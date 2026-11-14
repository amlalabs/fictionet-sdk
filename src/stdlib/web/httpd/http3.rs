//! HTTP/3 connection coordination over the QUIC stream carrier.

use std::convert::Infallible;
use std::sync::Arc;
use std::time::SystemTime;

use fictionet::stdlib::codec::{self, Wire};
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Charge, ChargedBytes, Child, ChildId, Chunk, Closing, Env, Layer,
    Mux, MuxCommand, MuxEvent, MuxOp, ScopeSource, Slots, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::protocols::{fields::Fields, http2::ErrorCode, http3 as wire, qpack};
use fictionet::stdlib::services::quic::{
    Control, ControlCommand, ControlEvent, Dir, Quic, Stream, VarInt,
};

use super::http2::RequestHead;
use super::response::Dates;
use super::{
    Ending, ExchangeCommand, ExchangeEvent, HttpExchange, Limits, Opening, RequestTrailers,
};
use fictionet_buf::Audit;
use wire::error_code as code;

type Input = MuxEvent<ByteStream<VarInt>, Control, Stream>;
type Output = MuxCommand<ByteStream<VarInt>, Control>;
type Up = MuxEvent<HttpExchange, Top, Opening>;
type Command = MuxCommand<HttpExchange, Top>;
type Reader = codec::Stream<wire::StreamItems, ChargedBytes>;
/// The connection's environment, with its streams' timers.
type Http3Env<'e> = Env<'e, (), Timer>;

/// A stream's deadline, named by the stream's channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Timer {
    /// A request's head has not all arrived within the header timeout.
    Head(ChildId),
    /// Bytes queued on a stream have not all been written within the
    /// write timeout.
    Write(ChildId),
}

impl Timer {
    /// The channel whose deadline this is.
    fn channel(self) -> ChildId {
        match self {
            Timer::Head(id) | Timer::Write(id) => id,
        }
    }
}

const WINDOW: u64 = 16 * 1024;
// One decoded frame and its message event can coexist. Header decoding
// additionally holds field descriptors and expanded strings. This reserve
// belongs to the synchronous codec call, never to escaped output.
const SCRATCH: usize = 2 * wire::MAX_FRAME
    + 4 * qpack::MAX_FIELD_SECTION_SIZE as usize
    + 4 * qpack::MAX_FIELDS * size_of::<qpack::Field>()
    + 4 * qpack::MAX_STRING;

/// What an HTTP/3 server connection shows its peer besides its responses:
/// the SETTINGS it sends, the unidirectional streams it opens, reserved
/// frames, and the [`qpack::Policy`] it compresses fields with.
///
/// A world picks one per server with
/// [`Server::http3_profile`](super::Server::http3_profile) or
/// [`Responder::http3_profile`](super::Responder::http3_profile), which
/// check it once, so its HTTP/3 looks like the server it stands for.
/// [`Standard`] is the default. The connection enforces what a profile
/// advertises: the QPACK limits bound its decoder, and the field section
/// size bounds requests.
///
/// ```
/// use fictionet::stdlib::protocols::qpack::{self, Huffman, Policy};
/// use fictionet::stdlib::web::httpd::{Http3Profile, Http3Setting, Http3Stream};
///
/// /// A static-only server that sends no field section size.
/// struct Small;
/// impl Http3Profile for Small {
///     fn qpack(&self) -> &dyn Policy {
///         &qpack::StaticOnly { huffman: Huffman::Shorter }
///     }
///     fn settings(&self) -> &[Http3Setting] {
///         &[Http3Setting::QpackTableCapacity(0), Http3Setting::QpackBlockedStreams(0)]
///     }
///     fn streams(&self) -> &[Http3Stream] {
///         &[Http3Stream::Control, Http3Stream::Decoder]
///     }
///     fn reserved_frames(&self) -> &[&'static [u8]] { &[] }
/// }
/// ```
pub trait Profile: Send + Sync {
    /// How the connection's QPACK encoder uses the peer's table and writes
    /// fields.
    fn qpack(&self) -> &dyn qpack::Policy;

    /// SETTINGS entries, in the order they are sent. A QPACK limit left out
    /// is zero (RFC 9114 section 7.2.4.1).
    fn settings(&self) -> &[Setting];

    /// The unidirectional streams opened when the connection starts, in
    /// order. The control stream must be among them. A decoder stream is
    /// needed when the profile advertises a table capacity, and an encoder
    /// stream when its policy may use the peer's table (RFC 9204 section
    /// 4.2 lets a server leave either out otherwise).
    fn streams(&self) -> &[Local];

    /// Payloads of reserved frames (RFC 9114 section 7.2.8) sent once per
    /// connection, just before the first response HEADERS. Each gets its
    /// own reserved type.
    fn reserved_frames(&self) -> &[&'static [u8]];
}

/// One entry a [`Profile`] puts in SETTINGS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Setting {
    /// SETTINGS_MAX_FIELD_SECTION_SIZE. The connection advertises and
    /// enforces this value, lowered to its [`Limits`] head size and to
    /// [`wire::MAX_FIELD_SECTION_SIZE`].
    FieldSectionSize(u64),
    /// SETTINGS_QPACK_MAX_TABLE_CAPACITY, the decoder's table limit. At most
    /// [`qpack::MAX_TABLE_CAPACITY`].
    QpackTableCapacity(u64),
    /// SETTINGS_QPACK_BLOCKED_STREAMS. At most [`qpack::MAX_BLOCKED_STREAMS`].
    QpackBlockedStreams(u64),
    /// A reserved identifier of the form 0x1f * N + 0x21 with a value of the
    /// same form, both drawn for each connection (RFC 9114 section 7.2.4.1).
    Reserved,
}

/// A unidirectional stream a [`Profile`] opens.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Local {
    /// The control stream, which starts with SETTINGS.
    Control,
    /// The QPACK encoder stream.
    Encoder,
    /// The QPACK decoder stream.
    Decoder,
    /// A stream of a reserved type (RFC 9114 section 6.2.3), drawn for each
    /// connection, carrying these bytes and then closed. Peers ignore it.
    Reserved(&'static [u8]),
}

/// The default [`Profile`]. It advertises a 4096-byte table with 16 blocked
/// streams and its field section size, opens the control, encoder and
/// decoder streams, sends no reserved frames, and encodes with
/// [`qpack::Selective`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Standard;

impl Profile for Standard {
    fn qpack(&self) -> &dyn qpack::Policy {
        &qpack::Selective
    }
    fn settings(&self) -> &[Setting] {
        const SETTINGS: [Setting; 3] = [
            Setting::FieldSectionSize(wire::MAX_FIELD_SECTION_SIZE),
            Setting::QpackTableCapacity(4096),
            Setting::QpackBlockedStreams(16),
        ];
        &SETTINGS
    }
    fn streams(&self) -> &[Local] {
        &[Local::Control, Local::Encoder, Local::Decoder]
    }
    fn reserved_frames(&self) -> &[&'static [u8]] {
        &[]
    }
}

/// Why a [`Profile`] cannot serve a connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProfileError {
    /// This SETTINGS entry appears more than once.
    RepeatedSetting(Setting),
    /// The table capacity is above [`qpack::MAX_TABLE_CAPACITY`].
    TableCapacity(u64),
    /// The blocked streams are above [`qpack::MAX_BLOCKED_STREAMS`].
    BlockedStreams(u64),
    /// The profile opens this many control streams, not one.
    ControlStreams(usize),
    /// This QPACK stream is opened more than once.
    RepeatedStream(Local),
    /// The profile advertises a table capacity but opens no decoder stream.
    NoDecoderStream,
    /// The policy may use the peer's table but the profile opens no
    /// encoder stream.
    NoEncoderStream,
    /// The profile opens more unidirectional streams than the 255 a
    /// connection counts.
    TooManyStreams(usize),
}

impl std::fmt::Display for ProfileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::RepeatedSetting(s) => write!(f, "the HTTP/3 profile repeats {s:?}"),
            Self::TableCapacity(v) => write!(
                f,
                "the HTTP/3 profile's QPACK table capacity {v} is above {}",
                qpack::MAX_TABLE_CAPACITY
            ),
            Self::BlockedStreams(v) => write!(
                f,
                "the HTTP/3 profile's {v} QPACK blocked streams are above {}",
                qpack::MAX_BLOCKED_STREAMS
            ),
            Self::ControlStreams(n) => {
                write!(f, "the HTTP/3 profile opens {n} control streams, not one")
            }
            Self::RepeatedStream(s) => write!(f, "the HTTP/3 profile opens {s:?} twice"),
            Self::NoDecoderStream => f.write_str(
                "the HTTP/3 profile advertises a QPACK table but opens no decoder stream",
            ),
            Self::NoEncoderStream => f.write_str(
                "the HTTP/3 profile's policy uses a QPACK table but it opens no encoder stream",
            ),
            Self::TooManyStreams(n) => {
                write!(f, "the HTTP/3 profile opens {n} streams, more than 255")
            }
        }
    }
}

impl std::error::Error for ProfileError {}

/// A [`Profile`] checked once, with the limits every connection takes from
/// it. The builders that take a profile make one, so a profile that cannot
/// serve fails there, never when a client connects.
#[derive(Clone)]
pub struct Checked {
    /// None for [`Standard`], with no allocation.
    profile: Option<Arc<dyn Profile>>,
    limits: qpack::Settings,
    /// The advertised SETTINGS_MAX_FIELD_SECTION_SIZE, before lowering.
    fields: Option<u64>,
}

impl Checked {
    /// Checks that `profile` names each SETTINGS entry at most once, stays
    /// within the QPACK codec's maxima, opens one control stream, and opens
    /// the QPACK streams its limits and policy need, each at most once.
    pub fn new(profile: impl Profile + 'static) -> Result<Self, ProfileError> {
        let (limits, fields) = check(&profile)?;
        Ok(Self {
            profile: Some(Arc::new(profile)),
            limits,
            fields,
        })
    }

    /// The profile itself.
    pub fn profile(&self) -> &dyn Profile {
        self.profile.as_deref().unwrap_or(&Standard)
    }

    /// The unidirectional streams a connection holds besides requests: the
    /// peer's control and QPACK streams, and the profile's own.
    pub fn unidirectional(&self) -> usize {
        3 + self.profile().streams().len()
    }
}

impl Default for Checked {
    /// [`Standard`].
    fn default() -> Self {
        let (limits, fields) = check(&Standard).expect("the standard profile serves");
        Self {
            profile: None,
            limits,
            fields,
        }
    }
}

impl std::fmt::Debug for Checked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Checked")
            .field("limits", &self.limits)
            .field("fields", &self.fields)
            .finish_non_exhaustive()
    }
}

/// The QPACK limits and field section size `profile` advertises, if it can
/// serve a connection.
fn check(profile: &dyn Profile) -> Result<(qpack::Settings, Option<u64>), ProfileError> {
    let mut capacity = None;
    let mut blocked = None;
    let mut fields = None;
    for setting in profile.settings() {
        let (slot, value) = match *setting {
            Setting::FieldSectionSize(v) => (&mut fields, v),
            Setting::QpackTableCapacity(v) => (&mut capacity, v),
            Setting::QpackBlockedStreams(v) => (&mut blocked, v),
            Setting::Reserved => continue,
        };
        if slot.replace(value).is_some() {
            return Err(ProfileError::RepeatedSetting(*setting));
        }
    }
    let capacity = capacity.unwrap_or(0);
    if capacity > qpack::MAX_TABLE_CAPACITY {
        return Err(ProfileError::TableCapacity(capacity));
    }
    let blocked = blocked.unwrap_or(0);
    let limits = usize::try_from(blocked)
        .ok()
        .and_then(|blocked| qpack::Settings::new(capacity, blocked))
        .ok_or(ProfileError::BlockedStreams(blocked))?;
    let streams = profile.streams();
    if streams.len() > usize::from(u8::MAX) {
        return Err(ProfileError::TooManyStreams(streams.len()));
    }
    let count = |kind: Local| streams.iter().filter(|s| **s == kind).count();
    match count(Local::Control) {
        1 => {}
        n => return Err(ProfileError::ControlStreams(n)),
    }
    for kind in [Local::Encoder, Local::Decoder] {
        if count(kind) > 1 {
            return Err(ProfileError::RepeatedStream(kind));
        }
    }
    if limits.table_capacity() != 0 && count(Local::Decoder) == 0 {
        return Err(ProfileError::NoDecoderStream);
    }
    if profile.qpack().capacity(qpack::MAX_TABLE_CAPACITY) != 0 && count(Local::Encoder) == 0 {
        return Err(ProfileError::NoEncoderStream);
    }
    Ok((limits, fields))
}

/// A reserved identifier, 0x1f * N + 0x21 below 2^62 (RFC 9114 sections
/// 6.2.3, 7.2.4.1 and 7.2.8).
fn reserved_id(entropy: &mut fictionet::Stream) -> u64 {
    const N: u64 = (wire::MAX_VARINT - 0x21) / 0x1f + 1;
    0x1f * (entropy.random_u64() % N) + 0x21
}

/// HTTP/3 for one server connection whose TLS configuration negotiates `h3`.
/// Compose below it a [`QuicLayer`](fictionet::stdlib::services::quic::QuicLayer),
/// and above it the same [`HttpExchange`] children as HTTP/2.
/// [`super::Responder::http3`] supplies the SDK's handler children.
///
/// A [`Profile`] sets what the connection advertises and how it encodes;
/// [`Standard`] is the default. QPACK accepts dynamic references within the
/// advertised limits. Responses reference only acknowledged inserts, so they
/// never block on QPACK. Server push and extended CONNECT are not enabled.
/// The peer must allow as many unidirectional streams as the profile opens.
///
/// Stream inputs, slots, response bytes and escaped request fields carry
/// budget charges. The existing allocating codecs run with a conservative
/// temporary reservation. This is not a whole-engine allocation proof.
#[derive(Audit)]
pub struct Http3 {
    scopes: ScopeSource,
    #[audit(skip)]
    limits: Limits,
    channels: Slots<Channel>,
    exchanges: Slots<ChildId>,
    initialized: bool,
    connected: bool,
    local_opened: u8,
    opening: bool,
    critical: Critical,
    #[audit(skip)]
    decoder: qpack::Table,
    #[audit(skip)]
    encoder: qpack::Encoder,
    #[audit(skip)]
    profile: Checked,
    reserved_sent: bool,
    decoder_charge: Option<Charge>,
    encoder_charge: Option<Charge>,
    decoder_output: DecoderFeedback,
    encoder_output: Option<Chunk>,
    peer_fields: u64,
    up: Option<Up>,
    close: Option<u64>,
    closing: bool,
    gone: bool,
    cursor: Option<ChildId>,
    send_cursor: Option<ChildId>,
    #[audit(skip)]
    dates: Dates,
    dates_charge: Option<Charge>,
    shutdown: Option<u64>,
    next_request: u64,
    goaway_sent: bool,
}

#[derive(Audit, Default)]
struct Critical {
    control: bool,
    encoder: bool,
    decoder: bool,
}

/// Observation of the production critical stream and completion guards.
#[cfg(feature = "explore")]
pub mod exploration {
    use super::{Critical, Sending, qpack, wire};
    use fictionet_buf::Chunk;

    /// The three critical stream kinds a peer can open.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum Kind {
        /// The control stream.
        Control,
        /// The QPACK encoder stream.
        Encoder,
        /// The QPACK decoder stream.
        Decoder,
    }

    /// The production uniqueness guard, with no enclosing connection state.
    #[derive(Default)]
    pub struct Streams(Critical);

    impl Streams {
        /// Applies the production admission decision.
        pub fn accept(&mut self, kind: Kind) -> Result<bool, u64> {
            self.0.accept(match kind {
                Kind::Control => wire::StreamHeader::Control,
                Kind::Encoder => wire::StreamHeader::QpackEncoder,
                Kind::Decoder => wire::StreamHeader::QpackDecoder,
            })
        }

        /// Every field held by the guard, in control, encoder, decoder order.
        pub fn key(&self) -> [bool; 3] {
            let Critical {
                control,
                encoder,
                decoder,
            } = self.0;
            [control, encoder, decoder]
        }
    }

    /// A disabled rule of the server's QPACK decoder feedback slot.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum FeedbackMutation {
        /// Keep every rule.
        #[default]
        None,
        /// Streams that make feedback keep reading while an instruction waits.
        Ungated,
        /// A reset stream's cancellation does not wait for the slot.
        CancelUngated,
    }

    /// The server's QPACK decoder feedback slot, with no enclosing connection.
    pub struct Feedback(super::DecoderFeedback);

    impl Feedback {
        /// An empty slot with one rule optionally disabled.
        pub fn new(mutation: FeedbackMutation) -> Self {
            Self(super::DecoderFeedback {
                output: None,
                mutation,
            })
        }

        /// Whether the server pauses streams that can make feedback.
        pub fn waiting(&self) -> bool {
            self.0.waiting()
        }

        /// Whether the server holds back a reset stream's cancellation.
        pub fn cancel_waits(&self) -> bool {
            self.0.cancel_waits()
        }

        /// Holds an instruction to send, as the server does. The slot must
        /// be empty; a server that holds a second one stops.
        pub fn hold(
            &mut self,
            budget: &fictionet_buf::Budget,
            instruction: qpack::DecoderInstruction,
        ) -> bool {
            self.0.hold(budget, instruction)
        }

        /// Whether an instruction is waiting.
        pub fn is_some(&self) -> bool {
            self.0.is_some()
        }

        /// Takes the waiting instruction's bytes, as the decoder stream does.
        pub fn take(&mut self) -> Option<Chunk> {
            self.0.take()
        }

        /// The waiting bytes, the slot's only state besides its rule.
        pub fn key(&self) -> Option<Vec<u8>> {
            self.0.output.as_deref().map(<[u8]>::to_vec)
        }
    }

    /// Takes a QPACK table's lifetime reservation as the server does, for
    /// the decoder table it builds when the connection starts.
    pub fn reserve_table(
        budget: &fictionet_buf::Budget,
        table: &qpack::Table,
    ) -> Option<fictionet_buf::Charge> {
        super::reserve_table(budget, table, table.most_held())
    }

    /// A production send whose bytes have all been handed to the transport.
    pub struct Completion(Sending);

    impl Completion {
        /// Starts with an empty pending buffer and the given outstanding count.
        pub fn new(flight: u64) -> Self {
            Self(Sending {
                bytes: Chunk::default(),
                flight,
                body: 0,
            })
        }

        /// Applies the production completion decision.
        pub fn complete(&mut self, bytes: u64) -> Option<bool> {
            self.0.complete(bytes).ok()
        }

        /// All mutable state. The other fields are fixed by this wrapper's API.
        pub fn key(&self) -> u64 {
            let Sending {
                bytes,
                flight,
                body,
            } = &self.0;
            assert!(bytes.is_empty());
            assert_eq!(*body, 0);
            *flight
        }
    }
}

impl Critical {
    fn accept(&mut self, header: wire::StreamHeader) -> Result<bool, u64> {
        let seen = match header {
            wire::StreamHeader::Control => &mut self.control,
            wire::StreamHeader::QpackEncoder => &mut self.encoder,
            wire::StreamHeader::QpackDecoder => &mut self.decoder,
            wire::StreamHeader::Push(_) => return Err(code::STREAM_CREATION_ERROR),
            wire::StreamHeader::Unknown(_) => return Ok(false),
        };
        if *seen {
            return Err(code::STREAM_CREATION_ERROR);
        }
        *seen = true;
        Ok(true)
    }
}

#[derive(Audit)]
struct Sending {
    bytes: Chunk,
    flight: u64,
    body: u64,
}

impl Sending {
    fn complete(&mut self, bytes: u64) -> Result<bool, ()> {
        if bytes > self.flight {
            return Err(());
        }
        self.flight -= bytes;
        Ok(self.flight == 0 && self.bytes.is_empty())
    }
}

#[derive(Audit)]
struct Channel {
    lower: Child,
    stream: u64,
    local: Option<Local>,
    critical: bool,
    input: Reader,
    #[audit(skip)]
    request: Option<wire::RequestStream>,
    peer_encoder: bool,
    blocked: Option<(qpack::BlockedSection, Charge)>,
    cancelled: bool,
    exchange: Option<ChildId>,
    pending: Option<ExchangeEvent>,
    input_done: bool,
    trailers: Option<RequestTrailers>,
    receive_due: u64,
    receive_credit: u64,
    send_credit: u64,
    app_credit: u64,
    app_due: u64,
    sending: Option<Sending>,
    written: u64,
    report_written: bool,
    response_started: bool,
    finish: bool,
    fin_sent: bool,
    reset: Option<u64>,
    stop_sent: bool,
    reset_sent: bool,
    retiring: bool,
    lost: bool,
}

impl Channel {
    fn new(
        lower: Child,
        stream: Stream,
        local: Option<Local>,
        budget: &Budget,
        limit: u64,
    ) -> Self {
        let id = u64::from(stream.id);
        let request = (!stream.local && stream.id.dir() == Dir::Bi).then(|| {
            wire::RequestStream::new(id, wire::MessageSide::Request, false)
                .expect("client bidirectional stream")
                .with_field_limit(limit)
        });
        let decoder = if request.is_some() {
            wire::StreamItems::request()
        } else {
            wire::StreamItems::unidirectional()
        };
        Self {
            lower,
            stream: id,
            local,
            critical: local.is_some_and(|l| !matches!(l, Local::Reserved(_))),
            input: codec::Stream::in_storage(decoder, 0, ChargedBytes::new(budget)),
            request,
            peer_encoder: false,
            blocked: None,
            cancelled: false,
            exchange: None,
            pending: None,
            input_done: stream.local,
            trailers: None,
            receive_due: if stream.local {
                0
            } else {
                wire::MAX_FRAME as u64
            },
            receive_credit: 0,
            send_credit: 0,
            app_credit: 0,
            app_due: 0,
            sending: None,
            written: 0,
            report_written: false,
            response_started: false,
            finish: false,
            fin_sent: false,
            reset: None,
            // A local unidirectional stream has no receiving side to stop.
            stop_sent: local.is_some(),
            reset_sent: false,
            retiring: false,
            lost: false,
        }
    }

    /// Resets the stream, channel `id`, with `code`. Its deadlines go.
    fn cancel(&mut self, env: &mut Http3Env<'_>, id: ChildId, code: u64) {
        self.reset.get_or_insert(code);
        self.pending = None;
        self.trailers = None;
        self.sending = None;
        self.input_done = true;
        self.receive_due = 0;
        self.app_due = 0;
        env.disarm(&Timer::Head(id));
        env.disarm(&Timer::Write(id));
    }
}

impl Http3 {
    /// A server connection with these per-request limits and the
    /// [`Standard`] profile.
    pub fn new(scopes: &ScopeSource, limits: Limits) -> Self {
        let streams = (limits.streams as usize).min(4096);
        let profile = Checked::default();
        Self {
            scopes: scopes.clone(),
            limits,
            channels: Slots::new(scopes, streams + profile.unidirectional()),
            exchanges: Slots::new(scopes, streams),
            initialized: false,
            connected: false,
            local_opened: 0,
            opening: false,
            critical: Critical::default(),
            decoder: qpack::Table::new(profile.limits.table_capacity()),
            encoder: qpack::Encoder::new(0, wire::MAX_FIELD_SECTION_SIZE),
            profile,
            reserved_sent: false,
            decoder_charge: None,
            encoder_charge: None,
            decoder_output: DecoderFeedback::default(),
            encoder_output: None,
            peer_fields: u64::MAX,
            up: None,
            close: None,
            closing: false,
            gone: false,
            cursor: None,
            send_cursor: None,
            dates: Dates::new(None),
            dates_charge: None,
            shutdown: None,
            next_request: 0,
            goaway_sent: false,
        }
    }

    /// Dates response heads from the world's clock.
    pub fn date(mut self, start: SystemTime) -> Self {
        self.dates = Dates::new(Some(start));
        self
    }

    /// Chooses what this connection advertises and how it encodes, before
    /// it opens.
    pub fn profile(mut self, profile: Checked) -> Self {
        assert!(!self.initialized, "the profile precedes the connection");
        self.decoder = qpack::Table::new(profile.limits.table_capacity());
        let streams = (self.limits.streams as usize).min(4096);
        self.channels = Slots::new(&self.scopes, streams + profile.unidirectional());
        self.profile = profile;
        self
    }

    /// Rejects requests not yet admitted and drains existing exchanges.
    /// The GOAWAY cutoff is the next request identifier beyond every request
    /// already admitted, so an out-of-order lower identifier can still arrive.
    /// The transport remains open to retransmit responses and GOAWAY until
    /// the peer closes it or its idle timeout expires. Local write completion
    /// only means QUIC accepted bytes; it cannot authorize discarding them.
    pub fn graceful_shutdown(&mut self) {
        self.shutdown.get_or_insert(self.next_request);
    }

    fn field_limit(&self) -> u64 {
        (self.limits.head.head as u64)
            .min(wire::MAX_FIELD_SECTION_SIZE)
            .min(self.profile.fields.unwrap_or(u64::MAX))
    }

    fn init(&mut self, budget: &Budget) -> bool {
        if self.initialized {
            return true;
        }
        let streams = (self.limits.streams as usize).min(4096);
        let unidirectional = self.profile.unidirectional();
        let Some(channels) = Slots::with_budget(&self.scopes, streams + unidirectional, budget)
        else {
            return false;
        };
        let Some(exchanges) = Slots::with_budget(&self.scopes, streams, budget) else {
            return false;
        };
        let Some(dates) = budget.charge(self.dates.held()) else {
            return false;
        };
        let Some(decoder) = reserve_table(budget, &self.decoder, self.decoder.most_held()) else {
            return false;
        };
        self.channels = channels;
        self.exchanges = exchanges;
        self.dates_charge = Some(dates);
        self.decoder_charge = Some(decoder);
        self.initialized = true;
        true
    }

    fn fail(&mut self, env: &mut Http3Env<'_>, code: u64) {
        if !self.closing {
            self.close = Some(code);
            self.close(env);
        }
    }

    /// The connection is closing: no stream waits for time any more.
    fn close(&mut self, env: &mut Http3Env<'_>) {
        self.closing = true;
        env.disarm_where(|_| true);
    }

    /// Arms `timer` for `timeout` from now, unless the connection is
    /// closing. A timeout that has already elapsed acts immediately.
    fn arm(&mut self, env: &mut Http3Env<'_>, timer: Timer, timeout: std::time::Duration) {
        if !self.closing {
            let at = env.now() + timeout;
            if at <= env.now() {
                let Ok(()) = self.on_timer(env, timer);
                return;
            }
            // A refused time is noted in the environment, which ends the
            // stack.
            let _ = env.arm(timer, at);
        }
    }

    /// The next command a cancellation owes: the connection's close, or,
    /// for channel `id` once reset, its stop, its reset, and its retirement
    /// in that order.
    fn take_cancelled(&mut self, id: Option<ChildId>) -> Option<Output> {
        if let Some(code) = self.close.take() {
            return Some(MuxCommand::control(ControlCommand::Close(
                VarInt::from_u64(code).unwrap(),
            )));
        }
        let channel = self.channels.get_mut(id?)?;
        let code = VarInt::from_u64(channel.reset?).unwrap();
        if !channel.stop_sent {
            channel.stop_sent = true;
            return Some(channel.lower.send(StreamCommand::StopReceive(code)));
        }
        if !channel.reset_sent && channel.request.is_some() {
            channel.reset_sent = true;
            return Some(channel.lower.send(StreamCommand::ResetSend(code)));
        }
        channel.retiring = true;
        Some(MuxCommand::from_op(MuxOp::Close(
            channel.lower.id(),
            Closing::Done,
        )))
    }

    fn channel(&self, lower: ChildId) -> Option<ChildId> {
        self.channels
            .ids()
            .find(|&id| self.channels.get(id).unwrap().lower.id() == lower)
    }

    fn error(&mut self, env: &mut Http3Env<'_>, id: ChildId, error: wire::Error) {
        match error {
            wire::Error::Qpack(
                qpack::Error::FieldSectionTooLarge | qpack::Error::TooManyFields,
            ) => {
                self.channels
                    .get_mut(id)
                    .unwrap()
                    .cancel(env, id, code::EXCESSIVE_LOAD);
            }
            wire::Error::Message(_) | wire::Error::Incomplete => {
                self.channels.get_mut(id).unwrap().cancel(
                    env,
                    id,
                    error.application_code().unwrap(),
                );
            }
            _ => self.fail(
                env,
                error.application_code().unwrap_or(code::INTERNAL_ERROR),
            ),
        }
    }

    fn fields(budget: &Budget, head: wire::HeaderList) -> Option<Fields> {
        let mut fields = Fields::new();
        for field in head.fields {
            let kept = fields
                .write(
                    budget,
                    field.name.len() + field.value.len(),
                    field.never_index,
                    |out| {
                        let (name, rest) = out.split_at_mut(field.name.len());
                        name.copy_from_slice(&field.name);
                        rest[..field.value.len()].copy_from_slice(&field.value);
                        Ok::<_, Infallible>((field.name.len(), field.value.len()))
                    },
                )
                .ok()?;
            if !kept {
                return None;
            }
        }
        Some(fields)
    }

    fn item(&mut self, env: &mut Http3Env<'_>, id: ChildId, item: wire::StreamItem) {
        match item {
            wire::StreamItem::Header(header) => {
                match self.critical.accept(header) {
                    Err(code) => {
                        self.fail(env, code);
                        return;
                    }
                    Ok(critical) => self.channels.get_mut(id).unwrap().critical = critical,
                }
                let channel = self.channels.get_mut(id).unwrap();
                channel.peer_encoder = header == wire::StreamHeader::QpackEncoder;
                // The prefix decoder ends before handing its buffered suffix on.
                let _ = channel.input.next();
                let empty = codec::Stream::in_storage(
                    wire::StreamItems::unidirectional(),
                    0,
                    ChargedBytes::new(env.budget()),
                );
                let old = std::mem::replace(&mut channel.input, empty);
                channel.input =
                    old.swap(wire::StreamItems::after_header(header, codec::Side::Client));
            }
            wire::StreamItem::EncoderInstruction(instruction) => {
                if self.decoder.apply(instruction).is_err() {
                    self.fail(env, code::QPACK_ENCODER_STREAM_ERROR);
                } else if let Some(increment) = self.decoder.take_increment() {
                    self.feedback(env, increment);
                }
            }
            wire::StreamItem::DecoderInstruction(instruction) => {
                if self.encoder.apply_instruction(instruction).is_err() {
                    self.fail(env, code::QPACK_DECODER_STREAM_ERROR);
                }
            }
            wire::StreamItem::Frame(frame) => {
                let channel = self.channels.get_mut(id).unwrap();
                let Some(request) = &mut channel.request else {
                    match frame {
                        wire::Frame::Settings(settings) => {
                            self.peer_fields = settings
                                .get(wire::setting::MAX_FIELD_SECTION_SIZE)
                                .unwrap_or(u64::MAX);
                            let peer_max = settings
                                .get(wire::setting::QPACK_MAX_TABLE_CAPACITY)
                                .unwrap_or(0);
                            let capacity = self
                                .profile
                                .profile()
                                .qpack()
                                .capacity(peer_max)
                                .min(peer_max);
                            // Required Insert Counts depend on the peer's
                            // maximum, but an encoder that never uses its
                            // table needs neither them nor table storage.
                            let mut encoder = qpack::Encoder::new(
                                if capacity == 0 { 0 } else { peer_max },
                                self.peer_fields,
                            );
                            let Some(charge) =
                                reserve_table(env.budget(), encoder.table(), encoder.most_held())
                            else {
                                self.fail(env, code::EXCESSIVE_LOAD);
                                return;
                            };
                            let capacity = capacity.min(encoder.table().max_capacity());
                            if capacity != 0 {
                                let instruction = encoder.set_capacity(capacity).unwrap();
                                self.encoder_output =
                                    styled(env.budget(), qpack::MAX_INTEGER_BYTES, |out| {
                                        instruction.write_styled(
                                            self.profile.profile().qpack().style(),
                                            out,
                                        )
                                    });
                                if self.encoder_output.is_none() {
                                    self.fail(env, code::EXCESSIVE_LOAD);
                                    return;
                                }
                            }
                            self.encoder = encoder;
                            self.encoder_charge = Some(charge);
                        }
                        // No push was promised, so no push can be cancelled.
                        wire::Frame::CancelPush(_) => self.fail(env, code::ID_ERROR),
                        // RFC 9218 section 7.2: a priority update for a push
                        // that was never promised is an H3_ID_ERROR, and no
                        // push was promised.
                        wire::Frame::PriorityUpdate {
                            element: wire::PriorityElement::Push(_),
                            ..
                        } => self.fail(env, code::ID_ERROR),
                        _ => {}
                    }
                    return;
                };
                let result = request.step(&frame, &self.decoder);
                self.request_result(env, id, result);
            }
        }
    }

    fn feedback(&mut self, env: &mut Http3Env<'_>, instruction: qpack::DecoderInstruction) {
        if !self.decoder_output.hold(env.budget(), instruction) {
            self.fail(env, code::EXCESSIVE_LOAD);
        }
    }

    fn request_result(
        &mut self,
        env: &mut Http3Env<'_>,
        id: ChildId,
        result: Result<wire::RequestResult, wire::Error>,
    ) {
        let event = match result {
            Err(error) => {
                self.error(env, id, error);
                return;
            }
            Ok(wire::RequestResult::Blocked(section)) => {
                let (count, bytes) = self
                    .channels
                    .ids()
                    .filter_map(|id| self.channels.get(id)?.blocked.as_ref())
                    .fold((0, 0), |(count, bytes), (s, _)| {
                        // An insert can make a retained section ready before
                        // the fair stream scan resumes it. It no longer counts
                        // against SETTINGS_QPACK_BLOCKED_STREAMS.
                        (
                            count
                                + usize::from(
                                    s.required_insert_count() > self.decoder.insert_count(),
                                ),
                            bytes + s.held(),
                        )
                    });
                if count >= self.profile.limits.blocked_streams() {
                    self.fail(env, code::QPACK_DECOMPRESSION_FAILED);
                    return;
                }
                if section.held() > qpack::MAX_BLOCKED_BYTES.saturating_sub(bytes) {
                    self.fail(env, code::EXCESSIVE_LOAD);
                    return;
                }
                let Some(charge) = env.budget().charge(section.held()) else {
                    self.fail(env, code::EXCESSIVE_LOAD);
                    return;
                };
                self.channels.get_mut(id).unwrap().blocked = Some((section, charge));
                return;
            }
            Ok(wire::RequestResult::Event { event, ack }) => {
                if let Some(ack) = ack {
                    self.feedback(env, ack);
                }
                match event {
                    Ok(event) => event,
                    Err(error) => {
                        self.error(env, id, error);
                        return;
                    }
                }
            }
        };
        match event {
            wire::Event::Headers(head) => {
                if head
                    .fields
                    .iter()
                    .filter(|f| !f.name.starts_with(b":"))
                    .count()
                    > self.limits.head.headers
                {
                    self.channels
                        .get_mut(id)
                        .unwrap()
                        .cancel(env, id, code::EXCESSIVE_LOAD);
                    return;
                }
                let Some(fields) = Self::fields(env.budget(), head) else {
                    self.channels
                        .get_mut(id)
                        .unwrap()
                        .cancel(env, id, code::EXCESSIVE_LOAD);
                    return;
                };
                let length = fields
                    .get(b"content-length")
                    .and_then(|v| std::str::from_utf8(v).ok()?.parse().ok());
                let channel = self.channels.get_mut(id).unwrap();
                if self.shutdown.is_some_and(|cutoff| channel.stream >= cutoff) {
                    channel.cancel(env, id, code::REQUEST_REJECTED);
                    return;
                }
                let Ok(child) = self.exchanges.insert(id) else {
                    channel.cancel(env, id, code::REQUEST_REJECTED);
                    return;
                };
                channel.exchange = Some(child.id());
                env.disarm(&Timer::Head(id));
                channel.app_due = WINDOW;
                self.next_request = self.next_request.max(channel.stream + 4);
                self.up = Some(MuxEvent::Opened(
                    child,
                    Opening {
                        head: RequestHead::http3(fields, length),
                        ended: false,
                        at: env.now(),
                    },
                    WINDOW,
                ));
            }
            wire::Event::Data(bytes) => {
                let channel = self.channels.get_mut(id).unwrap();
                match Chunk::copy_of(env.budget(), &bytes) {
                    Some(bytes) => channel.pending = Some(ExchangeEvent::Data(bytes)),
                    None => channel.cancel(env, id, code::EXCESSIVE_LOAD),
                }
            }
            wire::Event::Trailers(head) => {
                let fields = Self::fields(env.budget(), head);
                let channel = self.channels.get_mut(id).unwrap();
                match fields {
                    Some(fields) => channel.trailers = Some(RequestTrailers::new(fields)),
                    None => channel.cancel(env, id, code::EXCESSIVE_LOAD),
                }
            }
            wire::Event::Unknown(_) => {}
            _ => self.fail(env, code::FRAME_UNEXPECTED),
        }
    }

    fn read(&mut self, env: &mut Http3Env<'_>, id: ChildId) -> bool {
        let channel = self.channels.get_mut(id).unwrap();
        if channel.local.is_some()
            || channel.input_done
            || channel.pending.is_some()
            || channel.reset.is_some()
            || self.decoder_output.waiting() && (channel.request.is_some() || channel.peer_encoder)
        {
            return false;
        }
        let Some(_scratch) = env.budget().charge(SCRATCH) else {
            channel.cancel(env, id, code::EXCESSIVE_LOAD);
            if channel.critical {
                self.fail(env, code::EXCESSIVE_LOAD);
            }
            return true;
        };
        if let Some((section, _)) = &channel.blocked {
            if section.required_insert_count() > self.decoder.insert_count() {
                return false;
            }
            let (section, _charge) = channel.blocked.take().unwrap();
            let result = channel
                .request
                .as_mut()
                .unwrap()
                .resume(channel.stream, section.retry(&self.decoder));
            self.request_result(env, id, result);
            return true;
        }
        let before = channel.input.offset();
        let item = channel.input.next();
        let consumed = channel.input.offset() - before;
        channel.receive_due += consumed;
        if let Some(item) = item {
            match item {
                Ok(Ok(item)) => self.item(env, id, item),
                Ok(Err(error)) | Err(codec::Fail::Protocol(error)) => self.error(env, id, error),
                Err(codec::Fail::Truncated { .. }) => {
                    if channel.request.is_some() {
                        self.fail(env, code::FRAME_ERROR);
                    } else {
                        channel.cancel(env, id, code::NO_ERROR);
                    }
                }
                Err(_) => self.fail(env, code::EXCESSIVE_LOAD),
            }
            return true;
        }
        if channel.input.is_done() {
            channel.input_done = true;
            channel.receive_due = 0;
            if let Some(request) = &mut channel.request {
                match request.finish() {
                    Ok(()) => {
                        channel.pending = Some(match channel.trailers.take() {
                            Some(trailers) => ExchangeEvent::Trailers(trailers),
                            None => ExchangeEvent::End,
                        });
                    }
                    Err(error) => self.error(env, id, error),
                }
            } else if channel.critical {
                self.fail(env, code::CLOSED_CRITICAL_STREAM);
            } else {
                channel.cancel(env, id, code::NO_ERROR);
            }
            return true;
        }
        consumed != 0
    }

    fn encode_headers(
        &mut self,
        env: &mut Http3Env<'_>,
        stream: u64,
        status: Option<http::StatusCode>,
        headers: &http::HeaderMap,
    ) -> Option<Chunk> {
        let _scratch = env.budget().charge(SCRATCH)?;
        let date = if status.is_some() && !headers.contains_key(http::header::DATE) {
            self.dates.at(env.now())
        } else {
            None
        };
        let count = headers.len() + usize::from(status.is_some()) + usize::from(date.is_some());
        let size = headers
            .iter()
            .try_fold(0u64, |total, (name, value)| {
                if name.as_str().len() > qpack::MAX_STRING
                    || value.as_bytes().len() > qpack::MAX_STRING
                {
                    return None;
                }
                total.checked_add(
                    (name.as_str().len() + value.as_bytes().len()) as u64 + qpack::ENTRY_OVERHEAD,
                )
            })?
            .checked_add(if status.is_some() { 42 } else { 0 })?
            .checked_add(date.as_ref().map_or(0, |v| 36 + v.as_bytes().len() as u64))?;
        if count > qpack::MAX_FIELDS || size > self.peer_fields.min(wire::MAX_FIELD_SECTION_SIZE) {
            return None;
        }
        let mut fields = Vec::with_capacity(count);
        if let Some(status) = status {
            fields.push(qpack::Field::new(":status", status.as_str()));
        }
        for (name, value) in headers {
            if !matches!(
                name.as_str(),
                "connection" | "proxy-connection" | "keep-alive" | "transfer-encoding" | "upgrade"
            ) {
                let mut field = qpack::Field::new(name.as_str(), value.as_bytes());
                field.never_index = value.is_sensitive();
                fields.push(field);
            }
        }
        if let Some(date) = date {
            fields.push(qpack::Field::new("date", date.as_bytes()));
        }
        if fields.iter().map(qpack::Field::size).sum::<u64>() > self.peer_fields {
            return None;
        }
        if self.encoder_output.is_none() && self.encoder.table().capacity() != 0 {
            // An instruction is smaller than the RFC size of its field. Pay
            // for the entire batch before changing the encoder's table.
            let bound = fields.iter().map(qpack::Field::size).sum::<u64>() as usize;
            if let Some(mut bytes) = ChargedBytes::with_capacity(env.budget(), bound) {
                bytes
                    .fill(|out| {
                        for field in &fields {
                            if let Some(instruction) =
                                self.encoder.warm(field, self.profile.profile().qpack())
                            {
                                instruction
                                    .write_styled(self.profile.profile().qpack().style(), out)?;
                            }
                        }
                        Ok::<(), qpack::Error>(())
                    })
                    .expect("QPACK insertions fit the fields' RFC sizes");
                if !bytes.is_empty() {
                    bytes.trim();
                    self.encoder_output = Some(bytes.into_chunk());
                }
            }
        }
        let headers = wire::HeaderList { fields };
        let kind = if status.is_some() {
            wire::HeaderKind::Response
        } else {
            wire::HeaderKind::Trailers
        };
        let section = headers.section(&mut self.encoder, stream, kind).ok()?;
        let mut payload = Vec::new();
        section
            .write_styled(self.profile.profile().qpack().style(), &mut payload)
            .ok()?;
        // Reserved frames go once, before the first response HEADERS.
        let reserved: &[&[u8]] = if status.is_some() && !self.reserved_sent {
            self.profile.profile().reserved_frames()
        } else {
            &[]
        };
        let bound = reserved
            .iter()
            .try_fold(payload.len() + wire::MAX_FRAME_HEADER, |n, frame| {
                n.checked_add(frame.len() + wire::MAX_FRAME_HEADER)
            })?;
        let budget = env.budget().clone();
        let entropy = env.entropy();
        let bytes = styled(&budget, bound, |out| {
            use fictionet::stdlib::protocols::quic;
            for frame in reserved {
                quic::VarInt(reserved_id(entropy))
                    .write(out)
                    .map_err(drop)?;
                quic::VarInt(frame.len() as u64).write(out).map_err(drop)?;
                out.extend_from_slice(frame);
            }
            wire::Frame::Headers(payload).write(out).map_err(drop)
        })?;
        self.reserved_sent |= status.is_some();
        Some(bytes)
    }

    /// Takes an event from the connection below, in whole, in part, or
    /// not at all.
    fn admit_event(&mut self, env: &mut Http3Env<'_>, event: Input) -> Admit<Input> {
        if !self.init(env.budget()) {
            return Admit::Blocked(event);
        }
        match event {
            MuxEvent::Control(ControlEvent::Connected) => self.connected = true,
            MuxEvent::Control(ControlEvent::Unopened(_)) => {
                self.local_opened += 1;
                self.opening = false;
            }
            MuxEvent::Control(ControlEvent::Lost(_)) | MuxEvent::Control(ControlEvent::Ended) => {
                self.close(env);
                self.gone = true;
            }
            MuxEvent::Control(_) => {}
            MuxEvent::Opened(lower, stream, atomic) => {
                if self.closing {
                    return Admit::Closed(MuxEvent::Opened(lower, stream, atomic));
                }
                if stream.local && (stream.id.dir() != Dir::Uni || !self.opening) {
                    self.fail(env, code::STREAM_CREATION_ERROR);
                    return Admit::Taken;
                }
                if !stream.local && stream.id.dir() == Dir::Bi && u64::from(stream.id) % 4 != 0 {
                    self.fail(env, code::STREAM_CREATION_ERROR);
                    return Admit::Taken;
                }
                let local = stream
                    .local
                    .then(|| self.profile.profile().streams()[usize::from(self.local_opened)]);
                let channel = Channel::new(lower, stream, local, env.budget(), self.field_limit());
                let request = channel.request.is_some();
                let Ok(child) = self.channels.insert(channel) else {
                    self.fail(env, code::EXCESSIVE_LOAD);
                    return Admit::Taken;
                };
                if request {
                    self.arm(env, Timer::Head(child.id()), self.limits.header_timeout);
                }
                if stream.local {
                    self.local_opened += 1;
                    self.opening = false;
                }
            }
            MuxEvent::Credit(lower, amount) => {
                if let Some(id) = self.channel(lower) {
                    self.channels.get_mut(id).unwrap().send_credit = self
                        .channels
                        .get(id)
                        .unwrap()
                        .send_credit
                        .saturating_add(amount);
                }
            }
            MuxEvent::Closed(lower) => {
                if let Some(id) = self.channel(lower) {
                    let channel = self.channels.get_mut(id).unwrap();
                    if channel.critical && !self.closing {
                        self.fail(env, code::CLOSED_CRITICAL_STREAM);
                    } else {
                        channel.lost = true;
                        env.disarm(&Timer::Head(id));
                        env.disarm(&Timer::Write(id));
                    }
                }
            }
            MuxEvent::Child(lower, event) => {
                if let Some(id) = self.channel(lower) {
                    let channel = self.channels.get_mut(id).unwrap();
                    match event {
                        StreamEvent::Data(mut bytes) => {
                            if channel.input_done || channel.reset.is_some() {
                                return Admit::Taken;
                            }
                            // A QUIC delivery can contain the stream type and
                            // several instructions. Let the codec consume one
                            // item and change its input limit before admitting
                            // the charged remainder through the carrier again.
                            let n = channel.input.push(&bytes);
                            if n == 0 && !bytes.is_empty() {
                                return Admit::Blocked(MuxEvent::Child(
                                    lower,
                                    StreamEvent::Data(bytes),
                                ));
                            }
                            bytes.advance(n);
                            if !bytes.is_empty() {
                                return Admit::Partial(MuxEvent::Child(
                                    lower,
                                    StreamEvent::Data(bytes),
                                ));
                            }
                        }
                        StreamEvent::Ended => channel.input.end(),
                        StreamEvent::Written(bytes) => {
                            if channel.reset.is_none() {
                                let result = channel.sending.as_mut().map(|s| s.complete(bytes));
                                match result {
                                    Some(Ok(true)) => {
                                        let sent = channel.sending.take().unwrap();
                                        channel.written += sent.body;
                                        channel.report_written |= sent.body != 0;
                                        channel.app_due += sent.body;
                                        env.disarm(&Timer::Write(id));
                                    }
                                    Some(Ok(false)) => {
                                        if bytes != 0 {
                                            self.arm(
                                                env,
                                                Timer::Write(id),
                                                self.limits.write_timeout,
                                            );
                                        }
                                    }
                                    _ => self.fail(env, code::INTERNAL_ERROR),
                                }
                            }
                        }
                        StreamEvent::ReceiveReset(_)
                        | StreamEvent::SendStopped(_)
                        | StreamEvent::Reset => {
                            if channel.critical {
                                self.fail(env, code::CLOSED_CRITICAL_STREAM);
                            } else {
                                channel.cancel(env, id, code::REQUEST_CANCELLED);
                            }
                        }
                    }
                }
            }
        }
        Admit::Taken
    }
}

/// Writes at most `bound` bytes into a charged chunk.
fn styled<E>(
    budget: &Budget,
    bound: usize,
    write: impl FnOnce(&mut Vec<u8>) -> Result<(), E>,
) -> Option<Chunk> {
    let mut bytes = ChargedBytes::with_capacity(budget, bound)?;
    bytes.fill(write).ok()?;
    bytes.trim();
    Some(bytes.into_chunk())
}

/// Charges a QPACK table's lifetime reservation, `most_held`, once and
/// before the table holds anything. The table charges nothing per insert.
/// The table is read only by exploration, which can disable this rule.
#[cfg_attr(not(feature = "explore"), expect(unused_variables))]
fn reserve_table(budget: &Budget, table: &qpack::Table, most_held: usize) -> Option<Charge> {
    #[cfg(feature = "explore")]
    if table.mutation() == qpack::TableMutation::Unreserved {
        return Some(Charge::nothing(budget));
    }
    budget.charge(most_held)
}

/// The one QPACK decoder instruction waiting to be sent on the decoder
/// stream. Request streams and the peer's encoder stream pause while it
/// waits, and so does a stream reset's cancellation, so nothing ever makes
/// a second one. Nothing may replace a waiting acknowledgment: decoding
/// has already advanced the table's reported count.
#[derive(Audit, Default)]
struct DecoderFeedback {
    output: Option<Chunk>,
    #[cfg(feature = "explore")]
    #[audit(skip)]
    mutation: exploration::FeedbackMutation,
}

impl DecoderFeedback {
    /// Whether streams that can make feedback must pause.
    fn waiting(&self) -> bool {
        #[cfg(feature = "explore")]
        if self.mutation == exploration::FeedbackMutation::Ungated {
            return false;
        }
        self.output.is_some()
    }

    /// Whether a reset stream's cancellation must wait.
    fn cancel_waits(&self) -> bool {
        #[cfg(feature = "explore")]
        if self.mutation == exploration::FeedbackMutation::CancelUngated {
            return false;
        }
        self.output.is_some()
    }

    /// Holds `instruction` to send. False if its bytes cannot be charged.
    fn hold(&mut self, budget: &Budget, instruction: qpack::DecoderInstruction) -> bool {
        assert!(self.output.is_none());
        self.output = encode(budget, &instruction, qpack::MAX_INTEGER_BYTES);
        self.output.is_some()
    }

    /// Whether an instruction is waiting to be sent.
    fn is_some(&self) -> bool {
        self.output.is_some()
    }

    /// Takes the waiting instruction's bytes to send.
    fn take(&mut self) -> Option<Chunk> {
        self.output.take()
    }
}

fn encode<T: Wire>(budget: &Budget, value: &T, bound: usize) -> Option<Chunk> {
    let mut bytes = ChargedBytes::with_capacity(budget, bound)?;
    bytes.fill(|out| value.write(out)).ok()?;
    bytes.trim();
    Some(bytes.into_chunk())
}

fn data_frame(budget: &Budget, body: &[u8]) -> Option<Chunk> {
    use fictionet::stdlib::protocols::quic;
    let mut out = ChargedBytes::with_capacity(budget, body.len().checked_add(16)?)?;
    out.fill(|out| {
        quic::VarInt(0).write(out)?;
        quic::VarInt(body.len() as u64).write(out)?;
        out.extend_from_slice(body);
        Ok::<(), quic::Error>(())
    })
    .ok()?;
    Some(out.into_chunk())
}

impl Http3 {
    /// Visits the channel after the last visited, or the first: a stream
    /// cancelled to the peer's encoder, an event handed up, or input read.
    /// Returns whether anything moved.
    fn visit(&mut self, env: &mut Http3Env<'_>) -> bool {
        let next = self
            .channels
            .ids()
            .find(|id| self.cursor.is_none_or(|cursor| *id > cursor))
            .or_else(|| self.channels.ids().next());
        let Some(id) = next else {
            return false;
        };
        self.cursor = Some(id);
        let channel = self.channels.get_mut(id).unwrap();
        if !self.closing
            && self.profile.limits.table_capacity() != 0
            && channel.request.is_some()
            && !channel.cancelled
            && (channel.reset.is_some()
                || (channel.lost || channel.stop_sent) && !channel.input_done)
        {
            if self.decoder_output.cancel_waits() {
                return false;
            }
            channel.cancelled = true;
            channel.blocked = None;
            let stream = channel.stream;
            self.feedback(env, qpack::DecoderInstruction::StreamCancel(stream));
            env.made_output();
            return true;
        }
        let mut moved = false;
        if channel.lost || self.gone {
            if let Some(exchange) = channel.exchange.take() {
                self.exchanges.remove(exchange);
                self.up = Some(MuxEvent::Child(
                    exchange,
                    ExchangeEvent::Closed {
                        why: if channel.fin_sent && channel.reset.is_none() {
                            Ending::Done
                        } else {
                            Ending::Gone
                        },
                        written: channel.written,
                    },
                ));
            }
            self.channels.remove(id);
            env.disarm(&Timer::Head(id));
            env.disarm(&Timer::Write(id));
            // The channel's loss, or the connection's, is taken in.
            env.took_input();
            moved = true;
        } else if !self.closing {
            if let Some(exchange) = channel.exchange {
                if let Some(code) = channel.reset {
                    channel.exchange = None;
                    self.exchanges.remove(exchange);
                    self.up = Some(MuxEvent::Child(
                        exchange,
                        ExchangeEvent::Closed {
                            why: Ending::ApplicationReset(code),
                            written: channel.written,
                        },
                    ));
                    env.made_output();
                    moved = true;
                } else if channel.app_due != 0 && !channel.finish {
                    let amount = std::mem::take(&mut channel.app_due);
                    channel.app_credit += amount;
                    self.up = Some(MuxEvent::Credit(exchange, amount));
                    env.made_output();
                    moved = true;
                } else if let Some(event) = channel.pending.take() {
                    match event {
                        ExchangeEvent::Data(mut bytes) => {
                            if bytes.is_empty() {
                                // An empty piece is dropped.
                                env.took_input();
                                moved = true;
                            }
                            let n = (bytes.len() as u64).min(channel.receive_credit) as usize;
                            if n > 0 {
                                channel.receive_credit -= n as u64;
                                self.up = Some(MuxEvent::Child(
                                    exchange,
                                    ExchangeEvent::Data(bytes.split_to(n)),
                                ));
                                env.made_output();
                                moved = true;
                            }
                            if !bytes.is_empty() {
                                channel.pending = Some(ExchangeEvent::Data(bytes));
                            }
                        }
                        event => {
                            self.up = Some(MuxEvent::Child(exchange, event));
                            env.made_output();
                            moved = true;
                        }
                    }
                }
            }
            if self.up.is_none() && self.read(env, id) {
                env.took_input();
                moved = true;
            }
        }
        moved
    }
}

impl Layer for Http3 {
    type Lower = Quic;
    type Upper = Mux<HttpExchange, Top, Opening>;
    type Report = ();
    type Timer = Timer;
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Http3Env<'_>,
        event: Input,
    ) -> Result<Admit<Input>, Infallible> {
        Ok(self.admit_event(env, event))
    }

    fn on_command(
        &mut self,
        env: &mut Http3Env<'_>,
        command: Command,
    ) -> Result<Admit<Command>, Infallible> {
        let exchange = match command.op() {
            MuxOp::Child(id, _)
            | MuxOp::Credit(id, _)
            | MuxOp::Window(id, ..)
            | MuxOp::Close(id, _) => *id,
            MuxOp::Control(never) => match *never {},
        };
        let Some(&id) = self.exchanges.get(exchange) else {
            return Ok(Admit::Closed(command));
        };
        let channel = self.channels.get(id).unwrap();
        if channel.reset.is_some() || self.closing {
            return Ok(Admit::Closed(command));
        }
        if matches!(
            command.op(),
            MuxOp::Child(
                _,
                ExchangeCommand::Head(_)
                    | ExchangeCommand::Data(_)
                    | ExchangeCommand::Trailers(_)
                    | ExchangeCommand::End
            )
        ) && channel.sending.is_some()
        {
            return Ok(Admit::Blocked(command));
        }
        match command.into_op() {
            MuxOp::Credit(_, amount) | MuxOp::Window(_, amount, _) => {
                let channel = self.channels.get_mut(id).unwrap();
                channel.receive_credit = channel.receive_credit.saturating_add(amount);
            }
            MuxOp::Close(_, why) => {
                let code = match why {
                    Closing::Prohibited | Closing::ResourceShortage => code::REQUEST_REJECTED,
                    _ => code::INTERNAL_ERROR,
                };
                self.channels.get_mut(id).unwrap().cancel(env, id, code);
            }
            MuxOp::Child(_, command) => {
                let stream = self.channels.get(id).unwrap().stream;
                let (bytes, body, end) = match command {
                    ExchangeCommand::Head(head) => {
                        if self.channels.get(id).unwrap().response_started {
                            self.channels.get_mut(id).unwrap().cancel(
                                env,
                                id,
                                code::INTERNAL_ERROR,
                            );
                            return Ok(Admit::Taken);
                        }
                        let bytes =
                            self.encode_headers(env, stream, Some(head.status), &head.headers);
                        self.channels.get_mut(id).unwrap().response_started =
                            !head.status.is_informational();
                        (bytes, 0, head.end)
                    }
                    ExchangeCommand::Trailers(trailers) => {
                        (self.encode_headers(env, stream, None, &trailers), 0, true)
                    }
                    ExchangeCommand::Data(bytes) => {
                        let channel = self.channels.get_mut(id).unwrap();
                        if !channel.response_started || bytes.len() as u64 > channel.app_credit {
                            channel.cancel(env, id, code::INTERNAL_ERROR);
                            return Ok(Admit::Taken);
                        }
                        channel.app_credit -= bytes.len() as u64;
                        let length = bytes.len();
                        (data_frame(env.budget(), &bytes), length as u64, false)
                    }
                    ExchangeCommand::End => {
                        self.channels.get_mut(id).unwrap().finish = true;
                        return Ok(Admit::Taken);
                    }
                    ExchangeCommand::Reset(reason) => {
                        let code = match reason {
                            ErrorCode::Cancel => code::REQUEST_CANCELLED,
                            ErrorCode::RefusedStream => code::REQUEST_REJECTED,
                            ErrorCode::ProtocolError => code::MESSAGE_ERROR,
                            _ => code::INTERNAL_ERROR,
                        };
                        self.channels.get_mut(id).unwrap().cancel(env, id, code);
                        return Ok(Admit::Taken);
                    }
                };
                let channel = self.channels.get_mut(id).unwrap();
                if let Some(bytes) = bytes {
                    channel.sending = Some(Sending {
                        bytes,
                        flight: 0,
                        body,
                    });
                    channel.finish |= end;
                    self.arm(env, Timer::Write(id), self.limits.write_timeout);
                } else {
                    channel.cancel(env, id, code::EXCESSIVE_LOAD);
                }
            }
            MuxOp::Control(never) => match never {},
        }
        Ok(Admit::Taken)
    }

    fn advance(&mut self, env: &mut Http3Env<'_>) -> Result<bool, Infallible> {
        if !self.init(env.budget()) {
            return Ok(false);
        }
        // The channels in turn, from the one after the last visited, each
        // once, until one moves.
        for _ in 0..self.channels.len() {
            if self.up.is_some() {
                break;
            }
            if self.visit(env) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn take_command(&mut self, env: &mut Http3Env<'_>) -> Option<Output> {
        if let Some(command) = self.take_cancelled(None) {
            return Some(command);
        }
        if self.closing {
            return None;
        }
        if self.connected
            && usize::from(self.local_opened) < self.profile.profile().streams().len()
            && !self.opening
        {
            self.opening = true;
            // A reserved stream is optional: a peer that allows too few
            // streams for it still gets the critical ones.
            let next = self.profile.profile().streams()[usize::from(self.local_opened)];
            return Some(MuxCommand::control(if matches!(next, Local::Reserved(_)) {
                ControlCommand::OpenIfAllowed(Dir::Uni)
            } else {
                ControlCommand::OpenOrClose {
                    direction: Dir::Uni,
                    error: VarInt::from_u32(code::STREAM_CREATION_ERROR as u32),
                }
            }));
        }
        let ready = |id: ChildId| {
            let channel = self.channels.get(id).unwrap();
            channel.receive_due > 0
                || channel.reset.is_some() && !channel.retiring
                || channel.local.is_some() && !channel.response_started
                || channel.sending.is_none()
                    && match channel.local {
                        Some(Local::Encoder) => self.encoder_output.is_some(),
                        Some(Local::Decoder) => self.decoder_output.is_some(),
                        _ => false,
                    }
                || channel
                    .sending
                    .as_ref()
                    .is_some_and(|s| !s.bytes.is_empty() && channel.send_credit > 0)
                || channel.finish
                    && channel.sending.is_none()
                    && (!channel.fin_sent || !channel.stop_sent)
                || channel.local == Some(Local::Control)
                    && self.shutdown.is_some()
                    && !self.goaway_sent
                    && channel.sending.is_none()
        };
        let id = self
            .channels
            .ids()
            .find(|id| self.send_cursor.is_none_or(|cursor| *id > cursor) && ready(*id))
            .or_else(|| self.channels.ids().find(|id| ready(*id)))?;
        self.send_cursor = Some(id);
        if let Some(command) = self.take_cancelled(Some(id)) {
            return Some(command);
        }
        let channel = self.channels.get_mut(id).unwrap();
        if channel.receive_due > 0 {
            return Some(
                channel
                    .lower
                    .grant(std::mem::take(&mut channel.receive_due)),
            );
        }
        if let Some(local) = channel.local
            && !channel.response_started
        {
            use fictionet::stdlib::protocols::quic;
            let budget = env.budget().clone();
            let entropy = env.entropy();
            let bytes = match local {
                Local::Control => {
                    let entries = self
                        .profile
                        .profile()
                        .settings()
                        .iter()
                        .map(|setting| {
                            let (id, value) = match *setting {
                                Setting::FieldSectionSize(_) => {
                                    (wire::setting::MAX_FIELD_SECTION_SIZE, self.field_limit())
                                }
                                Setting::QpackTableCapacity(_) => (
                                    wire::setting::QPACK_MAX_TABLE_CAPACITY,
                                    self.profile.limits.table_capacity(),
                                ),
                                Setting::QpackBlockedStreams(_) => (
                                    wire::setting::QPACK_BLOCKED_STREAMS,
                                    self.profile.limits.blocked_streams() as u64,
                                ),
                                Setting::Reserved => (reserved_id(entropy), reserved_id(entropy)),
                            };
                            wire::Setting { id, value }
                        })
                        .collect();
                    let frame = wire::Frame::Settings(wire::Settings { entries });
                    styled(
                        env.budget(),
                        1 + wire::MAX_FRAME_HEADER + wire::MAX_SETTINGS_BYTES,
                        |out| {
                            out.push(0);
                            frame.write(out)
                        },
                    )?
                }
                Local::Encoder => Chunk::copy_of(env.budget(), &[2])?,
                Local::Decoder => Chunk::copy_of(env.budget(), &[3])?,
                Local::Reserved(payload) => styled(&budget, 8 + payload.len(), |out| {
                    quic::VarInt(reserved_id(entropy)).write(out)?;
                    out.extend_from_slice(payload);
                    Ok::<(), quic::Error>(())
                })?,
            };
            // A reserved stream ends after its bytes.
            let finish = matches!(local, Local::Reserved(_));
            let channel = self.channels.get_mut(id).unwrap();
            channel.response_started = true;
            channel.finish = finish;
            channel.sending = Some(Sending {
                bytes,
                flight: 0,
                body: 0,
            });
            self.arm(env, Timer::Write(id), self.limits.write_timeout);
            if let Some(command) = self.take_cancelled(Some(id)) {
                return Some(command);
            }
        }
        let channel = self.channels.get_mut(id).unwrap();
        if channel.sending.is_none() {
            let bytes = match channel.local {
                Some(Local::Encoder) => self.encoder_output.take(),
                Some(Local::Decoder) => self.decoder_output.take(),
                _ => None,
            };
            if let Some(bytes) = bytes {
                channel.sending = Some(Sending {
                    bytes,
                    flight: 0,
                    body: 0,
                });
                self.arm(env, Timer::Write(id), self.limits.write_timeout);
                if let Some(command) = self.take_cancelled(Some(id)) {
                    return Some(command);
                }
            }
        }
        let channel = self.channels.get_mut(id).unwrap();
        if channel.local == Some(Local::Control)
            && channel.sending.is_none()
            && !self.goaway_sent
            && let Some(cutoff) = self.shutdown
        {
            let bytes = encode(env.budget(), &wire::Frame::Goaway(cutoff), 24)?;
            channel.sending = Some(Sending {
                bytes,
                flight: 0,
                body: 0,
            });
            self.goaway_sent = true;
            self.arm(env, Timer::Write(id), self.limits.write_timeout);
            if let Some(command) = self.take_cancelled(Some(id)) {
                return Some(command);
            }
        }
        let channel = self.channels.get_mut(id).unwrap();
        if let Some(sending) = &mut channel.sending {
            let length = (sending.bytes.len() as u64).min(channel.send_credit) as usize;
            if length > 0 {
                channel.send_credit -= length as u64;
                sending.flight += length as u64;
                return Some(
                    channel
                        .lower
                        .send(StreamCommand::Write(sending.bytes.split_to(length))),
                );
            }
        }
        if channel.finish && channel.sending.is_none() {
            if !channel.fin_sent {
                channel.fin_sent = true;
                return Some(channel.lower.send(StreamCommand::End));
            }
            if !channel.stop_sent {
                channel.stop_sent = true;
                return Some(
                    channel
                        .lower
                        .send(StreamCommand::StopReceive(VarInt::from_u32(
                            code::NO_ERROR as u32,
                        ))),
                );
            }
        }
        None
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Up> {
        self.up.take().or_else(|| self.take_urgent(_env))
    }

    fn take_urgent(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Up> {
        let id = self.channels.ids().find(|&id| {
            let c = self.channels.get(id).unwrap();
            c.exchange.is_some() && c.report_written
        })?;
        let channel = self.channels.get_mut(id).unwrap();
        channel.report_written = false;
        Some(MuxEvent::Child(
            channel.exchange.unwrap(),
            ExchangeEvent::Written(channel.written),
        ))
    }

    /// A stream's head or write deadline passed: the stream is reset, and
    /// a critical stream closes the connection. A timer whose purpose has
    /// gone does nothing: the head arrived, the write completed, the stream
    /// was reset or lost, or the connection is closing.
    fn on_timer(&mut self, env: &mut Http3Env<'_>, timer: Timer) -> Result<(), Infallible> {
        if self.closing {
            return Ok(());
        }
        let id = timer.channel();
        let Some(channel) = self.channels.get_mut(id) else {
            return Ok(());
        };
        if channel.reset.is_some()
            || channel.lost
            || match timer {
                Timer::Head(_) => channel.request.is_none() || channel.exchange.is_some(),
                Timer::Write(_) => channel.sending.is_none(),
            }
        {
            return Ok(());
        }
        channel.cancel(env, id, code::REQUEST_CANCELLED);
        if channel.critical {
            self.fail(env, code::EXCESSIVE_LOAD);
        }
        Ok(())
    }

    fn is_terminal(&self) -> bool {
        self.gone && self.channels.is_empty() && self.up.is_none()
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../../../verification/quic/kani/http3.rs"]
mod proofs;
