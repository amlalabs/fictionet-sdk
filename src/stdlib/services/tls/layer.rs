//! The synchronous TLS state machine. The driver owns bytes once they leave it.

use std::io;
use std::ops::Range;
use std::sync::Arc;
use std::task::Poll;

use rustls::ServerConfig;
use rustls::server::{
    Accepted, AcceptedAlert, Acceptor, IntoConnectionError, UnbufferedServerConnection,
};
use rustls::unbuffered::{ConnectionState, EncryptError, UnbufferedStatus};

use super::budget::{Lent, TlsBudget};
use super::{AtOnce, HandshakeError, Pick, RunClock, SessionStore};
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Charge, Chunk, Env, Layer, LayerWork, StreamCommand, StreamEvent,
};
use fictionet::time::Instant;
use fictionet::world::{Env as WorldEnv, Step as WorldStep};
use fictionet_buf::Audit;

/// The most plaintext one record carries (RFC 8446 section 5.1, RFC 5246
/// section 6.2.1). One write takes at most this much.
const PLAINTEXT: usize = 1 << 14;
/// A record's header: its type, version and length.
const HEADER: usize = 5;
/// The most a record's body may be: 2^14 + 2048 bytes in TLS 1.2 (RFC 5246
/// section 6.2.3); TLS 1.3 allows less, 2^14 + 256 (RFC 8446 section 5.2).
/// rustls refuses a header that says more.
const BODY: usize = (1 << 14) + 2048;
/// The room kept from the first byte for the buffer the connection's final
/// alert goes down in: a fatal alert or a `close_notify` record, or the
/// acceptor's alert, all well under it.
const ALERT_ROOM: usize = 64;
const UNRECOGNIZED_NAME: [u8; 7] = [21, 3, 3, 0, 2, 2, 112];

/// Whether the layer runs without the rule [`TlsMutation::$rule`] takes
/// out: only ever in a build with the `explore` feature.
#[cfg(feature = "explore")]
macro_rules! without {
    ($layer:expr, $rule:ident) => {
        $layer.mutation == TlsMutation::$rule
    };
}

#[cfg(not(feature = "explore"))]
macro_rules! without {
    ($layer:expr, $rule:ident) => {
        false
    };
}

/// A rule of [`TlsLayer`] taken out, chosen at run time with
/// [`TlsLayer::mutate`]. The explorer runs the layer with each, and must
/// find the property the rule keeps broken.
#[cfg(feature = "explore")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TlsMutation {
    /// Every rule kept.
    #[default]
    None,
    /// rustls queues an alert after this side's `close_notify` (its own
    /// rule, broken in rustls).
    LoudAfterClose,
    /// The world's pick is answered even after the layer failed or was
    /// reset.
    AnswerAfterFailure,
    /// A completion from below is taken even if it reports more than is
    /// out.
    UncheckedWritten,
    /// The acceptor's alert goes down without being counted as emitted.
    UncountedAlert,
    /// A plaintext write is completed at any completion from below, before
    /// its ciphertext is all out.
    NoFence,
    /// The completed plaintext handed up stays counted, and goes up again.
    KeepCredit,
    /// A write is taken while the handshake is still going.
    WriteWhileHandshaking,
    /// A write is taken after the layer began to close.
    WriteWhileClosing,
    /// The end goes down while ciphertext is still out.
    EndBeforeDrain,
    /// The end goes down again each time nothing else is pending.
    EndAgain,
    /// A reset keeps the output already made, and the connection.
    AbortKeepsOutput,
    /// A completion from below does not complete the plaintext write it
    /// finished.
    IgnoreWritten,
    /// The acceptor's alert, once written, is kept as if still pending.
    KeepWrittenAlert,
    /// Nothing more is read once the layer began to close.
    NoReadAfterClose,
    /// Early data the config accepted is handed up as plaintext, before
    /// the handshake is done.
    TakeEarlyData,
}

/// What a [`TlsLayer`] holds, for explorations that take two states with
/// equal snapshots as one: its own fields, and what rustls holds in the
/// acceptor, the accepted hello and the connection. Times are taken from
/// the instant the snapshot is read.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TlsSnapshot {
    acceptor: Option<rustls::explore::Snapshot>,
    accepted: Option<Option<rustls::explore::Snapshot>>,
    unpaid_config: bool,
    /// A picked session store waiting for its place to be paid, and the
    /// bytes paid for the one in place.
    unpaid_sessions: bool,
    sessions_paid: Option<usize>,
    tls: Option<rustls::explore::Snapshot>,
    lent: bool,
    input: Option<Vec<u8>>,
    pending: bool,
    alert_room: Option<usize>,
    to_write: Option<Vec<u8>>,
    to_close: bool,
    hello: Option<(Option<String>, Vec<Vec<u8>>)>,
    work: bool,
    /// The deadline: armed in the driver's timers, or set to this many
    /// microseconds from now and not yet armed.
    deadline: (bool, Option<i128>),
    initialized: bool,
    alert: Option<usize>,
    reject: bool,
    first_byte: Option<u8>,
    failure: Option<std::mem::Discriminant<HandshakeError>>,
    failed: bool,
    peer_closed: bool,
    input_ended: bool,
    ended: bool,
    closing: bool,
    end_sent: bool,
    reset: bool,
    reset_sent: bool,
    below: Option<TlsHeld>,
    above: Option<TlsHeld>,
    ciphertext_emitted: u64,
    ciphertext_completed: u64,
    plaintext_completion: Option<(usize, Option<u64>)>,
    completed_plaintext_bytes: u64,
    mutation: TlsMutation,
}

#[cfg(feature = "explore")]
impl TlsSnapshot {
    /// The ciphertext bytes handed below, and those reported written.
    pub fn ciphertext(&self) -> (u64, u64) {
        (self.ciphertext_emitted, self.ciphertext_completed)
    }

    /// The plaintext bytes of the write taken and not yet completed.
    pub fn plaintext_pending(&self) -> u64 {
        self.plaintext_completion
            .map_or(0, |(bytes, _)| bytes as u64)
    }

    /// The plaintext bytes completed and not yet handed up.
    pub fn credit(&self) -> u64 {
        self.completed_plaintext_bytes
    }

    /// Whether an event waits to go up: plaintext, an end, a reset or a
    /// completion.
    pub fn events_waiting(&self) -> bool {
        self.above.is_some() || self.completed_plaintext_bytes != 0
    }

    /// The command waiting for the driver.
    pub fn below(&self) -> Option<&TlsHeld> {
        self.below.as_ref()
    }

    /// Whether the layer began to close: its `close_notify`, a failure or
    /// a reset.
    pub fn closing(&self) -> bool {
        self.closing
    }

    /// Whether the connection failed.
    pub fn failed(&self) -> bool {
        self.failed
    }

    /// Whether the connection was reset.
    pub fn reset(&self) -> bool {
        self.reset
    }
}

/// A command or event a [`TlsSnapshot`] holds.
#[cfg(feature = "explore")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TlsHeld {
    /// Bytes.
    Bytes(Vec<u8>),
    /// A completion.
    Written(u64),
    /// The end of the stream.
    End,
    /// A reset.
    Reset,
}

#[cfg(feature = "explore")]
impl TlsHeld {
    /// The command as a snapshot holds it.
    pub fn command(command: &StreamCommand) -> TlsHeld {
        match command {
            StreamCommand::Write(bytes) => TlsHeld::Bytes(bytes.to_vec()),
            StreamCommand::End => TlsHeld::End,
            StreamCommand::Reset => TlsHeld::Reset,
            StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
        }
    }

    /// The event as a snapshot holds it.
    pub fn event(event: &StreamEvent) -> TlsHeld {
        match event {
            StreamEvent::Data(bytes) => TlsHeld::Bytes(bytes.to_vec()),
            StreamEvent::Written(n) => TlsHeld::Written(*n),
            StreamEvent::Ended => TlsHeld::End,
            StreamEvent::Reset => TlsHeld::Reset,
            StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
        }
    }
}

/// The client's requested name and application protocols, before selection.
#[derive(Audit)]
pub struct Hello {
    server_name: Option<String>,
    alpn: Vec<Vec<u8>>,
    _charge: Charge,
}

impl Hello {
    /// The server name from the client's hello.
    pub fn server_name(&self) -> Option<&str> {
        self.server_name.as_deref()
    }

    /// Offered application protocols, in the client's order.
    pub fn alpn(&self) -> Vec<&[u8]> {
        self.alpn.iter().map(Vec::as_slice).collect()
    }
}

/// What a pick answers a hello with: the config, fixed for the run, and the
/// session store the server's connections share, if it keeps sessions.
#[derive(Clone)]
pub struct SelectedConfig {
    /// The connection's settings.
    pub config: Arc<ServerConfig>,
    /// Goes into the connection's run state as `server_sessions` before
    /// the connection is made.
    pub sessions: Option<SessionStore>,
}

impl Audit for SelectedConfig {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        if self.sessions.is_some() {
            held.unseen::<SessionStore>();
        }
    }
}

impl From<Arc<ServerConfig>> for SelectedConfig {
    fn from(config: Arc<ServerConfig>) -> Self {
        Self {
            config,
            sessions: None,
        }
    }
}

/// What picks the config for a client's hello, at once or by a step of
/// type `W`: the config, or `None` to refuse the name the client asked for.
type Selector<W> = dyn Fn(&Hello) -> Pick<Option<SelectedConfig>, W> + Send + Sync;

/// How a [`TlsLayer`] gets its config once it has read the client's hello.
enum Select<W> {
    /// Always this one.
    Config(Arc<ServerConfig>),
    /// What this picks for the hello.
    With(Arc<Selector<W>>),
    /// What the layer's owner gives it ([`TlsLayer::answer`]). The layer
    /// hands no work.
    Owner,
}

impl<W> Clone for Select<W> {
    fn clone(&self) -> Self {
        match self {
            Select::Config(config) => Select::Config(config.clone()),
            Select::With(select) => Select::With(select.clone()),
            Select::Owner => Select::Owner,
        }
    }
}

/// The work of a [`TlsLayer`]: choosing the config for the client's
/// [`Hello`]. Its result is the config, or `None` to refuse the name the
/// client asked for with `unrecognized_name`.
///
/// A layer with one config has it at once, and so does one whose
/// selection picks at once ([`Pick::Now`]). One whose selection gives a
/// step ([`Pick::Step`]) waits for it. In a
/// [`Harness`](fictionet::stdlib::layer::Harness) with no worker, the test
/// reads the hello here and completes the work itself.
#[derive(Audit)]
pub struct Choosing<W = AtOnce<Option<SelectedConfig>>> {
    hello: Arc<Hello>,
    /// What gives the config, until it is given.
    pick: Option<Pick<Option<SelectedConfig>, W>>,
}

impl<W> Choosing<W> {
    /// What the client asked for.
    pub fn hello(&self) -> &Hello {
        &self.hello
    }
}

impl<S, P, W> WorldStep<S, P> for Choosing<W>
where
    W: WorldStep<S, P, Output = Option<SelectedConfig>>,
{
    type Output = Option<SelectedConfig>;

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Option<SelectedConfig>> {
        match self.pick.take() {
            Some(Pick::Now(config)) => Poll::Ready(config),
            Some(Pick::Step(mut step)) => {
                let picked = step.step(env);
                if picked.is_pending() {
                    self.pick = Some(Pick::Step(step));
                }
                picked
            }
            None => panic!("a choice is not stepped after its config"),
        }
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        if let Some(Pick::Step(step)) = self.pick {
            step.cancel(env);
        }
    }
}

impl<S, P, W> LayerWork<S, P> for Choosing<W> where
    W: WorldStep<S, P, Output = Option<SelectedConfig>> + Audit
{
}

/// Server TLS over an ordered stream, exposing a decrypted ordered stream.
///
/// Once it has read the client's [`Hello`] it asks for its config as work
/// ([`Choosing`]): always the same one ([`new`](Self::new)), or one picked
/// for the hello ([`selecting`](Self::selecting)). A layer made with
/// [`answered`](Self::answered) hands no work, and its owner gives the
/// config with [`answer`](Self::answer). No config refuses
/// the name with `unrecognized_name`. A handshake that has not finished by
/// its deadline ([`handshake_by`](Self::handshake_by)) fails with
/// [`HandshakeError::TimedOut`] and the connection ends. The layer holds
/// the connection's [`rustls::RunState`] ([`run_state`](super::run_state)),
/// which supplies its randomness, time and session storage. Its time moves
/// on with the world's clock from the first event the layer sees. A store
/// the pick carries ([`SelectedConfig::sessions`]) replaces the run state's
/// server session store before the connection is made.
/// A failure remains available while its alert drains, allowing the carrier to
/// report the original TLS failure even if sending the alert also fails.
///
/// After the hello the connection runs on rustls's unbuffered API, and the
/// chunks that arrive from below are the record buffers. A record is
/// decrypted where it arrived, and its plaintext goes up as a slice of that
/// chunk: the records whole in one chunk go up together, as one slice, with
/// nothing copied or allocated. Only a record that arrives across chunks
/// is copied, into one buffer with the rest of it, paid for first; so is a
/// handshake message that spans records, as rustls joins it in the buffer
/// it arrived in. A write is sealed into one buffer of exactly its
/// record's size, which goes down whole.
///
/// The connection's budget pays for every buffer it holds, rustls's own
/// included: the bytes waiting for the rest of their record, the records
/// going down, the handshake records rustls queues, what parsing each of
/// the client's handshake messages holds (the hello's until it is
/// answered), and the hello snapshot.
/// A buffer the budget has no room for waits: the layer takes no more input,
/// keeps the write it could not pay for, and goes on when memory frees. An
/// idle connection holds no buffer. It is charged the hello and the room
/// kept for its final alert, a fatal alert or a `close_notify`, which goes
/// out whatever the budget says. rustls's protocol state, such as keys, the
/// transcript and certificates, is not a buffer and is not charged.
#[derive(Audit)]
pub struct TlsLayer<W = AtOnce<Option<SelectedConfig>>> {
    /// The time, randomness and session storage rustls reads and changes,
    /// handed to it on every call.
    #[audit(skip)]
    shared: rustls::RunState,
    /// Pays for the place a picked session store takes in `shared`, for
    /// as long as it is there. Declared after `shared`, so the place is
    /// freed before its charge is given back.
    sessions_paid: Option<Charge>,
    #[audit(skip)]
    clock: RunClock,
    // rustls keeps the buffers it charged in its own state: what the
    // acceptor, the accepted hello and the connection hold is counted in
    // `lent`, through the adapter that charges them.
    #[audit(skip)]
    acceptor: Option<Acceptor>,
    #[audit(skip)]
    accepted: Option<Accepted>,
    /// The config picked for `accepted`, kept while the budget has no room
    /// for the server's flight.
    #[audit(skip)]
    unpaid_config: Option<Arc<ServerConfig>>,
    /// The session store picked with `unpaid_config`, kept while the
    /// budget has no room for its place in the run state.
    #[audit(skip)]
    unpaid_sessions: Option<SessionStore>,
    #[audit(skip)]
    tls: Option<UnbufferedServerConnection>,
    /// What rustls holds of the budget, from the first byte.
    lent: Option<Lent>,
    /// Bytes from below not done with yet: the parts of a handshake message
    /// being joined, then a record not yet whole, or records rustls has not
    /// processed yet when [`Self::pending`] says so.
    input: Option<Chunk>,
    /// rustls stopped before the end of `input`: there may be whole records
    /// in it still to process.
    pending: bool,
    /// Pays for the buffer the final alert goes down in, when the budget
    /// has no room for it. Kept from the first byte.
    alert_room: Option<Charge>,
    /// A plaintext write waiting to be sealed.
    to_write: Option<Chunk>,
    /// A `close_notify` waiting to be sealed.
    to_close: bool,
    hello: Option<Arc<Hello>>,
    #[audit(skip)]
    select: Select<W>,
    work: bool,
    /// The config the owner gave a layer made with
    /// [`answered`](Self::answered), not yet taken.
    #[audit(skip)]
    answer: Option<Option<SelectedConfig>>,
    /// The handshake's deadline, and whether its timer is armed.
    #[audit(skip)]
    deadline: Deadline,
    initialized: bool,
    #[audit(skip)]
    alert: Option<AcceptedAlert>,
    reject: bool,
    first_byte: Option<u8>,
    #[audit(skip)]
    failure: Option<HandshakeError>,
    failed: bool,
    /// The peer's `close_notify` arrived: nothing more is read.
    peer_closed: bool,
    input_ended: bool,
    ended: bool,
    closing: bool,
    end_sent: bool,
    reset: bool,
    reset_sent: bool,
    below: Option<StreamCommand>,
    above: Option<StreamEvent>,
    ciphertext_emitted: u64,
    ciphertext_completed: u64,
    plaintext_completion: Option<PlaintextCompletion>,
    completed_plaintext_bytes: u64,
    /// The rule an exploration broke on purpose, if any.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    mutation: TlsMutation,
}

/// Where the handshake's deadline ([`TlsLayer::handshake_by`]) stands.
/// It holds a time and nothing on the heap.
#[derive(Clone, Copy, Debug)]
enum Deadline {
    /// There is none, or none any more: the handshake finished, failed or
    /// was reset, or its timer went off.
    None,
    /// Set, and armed in the layer's first call, which has an
    /// environment to arm it with.
    Set(Instant),
    /// Armed: the layer's one timer goes off when the handshake is due.
    Armed,
}

/// An accepted plaintext write, completed upstream once downstream has
/// completed the ciphertext through `ciphertext_end`. The end is unknown
/// until the write is sealed.
#[derive(Audit, Clone, Copy)]
struct PlaintextCompletion {
    plaintext_bytes: usize,
    ciphertext_end: Option<u64>,
}

/// One state rustls reached, with what it borrowed let go.
enum Step {
    /// A record decrypted where it lies: its plaintext, and its own bytes
    /// to discard after the discard the state came with.
    Plain(Range<usize>, usize),
    /// Keep going.
    Next,
    /// Stop: rustls wants more input, or what it offers has no room yet.
    Stop,
    /// Stop: what is left of the input waits for the slots to free.
    Wait,
}

/// A buffer of `len` bytes for records going down, paid for by `budget`,
/// or, for the final alert, by the room kept for it when the budget has
/// none. `None` if neither pays.
fn block(budget: &Budget, len: usize, alert_room: Option<&mut Option<Charge>>) -> Option<Block> {
    let charge = match budget.charge(len) {
        Some(charge) => charge,
        None => {
            let room = alert_room?;
            if room.as_ref()?.bytes() < len {
                return None;
            }
            room.take()?
        }
    };
    Some(Block {
        bytes: vec![0; len],
        written: 0,
        charge,
    })
}

/// Records going down, written into a buffer paid for before it was made.
#[derive(Audit)]
struct Block {
    bytes: Vec<u8>,
    written: usize,
    charge: Charge,
}

impl Block {
    fn room(&mut self) -> &mut [u8] {
        &mut self.bytes[self.written..]
    }

    fn room_len(&self) -> usize {
        self.bytes.len() - self.written
    }

    /// The records written, as a chunk that carries the charge.
    fn into_chunk(mut self) -> Result<Chunk, HandshakeError> {
        self.bytes.truncate(self.written);
        Chunk::paid(self.bytes, self.charge)
            .map_err(|_| HandshakeError::Failed("TLS output outgrew its charge".into()))
    }
}

impl TlsLayer {
    /// The most input held while a handshake message is joined: the records
    /// joined so far and the one arriving, headers included. rustls's
    /// buffered reader holds no more (`MAX_HANDSHAKE_SIZE`), and a message
    /// whose parts need more fails the connection.
    pub const JOINED: usize = 0xffff;

    /// Serves `config` to every client, with the run state `shared`. Waits
    /// for a ClientHello without allocating rustls state yet.
    pub fn new(config: Arc<ServerConfig>, shared: rustls::RunState) -> Self {
        Self::with(Select::Config(config), shared)
    }

    /// Serves the config its owner gives once it has read the client's
    /// hello ([`answer`](Self::answer)). It hands no work.
    pub fn answered(shared: rustls::RunState) -> Self {
        Self::with(Select::Owner, shared)
    }
}

impl<W> TlsLayer<W> {
    /// Serves the config `select` picks for the client's hello, at once or
    /// after a step of type `W`: only this handshake waits for the step.
    /// `None` refuses the name the client asked for.
    pub fn selecting(
        select: impl Fn(&Hello) -> Pick<Option<SelectedConfig>, W> + Send + Sync + 'static,
        shared: rustls::RunState,
    ) -> Self {
        Self::with(Select::With(Arc::new(select)), shared)
    }

    /// Gives a layer made with [`answered`](Self::answered) its config, once
    /// it has the client's [`hello`](Self::hello): `None` refuses the name
    /// the client asked for. The layer takes it in its next call. An answer
    /// before the hello, or a second one, fails the handshake.
    pub fn answer(&mut self, config: Option<SelectedConfig>) {
        self.answer = Some(config);
    }

    /// Fails the handshake if it has not finished at `at`, picking
    /// included.
    pub fn handshake_by(mut self, at: Instant) -> Self {
        self.deadline = Deadline::Set(at);
        self
    }

    fn with(select: Select<W>, shared: rustls::RunState) -> Self {
        Self {
            shared,
            clock: RunClock::default(),
            acceptor: None,
            accepted: None,
            unpaid_config: None,
            unpaid_sessions: None,
            sessions_paid: None,
            tls: None,
            input: None,
            pending: false,
            alert_room: None,
            to_write: None,
            to_close: false,
            hello: None,
            select,
            work: false,
            answer: None,
            deadline: Deadline::None,
            initialized: false,
            lent: None,
            alert: None,
            reject: false,
            first_byte: None,
            failure: None,
            failed: false,
            peer_closed: false,
            input_ended: false,
            ended: false,
            closing: false,
            end_sent: false,
            reset: false,
            reset_sent: false,
            below: None,
            above: None,
            ciphertext_emitted: 0,
            ciphertext_completed: 0,
            plaintext_completion: None,
            completed_plaintext_bytes: 0,
            #[cfg(feature = "explore")]
            mutation: TlsMutation::None,
        }
    }

    /// Runs the layer from now on without the rule `mutation` takes out,
    /// or with every rule for [`TlsMutation::None`].
    #[cfg(feature = "explore")]
    pub fn mutate(mut self, mutation: TlsMutation) -> Self {
        self.mutation = mutation;
        self
    }

    /// A copy of the layer, charging `budget`, for explorations that start
    /// from a state they reached once rather than replaying the handshake.
    /// Only an established layer is copied ([`Self::is_established`]).
    /// `None` for any other. The bytes it holds each way are copied into
    /// chunks of their own.
    ///
    /// The connection is rustls's fork, which pays for nothing it holds
    /// (see `rustls::budget`); the copy's own charges, the room for its
    /// final alert and a picked session store's place, are taken from
    /// `budget` anew.
    #[cfg(feature = "explore")]
    pub fn fork_established(&self, budget: &Budget) -> Option<Self> {
        let tls = self.tls.as_ref().filter(|_| self.is_established())?;
        let chunk = |chunk: &Chunk| Chunk::unpaid(chunk.to_vec());
        let command = |command: &StreamCommand| match command {
            StreamCommand::Write(bytes) => StreamCommand::Write(chunk(bytes)),
            StreamCommand::End => StreamCommand::End,
            StreamCommand::Reset => StreamCommand::Reset,
            StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => match *never {},
        };
        let event = |event: &StreamEvent| match event {
            StreamEvent::Data(bytes) => StreamEvent::Data(chunk(bytes)),
            StreamEvent::Written(n) => StreamEvent::Written(*n),
            StreamEvent::Ended => StreamEvent::Ended,
            StreamEvent::Reset => StreamEvent::Reset,
            StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
        };
        let (_, room, lent) = TlsBudget::with_room(budget, ALERT_ROOM).ok()?;
        let sessions_paid = match &self.sessions_paid {
            Some(paid) => Some(budget.charge(paid.bytes())?),
            None => None,
        };
        Some(Self {
            shared: fictionet_buf::Fork::fork(&self.shared),
            sessions_paid,
            clock: self.clock,
            acceptor: None,
            accepted: None,
            unpaid_config: None,
            unpaid_sessions: None,
            tls: Some(fictionet_buf::Fork::fork(tls)),
            lent: self.lent.as_ref().map(|_| lent),
            input: self.input.as_ref().map(chunk),
            pending: self.pending,
            alert_room: self.alert_room.as_ref().map(|_| room),
            to_write: self.to_write.as_ref().map(chunk),
            to_close: self.to_close,
            hello: self.hello.clone(),
            select: self.select.clone(),
            work: false,
            answer: None,
            deadline: Deadline::None,
            initialized: self.initialized,
            alert: None,
            reject: false,
            first_byte: self.first_byte,
            failure: None,
            failed: false,
            peer_closed: self.peer_closed,
            input_ended: self.input_ended,
            ended: self.ended,
            closing: self.closing,
            end_sent: self.end_sent,
            reset: false,
            reset_sent: self.reset_sent,
            below: self.below.as_ref().map(command),
            above: self.above.as_ref().map(event),
            ciphertext_emitted: self.ciphertext_emitted,
            ciphertext_completed: self.ciphertext_completed,
            plaintext_completion: self.plaintext_completion,
            completed_plaintext_bytes: self.completed_plaintext_bytes,
            mutation: self.mutation,
        })
    }

    /// Whether [`Self::fork_established`] copies the layer, for
    /// explorations: its handshake done, its deadline gone, and no
    /// failure or reset, whose error a copy would not carry.
    #[cfg(feature = "explore")]
    pub fn is_established(&self) -> bool {
        self.tls.as_ref().is_some_and(|tls| !tls.is_handshaking())
            && self.acceptor.is_none()
            && self.accepted.is_none()
            && self.unpaid_config.is_none()
            && self.unpaid_sessions.is_none()
            && !self.work
            && self.answer.is_none()
            && matches!(self.deadline, Deadline::None)
            && self.alert.is_none()
            && !self.reject
            && self.failure.is_none()
            && !self.failed
            && !self.reset
    }

    /// What the layer holds, with times taken from `now`, for explorations.
    #[cfg(feature = "explore")]
    pub fn snapshot(&self, now: Instant) -> TlsSnapshot {
        let micros = |at: Instant| {
            let at = at.since_start().as_micros() as i128;
            at - now.since_start().as_micros() as i128
        };
        TlsSnapshot {
            acceptor: self.acceptor.as_ref().and_then(Acceptor::snapshot),
            accepted: self.accepted.as_ref().map(Accepted::snapshot),
            unpaid_config: self.unpaid_config.is_some(),
            unpaid_sessions: self.unpaid_sessions.is_some(),
            sessions_paid: self.sessions_paid.as_ref().map(Charge::bytes),
            tls: self.tls.as_ref().map(|tls| tls.snapshot()),
            lent: self.lent.is_some(),
            input: self.input.as_ref().map(|input| input.to_vec()),
            pending: self.pending,
            alert_room: self.alert_room.as_ref().map(Charge::bytes),
            to_write: self.to_write.as_ref().map(|bytes| bytes.to_vec()),
            to_close: self.to_close,
            hello: self
                .hello
                .as_ref()
                .map(|hello| (hello.server_name.clone(), hello.alpn.clone())),
            work: self.work,
            deadline: match self.deadline {
                Deadline::None => (false, None),
                Deadline::Set(at) => (false, Some(micros(at))),
                Deadline::Armed => (true, None),
            },
            initialized: self.initialized,
            alert: self.alert.as_ref().map(AcceptedAlert::len),
            reject: self.reject,
            first_byte: self.first_byte,
            failure: self.failure.as_ref().map(std::mem::discriminant),
            failed: self.failed,
            peer_closed: self.peer_closed,
            input_ended: self.input_ended,
            ended: self.ended,
            closing: self.closing,
            end_sent: self.end_sent,
            reset: self.reset,
            reset_sent: self.reset_sent,
            below: self.below.as_ref().map(TlsHeld::command),
            above: self.above.as_ref().map(TlsHeld::event),
            ciphertext_emitted: self.ciphertext_emitted,
            ciphertext_completed: self.ciphertext_completed,
            plaintext_completion: self
                .plaintext_completion
                .map(|c| (c.plaintext_bytes, c.ciphertext_end)),
            completed_plaintext_bytes: self.completed_plaintext_bytes,
            mutation: self.mutation,
        }
    }

    /// What the client asked for, once its hello is complete.
    pub fn hello(&self) -> Option<&Hello> {
        self.hello.as_deref()
    }

    /// Whether a successful handshake is still outstanding.
    pub fn is_handshaking(&self) -> bool {
        self.tls.as_ref().is_none_or(|tls| tls.is_handshaking())
    }

    /// The negotiated application protocol, if any.
    pub fn alpn(&self) -> Option<&[u8]> {
        self.tls.as_ref().and_then(|tls| tls.alpn_protocol())
    }

    /// The protocol failure, including while its alert is still pending.
    pub fn failure(&self) -> Option<&HandshakeError> {
        self.failure.as_ref()
    }

    /// Takes the protocol failure. Taking it does not reopen the connection.
    pub fn take_failure(&mut self) -> Option<HandshakeError> {
        self.failure.take()
    }

    /// Whether ciphertext remains queued or awaits downstream completion.
    pub fn output_pending(&self) -> bool {
        self.below.is_some()
            || self.ciphertext_emitted != self.ciphertext_completed
            || self.alert.is_some()
            || self.reject
            || self.to_write.is_some()
            || self.to_close
            || self.tls.as_ref().is_some_and(|tls| tls.wants_write())
    }

    fn fail(&mut self, error: HandshakeError) {
        if !self.failed {
            self.failure = Some(error);
            self.failed = true;
            self.closing = true;
            // Nothing more is read or written but the alert.
            self.to_write = None;
            self.to_close = false;
            self.pending = false;
            self.input = None;
        }
    }

    /// Whether the handshake is still outstanding and may yet finish: not
    /// failed and not reset.
    fn awaits_handshake(&self) -> bool {
        self.is_handshaking() && !self.failed && !self.reset
    }

    /// Fails a handshake that has not finished by its deadline. No alert:
    /// the client hears the end of the stream.
    fn time_out(&mut self) {
        self.work = false;
        self.accepted = None;
        self.fail(HandshakeError::TimedOut);
    }

    /// Brings the handshake's timer in line with the handshake, around
    /// every call. A deadline set and not yet armed is armed, or, if it
    /// has already passed, fails the handshake as its timer would have.
    /// Once the handshake is no longer outstanding the timer is disarmed
    /// for good.
    fn keep_deadline(&mut self, env: &mut Env<'_, ()>) {
        match self.deadline {
            Deadline::None => {}
            _ if !self.awaits_handshake() => {
                if matches!(self.deadline, Deadline::Armed) {
                    env.disarm(&());
                }
                self.deadline = Deadline::None;
            }
            Deadline::Set(at) if at <= env.now() => {
                self.deadline = Deadline::None;
                self.time_out();
            }
            Deadline::Set(at) => {
                self.deadline = Deadline::Armed;
                // Later than now: the case above took the rest.
                let _ = env.arm((), at);
            }
            Deadline::Armed => {}
        }
    }

    /// Runs one of the layer's calls with its deadline kept around it,
    /// after moving the run state's clock to the world's time.
    fn timed<R>(
        &mut self,
        env: &mut Env<'_, ()>,
        call: impl FnOnce(&mut Self, &mut Env<'_, ()>) -> R,
    ) -> R {
        self.clock.tick(&mut self.shared, env.now());
        self.keep_deadline(env);
        let result = call(self, env);
        self.keep_deadline(env);
        result
    }

    fn protocol_error(error: rustls::Error) -> HandshakeError {
        match error {
            rustls::Error::AlertReceived(alert) => HandshakeError::Alert(u8::from(alert)),
            error => HandshakeError::Failed(error.to_string()),
        }
    }

    fn abort(&mut self) {
        self.reset = true;
        self.input_ended = true;
        self.closing = true;
        self.work = false;
        self.answer = None;
        self.above = None;
        if !without!(self, AbortKeepsOutput) {
            self.below = None;
            self.tls = None;
        }
        self.acceptor = None;
        self.accepted = None;
        self.unpaid_config = None;
        self.unpaid_sessions = None;
        self.input = None;
        self.pending = false;
        self.alert_room = None;
        self.to_write = None;
        self.to_close = false;
        self.hello = None;
        self.alert = None;
        self.reject = false;
        self.failure = None;
        self.ciphertext_completed = self.ciphertext_emitted;
        self.plaintext_completion = None;
        self.completed_plaintext_bytes = 0;
    }

    /// Asks the acceptor for the client's hello: taken once it is whole and
    /// the budget pays for what parsing it holds, which the hello keeps
    /// until it is answered. Until then the acceptor stays, and
    /// [`Self::hello_waits`] says whether it is the room it waits for.
    fn accept(&mut self) {
        let Some(acceptor) = self.acceptor.as_mut() else {
            return;
        };
        match acceptor.accept(&mut self.shared) {
            Ok(Some(accepted)) => {
                self.accepted = Some(accepted);
                self.acceptor = None;
            }
            Ok(None) => {}
            Err(error) => {
                if self.first_byte == Some(22) {
                    self.alert = acceptor.take_alert();
                }
                self.acceptor = None;
                self.fail(Self::protocol_error(error));
            }
        }
    }

    /// The client's hello is whole, and waits for the budget to pay for
    /// what parsing it holds.
    fn hello_waits(&self) -> bool {
        self.acceptor.as_ref().is_some_and(Acceptor::wants_budget)
    }

    /// Puts the session store the pick carried into the run state, its
    /// place paid for first. `false` if the budget had no room: the store
    /// is kept to try again when memory frees.
    fn install_sessions(&mut self, budget: &Budget) -> bool {
        let Some(sessions) = self.unpaid_sessions.take() else {
            return true;
        };
        let Some(charge) = budget.charge(size_of::<SessionStore>()) else {
            self.unpaid_sessions = Some(sessions);
            return false;
        };
        self.shared.server_sessions = Box::new(sessions);
        self.sessions_paid = Some(charge);
        true
    }

    /// Answers the client's hello with `config`. `false` if the budget had
    /// no room for the server's flight: the hello and the config are kept
    /// to try again when memory frees.
    fn connect(&mut self, config: Arc<ServerConfig>) -> bool {
        let Some(mut accepted) = self.accepted.take() else {
            return true;
        };
        match accepted.into_unbuffered(config.clone(), &mut self.shared) {
            #[cfg(feature = "explore")]
            Ok(mut tls) if without!(self, LoudAfterClose) => {
                tls.set_mutation(rustls::explore::Mutation::LoudAfterClose);
                self.tls = Some(tls);
            }
            Ok(tls) => self.tls = Some(tls),
            Err(IntoConnectionError::Unpaid) => {
                self.accepted = Some(accepted);
                self.unpaid_config = Some(config);
                return false;
            }
            Err(IntoConnectionError::Failed(error)) => {
                self.alert = accepted.take_alert();
                self.fail(Self::protocol_error(error));
            }
        }
        true
    }

    /// The acceptor's answer for the carrier below: `unrecognized_name`, or
    /// the alert it made. `None` if neither the budget nor the room kept for
    /// the final alert pays for its buffer yet.
    fn acceptor_output(&mut self, budget: &Budget) -> Result<Option<Chunk>, HandshakeError> {
        let failed = |error: io::Error| HandshakeError::Failed(error.to_string());
        let len = match (self.reject, &self.alert) {
            (true, _) => UNRECOGNIZED_NAME.len(),
            (false, Some(alert)) => alert.len(),
            (false, None) => return Ok(None),
        };
        let Some(mut out) = block(budget, len, Some(&mut self.alert_room)) else {
            return Ok(None);
        };
        if self.reject {
            out.room().copy_from_slice(&UNRECOGNIZED_NAME);
            out.written = len;
        } else if let Some(alert) = self.alert.as_mut() {
            let mut room = out.room();
            alert.write_all(&mut room).map_err(failed)?;
            out.written = len - room.len();
        }
        out.into_chunk().map(Some)
    }

    /// Runs rustls over the input held, in place. Records are decrypted
    /// where they arrived, and the plaintext of every one rustls takes in
    /// this call goes up as one chunk: each record's plaintext is moved
    /// back over the bytes already done with to follow the one before, in
    /// the same buffer. Handshake records rustls queues, a write waiting to
    /// be sealed and a `close_notify` go down in one buffer, paid for
    /// first. Stops when rustls wants more input, when the slots each way
    /// are taken or memory has no room, or when the connection fails.
    /// Returns whether anything moved.
    fn pump(&mut self, budget: &Budget) -> Result<bool, HandshakeError> {
        let Some(tls) = self.tls.as_mut() else {
            return Ok(false);
        };
        // Once the connection failed only its alert goes out: no input is
        // read again, and rustls is asked for nothing but what it queued.
        if self.failed && !tls.wants_write() {
            return Ok(false);
        }
        // Input is read only while there is room above for its plaintext.
        // Without it, output still goes: rustls is given no input, which
        // it allows while no handshake message is being joined in it.
        let read = !self.failed
            && self.above.is_none()
            && !(self.closing && without!(self, NoReadAfterClose));
        let mut none: [u8; 0] = [];
        let bytes: &mut [u8] = match (&mut self.input, read) {
            (Some(input), true) => match input.make_mut(budget) {
                Some(bytes) => bytes,
                None => return Ok(false),
            },
            (Some(_), false) if !self.failed && tls.joined() != 0 => return Ok(false),
            _ => &mut none,
        };

        let below_free = self.below.is_none();
        let mut out: Option<Block> = None;
        let mut plain: Option<Range<usize>> = None;
        let mut done = 0;
        let mut error = None;
        let mut sealed = None;
        #[cfg(feature = "explore")]
        let mut early: Option<Vec<u8>> = None;
        let mut stopped = Step::Stop;
        loop {
            let UnbufferedStatus { discard, state } =
                tls.process_tls_records(&mut bytes[done..], &mut self.shared);
            let step = match state {
                Err(e) => {
                    error = Some(Self::protocol_error(e));
                    Step::Stop
                }
                Ok(ConnectionState::ReadTraffic(mut traffic)) => match traffic.next_record() {
                    Some(Ok(record)) => Step::Plain(record.payload, record.discard),
                    Some(Err(e)) => {
                        error = Some(Self::protocol_error(e));
                        Step::Stop
                    }
                    None => Step::Next,
                },
                Ok(ConnectionState::EncodeTlsData(mut encode)) => {
                    if out.is_none() && below_free {
                        let queued = encode.queued_len();
                        let room = self.failed.then_some(&mut self.alert_room);
                        out = block(budget, queued, room);
                    }
                    match out.as_mut() {
                        Some(block) if block.room_len() >= encode.len() => {
                            block.written += encode
                                .encode(block.room())
                                .map_err(|e| HandshakeError::Failed(e.to_string()))?;
                            Step::Next
                        }
                        // The record stays queued until there is room.
                        _ => Step::Wait,
                    }
                }
                Ok(ConnectionState::TransmitTlsData(transmit)) => {
                    transmit.done();
                    // What a failed connection queued is out.
                    match self.failed {
                        true => Step::Stop,
                        false => Step::Next,
                    }
                }
                Ok(ConnectionState::PeerClosed) => {
                    self.peer_closed = true;
                    Step::Next
                }
                Ok(ConnectionState::WriteTraffic(mut write)) if !self.failed && out.is_none() => {
                    if let Some(plaintext) = self.to_write.as_ref() {
                        let need = write.encrypted_len(plaintext.len());
                        if let Some(block) =
                            seal(budget, need, |room| write.encrypt(plaintext, room))?
                        {
                            sealed = Some(plaintext.len());
                            out = Some(block);
                        }
                    } else if self.to_close {
                        let len = write.close_notify_len();
                        if let Some(mut block) = block(budget, len, Some(&mut self.alert_room)) {
                            block.written = write
                                .queue_close_notify(block.room())
                                .map_err(|e| HandshakeError::Failed(e.to_string()))?;
                            self.to_close = false;
                            self.closing = true;
                            out = Some(block);
                        }
                    }
                    Step::Stop
                }
                // The budget has no room for what the next message may
                // make: it waits in the input until memory frees.
                Ok(ConnectionState::BlockedBudget) => Step::Wait,
                #[cfg(feature = "explore")]
                Ok(ConnectionState::ReadEarlyData(mut data)) if without!(self, TakeEarlyData) => {
                    if let Some(Ok(bytes)) = data.next_record() {
                        early = Some(bytes.to_vec());
                    }
                    Step::Stop
                }
                Ok(ConnectionState::ReadEarlyData(_)) => {
                    error = Some(HandshakeError::Failed(
                        "early data is not taken on this connection".into(),
                    ));
                    Step::Stop
                }
                Ok(_) => Step::Stop,
            };
            // The state is let go: its record's plaintext can be moved.
            match step {
                Step::Plain(at, own) => {
                    let at = done + at.start..done + at.end;
                    match plain.as_mut() {
                        None => plain = Some(at),
                        Some(gathered) => {
                            let len = at.len();
                            bytes.copy_within(at, gathered.end);
                            gathered.end += len;
                        }
                    }
                    done += discard + own;
                }
                Step::Next => done += discard,
                stop @ (Step::Stop | Step::Wait) => {
                    done += discard;
                    stopped = stop;
                    break;
                }
            }
            if error.is_some() {
                break;
            }
        }

        #[cfg(feature = "explore")]
        let plain_early = early.is_some();
        #[cfg(not(feature = "explore"))]
        let plain_early = false;
        let moved = plain.is_some() || plain_early || out.is_some() || done != 0 || error.is_some();
        if read {
            self.pending = matches!(stopped, Step::Wait) && error.is_none();
        }
        if let Some(input) = self.input.take_if(|_| read) {
            // Records with no plaintext hand nothing up: an empty chunk
            // above reads as the end of the stream.
            if let Some(plain) = plain.filter(|plain| !plain.is_empty()) {
                self.above = Some(StreamEvent::Data(input.slice(plain)));
            }
            if done < input.len() {
                self.input = Some(input.slice(done..input.len()));
            }
        }
        #[cfg(feature = "explore")]
        if let Some(bytes) = early {
            self.above = Some(StreamEvent::Data(Chunk::unpaid(bytes)));
        }
        if let Some(block) = out {
            let bytes = block.into_chunk()?;
            self.ciphertext_emitted += bytes.len() as u64;
            if let Some(plaintext_bytes) = sealed {
                self.to_write = None;
                self.plaintext_completion = Some(PlaintextCompletion {
                    plaintext_bytes,
                    ciphertext_end: Some(self.ciphertext_emitted),
                });
            }
            self.below = Some(StreamCommand::Write(bytes));
        }
        if self.peer_closed {
            self.input_ended = true;
        }
        if let Some(error) = error {
            self.fail(error);
        }
        Ok(moved)
    }

    /// Takes `chunk` in as input: whole records are processed where they
    /// lie, and bytes that continue a record held are joined to it in one
    /// buffer, paid for first, up to the end of that record. A handshake
    /// message whose parts need more than [`Self::JOINED`] bytes fails the
    /// connection. Returns what is left of the chunk, which waits, or
    /// `None` once all of it is taken.
    fn take_input(
        &mut self,
        budget: &Budget,
        mut chunk: Chunk,
    ) -> Result<Option<Chunk>, HandshakeError> {
        loop {
            if chunk.is_empty() {
                return Ok(None);
            }
            if self.failed || self.pending || self.above.is_some() {
                return Ok(Some(chunk));
            }
            let joined = self.tls.as_ref().map_or(0, |tls| tls.joined());
            let Some(input) = self.input.as_mut() else {
                // Nothing held: the chunk itself, the one piece holding its
                // backing, is the record buffer, paid for by this
                // connection before it is taken.
                if !chunk.repay(budget) {
                    return Ok(Some(chunk));
                }
                self.input = Some(chunk);
                self.pump(budget)?;
                return Ok(None);
            };
            match join(input, &mut chunk, joined, budget)? {
                Joined::Took => {}
                Joined::Unpaid => return Ok(Some(chunk)),
                Joined::Outgrew => {
                    self.fail(HandshakeError::Failed(
                        "a handshake message outgrew the most a message may be joined in".into(),
                    ));
                    continue;
                }
            }
            self.pump(budget)?;
        }
    }

    /// The plaintext completed since it was last taken, handed up once.
    fn take_credit(&mut self) -> u64 {
        if without!(self, KeepCredit) {
            return self.completed_plaintext_bytes;
        }
        std::mem::take(&mut self.completed_plaintext_bytes)
    }

    fn complete_plaintext_write(&mut self) {
        if let Some(PlaintextCompletion {
            plaintext_bytes,
            ciphertext_end: Some(end),
        }) = self.plaintext_completion
            && (self.ciphertext_completed >= end || without!(self, NoFence))
        {
            self.completed_plaintext_bytes += plaintext_bytes as u64;
            self.plaintext_completion = None;
        }
    }
}

/// What [`join`] did with the start of a chunk.
enum Joined {
    /// It took the bytes, up to the end of the record arriving.
    Took,
    /// The input held needs a larger buffer and the budget has no room:
    /// nothing was taken.
    Unpaid,
    /// The parts of the handshake message being joined would need more
    /// than [`TlsLayer::JOINED`]: nothing was taken, and the connection
    /// fails.
    Outgrew,
}

/// Takes the start of `chunk` into `input`, the bytes held, up to the end
/// of the record arriving after `joined` bytes of them, which rustls is
/// joining as a handshake message. The bytes go in after what is held, in
/// place when the buffer has room. Otherwise they go with what is held
/// into a new buffer, paid for first while the old one is still held, with
/// room for the whole record arriving and, while a message is being
/// joined, for twice what is held, up to [`TlsLayer::JOINED`]: joining a
/// message from many records copies what is held a few times, not once a
/// record.
fn join(
    input: &mut Chunk,
    chunk: &mut Chunk,
    joined: usize,
    budget: &Budget,
) -> Result<Joined, HandshakeError> {
    let end = record_end(input, joined);
    if joined != 0 && end > TlsLayer::JOINED {
        return Ok(Joined::Outgrew);
    }
    let take = end.saturating_sub(input.len()).min(chunk.len());
    if input.extend_within(&chunk[..take]).is_err() {
        let room = match joined {
            0 => end,
            _ => end.max(input.len() * 2).min(TlsLayer::JOINED),
        };
        let Some(mut bytes) = Chunk::block(budget, 0, room) else {
            return Ok(Joined::Unpaid);
        };
        bytes
            .extend_within(input)
            .and_then(|()| bytes.extend_within(&chunk[..take]))
            .map_err(|_| HandshakeError::Failed("a record outgrew its buffer".into()))?;
        *input = bytes;
    }
    chunk.advance(take);
    Ok(Joined::Took)
}

/// Where the record arriving after `joined` bytes of `input` ends, or its
/// header while that is incomplete. A body longer than a record may be
/// counts as the most it may be: rustls refuses the header once it is
/// whole, and nothing past that is taken.
fn record_end(input: &[u8], joined: usize) -> usize {
    match input.get(joined + 3..joined + HEADER) {
        Some(len) => joined + HEADER + usize::from(u16::from_be_bytes([len[0], len[1]])).min(BODY),
        None => joined + HEADER,
    }
}

/// Seals plaintext with `encrypt` into a buffer of `need` bytes, paid for
/// first; once more into the larger size encrypt asks for, if a key update
/// it started adds a record. `None` if the budget has no room.
fn seal(
    budget: &Budget,
    mut need: usize,
    mut encrypt: impl FnMut(&mut [u8]) -> Result<usize, EncryptError>,
) -> Result<Option<Block>, HandshakeError> {
    loop {
        let Some(mut block) = block(budget, need, None) else {
            return Ok(None);
        };
        match encrypt(block.room()) {
            Ok(written) => {
                block.written = written;
                return Ok(Some(block));
            }
            Err(EncryptError::InsufficientSize(more)) if more.required_size > need => {
                need = more.required_size;
            }
            Err(e) => return Err(HandshakeError::Failed(e.to_string())),
        }
    }
}

/// The layer's calls, which [`Layer`] runs with the handshake's deadline
/// kept around them ([`TlsLayer::timed`]).
impl<W> TlsLayer<W> {
    fn event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, HandshakeError> {
        match event {
            event if self.reset => Ok(Admit::Closed(event)),
            StreamEvent::Written(n) => {
                if !without!(self, UncheckedWritten)
                    && n > self.ciphertext_emitted - self.ciphertext_completed
                {
                    return Err(HandshakeError::Failed(
                        "TLS output completed more than once".into(),
                    ));
                }
                self.ciphertext_completed += n;
                if !without!(self, IgnoreWritten) {
                    self.complete_plaintext_write();
                }
                Ok(Admit::Taken)
            }
            StreamEvent::Reset => {
                self.abort();
                self.reset_sent = true;
                self.above = Some(StreamEvent::Reset);
                Ok(Admit::Taken)
            }
            event if self.input_ended || self.failed || self.reset => Ok(Admit::Closed(event)),
            StreamEvent::Ended => {
                // The end comes after every record already read: after the
                // plaintext waiting above, and after records waiting for
                // room.
                if self.above.is_some() || self.pending {
                    return Ok(Admit::Blocked(StreamEvent::Ended));
                }
                self.input_ended = true;
                if self.is_handshaking() {
                    self.fail(HandshakeError::Closed);
                }
                Ok(Admit::Taken)
            }
            StreamEvent::Data(chunk) => {
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                if self.accepted.is_some()
                    || self.above.is_some()
                    || self.below.is_some()
                    || self.pending
                    || self.tls.as_ref().is_some_and(|tls| tls.wants_write())
                {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                if !self.initialized {
                    // The room for the final alert's buffer is kept from
                    // the first byte, so that the alert goes out whatever
                    // the budget says when it is sent.
                    let Ok((budget, room, lent)) = TlsBudget::with_room(env.budget(), ALERT_ROOM)
                    else {
                        return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                    };
                    self.alert_room = Some(room);
                    self.lent = Some(lent);
                    self.acceptor = Some(Acceptor::with_budget(budget));
                    self.initialized = true;
                }
                let before = chunk.len();
                let rest = if self.tls.is_some() {
                    match self.take_input(env.budget(), chunk)? {
                        Some(rest) => rest,
                        None => return Ok(Admit::Taken),
                    }
                } else if self.acceptor.is_some() {
                    // A whole hello waiting for the room to parse it is
                    // taken first: nothing more is read before it.
                    if self.hello_waits() {
                        self.accept();
                        if self.failed {
                            return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                        }
                        if self.hello_waits() || self.accepted.is_some() {
                            return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                        }
                    }
                    let Some(acceptor) = self.acceptor.as_mut() else {
                        return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                    };
                    let mut chunk = chunk;
                    self.first_byte.get_or_insert(chunk[0]);
                    let n = match acceptor.read_tls(&mut &chunk[..]) {
                        Ok(0) => {
                            self.fail(HandshakeError::Failed("TLS took no input bytes".into()));
                            return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                        }
                        Ok(n) => n,
                        // No room to read into: the bytes wait, and the
                        // runner comes back when memory frees.
                        Err(error) if error.kind() == io::ErrorKind::OutOfMemory => {
                            return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                        }
                        Err(error) => {
                            self.fail(HandshakeError::Failed(error.to_string()));
                            return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                        }
                    };
                    chunk.advance(n);
                    self.accept();
                    chunk
                } else {
                    return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                };
                Ok(if rest.is_empty() {
                    Admit::Taken
                } else if rest.len() == before {
                    Admit::Blocked(StreamEvent::Data(rest))
                } else {
                    Admit::Partial(StreamEvent::Data(rest))
                })
            }
        }
    }

    fn command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, HandshakeError> {
        if matches!(command, StreamCommand::Reset) && !self.reset {
            self.abort();
            return Ok(Admit::Taken);
        }
        let closing = self.closing
            && !(matches!(command, StreamCommand::Write(_)) && without!(self, WriteWhileClosing));
        if closing || self.failed || self.reset {
            return Ok(Admit::Closed(command));
        }
        match command {
            StreamCommand::Reset => Ok(Admit::Closed(StreamCommand::Reset)),
            StreamCommand::End => {
                if self.is_handshaking() || self.output_pending() || self.pending {
                    return Ok(Admit::Blocked(StreamCommand::End));
                }
                // Taken once it is sealed; without room it waits above.
                self.to_close = true;
                self.pump(env.budget())?;
                if std::mem::take(&mut self.to_close) {
                    return Ok(Admit::Blocked(StreamCommand::End));
                }
                Ok(Admit::Taken)
            }
            StreamCommand::Write(mut chunk) => {
                // One plaintext write is outstanding until its ciphertext
                // completes. Pipelining needs a completion record and a
                // charge for each queued write.
                if (self.is_handshaking() && !without!(self, WriteWhileHandshaking))
                    || self.plaintext_completion.is_some()
                    || self.output_pending()
                    || self.pending
                {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                // At most one record's plaintext, sealed into one buffer,
                // and taken once it is; without room it waits above.
                let take = chunk.len().min(PLAINTEXT);
                self.to_write = Some(chunk.slice(0..take));
                self.pump(env.budget())?;
                if self.to_write.take().is_some() {
                    return Ok(Admit::Blocked(StreamCommand::Write(chunk)));
                }
                chunk.advance(take);
                Ok(if chunk.is_empty() {
                    Admit::Taken
                } else {
                    Admit::Partial(StreamCommand::Write(chunk))
                })
            }
        }
    }

    fn done(
        &mut self,
        env: &mut Env<'_, ()>,
        config: Option<SelectedConfig>,
    ) -> Result<(), HandshakeError> {
        if (self.failed || self.reset) && !without!(self, AnswerAfterFailure) {
            // A pick that finished after the handshake gave up.
            return Ok(());
        }
        if self.accepted.is_none() {
            return Err(HandshakeError::Failed(
                "TLS configuration without a client hello".into(),
            ));
        }
        self.work = false;
        let Some(config) = config else {
            self.accepted = None;
            self.reject = true;
            self.fail(HandshakeError::Rejected);
            return Ok(());
        };
        // Without room for the store's place or the flight, `advance`
        // tries again when memory frees.
        self.unpaid_sessions = config.sessions;
        if !self.install_sessions(env.budget()) {
            self.unpaid_config = Some(config.config);
            return Ok(());
        }
        self.connect(config.config);
        Ok(())
    }

    fn step(&mut self, env: &mut Env<'_, ()>) -> Result<bool, HandshakeError> {
        if self.reset {
            if self.below.is_none() && !self.reset_sent {
                self.below = Some(StreamCommand::Reset);
                self.reset_sent = true;
                env.made_output();
                return Ok(true);
            }
            return Ok(false);
        }
        // Memory freed since the budget had no room to parse the hello.
        if self.hello_waits() {
            self.accept();
            if self.hello_waits() {
                return Ok(false);
            }
            if self.failed {
                // The hello was read, and refused.
                env.took_input();
                return Ok(true);
            }
        }
        if self.hello.is_none()
            && let Some(accepted) = self.accepted.as_ref()
        {
            let hello = accepted.client_hello();
            let (count, payload) = hello.alpn().map_or((0, 0), |protocols| {
                protocols.fold((0, 0), |(count, size), protocol| {
                    (count + 1, size + protocol.len())
                })
            });
            let bytes = std::mem::size_of::<Hello>()
                + 2 * std::mem::size_of::<usize>()
                + count * std::mem::size_of::<Vec<u8>>()
                + payload
                + hello.server_name().map_or(0, str::len);
            let Some(charge) = env.budget().charge(bytes) else {
                return Ok(false);
            };
            let mut alpn = Vec::with_capacity(count);
            if let Some(protocols) = hello.alpn() {
                alpn.extend(protocols.map(<[u8]>::to_vec));
            }
            self.hello = Some(Arc::new(Hello {
                server_name: hello.server_name().map(str::to_owned),
                alpn,
                _charge: charge,
            }));
            self.work = true;
            env.made_output();
            return Ok(true);
        }
        // The owner's answer to the hello.
        if let Some(config) = self.answer.take() {
            self.done(env, config)?;
            env.took_input();
            return Ok(true);
        }
        // Memory freed since the budget had no room for the server's
        // flight.
        let mut moved = false;
        if let Some(config) = self.unpaid_config.take() {
            if !self.install_sessions(env.budget()) {
                self.unpaid_config = Some(config);
                return Ok(false);
            }
            if !self.connect(config) {
                return Ok(false);
            }
            // The config the pick gave is in, and the flight it makes.
            env.took_input();
            moved = true;
        }
        // At most one charged chunk each way is retained by this layer.
        if self.below.is_none() && (self.reject || self.alert.is_some()) {
            let Some(bytes) = self.acceptor_output(env.budget())? else {
                return Ok(moved);
            };
            self.reject = false;
            if !without!(self, KeepWrittenAlert) {
                self.alert = None;
            } else if bytes.is_empty() {
                // The kept alert has nothing left to write.
                return Ok(moved);
            }
            // An answer with no bytes writes nothing, and the rest of the
            // step goes on.
            if !bytes.is_empty() {
                if !without!(self, UncountedAlert) {
                    self.ciphertext_emitted += bytes.len() as u64;
                }
                self.below = Some(StreamCommand::Write(bytes));
                env.made_output();
                return Ok(true);
            }
        }
        // Records rustls queued, records held back for the slots, a write
        // or a close waiting for memory. Each record it reads or writes
        // uses up input: bytes from below, plaintext from above, or a
        // handshake message rustls was given.
        if (self.below.is_none() || self.pending) && self.pump(env.budget())? {
            env.took_input();
            moved = true;
        }
        if self.above.is_none()
            && !self.ended
            && !self.pending
            && !self.failed
            && self.input_ended
            && !self.is_handshaking()
        {
            self.ended = true;
            self.above = Some(StreamEvent::Ended);
            env.made_output();
            return Ok(true);
        }
        if self.closing
            && (!self.end_sent || without!(self, EndAgain))
            && (!self.output_pending() || (without!(self, EndBeforeDrain) && self.below.is_none()))
        {
            self.end_sent = true;
            self.below = Some(StreamCommand::End);
            env.made_output();
            return Ok(true);
        }
        if self.failed
            && !self.output_pending()
            && let Some(error) = self.failure.take()
        {
            return Err(error);
        }
        Ok(moved)
    }
}

impl<W> Layer for TlsLayer<W> {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    /// The handshake's deadline, the one timer.
    type Timer = ();
    type Work = Choosing<W>;
    type Done = Option<SelectedConfig>;
    type Error = HandshakeError;

    /// Terminal once its own direction is over below: its `close_notify`
    /// and the end of the stream went down, or a reset did, and the
    /// carrier took them, or the carrier was reset. What the peer still
    /// sends is for the layer above, so a chain with this below it ends
    /// when that layer does.
    fn is_terminal(&self) -> bool {
        (self.end_sent || self.reset_sent) && self.below.is_none()
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, HandshakeError> {
        self.timed(env, |layer, env| layer.event(env, event))
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, HandshakeError> {
        self.timed(env, |layer, env| layer.command(env, command))
    }

    fn on_done(&mut self, env: &mut Env<'_, ()>, config: Self::Done) -> Result<(), HandshakeError> {
        self.timed(env, |layer, env| layer.done(env, config))
    }

    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, HandshakeError> {
        self.timed(env, Self::step)
    }

    /// The handshake is due: it fails if it is still outstanding.
    fn on_timer(&mut self, _: &mut Env<'_, ()>, _: ()) -> Result<(), HandshakeError> {
        self.deadline = Deadline::None;
        if self.awaits_handshake() {
            self.time_out();
        }
        Ok(())
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.below.take()
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
        if self.completed_plaintext_bytes != 0 {
            return Some(StreamEvent::Written(self.take_credit()));
        }
        self.above.take()
    }

    fn take_urgent(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
        (self.completed_plaintext_bytes != 0).then(|| StreamEvent::Written(self.take_credit()))
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Choosing<W>> {
        if !self.work {
            return None;
        }
        let hello = self.hello.clone()?;
        let pick = match &self.select {
            Select::Config(config) => Pick::Now(Some(config.clone().into())),
            Select::With(select) => select(&hello),
            // The owner answers: there is no work to hand.
            Select::Owner => return None,
        };
        self.work = false;
        Some(Choosing {
            hello,
            pick: Some(pick),
        })
    }
}

/// Bounded proofs over the write accounting, run with `cargo kani`.
#[cfg(kani)]
#[path = "../../../../verification/tls/kani/LayerProof.rs"]
mod proofs;

/// Bounded proofs that the input joined for a handshake message stays
/// within its budget and is moved a few times, with every allocation
/// counted, run with `cargo kani -Z stubbing -Z c-ffi -Z mem-predicates`.
#[cfg(kani)]
#[path = "../../../../verification/tls/kani/join.rs"]
mod resource_proofs;

impl<W> super::Negotiation for TlsLayer<W> {
    fn handshake(&self) -> super::Handshake<'_> {
        if self.failed || self.reset {
            super::Handshake::Failed
        } else if self.is_handshaking() {
            super::Handshake::Pending
        } else {
            super::Handshake::Established {
                server_name: self.hello().and_then(Hello::server_name),
                alpn: self.alpn(),
            }
        }
    }
}

#[cfg(test)]
mod tests;
