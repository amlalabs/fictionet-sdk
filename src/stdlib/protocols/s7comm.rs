//! The S7 layers, left as they were for the engine lanes: the ISO transport
//! (TPKT and COTP class 0) and the S7 server, both written on the old layer
//! framework and the old memory types. The codec they sit on is
//! `fictionet_protocols::s7comm`. Nothing builds this file.

use fictionet_protocols::s7comm::*;

// ---------------------------------------------------------------------------
// The transport layer: TPKT and COTP class 0
// ---------------------------------------------------------------------------

/// A transport selector, up to 255 bytes, as a COTP connection request
/// carries it. S7 uses two: the connection type (1 PG, 2 OP, 3 S7 basic)
/// and the rack and slot, `rack * 32 + slot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tsap {
    len: u8,
    bytes: [u8; cotp::MAX_PARAMETER],
}

impl Tsap {
    /// The selector `bytes`, or `None` if they are longer than a
    /// parameter holds.
    pub fn new(bytes: &[u8]) -> Option<Tsap> {
        let len = u8::try_from(bytes.len()).ok()?;
        let mut out = [0; cotp::MAX_PARAMETER];
        out[..bytes.len()].copy_from_slice(bytes);
        Some(Tsap { len, bytes: out })
    }

    /// Its bytes.
    pub fn as_slice(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

/// A connection request, as [`Transport`] hands it up to be accepted or
/// refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnectRequest {
    /// The caller's selector.
    pub calling: Tsap,
    /// The selector called: in S7, the rack and slot.
    pub called: Tsap,
    /// The TPDU size the connection will have if accepted.
    pub tpdu_size: usize,
}

/// What [`Transport`] hands up.
// A connection request comes once a connection and holds its selectors
// inline, so it allocates nothing.
#[allow(clippy::large_enum_variant)]
#[derive(Audit, Debug)]
pub enum TransportEvent {
    /// A connection request: answer it with [`TransportCommand::Accept`] or
    /// [`TransportCommand::Refuse`]. Nothing more is read until then.
    Connect(#[audit(skip)] ConnectRequest),
    /// One whole message, put back together from its data TPDUs, in
    /// storage charged to the connection's budget.
    Message(ChargedBytes),
}

/// What [`Transport`] takes from above.
#[derive(Audit, Debug)]
pub enum TransportCommand {
    /// Accept the connection request with a connection confirm.
    Accept,
    /// Refuse it with a disconnect request giving this reason, then close.
    Refuse(u8),
    /// Send one message in data TPDUs.
    Message(ChargedBytes),
    /// Refuse messages longer than this from now on: the PDU length.
    Limit(usize),
}

/// The port [`Transport`] offers.
pub type TransportPort = Messages<TransportEvent, TransportCommand>;

/// The transport's settings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransportSettings {
    /// The largest TPDU size accepted, from 128 to 2048 bytes, the class 0
    /// range. A connection gets the largest power of two no more than this
    /// and no more than the request asks.
    pub tpdu_size: usize,
    /// The reference the connection confirm gives the connection.
    pub reference: u16,
    /// The longest message taken before the upper layer sets a limit.
    pub message_limit: usize,
}

impl Default for TransportSettings {
    fn default() -> TransportSettings {
        TransportSettings {
            tpdu_size: cotp::MAX_CLASS0_TPDU_SIZE,
            reference: 1,
            message_limit: usize::from(Settings::default().most.pdu),
        }
    }
}

/// Where the COTP connection is.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    /// Waiting for a connection request.
    Listening,
    /// A request went up; nothing is read until it is answered.
    Offered { peer: u16, tpdu: usize },
    /// Connected.
    Open { peer: u16, tpdu: usize },
    /// Closed: nothing more is read or sent but what is queued.
    Closed,
}

/// The most a connection request's parse may allocate: a copy of the
/// TPDU's bytes, and the list of its parameters, each one as large as
/// a parameter is, at most one a two bytes of header, doubled once for
/// the list's growth.
fn control_parse_bound(len: usize) -> usize {
    len + 2 * (cotp::MAX_HEADER / 2) * size_of::<cotp::Parameter>()
}

/// The COTP class 0 connection of RFC 1006 and X.224 on a byte stream:
/// TPKT packets in, the connection request handed up, whole messages up
/// and down.
///
/// A malformed TPKT stream, an oversize TPDU or message, a TPDU out of
/// place, or a disconnect request closes the connection: in class 0 a
/// connection is released by closing TCP. A TPDU that does not read is
/// answered with the error TPDU first. Before the connection is offered
/// up, a request that does not allow class 0 is refused.
///
/// Its input, each message as it is put back together, and each answer
/// it writes are charged to the connection's budget before they are
/// allocated. With no room it reads nothing more, and waits.
#[derive(Audit)]
pub struct Transport {
    #[audit(skip)]
    settings: TransportSettings,
    input: Buffer<ChargedBytes>,
    /// Whether the input has moved to the connection's budget.
    bound: bool,
    phase: Phase,
    message: Option<ChargedBytes>,
    limit: usize,
    up: Option<MessageEvent<TransportEvent>>,
    out: Option<Chunk>,
    /// The connection closes once `out` is written.
    closing: bool,
    end_sent: bool,
    /// The peer ended its direction.
    input_ended: bool,
    ended_sent: bool,
}

impl Transport {
    /// A transport waiting for a connection request.
    pub fn new(settings: TransportSettings) -> Transport {
        let unbound = ChargedBytes::new(&Budget::new(0));
        Transport {
            settings,
            input: Buffer::in_storage(tpkt::MAX_PACKET, unbound),
            bound: false,
            phase: Phase::Listening,
            message: None,
            limit: settings.message_limit,
            up: None,
            out: None,
            closing: false,
            end_sent: false,
            input_ended: false,
            ended_sent: false,
        }
    }

    /// The TPDU size of the connection, once it is open.
    pub fn tpdu_size(&self) -> Option<usize> {
        match self.phase {
            Phase::Open { tpdu, .. } => Some(tpdu),
            _ => None,
        }
    }

    fn bind(&mut self, budget: &Budget) -> bool {
        if !self.bound {
            self.bound = self.input.storage_mut().transfer(budget);
        }
        self.bound
    }

    /// Closes the connection: what is queued goes out, then the stream
    /// ends, and the layer above hears that input is over.
    fn close(&mut self) {
        self.phase = Phase::Closed;
        self.closing = true;
        self.message = None;
    }

    /// Writes `tpdu` in a TPKT packet as the next output, charged first.
    /// `false`, changing nothing, when the budget has no room.
    fn send_tpdu(&mut self, budget: &Budget, tpdu: &cotp::Tpdu) -> bool {
        let Ok(bytes) = cotp::over_tpkt::from_tpdu(tpdu) else {
            return true;
        };
        let len = tpkt::HEADER_LEN + bytes.payload.len();
        let Some(mut out) = ChargedBytes::with_capacity(budget, len) else {
            return false;
        };
        let written = out.fill(|v| bytes.write(v));
        if written.is_ok() {
            self.out = Some(Chunk::from(out));
        }
        true
    }

    /// Reads what the input holds while nothing waits to go up or out.
    /// Returns whether anything changed.
    fn pump(&mut self, budget: &Budget) -> bool {
        let mut moved = false;
        while self.up.is_none() && self.out.is_none() {
            if matches!(self.phase, Phase::Offered { .. } | Phase::Closed) {
                break;
            }
            let limit = match self.phase {
                Phase::Open { tpdu, .. } => tpdu + tpkt::HEADER_LEN,
                _ => tpkt::MAX_PACKET,
            };
            let header = match tpkt::Header::parse(self.input.unread(), limit) {
                Ok(Some(header)) => header,
                Ok(None) => break,
                Err(_) => {
                    // No reader can find the next packet.
                    self.close();
                    moved = true;
                    break;
                }
            };
            let len = usize::from(header.length);
            if self.input.len() < len {
                break;
            }
            match self.packet(budget, len) {
                Step::Took => {
                    self.input.consume(len);
                    moved = true;
                }
                Step::Wait => break,
            }
        }
        if self.up.is_none() && !self.ended_sent && self.input_over() {
            self.up = Some(MessageEvent::Ended);
            self.ended_sent = true;
            moved = true;
        }
        moved
    }

    /// Whether no more input will be read.
    fn input_over(&self) -> bool {
        self.phase == Phase::Closed
            || (self.input_ended && self.input.is_empty() && self.up.is_none())
    }

    /// Handles the packet of `len` bytes at the start of the input.
    fn packet(&mut self, budget: &Budget, len: usize) -> Step {
        let tpdu = self
            .input
            .unread()
            .get(tpkt::HEADER_LEN..len)
            .unwrap_or_default();
        // A class 0 data TPDU: its header is the length indicator 2, the
        // code and the EOT bit with the TPDU number.
        if let [2, cotp::code::DATA, flags, ..] = tpdu {
            let (eot, tpdu_len) = (flags & cotp::code::EOT != 0, tpdu.len());
            let Phase::Open { tpdu: size, .. } = self.phase else {
                self.close();
                return Step::Took;
            };
            if tpdu_len > size {
                self.close();
                return Step::Took;
            }
            let data = self
                .input
                .unread()
                .get(tpkt::HEADER_LEN + 3..len)
                .unwrap_or_default();
            return match reassemble(&mut self.message, budget, data, eot, self.limit) {
                Segment::Pending => Step::Took,
                Segment::Whole(message) => {
                    self.up = Some(MessageEvent::Message(TransportEvent::Message(message)));
                    Step::Took
                }
                Segment::Wait => Step::Wait,
                Segment::TooLong => {
                    self.close();
                    Step::Took
                }
            };
        }
        // Any other TPDU is parsed whole, with what parsing allocates
        // charged first.
        let Some(_parse) = budget.charge(control_parse_bound(tpdu.len())) else {
            return Step::Wait;
        };
        let peer = match self.phase {
            Phase::Open { peer, .. } | Phase::Offered { peer, .. } => peer,
            _ => 0,
        };
        match cotp::Tpdu::parse(tpdu) {
            Ok(cotp::Tpdu::ConnectionRequest(request)) if self.phase == Phase::Listening => {
                self.offer(budget, &request)
            }
            Ok(_) => {
                // A disconnect, an error, a confirm or a second request:
                // the connection is over.
                self.close();
                Step::Took
            }
            Err(error) => {
                let reply = cotp::Tpdu::Error(cotp::ErrorTpdu::rejecting(peer, tpdu, &error));
                if !self.send_tpdu(budget, &reply) {
                    return Step::Wait;
                }
                self.close();
                Step::Took
            }
        }
    }

    /// Offers `request` up, or refuses one class 0 cannot answer.
    fn offer(&mut self, budget: &Budget, request: &cotp::Connect) -> Step {
        let Some(confirm) = request.confirm(self.settings.reference) else {
            let refusal =
                cotp::Tpdu::DisconnectRequest(request.refuse(cotp::reason::NOT_SPECIFIED));
            if !self.send_tpdu(budget, &refusal) {
                return Step::Wait;
            }
            self.close();
            return Step::Took;
        };
        let asked = request.tpdu_size().unwrap_or(cotp::DEFAULT_TPDU_SIZE);
        let confirm = confirm.with_tpdu_size(asked.min(self.settings.tpdu_size));
        let tpdu = confirm.tpdu_size().unwrap_or(cotp::ISO_DEFAULT_TPDU_SIZE);
        let tsap = |t: Option<&[u8]>| Tsap::new(t.unwrap_or_default());
        let (Some(calling), Some(called)) =
            (tsap(request.calling_tsap()), tsap(request.called_tsap()))
        else {
            self.close();
            return Step::Took;
        };
        self.phase = Phase::Offered {
            peer: request.src_ref,
            tpdu,
        };
        self.up = Some(MessageEvent::Message(TransportEvent::Connect(
            ConnectRequest {
                calling,
                called,
                tpdu_size: tpdu,
            },
        )));
        Step::Took
    }

    /// The data TPDUs that carry `message` on a connection of `tpdu`
    /// bytes, each in its TPKT packet, in storage charged first.
    fn segments(budget: &Budget, message: &[u8], tpdu: usize) -> Option<ChargedBytes> {
        let room = tpdu - 3;
        let count = message.len().div_ceil(room).max(1);
        let mut out = ChargedBytes::with_capacity(budget, message.len() + count * DT_OVERHEAD)?;
        let written = out.fill(|v| {
            let mut pieces = message.chunks(room).peekable();
            if pieces.peek().is_none() {
                write_segment(v, &[], true);
            }
            while let Some(piece) = pieces.next() {
                write_segment(v, piece, pieces.peek().is_none());
            }
            Ok::<(), Infallible>(())
        });
        written.ok().map(|()| out)
    }
}

/// What a data TPDU did to the message being put back together.
#[derive(Debug)]
enum Segment {
    /// More segments are to come.
    Pending,
    /// It was the last: the whole message.
    Whole(ChargedBytes),
    /// The budget has no room for the message; nothing changed.
    Wait,
    /// The message would pass the limit.
    TooLong,
}

/// Takes a data TPDU's bytes, `data`, into `message`. The first segment
/// charges the message's room before it allocates it: exactly its own
/// bytes when it is also the last, or the whole `limit` when more come, so
/// later segments are copied into room already paid for and the message
/// never moves.
fn reassemble(
    message: &mut Option<ChargedBytes>,
    budget: &Budget,
    data: &[u8],
    eot: bool,
    limit: usize,
) -> Segment {
    let held = message.as_ref().map_or(0, |m| m.len());
    if held + data.len() > limit {
        return Segment::TooLong;
    }
    if message.is_none() {
        let room = if eot { data.len() } else { limit };
        let Some(fresh) = ChargedBytes::with_capacity(budget, room) else {
            return Segment::Wait;
        };
        *message = Some(fresh);
    }
    let Some(held) = message else {
        return Segment::Wait;
    };
    if held.extend_within(data).is_err() {
        return Segment::TooLong;
    }
    match message.take() {
        Some(whole) if eot => Segment::Whole(whole),
        other => {
            *message = other;
            Segment::Pending
        }
    }
}

/// What became of a packet.
enum Step {
    /// It was handled and can be dropped.
    Took,
    /// It waits for memory and stays in the input.
    Wait,
}

impl Layer for Transport {
    type Lower = ByteStream;
    type Upper = TransportPort;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        match event {
            StreamEvent::Written(_) => Ok(Admit::Taken),
            event if self.phase == Phase::Closed || self.input_ended => Ok(Admit::Closed(event)),
            StreamEvent::Data(mut chunk) => {
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                if !self.bind(env.budget()) {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                let n = self.input.push(&chunk);
                self.pump(env.budget());
                if n == 0 {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                chunk.advance(n);
                Ok(if chunk.is_empty() {
                    Admit::Taken
                } else {
                    Admit::Partial(StreamEvent::Data(chunk))
                })
            }
            StreamEvent::Ended => {
                self.input_ended = true;
                self.pump(env.budget());
                Ok(Admit::Taken)
            }
            StreamEvent::Reset => {
                // A reset connection takes nothing more and sends nothing.
                self.close();
                self.out = None;
                self.end_sent = true;
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Infallible>,
        command: MessageCommand<TransportCommand>,
    ) -> Result<Admit<MessageCommand<TransportCommand>>, Infallible> {
        if self.closing {
            return Ok(Admit::Closed(command));
        }
        let budget = env.budget().clone();
        match command {
            MessageCommand::Send(TransportCommand::Limit(limit)) => {
                self.limit = limit;
                Ok(Admit::Taken)
            }
            MessageCommand::Send(command) if self.out.is_some() => {
                Ok(Admit::Blocked(MessageCommand::Send(command)))
            }
            MessageCommand::Send(TransportCommand::Accept) => {
                let Phase::Offered { peer, tpdu } = self.phase else {
                    return Ok(Admit::Taken);
                };
                let confirm = cotp::Connect {
                    dst_ref: peer,
                    src_ref: self.settings.reference,
                    ..cotp::Connect::default()
                }
                .with_tpdu_size(tpdu);
                if !self.send_tpdu(&budget, &cotp::Tpdu::ConnectionConfirm(confirm)) {
                    return Ok(Admit::Blocked(MessageCommand::Send(
                        TransportCommand::Accept,
                    )));
                }
                self.phase = Phase::Open { peer, tpdu };
                self.input.set_limit(tpdu + tpkt::HEADER_LEN);
                self.pump(&budget);
                Ok(Admit::Taken)
            }
            MessageCommand::Send(TransportCommand::Refuse(reason)) => {
                let Phase::Offered { peer, .. } = self.phase else {
                    return Ok(Admit::Taken);
                };
                let refusal = cotp::Disconnect {
                    dst_ref: peer,
                    src_ref: 0,
                    reason,
                    ..cotp::Disconnect::default()
                };
                if !self.send_tpdu(&budget, &cotp::Tpdu::DisconnectRequest(refusal)) {
                    return Ok(Admit::Blocked(MessageCommand::Send(
                        TransportCommand::Refuse(reason),
                    )));
                }
                self.close();
                Ok(Admit::Taken)
            }
            MessageCommand::Send(TransportCommand::Message(message)) => {
                let Phase::Open { tpdu, .. } = self.phase else {
                    return Ok(Admit::Closed(MessageCommand::Send(
                        TransportCommand::Message(message),
                    )));
                };
                let Some(out) = Transport::segments(&budget, &message, tpdu) else {
                    return Ok(Admit::Blocked(MessageCommand::Send(
                        TransportCommand::Message(message),
                    )));
                };
                drop(message);
                self.out = Some(Chunk::from(out));
                Ok(Admit::Taken)
            }
            MessageCommand::End => {
                self.close();
                Ok(Admit::Taken)
            }
        }
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        if !self.bind(env.budget()) {
            return Ok(false);
        }
        // Packets read from the input, or the end of it.
        let pumped = self.pump(env.budget());
        if pumped {
            env.took_input();
        }
        Ok(pumped)
    }

    fn take_command(&mut self, env: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
        if let Some(chunk) = self.out.take() {
            self.pump(env.budget());
            return Some(StreamCommand::Write(chunk));
        }
        if self.closing && !self.end_sent {
            self.end_sent = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<MessageEvent<TransportEvent>> {
        self.up.take()
    }
}

// ---------------------------------------------------------------------------
// The server layer
// ---------------------------------------------------------------------------

/// A rack and slot: which CPU a connection request may call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Station {
    /// The rack, 0 to 7.
    pub rack: u8,
    /// The slot, 0 to 31.
    pub slot: u8,
}

impl Station {
    /// Whether `called` names this station: two bytes, a connection type
    /// and `rack * 32 + slot`.
    pub fn called_by(&self, called: &[u8]) -> bool {
        matches!(called, [_, rs] if *rs == (self.rack << 5 | (self.slot & 0x1f)))
    }
}

/// A server's settings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// The most the server allows in setup communication: the PDU length
    /// and the jobs outstanding each way.
    pub most: Setup,
    /// The station connection requests must call, or `None` to accept any
    /// selector.
    pub station: Option<Station>,
}

impl Default for Settings {
    fn default() -> Settings {
        Settings {
            most: Setup {
                amq_calling: 8,
                amq_called: 8,
                pdu: 960,
            },
            station: None,
        }
    }
}

/// Why a [`Server`] gave up on its connection.
#[derive(Debug)]
pub enum ServerError {
    /// An answer took more bytes than it was given: a bug in this module.
    Encoding,
}

crate::error_display!(ServerError, f, {
    ServerError::Encoding => f.write_str("an answer took more room than it was charged"),
});

/// One thing to send down, and whether it answers a client's job.
#[derive(Audit, Debug)]
struct Outgoing {
    command: TransportCommand,
    answers_job: bool,
}

/// The rest of a fragmented answer.
#[derive(Audit)]
struct Continuation {
    #[audit(skip)]
    listing: Listing,
    sequence: u8,
    unit: u8,
    bytes: ChargedBytes,
    sent: usize,
}

/// An upload under way.
#[derive(Audit)]
struct Upload {
    id: u32,
    #[audit(skip)]
    block: Block,
    len: usize,
    sent: usize,
}

/// A download under way: the block coming in, and the job the PLC waits
/// on.
#[derive(Audit)]
struct Download {
    #[audit(skip)]
    file: BlockFile,
    expect: usize,
    bytes: ChargedBytes,
    awaiting: u16,
    ending: bool,
}

/// What an answer came to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sent {
    /// The answer is queued.
    Answer,
    /// The budget had no room for it; the fallback failure is queued.
    Fallback,
    /// There was no room for either.
    Wait,
}

impl From<Sent> for Handled {
    fn from(sent: Sent) -> Handled {
        match sent {
            Sent::Answer | Sent::Fallback => Handled::Done,
            Sent::Wait => Handled::Wait,
        }
    }
}

/// What became of a message from the peer.
enum Handled {
    /// It was answered, or needs no answer.
    Done,
    /// It waits for memory, unread.
    Wait,
    /// The connection is over.
    Close,
}

/// Where the S7 connection is.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    /// Waiting for the transport's connection request.
    Connecting,
    /// Connected; waiting for setup communication.
    Setup,
    /// Running with what was settled.
    Ready(#[audit(skip)] Setup),
}

/// The S7 connection of one client to one PLC, on [`Transport`]: setup
/// communication, then each job answered from the world's [`Plc`].
///
/// It keeps to what was settled: no answer longer than the PDU, the
/// client's jobs past the AmQ left unread until answers go out, and at
/// most one job of its own outstanding at the client (a download's). The
/// answers waiting to go out, the rest of a fragmented list and a
/// download's block are charged to the connection's budget before they
/// are allocated.
#[derive(Audit)]
pub struct Server<P> {
    #[audit(skip)]
    plc: P,
    #[audit(skip)]
    settings: Settings,
    stage: Stage,
    queue: Option<ChargedDeque<Outgoing>>,
    answers: usize,
    continuation: Option<Continuation>,
    upload: Option<Upload>,
    download: Option<Download>,
    sequence: u8,
    unit: u8,
    upload_id: u8,
    job_reference: u16,
    input_over: bool,
    end_sent: bool,
}

/// The most a server queues: the largest AmQ and two more, for a job of
/// its own and the transport's commands.
const MOST_QUEUED: usize = u16::MAX as usize + 2;

impl<P: Plc> Server<P> {
    /// A server for `plc`.
    pub fn new(plc: P, settings: Settings) -> Server<P> {
        Server {
            plc,
            settings,
            stage: Stage::Connecting,
            queue: None,
            answers: 0,
            continuation: None,
            upload: None,
            download: None,
            sequence: 0,
            unit: 0,
            upload_id: 0,
            job_reference: 0,
            input_over: false,
            end_sent: false,
        }
    }

    /// The world's PLC.
    pub fn plc(&self) -> &P {
        &self.plc
    }

    /// The world's PLC, to change.
    pub fn plc_mut(&mut self) -> &mut P {
        &mut self.plc
    }

    /// What setup communication settled, once it has.
    pub fn negotiated(&self) -> Option<Setup> {
        match self.stage {
            Stage::Ready(setup) => Some(setup),
            _ => None,
        }
    }

    /// The bytes held for a fragmented answer and a download.
    pub fn held(&self) -> usize {
        self.continuation.as_ref().map_or(0, |c| c.bytes.charged())
            + self.download.as_ref().map_or(0, |d| d.bytes.charged())
    }

    fn queue(&mut self, budget: &Budget) -> &mut ChargedDeque<Outgoing> {
        self.queue
            .get_or_insert_with(|| ChargedDeque::new(budget, MOST_QUEUED))
    }

    /// The jobs the client may have outstanding.
    fn amq(&self) -> usize {
        match self.stage {
            Stage::Ready(setup) => usize::from(setup.amq_calling),
            _ => 1,
        }
    }

    fn pdu(&self) -> usize {
        match self.stage {
            Stage::Ready(setup) => usize::from(setup.pdu),
            _ => usize::from(MIN_PDU),
        }
    }

    /// Queues `command`, in a place reserved before.
    fn push(&mut self, budget: &Budget, command: TransportCommand, answers_job: bool) {
        if answers_job {
            self.answers += 1;
        }
        let pushed = self.queue(budget).push_back(Outgoing {
            command,
            answers_job,
        });
        debug_assert!(pushed.is_ok(), "a place was reserved for every answer");
    }

    /// Writes `pdu` in storage charged first. `None` when the budget has
    /// no room.
    fn encode<B: Body>(budget: &Budget, pdu: &Pdu<B>) -> Option<Result<ChargedBytes, ServerError>> {
        let mut out = ChargedBytes::with_capacity(budget, pdu.encoded_len())?;
        Some(match out.fill(|v| pdu.write(v)) {
            Ok(()) => Ok(out),
            Err(_) => Err(ServerError::Encoding),
        })
    }

    /// Answers with `pdu`, or with the failure `fallback` makes when the
    /// budget has no room for it, or waits when it has no room for that
    /// either.
    fn answer<B: Body, F: Body>(
        &mut self,
        budget: &Budget,
        pdu: &Pdu<B>,
        fallback: &Pdu<F>,
    ) -> Result<Sent, ServerError> {
        let (bytes, sent) = match Self::encode(budget, pdu) {
            Some(bytes) => (bytes?, Sent::Answer),
            None => match Self::encode(budget, fallback) {
                Some(bytes) => (bytes?, Sent::Fallback),
                None => return Ok(Sent::Wait),
            },
        };
        self.push(budget, TransportCommand::Message(bytes), true);
        Ok(sent)
    }

    /// Refuses the job `reference` with `error`.
    fn refuse(
        &mut self,
        budget: &Budget,
        reference: u16,
        error: ErrorCode,
    ) -> Result<Handled, ServerError> {
        let pdu = ack(reference, error);
        let memory = ack(reference, ErrorCode::OUT_OF_MEMORY);
        Ok(self.answer(budget, &pdu, &memory)?.into())
    }

    /// Answers the user data request `request` with `reply`, or with
    /// [`ErrorCode::OUT_OF_MEMORY`] when there is no room for it.
    fn userdata_answer(
        &mut self,
        budget: &Budget,
        reference: u16,
        request: &UserdataParam,
        reply: UserdataReply<'_>,
    ) -> Result<Handled, ServerError> {
        let pdu = Pdu {
            rosctr: Rosctr::Userdata,
            reference,
            error: ErrorCode::NONE,
            body: reply,
        };
        let memory = Pdu {
            body: UserdataReply::failure(request, ErrorCode::OUT_OF_MEMORY),
            ..pdu
        };
        Ok(self.answer(budget, &pdu, &memory)?.into())
    }

    /// Handles one message from the client.
    fn message(&mut self, budget: &Budget, bytes: &[u8]) -> Result<Handled, ServerError> {
        // Every message is answered by at most two things queued: an
        // answer and a job of the server's own.
        if !self.queue(budget).reserve(2) {
            return Ok(Handled::Wait);
        }
        let message = match Message::parse(bytes) {
            Ok(message) => message,
            Err(malformed) => {
                return match malformed.reference() {
                    Some(reference) if self.answers < self.amq() => {
                        self.refuse(budget, reference, ErrorCode::WRONG_FRAMES)
                    }
                    Some(_) => Ok(Handled::Wait),
                    // Not S7comm at all, such as S7comm-plus: a CPU that
                    // does not speak it closes the connection.
                    None => Ok(Handled::Close),
                };
            }
        };
        let reference = message.header.reference;
        match message.header.rosctr {
            Rosctr::Ack | Rosctr::AckData => self.acknowledged(budget, &message),
            Rosctr::Job | Rosctr::Userdata if self.answers >= self.amq() => Ok(Handled::Wait),
            Rosctr::Job => match self.stage {
                Stage::Ready(setup) => match Job::parse(message.param, message.data) {
                    Ok(job) => self.job(budget, reference, setup, job),
                    Err(error) => self.refuse(budget, reference, error),
                },
                _ => match Job::parse(message.param, message.data) {
                    Ok(Job::Setup(asked)) => self.setup(budget, reference, asked),
                    Ok(_) => self.refuse(budget, reference, ErrorCode::INVALID_SEQUENCE),
                    Err(error) => self.refuse(budget, reference, error),
                },
            },
            Rosctr::Userdata => self.userdata(budget, &message),
        }
    }

    fn setup(
        &mut self,
        budget: &Budget,
        reference: u16,
        asked: Setup,
    ) -> Result<Handled, ServerError> {
        let settled = asked.negotiate(self.settings.most);
        let pdu = Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body: SetupRequest(settled),
        };
        let sent = self.refuse_or(budget, &pdu)?;
        if sent == Sent::Answer {
            self.stage = Stage::Ready(settled);
            self.push(
                budget,
                TransportCommand::Limit(usize::from(settled.pdu)),
                false,
            );
        }
        Ok(sent.into())
    }

    /// Answers with `pdu`, or [`ErrorCode::OUT_OF_MEMORY`] with no room.
    fn refuse_or<B: Body>(&mut self, budget: &Budget, pdu: &Pdu<B>) -> Result<Sent, ServerError> {
        let memory = ack(pdu.reference, ErrorCode::OUT_OF_MEMORY);
        self.answer(budget, pdu, &memory)
    }

    fn job(
        &mut self,
        budget: &Budget,
        reference: u16,
        setup: Setup,
        job: Job<'_>,
    ) -> Result<Handled, ServerError> {
        match job {
            // Settled once: a second setup is answered with what was.
            Job::Setup(_) => {
                let pdu = Pdu {
                    rosctr: Rosctr::AckData,
                    reference,
                    error: ErrorCode::NONE,
                    body: SetupRequest(setup),
                };
                Ok(self.refuse_or(budget, &pdu)?.into())
            }
            Job::Read(items) => self.read(budget, reference, items),
            Job::Write(items, values) => self.write(budget, reference, items, values),
            Job::StartUpload(file) => self.start_upload(budget, reference, file),
            Job::Upload(id) => self.upload_part(budget, reference, id),
            Job::EndUpload(id) => {
                if self.upload.as_ref().is_none_or(|u| u.id != id) {
                    return self.refuse(budget, reference, ErrorCode::INVALID_SEQUENCE);
                }
                let sent = self.refuse_or(budget, &done(reference, function::END_UPLOAD))?;
                if sent == Sent::Answer {
                    self.upload = None;
                }
                Ok(sent.into())
            }
            Job::RequestDownload(request) => self.request_download(budget, reference, request),
            // Jobs only a PLC sends.
            Job::DownloadBlock(_) | Job::DownloadEnded(..) => {
                self.refuse(budget, reference, ErrorCode::NOT_IMPLEMENTED)
            }
            Job::Control(service) => {
                // The answer's room is charged before the world acts.
                let Some(bytes) = Self::encode(budget, &done(reference, function::PI_SERVICE))
                else {
                    return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
                };
                let bytes = bytes?;
                match self.plc.control(&service) {
                    Ok(()) => {
                        self.push(budget, TransportCommand::Message(bytes), true);
                        Ok(Handled::Done)
                    }
                    Err(error) => {
                        drop(bytes);
                        self.refuse(budget, reference, error)
                    }
                }
            }
            Job::Stop => {
                let Some(bytes) = Self::encode(budget, &done(reference, function::PLC_STOP)) else {
                    return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
                };
                let bytes = bytes?;
                match self.plc.stop() {
                    Ok(()) => {
                        self.push(budget, TransportCommand::Message(bytes), true);
                        Ok(Handled::Done)
                    }
                    Err(error) => {
                        drop(bytes);
                        self.refuse(budget, reference, error)
                    }
                }
            }
        }
    }

    fn read(
        &mut self,
        budget: &Budget,
        reference: u16,
        items: Items<'_>,
    ) -> Result<Handled, ServerError> {
        let len = read_answer_len(items);
        if len > self.pdu() {
            return self.refuse(budget, reference, ErrorCode::WRONG_FRAMES);
        }
        let Some(mut out) = ChargedBytes::with_capacity(budget, len) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let plc = &mut self.plc;
        let written = out.fill(|v| {
            write_read_answer(v, reference, items, plc);
            Ok::<(), Infallible>(())
        });
        if written.is_err() {
            return Err(ServerError::Encoding);
        }
        self.push(budget, TransportCommand::Message(out), true);
        Ok(Handled::Done)
    }

    fn write(
        &mut self,
        budget: &Budget,
        reference: u16,
        items: Items<'_>,
        values: Values<'_>,
    ) -> Result<Handled, ServerError> {
        let len = ACK_HEADER_LEN + 2 + items.len();
        if len > self.pdu() {
            return self.refuse(budget, reference, ErrorCode::WRONG_FRAMES);
        }
        let Some(mut out) = ChargedBytes::with_capacity(budget, len) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let plc = &mut self.plc;
        let written = out.fill(|v| {
            let header = Pdu {
                rosctr: Rosctr::AckData,
                reference,
                error: ErrorCode::NONE,
                body: WriteReply(&[]),
            };
            let _ = header.write(v);
            let count = items.len();
            // The header said no items: the count and data length follow.
            v[ACK_HEADER_LEN + 1] = count as u8;
            v[8..10].copy_from_slice(&(count as u16).to_be_bytes());
            for (spec, (size, bytes)) in items.iter().zip(values.iter()) {
                let code = match spec.and_then(|item| item.check().map(|()| item)) {
                    Err(code) => code,
                    Ok(item)
                        if size.is_none_or(|s| s == DataSize::Null)
                            || bytes.len() != item.data_len() =>
                    {
                        ReturnCode::TYPE_INCONSISTENT
                    }
                    Ok(item) => match plc.write(&item, bytes) {
                        Ok(()) => ReturnCode::SUCCESS,
                        Err(code) => code,
                    },
                };
                v.push(code.0);
            }
            Ok::<(), Infallible>(())
        });
        if written.is_err() {
            return Err(ServerError::Encoding);
        }
        self.push(budget, TransportCommand::Message(out), true);
        Ok(Handled::Done)
    }

    fn start_upload(
        &mut self,
        budget: &Budget,
        reference: u16,
        file: BlockFile,
    ) -> Result<Handled, ServerError> {
        if self.upload.is_some() {
            return self.refuse(budget, reference, ErrorCode::NO_PARALLEL_UPLOAD);
        }
        let len = match self.plc.block_len(file.block) {
            Ok(len) => len,
            Err(error) => return self.refuse(budget, reference, error),
        };
        let Ok(len32) = u32::try_from(len) else {
            return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
        };
        if len32 > MAX_UPLOAD {
            return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
        }
        // Sessions are numbered 1 to 255.
        let id = u32::from(self.upload_id % u8::MAX + 1);
        let pdu = Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body: UploadStarted { id, len: len32 },
        };
        let sent = self.refuse_or(budget, &pdu)?;
        if sent == Sent::Answer {
            self.upload_id = id as u8;
            self.upload = Some(Upload {
                id,
                block: file.block,
                len,
                sent: 0,
            });
        }
        Ok(sent.into())
    }

    fn upload_part(
        &mut self,
        budget: &Budget,
        reference: u16,
        id: u32,
    ) -> Result<Handled, ServerError> {
        let Some(upload) = self.upload.as_ref().filter(|u| u.id == id) else {
            return self.refuse(budget, reference, ErrorCode::INVALID_SEQUENCE);
        };
        let (block, len, sent) = (upload.block, upload.len, upload.sent);
        let room = self.pdu() - ACK_HEADER_LEN - 2 - PART_HEADER;
        if self.plc.block_len(block) != Ok(len) {
            // The block changed under the upload.
            self.upload = None;
            return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
        }
        let end = len.min(sent + room);
        let header = Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body: BlockPart {
                function: function::UPLOAD,
                more: end < len,
                bytes: &[],
            },
        };
        let n = end - sent;
        // The part's room is charged, then the world copies the block's
        // bytes straight into it.
        let Some(mut out) = ChargedBytes::with_capacity(budget, header.encoded_len() + n) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let plc = &mut self.plc;
        let filled = out.fill(|v| {
            let _ = header.write(v);
            v[8..10].copy_from_slice(&((PART_HEADER + n) as u16).to_be_bytes());
            v[ACK_HEADER_LEN + 2..ACK_HEADER_LEN + 4].copy_from_slice(&(n as u16).to_be_bytes());
            let at = v.len();
            v.resize(at + n, 0);
            plc.upload(block, sent, &mut v[at..])
        });
        match filled {
            Ok(()) => {}
            Err(WriteFailure::Value(_)) => {
                drop(out);
                self.upload = None;
                return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
            }
            Err(WriteFailure::Bound) => return Err(ServerError::Encoding),
        }
        self.push(budget, TransportCommand::Message(out), true);
        if let Some(upload) = &mut self.upload {
            upload.sent = end;
        }
        Ok(Handled::Done)
    }

    fn request_download(
        &mut self,
        budget: &Budget,
        reference: u16,
        request: DownloadRequest,
    ) -> Result<Handled, ServerError> {
        if self.download.is_some() {
            return self.refuse(budget, reference, ErrorCode::OBJECT_STATE);
        }
        if request.load_len == 0 {
            return self.refuse(budget, reference, ErrorCode::PARAMETER_SYNTAX);
        }
        let Some(bytes) = ChargedBytes::with_capacity(budget, request.load_len as usize) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let job_reference = self.job_reference.wrapping_add(1);
        let job = Pdu {
            rosctr: Rosctr::Job,
            reference: job_reference,
            error: ErrorCode::NONE,
            body: DownloadJob {
                file: request.file,
                ended: None,
            },
        };
        let (Some(answer), Some(first)) = (
            Self::encode(budget, &done(reference, function::REQUEST_DOWNLOAD)),
            Self::encode(budget, &job),
        ) else {
            drop(bytes);
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let (answer, first) = (answer?, first?);
        self.push(budget, TransportCommand::Message(answer), true);
        self.push(budget, TransportCommand::Message(first), false);
        self.job_reference = job_reference;
        self.download = Some(Download {
            file: request.file,
            expect: request.load_len as usize,
            bytes,
            awaiting: job_reference,
            ending: false,
        });
        Ok(Handled::Done)
    }

    /// The client's answer to a job of the server's: a download's. The next
    /// job is charged before the part is taken in, so a refusal leaves the
    /// download as it was and the answer is read again once memory frees.
    fn acknowledged(
        &mut self,
        budget: &Budget,
        message: &Message<'_>,
    ) -> Result<Handled, ServerError> {
        let Some(download) = &self.download else {
            return Ok(Handled::Done);
        };
        if message.header.reference != download.awaiting {
            return Ok(Handled::Done);
        }
        if download.ending {
            self.download = None;
            return Ok(Handled::Done);
        }
        let part = match Reply::parse(message) {
            Ok(Reply::Part(part)) if part.function == function::DOWNLOAD_BLOCK => part,
            // The client gave up on the download.
            Err(ReplyError::Refused(_)) => {
                self.download = None;
                return Ok(Handled::Done);
            }
            Ok(_) | Err(_) => return self.end_download(budget, &[], false),
        };
        if download.bytes.len() + part.bytes.len() > download.expect {
            return self.end_download(budget, &[], false);
        }
        if !part.more {
            return self.end_download(budget, part.bytes, true);
        }
        let job_reference = self.job_reference.wrapping_add(1);
        let job = Pdu {
            rosctr: Rosctr::Job,
            reference: job_reference,
            error: ErrorCode::NONE,
            body: DownloadJob {
                file: download.file,
                ended: None,
            },
        };
        let Some(next) = Self::encode(budget, &job) else {
            return Ok(Handled::Wait);
        };
        let next = next?;
        let Some(download) = &mut self.download else {
            return Ok(Handled::Done);
        };
        if download.bytes.extend_within(part.bytes).is_err() {
            return Err(ServerError::Encoding);
        }
        download.awaiting = job_reference;
        self.job_reference = job_reference;
        self.push(budget, TransportCommand::Message(next), false);
        Ok(Handled::Done)
    }

    /// Ends a download: with `last` taken in and the block handed to the
    /// world when `whole`, and with a transfer error otherwise. The job
    /// that tells the client is charged before anything changes.
    fn end_download(
        &mut self,
        budget: &Budget,
        last: &[u8],
        whole: bool,
    ) -> Result<Handled, ServerError> {
        let Some(download) = &mut self.download else {
            return Ok(Handled::Done);
        };
        let job_reference = self.job_reference.wrapping_add(1);
        let mut job = Pdu {
            rosctr: Rosctr::Job,
            reference: job_reference,
            error: ErrorCode::NONE,
            body: DownloadJob {
                file: download.file,
                ended: Some(ErrorCode::NONE),
            },
        };
        let Some(bytes) = Self::encode(budget, &job) else {
            return Ok(Handled::Wait);
        };
        let mut bytes = bytes?;
        let complete = whole
            && download.bytes.extend_within(last).is_ok()
            && download.bytes.len() == download.expect;
        let error = if complete {
            match self.plc.download(download.file, &download.bytes) {
                Ok(()) => ErrorCode::NONE,
                Err(error) => error,
            }
        } else {
            ErrorCode::TRANSFER_FAILED
        };
        if error.is_error() {
            job.body.ended = Some(error);
            bytes.clear();
            if bytes.fill(|v| job.write(v)).is_err() {
                return Err(ServerError::Encoding);
            }
        }
        // The block is let go; the download waits only for the answer.
        download.awaiting = job_reference;
        download.ending = true;
        download.bytes = ChargedBytes::new(budget);
        self.job_reference = job_reference;
        self.push(budget, TransportCommand::Message(bytes), false);
        Ok(Handled::Done)
    }

    fn userdata(&mut self, budget: &Budget, message: &Message<'_>) -> Result<Handled, ServerError> {
        let reference = message.header.reference;
        let Some(param) = UserdataParam::parse(message.param) else {
            return self.refuse(budget, reference, ErrorCode::PARAMETER_CODING);
        };
        if param.direction != Direction::Request {
            return Ok(Handled::Done);
        }
        if !matches!(self.stage, Stage::Ready(_)) {
            let reply = UserdataReply::failure(&param, ErrorCode::INVALID_SEQUENCE);
            return self.userdata_answer(budget, reference, &param, reply);
        }
        let request = Userdata::parse(message).and_then(|u| UserdataRequest::parse(&u));
        let request = match request {
            Ok(request) => request,
            Err(error) => {
                let reply = UserdataReply::failure(&param, error);
                return self.userdata_answer(budget, reference, &param, reply);
            }
        };
        match request {
            UserdataRequest::ReadSzl { id, index } => {
                let szl = match self.plc.szl(id, index) {
                    Ok(szl) => szl,
                    Err(error) => {
                        let reply = UserdataReply::failure(&param, error);
                        return self.userdata_answer(budget, reference, &param, reply);
                    }
                };
                let Some(len) = szl.encoded_len() else {
                    let reply = UserdataReply::failure(&param, ErrorCode::SZL_UNAVAILABLE);
                    return self.userdata_answer(budget, reference, &param, reply);
                };
                self.listing(budget, reference, &param, Listing::Szl, len, |out| {
                    szl.write(id, index, out)
                })
            }
            UserdataRequest::ListBlocksOfType(kind) => {
                let entries = self.plc.blocks(kind);
                if entries.is_empty() {
                    let reply = UserdataReply::failure(&param, ErrorCode::NO_MORE_BLOCKS);
                    return self.userdata_answer(budget, reference, &param, reply);
                }
                let len = entries.len() * BlockEntry::LEN;
                self.listing(
                    budget,
                    reference,
                    &param,
                    Listing::BlocksOfType,
                    len,
                    |out| entries.iter().for_each(|e| e.write(out)),
                )
            }
            UserdataRequest::ListBlocks => {
                let reply = UserdataReply {
                    group: param.group,
                    subfunction: param.subfunction,
                    sequence: param.sequence,
                    unit: 0,
                    more: false,
                    result: Ok(Payload::Counts(self.plc.block_counts())),
                };
                self.userdata_answer(budget, reference, &param, reply)
            }
            UserdataRequest::BlockInfo(file) => match self.plc.block_info(file.block) {
                Ok(info) => {
                    let reply = UserdataReply {
                        group: param.group,
                        subfunction: param.subfunction,
                        sequence: param.sequence,
                        unit: 0,
                        more: false,
                        result: Ok(Payload::Info(info)),
                    };
                    self.userdata_answer(budget, reference, &param, reply)
                }
                Err(error) => {
                    let reply = UserdataReply::failure(&param, error);
                    self.userdata_answer(budget, reference, &param, reply)
                }
            },
            UserdataRequest::Next(listing, sequence) => {
                self.next_part(budget, reference, &param, listing, sequence)
            }
        }
    }

    /// The payload room of a user data answer.
    fn userdata_room(&self) -> usize {
        self.pdu() - HEADER_LEN - USERDATA_PARAM_FOLLOW - USERDATA_DATA_HEADER
    }

    /// Answers with a list of `len` bytes that `write` appends, in one
    /// answer when it fits, or its first part, keeping the rest for the
    /// follow-ups.
    fn listing(
        &mut self,
        budget: &Budget,
        reference: u16,
        param: &UserdataParam,
        listing: Listing,
        len: usize,
        write: impl FnOnce(&mut Vec<u8>),
    ) -> Result<Handled, ServerError> {
        let room = self.userdata_room();
        if len <= room {
            // One answer holds it: the list is written straight into it.
            let header = Pdu {
                rosctr: Rosctr::Userdata,
                reference,
                error: ErrorCode::NONE,
                body: UserdataReply {
                    group: param.group,
                    subfunction: param.subfunction,
                    sequence: param.sequence,
                    unit: 0,
                    more: false,
                    result: Ok(Payload::Bytes(&[])),
                },
            };
            let Some(mut out) = ChargedBytes::with_capacity(budget, header.encoded_len() + len)
            else {
                let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
                return self.userdata_answer(budget, reference, param, reply);
            };
            let filled = out.fill(|v| {
                let _ = header.write(v);
                let data = HEADER_LEN + USERDATA_PARAM_FOLLOW;
                v[8..10].copy_from_slice(&((USERDATA_DATA_HEADER + len) as u16).to_be_bytes());
                v[data + 2..data + 4].copy_from_slice(&(len as u16).to_be_bytes());
                write(v);
                Ok::<(), Infallible>(())
            });
            if filled.is_err() {
                return Err(ServerError::Encoding);
            }
            self.push(budget, TransportCommand::Message(out), true);
            return Ok(Handled::Done);
        }
        let Some(mut bytes) = ChargedBytes::with_capacity(budget, len) else {
            let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
            return self.userdata_answer(budget, reference, param, reply);
        };
        if bytes
            .fill(|v| {
                write(v);
                Ok::<(), Infallible>(())
            })
            .is_err()
        {
            return Err(ServerError::Encoding);
        }
        // A later request for a list drops one not fetched to its end.
        self.continuation = None;
        let sequence = self.sequence % u8::MAX + 1;
        let unit = self.unit.wrapping_add(1);
        let reply = UserdataReply {
            group: param.group,
            subfunction: param.subfunction,
            sequence,
            unit,
            more: true,
            result: Ok(Payload::Bytes(bytes.get(..room).unwrap_or_default())),
        };
        let pdu = Pdu {
            rosctr: Rosctr::Userdata,
            reference,
            error: ErrorCode::NONE,
            body: reply,
        };
        let Some(first) = Self::encode(budget, &pdu) else {
            drop(bytes);
            let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
            return self.userdata_answer(budget, reference, param, reply);
        };
        let first = first?;
        self.push(budget, TransportCommand::Message(first), true);
        self.sequence = sequence;
        self.unit = unit;
        self.continuation = Some(Continuation {
            listing,
            sequence,
            unit,
            bytes,
            sent: room,
        });
        Ok(Handled::Done)
    }

    fn next_part(
        &mut self,
        budget: &Budget,
        reference: u16,
        param: &UserdataParam,
        listing: Listing,
        sequence: u8,
    ) -> Result<Handled, ServerError> {
        let room = self.userdata_room();
        let Some(c) = self
            .continuation
            .as_ref()
            .filter(|c| c.listing == listing && c.sequence == sequence)
        else {
            let error = match listing {
                Listing::Szl => ErrorCode::SZL_UNAVAILABLE,
                Listing::BlocksOfType => ErrorCode::NO_MORE_BLOCKS,
            };
            let reply = UserdataReply::failure(param, error);
            return self.userdata_answer(budget, reference, param, reply);
        };
        let end = c.bytes.len().min(c.sent + room);
        let more = end < c.bytes.len();
        let reply = UserdataReply {
            group: param.group,
            subfunction: param.subfunction,
            sequence,
            unit: c.unit,
            more,
            result: Ok(Payload::Bytes(c.bytes.get(c.sent..end).unwrap_or_default())),
        };
        let pdu = Pdu {
            rosctr: Rosctr::Userdata,
            reference,
            error: ErrorCode::NONE,
            body: reply,
        };
        let Some(part) = Self::encode(budget, &pdu) else {
            let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
            return self.userdata_answer(budget, reference, param, reply);
        };
        let part = part?;
        self.push(budget, TransportCommand::Message(part), true);
        if more {
            if let Some(c) = &mut self.continuation {
                c.sent = end;
            }
        } else {
            self.continuation = None;
        }
        Ok(Handled::Done)
    }
}

/// The failure of job `reference` with `error`: an acknowledgement with
/// no parameters or data.
fn ack(reference: u16, error: ErrorCode) -> Pdu<Empty> {
    Pdu {
        rosctr: Rosctr::Ack,
        reference,
        error,
        body: Empty,
    }
}

/// The answer to job `reference` that carries only its function.
fn done(reference: u16, function: u8) -> Pdu<Done> {
    Pdu {
        rosctr: Rosctr::AckData,
        reference,
        error: ErrorCode::NONE,
        body: Done(function),
    }
}

/// The most bytes the answer to a read of `items` takes: each item that
/// passes [`Item::check`] with all its data, the others with a header
/// alone.
pub fn read_answer_len(items: Items<'_>) -> usize {
    let n = items.len();
    let data: usize = items
        .iter()
        .enumerate()
        .map(
            |(i, item)| match item.and_then(|it| it.check().map(|()| it)) {
                Ok(item) => value_len(item.data_len(), i + 1 == n),
                Err(_) => DATA_ITEM_HEADER,
            },
        )
        .sum();
    ACK_HEADER_LEN + 2 + data
}

/// Appends the answer to a read of `items` from `plc`, at most
/// [`read_answer_len`] bytes.
fn write_read_answer<P: Plc + ?Sized>(
    out: &mut Vec<u8>,
    reference: u16,
    items: Items<'_>,
    plc: &mut P,
) {
    let start = out.len();
    let header = Pdu {
        rosctr: Rosctr::AckData,
        reference,
        error: ErrorCode::NONE,
        body: ReadReply(&[]),
    };
    let _ = header.write(out);
    let count = items.len();
    out[start + ACK_HEADER_LEN + 1] = count as u8;
    for (i, item) in items.iter().enumerate() {
        let item = match item.and_then(|it| it.check().map(|()| it)) {
            Ok(item) => item,
            Err(code) => {
                out.extend_from_slice(&[code.0, 0, 0, 0]);
                continue;
            }
        };
        let header_at = out.len();
        let len = item.data_len();
        write_value_header(out, ReturnCode::SUCCESS, item.size.data_size(), len);
        let at = out.len();
        out.resize(at + len, 0);
        match plc.read(&item, &mut out[at..at + len]) {
            Ok(()) => {
                if i + 1 < count && len % 2 == 1 {
                    out.push(0);
                }
            }
            Err(code) => {
                out.truncate(header_at);
                out.extend_from_slice(&[code.0, 0, 0, 0]);
            }
        }
    }
    let data_len = (out.len() - start - ACK_HEADER_LEN - 2) as u16;
    out[start + 8..start + 10].copy_from_slice(&data_len.to_be_bytes());
}

impl<P: Plc> Layer for Server<P> {
    type Lower = TransportPort;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = ServerError;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: MessageEvent<TransportEvent>,
    ) -> Result<Admit<MessageEvent<TransportEvent>>, ServerError> {
        if self.input_over {
            return Ok(Admit::Closed(event));
        }
        let budget = env.budget().clone();
        match event {
            MessageEvent::Message(TransportEvent::Connect(request)) => {
                if self.stage != Stage::Connecting {
                    return Ok(Admit::Taken);
                }
                if !self.queue(&budget).reserve(1) {
                    return Ok(Admit::Blocked(MessageEvent::Message(
                        TransportEvent::Connect(request),
                    )));
                }
                let accepted = self
                    .settings
                    .station
                    .is_none_or(|s| s.called_by(request.called.as_slice()));
                if accepted {
                    self.stage = Stage::Setup;
                    self.push(&budget, TransportCommand::Accept, false);
                } else {
                    let reason = cotp::reason::SESSION_ENTITY_NOT_ATTACHED;
                    self.push(&budget, TransportCommand::Refuse(reason), false);
                }
                Ok(Admit::Taken)
            }
            MessageEvent::Message(TransportEvent::Message(bytes)) => {
                match self.message(&budget, &bytes)? {
                    Handled::Done => Ok(Admit::Taken),
                    Handled::Wait => Ok(Admit::Blocked(MessageEvent::Message(
                        TransportEvent::Message(bytes),
                    ))),
                    Handled::Close => {
                        self.input_over = true;
                        Ok(Admit::Taken)
                    }
                }
            }
            MessageEvent::Ended => {
                self.input_over = true;
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, ServerError> {
        match command {}
    }

    fn take_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
    ) -> Option<MessageCommand<TransportCommand>> {
        if let Some(outgoing) = self.queue.as_mut().and_then(ChargedDeque::pop_front) {
            if outgoing.answers_job {
                self.answers -= 1;
            }
            return Some(MessageCommand::Send(outgoing.command));
        }
        if self.input_over && !self.end_sent {
            self.end_sent = true;
            return Some(MessageCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// One connection's stack: the transport on the byte stream, and the
/// server on top.
pub type Stack<P> = Chain<Transport, Server<P>>;

/// The stack for one connection to `plc`.
pub fn stack<P: Plc>(plc: P, settings: Settings, transport: TransportSettings) -> Stack<P> {
    Chain::new(Transport::new(transport), Server::new(plc, settings))
}

#[cfg(kani)]
#[path = "../../../verification/s7/kani/mod.rs"]
mod proofs;

#[cfg(kani)]
#[path = "../../../verification/s7/kani/resources.rs"]
mod resource_proofs;

#[cfg(test)]
mod tests {
    //! The tests compare what is read back with what was written, what the
    //! server answers with what its PLC holds, and what a budget holds with
    //! what it was charged. None compares bytes with bytes this module made.

    use super::*;
    use fictionet::Seed;
    use crate::codec::Lcg;
    use fictionet::stdlib::layer::Harness;
    use crate::test_support;
    use std::collections::BTreeMap;

    // -- The PLC the tests serve -----------------------------------------

    /// A PLC with a few areas, some blocks and a run state, which notes the
    /// services it ran.
    struct Memory {
        flags: Vec<u8>,
        inputs: Vec<u8>,
        outputs: Vec<u8>,
        timers: Vec<u8>,
        dbs: BTreeMap<u16, Vec<u8>>,
        blocks: BTreeMap<Block, Vec<u8>>,
        downloaded: Vec<(BlockFile, Vec<u8>)>,
        inserted: Vec<Block>,
        identity: Identity,
        mode: Mode,
        reads: usize,
    }

    impl Memory {
        fn new() -> Memory {
            let mut dbs = BTreeMap::new();
            dbs.insert(1, (0..400u16).map(|i| (i * 7) as u8).collect());
            dbs.insert(2, vec![0; 3]);
            let mut blocks = BTreeMap::new();
            for n in 0..300u16 {
                blocks.insert(
                    Block {
                        kind: BlockType::Db,
                        number: n + 1,
                    },
                    vec![n as u8; 10],
                );
            }
            blocks.insert(
                Block {
                    kind: BlockType::Ob,
                    number: 1,
                },
                (0..2000u32).map(|i| (i % 251) as u8).collect(),
            );
            Memory {
                flags: vec![0; 64],
                inputs: (0..32).collect(),
                outputs: vec![0; 32],
                timers: vec![0; 2 * 16],
                dbs,
                blocks,
                downloaded: Vec::new(),
                inserted: Vec::new(),
                identity: Identity {
                    modules: vec![
                        ModuleIdentification::new(module::MODULE, "TEST-CPU-1", 0, [0, 1, 0, 1]),
                        ModuleIdentification::new(module::BASIC_FIRMWARE, "", 0, [b'V', 3, 2, 1]),
                    ],
                    components: (1..=40)
                        .map(|i| ComponentIdentification::new(i, &format!("component {i}")))
                        .collect(),
                },
                mode: Mode::Run,
                reads: 0,
            }
        }

        fn area(&mut self, area: Area) -> Result<&mut Vec<u8>, ReturnCode> {
            match area {
                Area::Flags => Ok(&mut self.flags),
                Area::Inputs | Area::Peripheral => Ok(&mut self.inputs),
                Area::Outputs => Ok(&mut self.outputs),
                Area::Timers => Ok(&mut self.timers),
                Area::DataBlock(n) => self.dbs.get_mut(&n).ok_or(ReturnCode::OBJECT_MISSING),
                _ => Err(ReturnCode::OBJECT_MISSING),
            }
        }

        /// Where `item` lies in its area's bytes.
        fn span(item: &Item) -> (usize, usize) {
            if item.area.numbered() {
                let start = item.start as usize * item.size.element_len();
                (start, start + item.data_len())
            } else if item.size == TransportSize::Bit {
                (item.byte_offset() as usize, item.byte_offset() as usize + 1)
            } else {
                let start = item.byte_offset() as usize;
                (start, start + item.data_len())
            }
        }
    }

    impl Plc for Memory {
        fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
            self.reads += 1;
            let (start, end) = Memory::span(item);
            let area = self.area(item.area)?;
            let bytes = area.get(start..end).ok_or(ReturnCode::INVALID_ADDRESS)?;
            if item.size == TransportSize::Bit {
                out[0] = (bytes[0] >> item.bit_offset()) & 1;
            } else {
                out.copy_from_slice(bytes);
            }
            Ok(())
        }

        fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), ReturnCode> {
            let (start, end) = Memory::span(item);
            let bit = item.bit_offset();
            let is_bit = item.size == TransportSize::Bit;
            let area = self.area(item.area)?;
            let bytes = area
                .get_mut(start..end)
                .ok_or(ReturnCode::INVALID_ADDRESS)?;
            if is_bit {
                bytes[0] = bytes[0] & !(1 << bit) | (data[0] & 1) << bit;
            } else {
                bytes.copy_from_slice(data);
            }
            Ok(())
        }

        fn identity(&self) -> Identity {
            self.identity.clone()
        }

        fn mode(&self) -> ModeStatus {
            ModeStatus::of(self.mode)
        }

        fn block_counts(&self) -> BlockCounts {
            let mut counts = BlockCounts::default();
            for kind in BlockType::ALL {
                let n = self.blocks.keys().filter(|b| b.kind == kind).count();
                counts.set(kind, n as u16);
            }
            counts
        }

        fn blocks(&self, kind: BlockType) -> Vec<BlockEntry> {
            self.blocks
                .keys()
                .filter(|b| b.kind == kind)
                .map(|b| BlockEntry {
                    number: b.number,
                    flags: 0x22,
                    language: Language::DB,
                })
                .collect()
        }

        fn block_info(&self, block: Block) -> Result<BlockInfo, ErrorCode> {
            let bytes = self.blocks.get(&block).ok_or(ErrorCode::BLOCK_NOT_FOUND)?;
            Ok(BlockInfo::new(block, Language::STL, bytes.len() as u16))
        }

        fn block_len(&mut self, block: Block) -> Result<usize, ErrorCode> {
            self.blocks
                .get(&block)
                .map(Vec::len)
                .ok_or(ErrorCode::BLOCK_NOT_FOUND)
        }

        fn upload(&mut self, block: Block, offset: usize, out: &mut [u8]) -> Result<(), ErrorCode> {
            let bytes = self.blocks.get(&block).ok_or(ErrorCode::BLOCK_NOT_FOUND)?;
            out.copy_from_slice(&bytes[offset..offset + out.len()]);
            Ok(())
        }

        fn download(&mut self, file: BlockFile, bytes: &[u8]) -> Result<(), ErrorCode> {
            self.downloaded.push((file, bytes.to_vec()));
            Ok(())
        }

        fn control(&mut self, service: &Control<'_>) -> Result<(), ErrorCode> {
            match service {
                Control::Start(_) if self.mode == Mode::Run => Err(ErrorCode::WRONG_MODE),
                Control::Start(_) => {
                    self.mode = Mode::Run;
                    Ok(())
                }
                Control::Insert(blocks) => {
                    for file in blocks.iter() {
                        self.inserted.push(file?.block);
                    }
                    Ok(())
                }
                _ => Err(ErrorCode::NOT_IMPLEMENTED),
            }
        }

        fn stop(&mut self) -> Result<(), ErrorCode> {
            self.mode = Mode::Stop;
            Ok(())
        }
    }

    // -- Driving a server ------------------------------------------------

    struct Session {
        h: Harness<Stack<Memory>>,
        client: Client,
        budget: Budget,
    }

    impl Session {
        fn with(budget: Budget, settings: Settings) -> Session {
            let stack = stack(Memory::new(), settings, TransportSettings::default());
            Session {
                h: Harness::with_budget(Seed::from_u64(7), stack, budget.clone()),
                client: Client::new(),
                budget,
            }
        }

        /// A session connected and set up with a PDU of `pdu` and an AmQ of
        /// `amq`.
        fn open(pdu: u16, amq: u16) -> Session {
            let mut s = Session::with(Budget::new(1 << 22), Settings::default());
            let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
            let events = s.send(&cr);
            assert!(matches!(events.as_slice(), [ClientEvent::Confirmed { .. }]));
            let (_, setup) = s.client.job(&SetupRequest(Setup {
                amq_calling: amq,
                amq_called: amq,
                pdu,
            }));
            let answer = s.message(&setup);
            let settled = Reply::parse(&Message::parse(&answer).unwrap()).unwrap();
            assert!(matches!(settled, Reply::Setup(_)));
            s
        }

        fn send(&mut self, bytes: &[u8]) -> Vec<ClientEvent> {
            self.h.push(bytes).unwrap();
            let out = self.h.take_output();
            self.client.push(&out).unwrap()
        }

        /// Sends `bytes` and returns the one message that answers.
        fn message(&mut self, bytes: &[u8]) -> Vec<u8> {
            match self.send(bytes).as_slice() {
                [ClientEvent::Message(m)] => m.clone(),
                other => panic!("one message answers, not {other:?}"),
            }
        }

        fn reply(&mut self, bytes: &[u8]) -> Result<Vec<u8>, ReplyError> {
            let m = self.message(bytes);
            let message = Message::parse(&m).unwrap();
            Reply::parse(&message).map(|_| m.clone())
        }

        fn read(&mut self, items: &[Item]) -> Vec<Result<Vec<u8>, ReturnCode>> {
            let (_, job) = self.client.job(&ReadRequest(items));
            let m = self.message(&job);
            let message = Message::parse(&m).unwrap();
            let Ok(Reply::Read(results)) = Reply::parse(&message) else {
                panic!("a read is answered with its results");
            };
            results
                .iter()
                .map(|r| r.map(|(_, bytes)| bytes.to_vec()))
                .collect()
        }

        fn write(&mut self, values: &[(Item, &[u8])]) -> Vec<ReturnCode> {
            let (_, job) = self.client.job(&WriteRequest(values));
            let m = self.message(&job);
            let message = Message::parse(&m).unwrap();
            let Ok(Reply::Write(results)) = Reply::parse(&message) else {
                panic!("a write is answered with its results");
            };
            results.iter().collect()
        }

        /// Reads a list through its fragments, joined.
        fn list(
            &mut self,
            request: UserdataRequest,
            listing: Listing,
        ) -> Result<Vec<u8>, ErrorCode> {
            let (_, bytes) = self.client.userdata(&request);
            let mut joined = Vec::new();
            let mut next = bytes;
            loop {
                let m = self.message(&next);
                let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
                match reply.result {
                    Ok(payload) => joined.extend_from_slice(payload.bytes().unwrap()),
                    Err((error, _)) => return Err(error),
                }
                if !reply.more {
                    return Ok(joined);
                }
                next = self
                    .client
                    .userdata(&UserdataRequest::Next(listing, reply.sequence))
                    .1;
            }
        }
    }

    fn db(n: u16, offset: u32, count: u16) -> Item {
        Item::bytes(Area::DataBlock(n), offset, count)
    }

    // -- Wire round trips ------------------------------------------------

    fn random_item(rng: &mut Lcg) -> Item {
        let areas = [
            Area::Peripheral,
            Area::Inputs,
            Area::Outputs,
            Area::Flags,
            Area::DataBlock(rng.next() as u16),
            Area::InstanceDataBlock(rng.next() as u16),
            Area::Local,
            Area::Counters,
            Area::Timers,
        ];
        let sizes = [
            TransportSize::Bit,
            TransportSize::Byte,
            TransportSize::Word,
            TransportSize::DInt,
            TransportSize::Real,
            TransportSize::DateAndTime,
            TransportSize::Counter,
            TransportSize::IecTimer,
        ];
        Item {
            area: areas[rng.index(areas.len())],
            size: sizes[rng.index(sizes.len())],
            count: rng.next() as u16,
            start: rng.next() as u32 & MAX_START,
        }
    }

    fn job_of(bytes: &[u8]) -> Job<'_> {
        let message = Message::parse(bytes).unwrap();
        Job::parse(message.param, message.data).unwrap()
    }

    fn pdu<B: Body>(rosctr: Rosctr, body: B) -> Vec<u8> {
        Pdu {
            rosctr,
            reference: 0x4242,
            error: ErrorCode::NONE,
            body,
        }
        .to_bytes()
        .unwrap()
    }

    #[test]
    fn reads_and_writes_reach_the_plc() {
        let mut s = Session::open(480, 4);
        let results = s.read(&[
            db(1, 10, 5),
            Item::bit(Area::Inputs, 5, 2),
            db(9, 0, 1),
            db(2, 2, 4),
        ]);
        let memory = Memory::new();
        assert_eq!(results[0].as_deref(), Ok(&memory.dbs[&1][10..15]));
        assert_eq!(results[1], Ok(vec![(memory.inputs[5] >> 2) & 1]));
        assert_eq!(results[2], Err(ReturnCode::OBJECT_MISSING));
        assert_eq!(results[3], Err(ReturnCode::INVALID_ADDRESS));

        let codes = s.write(&[
            (db(1, 100, 3), b"xyz"),
            (Item::bit(Area::Flags, 2, 6), &[1]),
            (db(1, 0, 4), b"no"),
        ]);
        assert_eq!(
            codes,
            [
                ReturnCode::SUCCESS,
                ReturnCode::SUCCESS,
                ReturnCode::TYPE_INCONSISTENT
            ]
        );
        let back = s.read(&[db(1, 100, 3), Item::bytes(Area::Flags, 2, 1), db(1, 0, 4)]);
        assert_eq!(back[0].as_deref(), Ok(&b"xyz"[..]));
        assert_eq!(back[1], Ok(vec![1 << 6]));
        assert_eq!(back[2].as_deref(), Ok(&memory.dbs[&1][..4]));
    }

    #[test]
    fn items_a_cpu_refuses_are_refused_one_by_one() {
        let mut s = Session::open(480, 1);
        let bad_bit = Item {
            count: 2,
            ..Item::bit(Area::Flags, 0, 0)
        };
        let unaligned = Item {
            start: 3,
            ..db(1, 0, 2)
        };
        let results = s.read(&[bad_bit, unaligned, db(1, 0, 0), db(1, 1, 1)]);
        assert_eq!(results[0], Err(ReturnCode::TYPE_INCONSISTENT));
        assert_eq!(results[1], Err(ReturnCode::INVALID_ADDRESS));
        assert_eq!(results[2], Err(ReturnCode::INVALID_ADDRESS));
        assert_eq!(results[3], Ok(vec![Memory::new().dbs[&1][1]]));
    }

    #[test]
    fn an_answer_longer_than_the_pdu_is_refused() {
        let mut s = Session::open(240, 1);
        let (_, job) = s.client.job(&ReadRequest(&[db(1, 0, 230)]));
        assert_eq!(
            s.reply(&job),
            Err(ReplyError::Refused(ErrorCode::WRONG_FRAMES))
        );
        // The most one item can carry in a PDU of 240 is read whole.
        let room = 240 - ACK_HEADER_LEN - 2 - DATA_ITEM_HEADER;
        assert_eq!(
            s.read(&[db(1, 0, room as u16)])[0].as_ref().map(Vec::len),
            Ok(room)
        );
    }

    #[test]
    fn jobs_before_setup_and_unknown_jobs_are_refused() {
        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
        s.send(&cr);
        let (_, read) = s.client.job(&ReadRequest(&[db(1, 0, 1)]));
        assert_eq!(
            s.reply(&read),
            Err(ReplyError::Refused(ErrorCode::INVALID_SEQUENCE))
        );
        let mut s = Session::open(480, 1);
        let unknown = Pdu {
            rosctr: Rosctr::Job,
            reference: 9,
            error: ErrorCode::NONE,
            body: Done(0x77),
        };
        let bytes = s.client.wrap(&unknown);
        assert_eq!(
            s.reply(&bytes),
            Err(ReplyError::Refused(ErrorCode::NOT_IMPLEMENTED))
        );
    }

    #[test]
    fn setup_settles_on_the_least_of_both_and_only_once() {
        let most = Settings::default().most;
        let greedy = Setup {
            amq_calling: 0,
            amq_called: 900,
            pdu: 9000,
        };
        let settled = greedy.negotiate(most);
        assert_eq!(settled.amq_calling, 1);
        assert_eq!(settled.amq_called, most.amq_called);
        assert_eq!(settled.pdu, most.pdu);
        let tiny = Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 20,
        };
        assert_eq!(tiny.negotiate(most).pdu, MIN_PDU);

        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
        s.send(&cr);
        let first = Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 480,
        };
        for asked in [first, greedy] {
            // The second setup is answered with what the first settled.
            let (_, job) = s.client.job(&SetupRequest(asked));
            let m = s.message(&job);
            let got = Reply::parse(&Message::parse(&m).unwrap());
            assert_eq!(got, Ok(Reply::Setup(first)));
        }
        assert_eq!(s.h.layer().upper().negotiated(), Some(first));
    }

    #[test]
    fn a_station_refuses_requests_for_another_rack_and_slot() {
        let settings = Settings {
            station: Some(Station { rack: 0, slot: 2 }),
            ..Settings::default()
        };
        let mut s = Session::with(Budget::new(1 << 20), settings);
        let cr = s.client.connect(&[1, 0], &[1, 3], 1024);
        assert_eq!(
            s.send(&cr),
            [ClientEvent::Disconnected {
                reason: cotp::reason::SESSION_ENTITY_NOT_ATTACHED
            }]
        );
        assert!(s.h.ended());
        let mut s = Session::with(Budget::new(1 << 20), settings);
        let cr = s.client.connect(&[1, 0], &[3, 2], 1024);
        assert!(matches!(
            s.send(&cr).as_slice(),
            [ClientEvent::Confirmed { .. }]
        ));
    }

    #[test]
    fn segmented_messages_are_put_back_together() {
        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 128);
        assert_eq!(s.send(&cr), [ClientEvent::Confirmed { tpdu_size: 128 }]);
        let (_, setup) = s.client.job(&SetupRequest(Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 960,
        }));
        s.message(&setup);
        // A write of 300 bytes goes in three TPDUs of 128 and comes back
        // in as many.
        let data: Vec<u8> = (0..300).map(|i| i as u8).collect();
        let (_, write) = s.client.job(&WriteRequest(&[(db(1, 0, 300), &data)]));
        assert!(write.len() > 2 * 128);
        let m = s.message(&write);
        assert!(matches!(
            Reply::parse(&Message::parse(&m).unwrap()),
            Ok(Reply::Write(_))
        ));
        assert_eq!(s.read(&[db(1, 0, 300)])[0].as_deref(), Ok(&data[..]));
        // Byte by byte, too.
        let (_, read) = s.client.job(&ReadRequest(&[db(1, 0, 150)]));
        let mut events = Vec::new();
        for b in &read {
            events.extend(s.send(std::slice::from_ref(b)));
        }
        assert!(matches!(events.as_slice(), [ClientEvent::Message(_)]));
    }

    #[test]
    fn a_message_past_the_pdu_closes_the_connection() {
        let mut s = Session::open(240, 1);
        let data = vec![0u8; 300];
        let (_, write) = s.client.job(&WriteRequest(&[
            (db(1, 0, 150), &data[..150]),
            (db(1, 0, 150), &data[..150]),
        ]));
        assert!(s.send(&write).is_empty());
        assert!(s.h.ended());
    }

    #[test]
    fn other_protocols_and_broken_streams_close_the_connection() {
        // S7comm-plus.
        let mut s = Session::open(480, 1);
        let mut plus = Vec::new();
        write_segment(
            &mut plus,
            &[PLUS_PROTOCOL_ID, 1, 0, 0, 0, 0, 0, 0, 0, 0],
            true,
        );
        assert!(s.send(&plus).is_empty());
        assert!(s.h.ended());
        // Not TPKT.
        let mut s = Session::open(480, 1);
        assert!(s.send(b"GET / HTTP/1.1\r\n\r\n").is_empty());
        assert!(s.h.ended());
        // A TPDU no class 0 reader takes is answered with an error TPDU.
        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let events = s.send(&[3, 0, 0, 7, 2, 0x10, 0]);
        assert!(matches!(events.as_slice(), [ClientEvent::Rejected { .. }]));
        assert!(s.h.ended());
    }

    #[test]
    fn the_system_status_list_comes_from_the_plc() {
        let mut s = Session::open(240, 1);
        let memory = Memory::new();
        let modules = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::MODULES,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        let list = SzlList::parse(&modules).unwrap();
        assert_eq!(
            list.records(),
            Some(Szl::Modules(memory.identity.modules.clone()))
        );
        // Forty component records do not fit one PDU of 240.
        let components = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::COMPONENTS,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        assert!(components.len() > 240);
        let list = SzlList::parse(&components).unwrap();
        assert_eq!(
            list.records(),
            Some(Szl::Components(memory.identity.components.clone()))
        );
        let one = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::COMPONENT,
                    index: 5,
                },
                Listing::Szl,
            )
            .unwrap();
        assert_eq!(
            SzlList::parse(&one).unwrap().records(),
            Some(Szl::Components(vec![memory.identity.components[4]]))
        );
        let mode = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::MODE,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        assert_eq!(
            SzlList::parse(&mode).unwrap().records(),
            Some(Szl::Mode(ModeStatus::of(Mode::Run)))
        );
        assert_eq!(
            s.list(
                UserdataRequest::ReadSzl {
                    id: SzlId(0x0a00),
                    index: 0
                },
                Listing::Szl
            ),
            Err(ErrorCode::SZL_UNAVAILABLE)
        );
        // A follow-up nothing is pending for.
        assert_eq!(
            s.list(UserdataRequest::Next(Listing::Szl, 77), Listing::Szl),
            Err(ErrorCode::SZL_UNAVAILABLE)
        );
    }

    #[test]
    fn blocks_are_listed_and_described() {
        let mut s = Session::open(240, 1);
        let memory = Memory::new();
        let (_, list) = s.client.userdata(&UserdataRequest::ListBlocks);
        let m = s.message(&list);
        let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
        let counts = BlockCounts::parse(reply.result.unwrap().bytes().unwrap()).unwrap();
        assert_eq!(counts, memory.block_counts());
        // Three hundred data blocks take several PDUs.
        let dbs = s
            .list(
                UserdataRequest::ListBlocksOfType(BlockType::Db),
                Listing::BlocksOfType,
            )
            .unwrap();
        let entries = BlockEntry::parse_all(&dbs).unwrap();
        assert_eq!(entries, memory.blocks(BlockType::Db));
        assert_eq!(
            s.list(
                UserdataRequest::ListBlocksOfType(BlockType::Sfc),
                Listing::BlocksOfType
            ),
            Err(ErrorCode::NO_MORE_BLOCKS)
        );
        let ob1 = Block {
            kind: BlockType::Ob,
            number: 1,
        };
        let file = BlockFile {
            block: ob1,
            filesystem: Filesystem::Active,
        };
        let (_, info) = s.client.userdata(&UserdataRequest::BlockInfo(file));
        let m = s.message(&info);
        let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
        let info = BlockInfo::parse(reply.result.unwrap().bytes().unwrap()).unwrap();
        assert_eq!(info, memory.block_info(ob1).unwrap());
        let missing = BlockFile {
            block: Block {
                kind: BlockType::Fc,
                number: 1,
            },
            ..file
        };
        let (_, info) = s.client.userdata(&UserdataRequest::BlockInfo(missing));
        let m = s.message(&info);
        let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
        assert_eq!(
            reply.result.map(|_| ()),
            Err((ErrorCode::BLOCK_NOT_FOUND, ReturnCode::OBJECT_MISSING))
        );
    }

    #[test]
    fn a_block_uploads_a_pdu_at_a_time() {
        let mut s = Session::open(240, 1);
        let ob1 = Block {
            kind: BlockType::Ob,
            number: 1,
        };
        let file = BlockFile {
            block: ob1,
            filesystem: Filesystem::Active,
        };
        let (_, start) = s.client.job(&StartUploadRequest(file));
        let m = s.message(&start);
        let Ok(Reply::UploadStarted(started)) = Reply::parse(&Message::parse(&m).unwrap()) else {
            panic!("start upload is answered with a session");
        };
        let want = Memory::new().blocks[&ob1].clone();
        assert_eq!(started.len as usize, want.len());
        // A second upload waits for the first to end.
        let (_, again) = s.client.job(&StartUploadRequest(file));
        assert_eq!(
            s.reply(&again),
            Err(ReplyError::Refused(ErrorCode::NO_PARALLEL_UPLOAD))
        );
        let mut got = Vec::new();
        loop {
            let (_, part) = s.client.job(&UploadRequest {
                id: started.id,
                end: false,
            });
            let m = s.message(&part);
            let Ok(Reply::Part(part)) = Reply::parse(&Message::parse(&m).unwrap()) else {
                panic!("an upload job is answered with a part");
            };
            assert!(m.len() <= 240);
            got.extend_from_slice(part.bytes);
            if !part.more {
                break;
            }
        }
        assert_eq!(got, want);
        let (_, wrong) = s.client.job(&UploadRequest {
            id: started.id + 1,
            end: true,
        });
        assert_eq!(
            s.reply(&wrong),
            Err(ReplyError::Refused(ErrorCode::INVALID_SEQUENCE))
        );
        let (_, end) = s.client.job(&UploadRequest {
            id: started.id,
            end: true,
        });
        assert!(s.reply(&end).is_ok());
        let missing = BlockFile {
            block: Block {
                kind: BlockType::Fb,
                number: 9,
            },
            ..file
        };
        let (_, start) = s.client.job(&StartUploadRequest(missing));
        assert_eq!(
            s.reply(&start),
            Err(ReplyError::Refused(ErrorCode::BLOCK_NOT_FOUND))
        );
    }

    /// Runs a download of `block` in parts of `part` bytes, the client
    /// answering each download job of the PLC, and returns how the PLC
    /// ended it.
    fn download(
        s: &mut Session,
        file: BlockFile,
        declared: usize,
        block: &[u8],
        part: usize,
    ) -> ErrorCode {
        let request = DownloadRequest {
            file,
            load_len: declared as u32,
            mc7_len: block.len() as u32,
        };
        let (_, job) = s.client.job(&request);
        let mut events = s.send(&job);
        let mut sent = 0;
        loop {
            let mut next = Vec::new();
            for event in events {
                let ClientEvent::Message(m) = event else {
                    panic!("only messages come, not {event:?}");
                };
                let message = Message::parse(&m).unwrap();
                match message.header.rosctr {
                    Rosctr::AckData => {
                        assert_eq!(
                            Reply::parse(&message),
                            Ok(Reply::Done(function::REQUEST_DOWNLOAD))
                        )
                    }
                    Rosctr::Job => match Job::parse(message.param, message.data).unwrap() {
                        Job::DownloadBlock(f) => {
                            assert_eq!(f, file);
                            let end = block.len().min(sent + part);
                            let answer = BlockPart {
                                function: function::DOWNLOAD_BLOCK,
                                more: end < block.len(),
                                bytes: &block[sent..end],
                            };
                            sent = end;
                            next.push(s.client.answer(message.header.reference, &answer));
                        }
                        Job::DownloadEnded(f, error) => {
                            assert_eq!(f, file);
                            let bytes = s
                                .client
                                .answer(message.header.reference, &Done(function::DOWNLOAD_ENDED));
                            assert!(s.send(&bytes).is_empty());
                            return error;
                        }
                        other => panic!("the PLC sends download jobs, not {other:?}"),
                    },
                    other => panic!("unexpected {other:?}"),
                }
            }
            assert!(!next.is_empty(), "the download goes on");
            events = next.iter().flat_map(|b| s.send(b)).collect();
        }
    }

    #[test]
    fn a_download_is_pulled_by_the_plc() {
        let mut s = Session::open(240, 2);
        let file = BlockFile {
            block: Block {
                kind: BlockType::Fc,
                number: 12,
            },
            filesystem: Filesystem::Passive,
        };
        let block: Vec<u8> = (0..1000u32).map(|i| (i % 253) as u8).collect();
        assert_eq!(
            download(&mut s, file, block.len(), &block, 200),
            ErrorCode::NONE
        );
        assert_eq!(
            s.h.layer().upper().plc().downloaded,
            vec![(file, block.clone())]
        );
        assert_eq!(s.h.layer().upper().held(), 0, "the block is let go");
        // More than declared is refused, and the world gets nothing.
        assert_eq!(
            download(&mut s, file, 10, &block[..20], 8),
            ErrorCode::TRANSFER_FAILED
        );
        assert_eq!(
            download(&mut s, file, 30, &block[..20], 8),
            ErrorCode::TRANSFER_FAILED
        );
        assert_eq!(s.h.layer().upper().plc().downloaded.len(), 1);
        let (_, insert) = s.client.job(&ControlRequest::Insert(&[file]));
        assert!(s.reply(&insert).is_ok());
        assert_eq!(s.h.layer().upper().plc().inserted, vec![file.block]);
    }

    #[test]
    fn stop_and_start_reach_the_plc() {
        let mut s = Session::open(480, 1);
        let (_, start) = s.client.job(&ControlRequest::Start(Restart::Warm));
        assert_eq!(
            s.reply(&start),
            Err(ReplyError::Refused(ErrorCode::WRONG_MODE))
        );
        let (_, stop) = s.client.job(&StopRequest);
        assert!(s.reply(&stop).is_ok());
        assert_eq!(s.h.layer().upper().plc().mode, Mode::Stop);
        let mode = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::MODE,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        assert_eq!(
            SzlList::parse(&mode).unwrap().records(),
            Some(Szl::Mode(ModeStatus::of(Mode::Stop)))
        );
        let (_, start) = s.client.job(&ControlRequest::Start(Restart::Cold));
        assert!(s.reply(&start).is_ok());
        assert_eq!(s.h.layer().upper().plc().mode, Mode::Run);
        let (_, compress) = s.client.job(&ControlRequest::Compress);
        assert_eq!(
            s.reply(&compress),
            Err(ReplyError::Refused(ErrorCode::NOT_IMPLEMENTED))
        );
    }

    #[test]
    fn jobs_past_the_amq_wait_until_answers_go_out() {
        let mut s = Session::open(480, 2);
        s.h.withhold();
        let mut bytes = Vec::new();
        for i in 0..5 {
            bytes.extend(s.client.job(&ReadRequest(&[db(1, i, 1)])).1);
        }
        s.h.push(&bytes).unwrap();
        assert!(s.h.output().is_empty());
        let server = s.h.layer().upper();
        assert!(server.answers <= 2, "the server holds at most the AmQ");
        // The answers the transport and its peer hold besides are a fixed
        // few; the rest of the jobs wait unread.
        assert!(server.plc().reads < 5, "jobs past the AmQ wait");
        s.h.allow_all().unwrap();
        let out = s.h.take_output();
        let events = s.client.push(&out).unwrap();
        assert_eq!(events.len(), 5, "every job is answered once answers go out");
        assert_eq!(s.h.layer().upper().plc().reads, 5);
    }

    #[test]
    fn a_budget_with_no_room_for_an_answer_answers_out_of_memory() {
        let mut s = Session::open(480, 1);
        let (_, read) = s.client.job(&ReadRequest(&[db(1, 0, 150)]));
        // Room for the job and an acknowledgement, not the read's answer.
        let room = s.budget.limit() - s.budget.used();
        let hold = s.h.hold(s.budget.charge(room - 2 * read.len()).unwrap());
        let m = s.message(&read);
        assert_eq!(
            Reply::parse(&Message::parse(&m).unwrap()),
            Err(ReplyError::Refused(ErrorCode::OUT_OF_MEMORY))
        );
        drop(hold);
        assert_eq!(
            s.read(&[db(1, 0, 150)])[0].as_deref(),
            Ok(&Memory::new().dbs[&1][..150])
        );
    }

    #[test]
    fn a_download_with_no_room_for_its_block_is_refused() {
        let file = BlockFile {
            block: Block {
                kind: BlockType::Db,
                number: 4,
            },
            filesystem: Filesystem::Passive,
        };
        let request = DownloadRequest {
            file,
            load_len: MAX_DOWNLOAD,
            mc7_len: 1,
        };
        let mut s = Session::with(Budget::new(64 * 1024), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
        s.send(&cr);
        let (_, setup) = s.client.job(&SetupRequest(Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 480,
        }));
        s.message(&setup);
        let (_, job) = s.client.job(&request);
        assert_eq!(
            s.reply(&job),
            Err(ReplyError::Refused(ErrorCode::OUT_OF_MEMORY))
        );
        assert_eq!(s.h.layer().upper().held(), 0);
        // With room, the same request starts a download: its answer and the
        // PLC's first download job.
        let mut s = Session::open(480, 1);
        let (_, job) = s.client.job(&request);
        assert_eq!(s.send(&job).len(), 2);
        assert!(s.h.layer().upper().held() >= MAX_DOWNLOAD as usize);
    }

    #[test]
    fn a_budget_with_no_room_at_all_reads_nothing_until_memory_frees() {
        let mut s = Session::open(480, 1);
        let room = s.budget.limit() - s.budget.used();
        let hold = s.h.hold(s.budget.charge(room).unwrap());
        let (_, write) = s.client.job(&WriteRequest(&[(db(1, 0, 2), b"ab")]));
        assert!(s.send(&write).is_empty());
        let before = Memory::new().dbs[&1][..2].to_vec();
        assert_eq!(
            s.h.layer().upper().plc().dbs[&1][..2],
            before[..],
            "nothing changed"
        );
        drop(hold);
        s.h.settle().unwrap();
        let out = s.h.take_output();
        let events = s.client.push(&out).unwrap();
        assert!(matches!(events.as_slice(), [ClientEvent::Message(_)]));
        assert_eq!(&s.h.layer().upper().plc().dbs[&1][..2], b"ab");
    }

    #[test]
    fn a_closed_connection_gives_back_everything_it_was_charged() {
        let budget = Budget::new(1 << 22);
        {
            let mut s = Session::with(budget.clone(), Settings::default());
            let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
            s.send(&cr);
            let (_, setup) = s.client.job(&SetupRequest(Setup {
                amq_calling: 1,
                amq_called: 1,
                pdu: 240,
            }));
            s.message(&setup);
            // A fragmented list left half read, and a download left open.
            let (_, list) = s
                .client
                .userdata(&UserdataRequest::ListBlocksOfType(BlockType::Db));
            s.message(&list);
            let file = BlockFile {
                block: Block {
                    kind: BlockType::Db,
                    number: 4,
                },
                filesystem: Filesystem::Passive,
            };
            let (_, job) = s.client.job(&DownloadRequest {
                file,
                load_len: 5000,
                mc7_len: 1,
            });
            s.send(&job);
            assert!(s.h.layer().upper().held() > 5000);
            s.h.end().unwrap();
        }
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_memory_only_plc_answers_with_the_defaults() {
        struct Bare([u8; 16]);
        impl Plc for Bare {
            fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
                let at = item.byte_offset() as usize;
                out.copy_from_slice(
                    self.0
                        .get(at..at + out.len())
                        .ok_or(ReturnCode::INVALID_ADDRESS)?,
                );
                Ok(())
            }
            fn write(&mut self, _: &Item, _: &[u8]) -> Result<(), ReturnCode> {
                Err(ReturnCode::ACCESS_DENIED)
            }
        }
        let stack = stack(
            Bare([5; 16]),
            Settings::default(),
            TransportSettings::default(),
        );
        let mut h = Harness::with_budget(Seed::from_u64(1), stack, Budget::new(1 << 20));
        let mut client = Client::new();
        h.push(&client.connect(&[1, 0], &[1, 2], 1024)).unwrap();
        h.push(
            &client
                .job(&SetupRequest(Setup {
                    amq_calling: 1,
                    amq_called: 1,
                    pdu: 240,
                }))
                .1,
        )
        .unwrap();
        h.push(
            &client
                .userdata(&UserdataRequest::ReadSzl {
                    id: SzlId::IDS,
                    index: 0,
                })
                .1,
        )
        .unwrap();
        h.push(&client.job(&StopRequest).1).unwrap();
        let events = client.push(&h.take_output()).unwrap();
        let messages: Vec<&Vec<u8>> = events
            .iter()
            .filter_map(|e| match e {
                ClientEvent::Message(m) => Some(m),
                _ => None,
            })
            .collect();
        assert_eq!(messages.len(), 3);
        let ids = UserdataReply::parse(&Message::parse(messages[1]).unwrap()).unwrap();
        let list = SzlList::parse(ids.result.unwrap().bytes().unwrap()).unwrap();
        assert_eq!(list.records(), Some(Szl::Ids(STANDARD_IDS.to_vec())));
        assert_eq!(
            Reply::parse(&Message::parse(messages[2]).unwrap()),
            Err(ReplyError::Refused(ErrorCode::NOT_IMPLEMENTED))
        );
    }

    // -- Costed replays --------------------------------------------------
    //
    // Every step of these sessions is costed with
    // verification/resources/cost.rs (verification/README.md, "Resource
    // properties"; the bounds are in verification/s7/README.md). A step's
    // charge is what the connection's budget held before it; what the step
    // charges besides is read from the budget after it, with the message it
    // took in, which it charged and dropped.

    use crate::cost::{Charged, Costs, Linear};
    use fictionet::stdlib::layer::FIRST_PLACES;

    /// One byte asked for each byte of input, and the charge besides.
    const COPY_ONCE: Linear = Linear {
        num: 1,
        den: 1,
        fixed: 0,
    };

    /// The places the server's queue first grows to, once a session: the
    /// first step that queues an answer allocates them.
    const QUEUE_PLACES: usize = FIRST_PLACES * size_of::<Outgoing>();

    /// A PLC whose answers allocate nothing of their own: memory, the
    /// mode record, a block it uploads, and downloads it takes.
    struct Flat {
        flags: [u8; 256],
        block: [u8; 700],
    }

    impl Plc for Flat {
        fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
            let at = item.byte_offset() as usize;
            out.copy_from_slice(
                self.flags
                    .get(at..at + out.len())
                    .ok_or(ReturnCode::INVALID_ADDRESS)?,
            );
            Ok(())
        }
        fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), ReturnCode> {
            let at = item.byte_offset() as usize;
            self.flags
                .get_mut(at..at + data.len())
                .ok_or(ReturnCode::INVALID_ADDRESS)?
                .copy_from_slice(data);
            Ok(())
        }
        fn szl(&mut self, id: SzlId, _index: u16) -> Result<Szl, ErrorCode> {
            match id {
                SzlId::MODE => Ok(Szl::Mode(ModeStatus::of(Mode::Run))),
                SzlId::PROTECTION => Ok(Szl::Protection(Protection::default())),
                _ => Err(ErrorCode::SZL_UNAVAILABLE),
            }
        }
        fn block_len(&mut self, _block: Block) -> Result<usize, ErrorCode> {
            Ok(self.block.len())
        }
        fn upload(
            &mut self,
            _block: Block,
            offset: usize,
            out: &mut [u8],
        ) -> Result<(), ErrorCode> {
            out.copy_from_slice(&self.block[offset..offset + out.len()]);
            Ok(())
        }
        fn download(&mut self, _file: BlockFile, _bytes: &[u8]) -> Result<(), ErrorCode> {
            Ok(())
        }
    }

    /// The PDU of `body`, as a client sends it.
    fn wire<B: Body>(rosctr: Rosctr, reference: u16, body: B) -> Vec<u8> {
        Pdu {
            rosctr,
            reference,
            error: ErrorCode::NONE,
            body,
        }
        .to_bytes()
        .unwrap()
    }

    /// Takes `message` into `server` as one costed step: the message is
    /// charged and copied in, handled, dropped, and what the server queued
    /// is taken out and kept, as the transport takes it.
    fn costed(
        costs: &mut Costs,
        server: &mut Server<Flat>,
        budget: &Budget,
        message: &[u8],
        fixed: usize,
        sent: &mut Vec<TransportCommand>,
    ) {
        let before = budget.used();
        let linear = Linear { fixed, ..COPY_ONCE };
        let handled = costs.step(message.len(), before, linear, || {
            let held = server.held();
            let bytes = ChargedBytes::copy_of(budget, message).expect("room");
            let handled = server.message(budget, &bytes);
            drop(bytes);
            // What the step charged: what the budget holds now, past what
            // it held, with what the step let go of what it held (a
            // download's block, a list fetched to its end) and the message.
            let released = held.saturating_sub(server.held());
            let charged = (budget.used() + released).saturating_sub(before) + message.len();
            Charged::new(matches!(handled, Ok(Handled::Done)), charged)
        });
        assert!(handled, "the step is handled");
        while let Some(out) = server.queue.as_mut().and_then(ChargedDeque::pop_front) {
            if out.answers_job {
                server.answers -= 1;
            }
            sent.push(out.command);
        }
    }

    /// The answers in `sent`, as PDUs.
    fn answers(sent: &[TransportCommand]) -> Vec<&ChargedBytes> {
        sent.iter()
            .filter_map(|c| match c {
                TransportCommand::Message(m) => Some(m),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn costed_server_sessions_stay_within_their_charge_and_copy_linearly() {
        let mut all = Costs::new("s7 server sessions");
        for pdu in [240u16, 480, 960] {
            let budget = Budget::new(1 << 22);
            let mut costs = Costs::new(format!("s7 server, PDU {pdu}"));
            let mut server = Server::new(
                Flat {
                    flags: [7; 256],
                    block: [9; 700],
                },
                Settings::default(),
            );
            server.stage = Stage::Setup;
            let mut sent = Vec::new();
            let setup = wire(
                Rosctr::Job,
                1,
                SetupRequest(Setup {
                    amq_calling: 1,
                    amq_called: 1,
                    pdu,
                }),
            );
            costed(
                &mut costs,
                &mut server,
                &budget,
                &setup,
                QUEUE_PLACES,
                &mut sent,
            );
            // Reads of every length that fits, and writes.
            for len in [1u16, 2, 17, 64, 200] {
                let read = wire(
                    Rosctr::Job,
                    2,
                    ReadRequest(&[Item::bytes(Area::Flags, 0, len)]),
                );
                costed(&mut costs, &mut server, &budget, &read, 0, &mut sent);
                let data = vec![len as u8; usize::from(len)];
                let write = wire(
                    Rosctr::Job,
                    3,
                    WriteRequest(&[(Item::bytes(Area::Flags, 0, len), &data)]),
                );
                costed(&mut costs, &mut server, &budget, &write, 0, &mut sent);
            }
            // The mode and protection records, and one not there.
            for id in [SzlId::MODE, SzlId::PROTECTION, SzlId::COMPONENTS] {
                let request = wire(
                    Rosctr::Userdata,
                    4,
                    UserdataRequest::ReadSzl { id, index: 4 },
                );
                costed(&mut costs, &mut server, &budget, &request, 0, &mut sent);
            }
            // An upload in parts.
            let file = BlockFile {
                block: Block {
                    kind: BlockType::Ob,
                    number: 1,
                },
                filesystem: Filesystem::Active,
            };
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 5, StartUploadRequest(file)),
                0,
                &mut sent,
            );
            let id = match Reply::parse(&Message::parse(answers(&sent).last().unwrap()).unwrap()) {
                Ok(Reply::UploadStarted(started)) => started.id,
                other => panic!("an upload starts, not {other:?}"),
            };
            loop {
                costed(
                    &mut costs,
                    &mut server,
                    &budget,
                    &wire(Rosctr::Job, 6, UploadRequest { id, end: false }),
                    0,
                    &mut sent,
                );
                let last = answers(&sent).last().copied().unwrap();
                let Ok(Reply::Part(part)) = Reply::parse(&Message::parse(last).unwrap()) else {
                    panic!("an upload part");
                };
                if !part.more {
                    break;
                }
            }
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 7, UploadRequest { id, end: true }),
                0,
                &mut sent,
            );
            // A download of 600 bytes the PLC pulls in parts of 150.
            let request = DownloadRequest {
                file,
                load_len: 600,
                mc7_len: 1,
            };
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 8, request),
                0,
                &mut sent,
            );
            let block = [5u8; 600];
            for at in (0..600).step_by(150) {
                let job = Message::parse(answers(&sent).last().unwrap())
                    .unwrap()
                    .header
                    .reference;
                let part = BlockPart {
                    function: function::DOWNLOAD_BLOCK,
                    more: at + 150 < 600,
                    bytes: &block[at..at + 150],
                };
                costed(
                    &mut costs,
                    &mut server,
                    &budget,
                    &wire(Rosctr::AckData, job, part),
                    0,
                    &mut sent,
                );
            }
            let ended = Message::parse(answers(&sent).last().unwrap())
                .unwrap()
                .header
                .reference;
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::AckData, ended, Done(function::DOWNLOAD_ENDED)),
                0,
                &mut sent,
            );
            assert_eq!(server.held(), 0, "the download is let go");
            // Jobs refused.
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 9, Done(0x77)),
                0,
                &mut sent,
            );
            costs.print();
            all.absorb(&costs);
        }
        all.print();
    }

    #[test]
    fn costed_reassembly_stays_within_its_charge_and_copies_linearly() {
        let mut all = Costs::new("s7 reassembly");
        for (limit, piece) in [(240usize, 1usize), (240, 125), (960, 61), (960, 960)] {
            let budget = Budget::new(1 << 20);
            let mut costs = Costs::new(format!("s7 reassembly, limit {limit}, pieces of {piece}"));
            let mut message = None;
            for round in 0..3 {
                let mut taken = 0;
                while taken < limit {
                    let n = piece.min(limit - taken);
                    let last = taken + n == limit;
                    let data = vec![round as u8; n];
                    let before = budget.used();
                    let took = costs.step(n, before, COPY_ONCE, || {
                        let segment = reassemble(&mut message, &budget, &data, last, limit);
                        let charged = budget.used().saturating_sub(before);
                        // The taker reads the whole message and drops it.
                        let took = match segment {
                            Segment::Whole(whole) => {
                                last && whole.len() == limit
                                    && whole.iter().all(|b| *b == round as u8)
                            }
                            Segment::Pending => !last,
                            Segment::Wait | Segment::TooLong => false,
                        };
                        Charged::new(took, charged)
                    });
                    assert!(took, "a segment within the limit is taken");
                    taken += n;
                }
            }
            costs.print();
            all.absorb(&costs);
        }
        all.print();
    }
}
