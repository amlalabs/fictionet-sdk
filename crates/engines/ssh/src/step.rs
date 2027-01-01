//! The decoded packet and application ports, and the work a step can run.

use alloc::boxed::Box;
use fictionet_core::Time;

use crate::engine::{Channel, Server, VERSION_NOT_SUPPORTED};
use crate::names;
use crate::types::{ChanReq, ChanType, GlobalReq, Ident, Msg, Notice, Ready, TransportOutput};
use crate::world::{Accounts, Bytes, World};

/// An input from the packet adapter.
pub enum Below<B, N> {
    PeerIdentification(Ident<B>),
    InvalidIdentification,
    /// An authenticated, decoded packet and its payload as received.
    Packet(Msg<B, N>, B),
    TransportError {
        reason: u32,
    },
    TransportLost,
    Transmitted {
        epoch: u64,
        bytes: u64,
    },
}

impl<B, N> From<(Msg<B, N>, B)> for Below<B, N> {
    fn from((message, payload): (Msg<B, N>, B)) -> Self {
        Self::Packet(message, payload)
    }
}

/// Why a take could not run.
pub enum TakeError<T> {
    /// The item needs room. Its owner can offer it again.
    Busy(T),
    /// The protocol rejected an application command.
    Refused,
    /// There is no such transition in the current protocol state.
    Disabled,
}

/// Why [`Server::recv`] has nothing to give.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecvError {
    /// No channel has this number.
    UnknownChannel,
    /// Everything is read, and the client sends no more.
    Finished,
}

/// A channel, as [`Server::channel`] shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelState {
    /// The octets that wait for [`Server::recv`].
    pub unread: usize,
    /// The most octets that one [`Command::SendData`] may carry now: what the
    /// client's window, its largest packet and one packet of the connection
    /// allow. 0 before the client confirms the channel, and once this side has
    /// ended its data or closed the channel.
    pub send_room: usize,
    /// The server carried out a request for a shell, a command or a subsystem.
    /// Your [`Command::AnswerRequest`] can accept one that it still refuses: a
    /// second one, or one that [`World::authorize_request`] rules out.
    pub started: bool,
    /// The client sends no more data (RFC 4254 section 5.3, EOF).
    pub client_ended: bool,
    /// The client closed the channel.
    pub client_closed: bool,
    /// Both sides closed the channel. When everything is read too,
    /// [`Command::Retire`] frees its number.
    pub closed: bool,
}

/// A command from the application.
pub enum Command<B, N> {
    Identify,
    Preamble {
        text: B,
    },
    Rekey,
    Banner {
        text: B,
        lang: B,
    },
    /// Send IGNORE or DEBUG. Refused while our initial strict offer can
    /// still match, and if it matches, until we send our first NEWKEYS.
    SendGeneric(Msg<B, N>),
    AnswerOpen {
        id: u32,
        accepted: bool,
        reason: u32,
    },
    AnswerGlobal {
        accepted: bool,
        allocated: u32,
    },
    AnswerRequest {
        id: u32,
        accepted: bool,
    },
    OpenLocal(ChanType<B>),
    GlobalRequest {
        want_reply: bool,
        request: GlobalReq<B>,
    },
    ChannelRequest {
        id: u32,
        want_reply: bool,
        request: ChanReq<B>,
    },
    SendData {
        id: u32,
        code: Option<u32>,
        bytes: B,
    },
    EndOutput {
        id: u32,
    },
    CloseChannel {
        id: u32,
    },
    ProgramExit {
        id: u32,
        exit: ChanReq<B>,
    },
    CloseAfterExit {
        id: u32,
    },
    Retire {
        id: u32,
    },
    Disconnect {
        reason: u32,
    },
}

// Only admission can return a busy item. Once it has moved into a
// handler, the protocol decides whether the command can run.
enum Decision {
    Accepted,
    Refused,
    Disabled,
}

enum Process {
    Packet,
    ExcessData,
}

enum Flush<B, N> {
    Disconnect(u32),
    Transport,
    Service,
    Prefix { cut: u64, prefix: Msg<B, N> },
}

/// RFC 4253 section 11.1 (`Ssh.disconnectReasonSendable`).
pub fn reason_sendable(reason: u32) -> bool {
    (1 <= reason && reason <= 15) || reason >= 0xFE00_0000
}

/// RFC 4254 section 5.1 (`Ssh.openFailureReasonSendable`): codes 1-4 or
/// private use.
pub fn open_reason_sendable(reason: u32) -> bool {
    (1 <= reason && reason <= 4) || reason >= 0xFE00_0000
}

/// RFC 3629 section 4 (`Ssh.validUtf8`): the sequence `byte` leads has
/// `more` continuation bytes, the first in `low..=high` and the others
/// `UTF8-tail` (0x80 to 0xBF). `more` is 4 for a byte that leads no
/// sequence: a continuation byte, the overlong leads 0xC0 and 0xC1, and
/// 0xF5 to 0xFF.
fn utf8_lead(byte: u8) -> (usize, u8, u8) {
    if byte <= 0x7f {
        (0, 0, 0)
    } else if byte >= 0xc2 && byte <= 0xdf {
        (1, 0x80, 0xbf)
    } else if byte == 0xe0 {
        (2, 0xa0, 0xbf)
    } else if (byte >= 0xe1 && byte <= 0xec) || (byte >= 0xee && byte <= 0xef) {
        (2, 0x80, 0xbf)
    } else if byte == 0xed {
        (2, 0x80, 0x9f)
    } else if byte == 0xf0 {
        (3, 0x90, 0xbf)
    } else if byte >= 0xf1 && byte <= 0xf3 {
        (3, 0x80, 0xbf)
    } else if byte == 0xf4 {
        (3, 0x80, 0x8f)
    } else {
        (4, 0, 0)
    }
}

/// RFC 3629 section 4 (`Ssh.utf8Tail`): 0x80 to 0xBF.
fn utf8_tail(byte: u8) -> bool {
    byte >= 0x80 && byte <= 0xbf
}

/// RFC 4253 section 4.2: a line before the identification is UTF-8, has
/// no CR or LF, and does not start with "SSH-". The UTF-8 rules are
/// RFC 3629's table (`Ssh.validUtf8`): no overlong forms, no surrogates,
/// nothing past U+10FFFF. Each sequence is checked at its lead byte; CR
/// and LF are single bytes, so checking lead bytes finds every one.
pub fn preamble_ok(text: &[u8]) -> bool {
    if names::starts_ssh(text) {
        return false;
    }
    let len = text.len();
    let mut pos = 0;
    while pos < len {
        let byte = text[pos];
        if byte == 10 || byte == 13 {
            return false;
        }
        let (more, low, high) = utf8_lead(byte);
        if more > 3 {
            return false;
        }
        if len - pos <= more {
            return false;
        }
        if more > 0 {
            let second = text[pos + 1];
            if second < low || second > high {
                return false;
            }
            if more > 1 && !utf8_tail(text[pos + 2]) {
                return false;
            }
            if more > 2 && !utf8_tail(text[pos + 3]) {
                return false;
            }
        }
        pos += 1 + more;
    }
    true
}

/// Whether a message is USERAUTH_SUCCESS.
fn is_success<B, N>(m: &Msg<B, N>) -> bool {
    match m {
        Msg::UserauthSuccess => true,
        _ => false,
    }
}

/// RFC 4253 sections 11.2, 11.3: IGNORE or DEBUG.
fn is_generic<B, N>(m: &Msg<B, N>) -> bool {
    match m {
        Msg::Ignore { .. } => true,
        Msg::Debug { .. } => true,
        _ => false,
    }
}

/// Whether a message is channel data, ordinary or extended.
fn is_data<B, N>(m: &Msg<B, N>) -> bool {
    match m {
        Msg::ChannelData { .. } => true,
        Msg::ChannelExtendedData { .. } => true,
        _ => false,
    }
}

/// RFC 4253 section 11.4: whether a server can answer a received message
/// with UNIMPLEMENTED.
fn is_unsupported<B, N>(m: &Msg<B, N>) -> bool {
    match m {
        Msg::Unrecognized { .. }
        | Msg::UserauthFailure { .. }
        | Msg::UserauthFailureMethods { .. }
        | Msg::UserauthSuccess
        | Msg::UserauthBanner { .. }
        | Msg::UserauthPkOk { .. }
        | Msg::UserauthPasswdChangereq { .. } => true,
        _ => false,
    }
}

/// RFC 4254 section 5.2: the octets of CHANNEL_EXTENDED_DATA besides its data
/// (message number, recipient, code and the data's length); ordinary data has
/// fewer.
const DATA_OVERHEAD_BYTES: u64 = 13;

/// Whether this side may still send data on the channel.
const fn may_send<B>(ch: &Channel<B>) -> bool {
    !(ch.closing | ch.received_close | ch.sent_eof)
}

const fn least(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// The payload limit less `DATA_OVERHEAD_BYTES`, or 0.
fn split_cut(payload_limit_bytes: u64) -> u64 {
    if payload_limit_bytes > DATA_OVERHEAD_BYTES {
        payload_limit_bytes - DATA_OVERHEAD_BYTES
    } else {
        0
    }
}

/// The first `cut` octets of a data message whose data is longer than `cut`,
/// as the same kind of message; `None` for shorter data or any other message.
fn data_prefix<B: Bytes, N>(m: &Msg<B, N>, cut: u64) -> Option<Msg<B, N>> {
    match m {
        Msg::ChannelData { recipient, data } => {
            if data.as_ref().len() as u64 <= cut {
                return None;
            }
            Some(Msg::ChannelData {
                recipient: *recipient,
                data: data.part(0, cut as usize),
            })
        }
        Msg::ChannelExtendedData {
            recipient,
            code,
            data,
        } => {
            if data.as_ref().len() as u64 <= cut {
                return None;
            }
            Some(Msg::ChannelExtendedData {
                recipient: *recipient,
                code: *code,
                data: data.part(0, cut as usize),
            })
        }
        _ => None,
    }
}

/// The octets of `data` after its first `cut`. Callers keep `cut` within the
/// data.
fn data_after<B: Bytes>(data: &B, cut: u64) -> B {
    data.part(cut as usize, data.as_ref().len())
}

/// Keeps the data of a data message after its first `cut` octets.
fn drop_data_prefix<B: Bytes, N>(m: &mut Msg<B, N>, cut: u64) {
    match m {
        Msg::ChannelData { data, .. } => *data = data_after(data, cut),
        Msg::ChannelExtendedData { data, .. } => *data = data_after(data, cut),
        _ => {}
    }
}

/// RFC 4254 sections 6.2-6.10, for a session channel that is open.
fn outgoing_request_allowed<B>(local_session: bool, r: &ChanReq<B>) -> bool {
    match r {
        ChanReq::PtyReq { .. }
        | ChanReq::X11Req { .. }
        | ChanReq::Env { .. }
        | ChanReq::Shell
        | ChanReq::Exec { .. }
        | ChanReq::Subsystem { .. }
        | ChanReq::WindowChange { .. }
        | ChanReq::Signal { .. } => local_session,
        ChanReq::XonXoff { .. } => !local_session,
        ChanReq::ExitStatus { .. } | ChanReq::ExitSignal { .. } | ChanReq::Other { .. } => false,
    }
}

fn is_exit<B>(r: &ChanReq<B>) -> bool {
    match r {
        ChanReq::ExitStatus { .. } => true,
        ChanReq::ExitSignal { .. } => true,
        _ => false,
    }
}

impl<B: Bytes, W: World<B>, A: Accounts<B>> Server<B, W, A> {
    fn output_room(&self) -> bool {
        self.output.len() < self.settings.outputs
    }

    fn notice_room(&self) -> bool {
        self.notices.len() < self.settings.notices
    }

    fn ready_room(&self) -> bool {
        self.ready.len() < self.settings.replies
    }

    /// Room for every reply a close can owe.
    fn ready_batch_room(&self) -> bool {
        // `channel_requests < replies` since `Builder::build`.
        self.ready.len() < self.settings.replies - self.settings.channel_requests
    }

    /// Room for one more waiting message kept whole.
    fn held_room(&self) -> bool {
        self.held.len() < self.settings.messages
    }

    /// Whether the oldest packet is one `process` answers with a message kept
    /// whole (a SERVICE_REQUEST or a USERAUTH_REQUEST) while `messages` such
    /// messages wait. Every other packet is answered with records only, so it
    /// never waits for this.
    fn held_full(&self) -> bool {
        if !self.oldest_is_kept() {
            // A USERAUTH_REQUEST waiting as a record.
            return !self.held_room();
        }
        let Some(p) = self.inbox.front() else {
            return false;
        };
        match &p.message {
            Msg::ServiceRequest { .. } => !self.held_room(),
            Msg::UserauthRequest(_) => !self.held_room(),
            _ => false,
        }
    }

    /// Strict KEX section 3.2: whether the oldest packet needs an
    /// UNIMPLEMENTED that must not be sent yet. The packet waits, so the
    /// answers keep the order of the messages (RFC 4253 section 11.4).
    fn answer_waits(&self) -> bool {
        if !self.strict_sending() {
            return false;
        }
        match self.oldest_kept() {
            Some(p) => is_unsupported(&p.message) && !self.precedes_service(p.message.number()),
            None => false,
        }
    }

    /// Room for one more waiting packet, one more kept whole and one more
    /// notice, with the records' payload under its limit. Admission comes
    /// before the packet is taken, so it does not depend on which packet comes
    /// next.
    fn receive_room(&self) -> bool {
        (self.inbox_len() < self.settings.received_packets)
            & (self.inbox.len() < self.settings.received_whole)
            & (self.inbox_payload < u64::from(self.settings.received_login_bytes))
            & self.notice_room()
    }

    fn transport_room(&self) -> bool {
        self.transport_ready.len() < self.settings.transport_messages
    }

    /// Whether `m` fits a packet under the current sending keys.
    fn fits(&self, m: &Msg<B, W::Num>) -> bool {
        self.world.encoded_size(m) <= self.world.send_payload_limit(&self.send_material)
    }

    /// Whether `m` may be sent and fits.
    fn sendable(&self, m: &Msg<B, W::Num>) -> bool {
        self.world.send_valid(m) && self.fits(m)
    }

    /// Whether one decoded packet fits, including the original payload.
    pub fn room_below(&self) -> bool {
        self.packets_enabled() && self.receive_room()
    }

    fn packets_enabled(&self) -> bool {
        !self.closed && self.identification_sent && self.peer_identification.is_some()
    }

    /// Whether there is room for any application command. A command can
    /// still be refused by the protocol. When a queue is full a command
    /// that does not need it, such as a read during a rekey, can still run.
    pub fn room_above(&self) -> bool {
        !self.closed
            && self.output_room()
            && self.notice_room()
            && self.transport_room()
            && self.ready_batch_room()
            && self.held_room()
            && self.channel_room()
            && self.pending_global_replies() < self.settings.global_requests
    }

    /// A reply kept as a record needs no space in the queue of whole
    /// messages. Reserving every queue for every command could block the
    /// very command that frees one.
    fn command_room(&self, command: &Command<B, W::Num>) -> bool {
        match command {
            Command::Identify | Command::Preamble { .. } => self.output_room(),
            Command::SendGeneric(_) => self.transport_room(),
            Command::Retire { .. } => self.notice_room(),
            Command::CloseChannel { .. } | Command::CloseAfterExit { .. } => {
                self.ready_batch_room()
            }
            Command::AnswerRequest { .. } => self.ready_room() && self.notice_room(),
            Command::ChannelRequest { .. } => {
                self.ready_room() && self.held_room() && self.notice_room()
            }
            Command::OpenLocal(_) => self.ready_room() && self.held_room() && self.channel_room(),
            Command::GlobalRequest { .. } => {
                self.ready_room()
                    && self.held_room()
                    && self.pending_global_replies() < self.settings.global_requests
            }
            Command::Banner { .. } | Command::SendData { .. } | Command::ProgramExit { .. } => {
                self.ready_room() && self.held_room()
            }
            Command::AnswerOpen { .. }
            | Command::AnswerGlobal { .. }
            | Command::EndOutput { .. } => self.ready_room(),
            // The transport and failure paths have reserved space.
            Command::Rekey | Command::Disconnect { .. } => true,
        }
    }

    /// Accepts a decoded `(message, payload)` or a report from the adapter.
    /// Reports such as [`Below::Transmitted`] never wait for inbox space.
    /// Transport messages act at intake. Service messages wait in order.
    ///
    /// # Errors
    /// A full inbox returns the exact pair in [`TakeError::Busy`] before
    /// advancing time. An out-of-sequence report, or a packet outside
    /// the identified connection, returns [`TakeError::Disabled`].
    pub fn take_below(
        &mut self,
        now: Time,
        item: impl Into<Below<B, W::Num>>,
    ) -> Result<(), TakeError<(Msg<B, W::Num>, B)>> {
        match item.into() {
            Below::Packet(message, payload) => {
                if !self.packets_enabled() {
                    return Err(TakeError::Disabled);
                }
                if !self.receive_room() {
                    return Err(TakeError::Busy((message, payload)));
                }
                self.now = self.now.max(now);
                self.receive(message, payload);
                return Ok(());
            }
            Below::PeerIdentification(v) => {
                if self.closed
                    || self.peer_identification.is_some()
                    || !self.world.ident_valid(&v)
                    || !names::is_version_2(v.proto.as_ref())
                {
                    return Err(TakeError::Disabled);
                }
                self.peer_identification = Some(v);
            }
            Below::InvalidIdentification if !self.closed => self.disconnect(VERSION_NOT_SUPPORTED),
            Below::TransportError { reason }
                if !self.closed && (!self.identification_sent || reason_sendable(reason)) =>
            {
                self.disconnect(reason);
            }
            Below::TransportLost => self.on_transport_lost(),
            Below::Transmitted { epoch, bytes }
                if !self.closed && crate::engine::holds_u64(self.unaccounted, epoch) =>
            {
                self.now = self.now.max(now);
                self.transmitted(epoch, bytes);
                return Ok(());
            }
            _ => return Err(TakeError::Disabled),
        }
        self.now = self.now.max(now);
        Ok(())
    }

    /// Gives the oldest output for the packet adapter.
    pub fn give_below(&mut self) -> Option<TransportOutput<B, W::Num, W::Material>> {
        self.output.pop()
    }

    /// Gives the oldest notice for the application.
    pub fn give_above(&mut self) -> Option<Notice<B>> {
        let notice = self.notices.pop();
        if let Some(Notice::Readable { id }) = &notice {
            if let Some(key) = self.find_channel(*id) {
                if let Some(ch) = self.channels.get_mut(key) {
                    ch.announced = false;
                }
            }
        }
        notice
    }

    /// Moves the client's next data on channel `id` into `out`, as much as is
    /// there and fits, and answers how much that was: 0 when nothing waits. What
    /// is still unread when the channel or the connection ends can still be read.
    ///
    /// Reading makes room for more: once enough is read, [`step`](Self::step)
    /// gives the client that much more window. So a program slows a client down
    /// by reading later.
    ///
    /// # Errors
    /// [`RecvError::Finished`] when everything is read and the client sends no
    /// more, [`RecvError::UnknownChannel`] when no channel has this number.
    pub fn recv(&mut self, id: u32, out: &mut [u8]) -> Result<usize, RecvError> {
        let Some(key) = self.find_channel(id) else {
            return Err(RecvError::UnknownChannel);
        };
        let Some(ch) = self.channels.get_mut(key) else {
            return Err(RecvError::UnknownChannel);
        };
        if ch.unread.is_empty() && (ch.received_eof || ch.received_close) {
            return Err(RecvError::Finished);
        }
        Ok(ch.unread.read(out))
    }

    /// What a program can do with channel `id`; `None` when no channel has this
    /// number.
    pub fn channel(&self, id: u32) -> Option<ChannelState> {
        let Some(key) = self.find_channel(id) else {
            return None;
        };
        let Some(ch) = self.channels.get(key) else {
            return None;
        };
        let send_room = if self.closed | !may_send(ch) | !ch.confirmed {
            0
        } else {
            let packet = split_cut(self.world.send_payload_limit(&self.send_material));
            least(packet, least(ch.send_window as u64, ch.peer_max as u64)) as usize
        };
        Some(ChannelState {
            unread: ch.unread.len(),
            send_room,
            started: ch.started,
            client_ended: ch.received_eof,
            client_closed: ch.received_close,
            closed: ch.sent_close & ch.received_close,
        })
    }

    /// Takes a command using only the queues it needs.
    ///
    /// # Errors
    /// [`TakeError::Busy`] returns the untouched command with no change to
    /// the engine or clock. The other answers are protocol decisions.
    pub fn take_above(
        &mut self,
        now: Time,
        command: Command<B, W::Num>,
    ) -> Result<(), TakeError<Command<B, W::Num>>> {
        if !self.command_room(&command) {
            return Err(TakeError::Busy(command));
        }
        match self.command(command) {
            Decision::Accepted => {
                self.now = self.now.max(now);
                Ok(())
            }
            Decision::Refused => Err(TakeError::Refused),
            Decision::Disabled => Err(TakeError::Disabled),
        }
    }

    fn command(&mut self, command: Command<B, W::Num>) -> Decision {
        match command {
            Command::Identify => self.on_identify(),
            Command::Preamble { text } => self.on_preamble(text),
            Command::Rekey => self.on_rekey(),
            Command::Banner { text, lang } => self.on_banner(text, lang),
            Command::SendGeneric(m) => self.on_send_generic(m),
            Command::AnswerOpen {
                id,
                accepted,
                reason,
            } => self.on_answer_open(id, accepted, reason),
            Command::AnswerGlobal {
                accepted,
                allocated,
            } => self.on_answer_global(accepted, allocated),
            Command::AnswerRequest { id, accepted } => self.on_answer_request(id, accepted),
            Command::OpenLocal(kind) => self.on_open_local(kind),
            Command::GlobalRequest {
                want_reply,
                request,
            } => self.on_global_request(want_reply, request),
            Command::ChannelRequest {
                id,
                want_reply,
                request,
            } => self.on_channel_request(id, want_reply, request),
            Command::SendData { id, code, bytes } => self.on_send_data(id, code, bytes),
            Command::EndOutput { id } => self.on_end_output(id),
            Command::CloseChannel { id } => self.on_close_channel(id),
            Command::ProgramExit { id, exit } => self.on_program_exit(id, exit),
            Command::CloseAfterExit { id } => self.on_close_after_exit(id),
            Command::Retire { id } => self.on_retire(id),
            Command::Disconnect { reason } => self.on_disconnect(reason),
        }
    }

    /// RFC 4253 section 4.2: sends the server's identification, once.
    #[inline(never)]
    fn on_identify(&mut self) -> Decision {
        if self.closed || self.identification_sent {
            return Decision::Disabled;
        }
        self.first_offer = Some(Box::new(self.world.offer(self.send_epoch)));
        self.identification_sent = true;
        let v = self.world.identification();
        let _ = self.output.push(TransportOutput::Identification(v));
        Decision::Accepted
    }

    /// RFC 4253 section 4.2: sends a line of text before the identification.
    #[inline(never)]
    fn on_preamble(&mut self, text: B) -> Decision {
        if self.closed || self.identification_sent {
            return Decision::Refused;
        }
        if !preamble_ok(text.as_ref()) {
            return Decision::Refused;
        }
        let _ = self.output.push(TransportOutput::Preamble(text));
        Decision::Accepted
    }

    /// The stream below is gone: what waits to be sent is dropped.
    #[inline(never)]
    fn on_transport_lost(&mut self) {
        self.output.clear();
        self.unaccounted = None;
        if self.closed {
            let _ = self.output.push(TransportOutput::Close);
        } else {
            self.stop(crate::engine::CONNECTION_LOST);
        }
    }

    /// Runs due timers, processes waiting packets and commits up to one
    /// normal packet for the adapter. Returns whether anything ran besides
    /// advancing the clock. A committed packet ends this turn.
    /// Report the size of each sent packet with [`Below::Transmitted`].
    pub fn step(&mut self, now: Time) -> bool {
        if self.closed {
            return false;
        }
        self.now = self.now.max(now);
        let timed = self.tick();
        let processed = self.process_all();
        let adjusted = self.adjust_window();
        self.flush_one() || adjusted || processed != 0 || timed
    }

    /// When to step without new input. Zero means work is ready now.
    /// Recheck after each take or give, which can unblock more work.
    pub fn wake(&self) -> Option<Time> {
        if self.closed {
            return None;
        }
        let adjusts = self.ready_room() && self.next_adjust().is_some();
        if adjusts || self.next_process().is_some() || self.flush_plan().is_some() {
            return Some(Time::ZERO);
        }
        Time::earliest(self.auth_deadline(), self.rekey_deadline())
    }

    /// RFC 4254 section 5.2: gives one channel that is owed it more window.
    fn adjust_window(&mut self) -> bool {
        if !self.ready_room() {
            return false;
        }
        let Some((key, bytes)) = self.next_adjust() else {
            return false;
        };
        let Some(ch) = self.channels.get_mut(key) else {
            return false;
        };
        ch.receive_window += bytes;
        let recipient = ch.peer;
        let _ = self.ready.push(Ready::WindowAdjust { recipient, bytes });
        true
    }

    /// Processes received service packets in order without committing
    /// output. Returns the number taken. Each pass removes one packet.
    pub fn process_all(&mut self) -> usize {
        let mut taken = 0;
        while self.process_one() {
            taken += 1;
        }
        taken
    }

    fn next_process(&self) -> Option<Process> {
        if self.closed || self.inbox_len() == 0 || self.auth.busy {
            return None;
        }
        if self.transport_room()
            & self.ready_batch_room()
            & self.notice_room()
            & !self.request_full()
            & !self.held_full()
            & !self.answer_waits()
        {
            Some(Process::Packet)
        } else if self.excess_head() {
            // Data past the receive window is a peer error even when
            // the normal reply queues are full.
            Some(Process::ExcessData)
        } else {
            None
        }
    }

    pub(crate) fn process_one(&mut self) -> bool {
        match self.next_process() {
            None => return false,
            Some(Process::Packet) => self.process(),
            Some(Process::ExcessData) => {
                let _ = self.inbox.pop();
                self.kept_taken();
                self.disconnect(crate::engine::PROTOCOL_ERROR);
            }
        }
        true
    }

    /// RFC 4253 section 9: starts a key exchange when none runs.
    #[inline(never)]
    fn on_rekey(&mut self) -> Decision {
        if self.closed || !self.identification_sent || self.exchange.is_some() {
            return Decision::Disabled;
        }
        self.begin_exchange();
        Decision::Accepted
    }

    /// An error, including attempted use of exhausted keys, needs no
    /// space in the output.
    fn transport_plan(&self, room: bool) -> Option<Flush<B, W::Num>> {
        if self.unaccounted.is_some() {
            return None;
        }
        let Some(m) = self.transport_ready.front() else {
            return None;
        };
        if self.keys_spent() {
            return Some(Flush::Disconnect(crate::engine::KEY_EXCHANGE_FAILED));
        }
        let number = m.number();
        if !self.sendable(m) {
            return Some(Flush::Disconnect(if 20 <= number && number <= 49 {
                crate::engine::KEY_EXCHANGE_FAILED
            } else {
                crate::engine::PROTOCOL_ERROR
            }));
        }
        if room && self.transport_send_allowed(number) {
            return Some(Flush::Transport);
        }
        None
    }

    /// Transport work has first use of the output.
    fn flush_plan(&self) -> Option<Flush<B, W::Num>> {
        if self.closed {
            return None;
        }
        let room = self.output_room() && self.notice_room() && self.unaccounted.is_none();
        if let Some(plan) = self.transport_plan(room) {
            return Some(plan);
        }
        let (data, sendable) = match self.ready.front() {
            None => return None,
            Some(Ready::Held) => {
                let Some(m) = self.held.front() else {
                    return None;
                };
                (is_data(m), self.sendable(m))
            }
            Some(r) => {
                let Some(m) = self.message(*r) else {
                    return None;
                };
                (false, self.sendable(&m))
            }
        };
        if self.keys_spent() {
            return Some(Flush::Disconnect(crate::engine::KEY_EXCHANGE_FAILED));
        }
        if !sendable && !data {
            return Some(Flush::Disconnect(crate::engine::PROTOCOL_ERROR));
        }
        if !room || !self.may_send_service() {
            return None;
        }
        if sendable {
            return Some(Flush::Service);
        }
        let cut = split_cut(self.world.send_payload_limit(&self.send_material));
        let Some(message) = self.held.front() else {
            return None;
        };
        let Some(prefix) = data_prefix(message, cut) else {
            return None;
        };
        if !self.sendable(&prefix) {
            return None;
        }
        Some(Flush::Prefix { cut, prefix })
    }

    pub(crate) fn flush_one(&mut self) -> bool {
        match self.flush_plan() {
            None => return false,
            Some(Flush::Disconnect(reason)) => self.disconnect(reason),
            Some(Flush::Transport) => self.flush_transport(),
            Some(Flush::Service) => self.flush_service(),
            Some(Flush::Prefix { cut, prefix }) => {
                if let Some(m) = self.held.front_mut() {
                    drop_data_prefix(m, cut);
                }
                self.emit(prefix);
            }
        }
        true
    }

    /// Whether a USERAUTH_SUCCESS waits to be sent. It is kept whole.
    fn success_waiting(&self) -> bool {
        let mut k = 0;
        while k < self.held.len() {
            if self.success_at(k) {
                return true;
            }
            k += 1;
        }
        false
    }

    /// Whether the `k`-th waiting message kept whole is USERAUTH_SUCCESS.
    fn success_at(&self, k: usize) -> bool {
        match self.held.get(k) {
            Some(m) => is_success(m),
            None => false,
        }
    }

    /// Whether the started service is "ssh-userauth" (`s.service = some
    /// "ssh-userauth"`).
    fn in_userauth(&self) -> bool {
        match &self.service {
            Some(s) => names::is_userauth(s.as_ref()),
            None => false,
        }
    }

    /// RFC 4252 section 5.4: a banner, before the client has logged in.
    #[inline(never)]
    fn on_banner(&mut self, text: B, lang: B) -> Decision {
        if self.closed || self.auth.accepted {
            return Decision::Refused;
        }
        if !self.in_userauth() || self.success_waiting() {
            return Decision::Refused;
        }
        let m = Msg::UserauthBanner { text, lang };
        if !self.sendable(&m) {
            return Decision::Refused;
        }
        self.hold(m);
        Decision::Accepted
    }

    /// RFC 4253 sections 11.2, 11.3: sends IGNORE or DEBUG.
    #[inline(never)]
    fn on_send_generic(&mut self, m: Msg<B, W::Num>) -> Decision {
        if self.closed || !self.identification_sent {
            return Decision::Refused;
        }
        if !is_generic(&m) || self.strict_sending() || !self.sendable(&m) {
            return Decision::Refused;
        }
        let _ = self.transport_ready.push(m);
        Decision::Accepted
    }

    /// The key of the open numbered `id`, when the peer asked for it.
    fn remote_open(&self, id: u32) -> Option<usize> {
        let key = id as usize;
        let Some(o) = self.openings.get(key) else {
            return None;
        };
        if o.peer.is_some() { Some(key) } else { None }
    }

    /// RFC 4254 section 5.1: the application's answer to an open of the peer.
    #[inline(never)]
    fn on_answer_open(&mut self, id: u32, accepted: bool, reason: u32) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        if !open_reason_sendable(reason) {
            return Decision::Refused;
        }
        let Some(key) = self.remote_open(id) else {
            return Decision::Refused;
        };
        // Numbers are unique, so this removes every open numbered `id`.
        let Some(o) = self.openings.remove(key) else {
            return Decision::Refused;
        };
        let Some(peer) = o.peer else {
            return Decision::Refused;
        };
        if accepted && self.world.authorize_open(&self.auth.account, &o.kind) {
            let window = o.window;
            let max_packet = o.max_packet;
            let ch = self.new_channel(o, peer, window, max_packet);
            let _ = self.channels.insert(key, ch);
            let _ = self.ready.push(Ready::OpenConfirmation {
                recipient: peer,
                sender: id,
            });
        } else {
            let _ = self.ready.push(Ready::OpenFailure {
                recipient: peer,
                reason,
            });
        }
        Decision::Accepted
    }

    /// RFC 4254 section 4: the application's answer to the peer's oldest
    /// global request.
    #[inline(never)]
    fn on_answer_global(&mut self, accepted: bool, allocated: u32) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        let Some(q) = self.global_in.pop() else {
            return Decision::Refused;
        };
        let reply = self.forward_result(&q, accepted, allocated);
        if q.want_reply {
            let _ = self.ready.push(reply);
        }
        Decision::Accepted
    }

    /// The place of the first channel numbered `local` that is not closing.
    fn open_channel(&self, id: u32) -> Option<usize> {
        match self.find_channel(id) {
            Some(pos) => match self.channels.get(pos) {
                Some(ch) => {
                    if ch.closing {
                        None
                    } else {
                        Some(pos)
                    }
                }
                None => None,
            },
            None => None,
        }
    }

    /// RFC 4254 section 5.4: the application's answer to the oldest request on
    /// a channel.
    #[inline(never)]
    fn on_answer_request(&mut self, id: u32, accepted: bool) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Decision::Refused;
        };
        let pending = match self.channels.get_mut(pos) {
            Some(ch) => match ch.requests_in.pop() {
                Some(q) => Some((ch.peer, q)),
                None => None,
            },
            None => None,
        };
        let Some((peer, q)) = pending else {
            return Decision::Refused;
        };
        let allowed = self.request_allowed_at(pos, &q.request);
        let ok =
            accepted && allowed && self.world.authorize_request(&self.auth.account, &q.request);
        if ok {
            self.apply_request(pos, &q.request);
        }
        if q.want_reply {
            if ok {
                let _ = self.ready.push(Ready::Success { recipient: peer });
            } else {
                let _ = self.ready.push(Ready::Failure { recipient: peer });
            }
        }
        Decision::Accepted
    }

    /// RFC 4254 sections 6.3.2, 7.2.
    fn outgoing_open_allowed(&self, kind: &ChanType<B>) -> bool {
        match kind {
            ChanType::ForwardedTcpip {
                conn_addr,
                conn_port,
                ..
            } => {
                let mut pos = 0;
                while pos < self.local_forwards.len() {
                    if let Some(f) = self.local_forwards.get(pos) {
                        if f.port == *conn_port
                            && self.world.listener_matches(&f.address, conn_addr)
                        {
                            return true;
                        }
                    }
                    pos += 1;
                }
                false
            }
            ChanType::X11 { .. } => self.x11_grant(false).is_some(),
            ChanType::Session => true,
            ChanType::DirectTcpip { .. } => true,
            ChanType::Other { .. } => false,
        }
    }

    /// RFC 4254 section 5.1: asks the peer to open a channel.
    #[inline(never)]
    fn on_open_local(&mut self, kind: ChanType<B>) -> Decision {
        if self.closed || !self.connection_active() {
            return Decision::Refused;
        }
        let Some(id) = self.allocate() else {
            return Decision::Refused;
        };
        if !self.outgoing_open_allowed(&kind)
            || !self.world.authorize_open(&self.auth.account, &kind)
        {
            return Decision::Refused;
        }
        let window = self.settings.window_bytes;
        let max_packet = self.settings.data_bytes;
        let m = Msg::ChannelOpen {
            sender: id,
            window,
            max_packet,
            kind: Box::new(kind),
        };
        if !self.sendable(&m) {
            return Decision::Refused;
        }
        let Msg::ChannelOpen { kind, .. } = m else {
            return Decision::Refused;
        };
        self.spend_x11(&kind, false);
        let _ = self.openings.insert(
            id as usize,
            crate::engine::Opening {
                id,
                peer: None,
                window,
                max_packet,
                kind: (*kind).clone(),
                sent: false,
            },
        );
        self.hold(Msg::ChannelOpen {
            sender: id,
            window,
            max_packet,
            kind,
        });
        Decision::Accepted
    }

    /// The global requests waiting for the peer's reply, and those waiting to
    /// be sent.
    fn pending_global_replies(&self) -> usize {
        let mut count = self.global_out.len();
        // A GLOBAL_REQUEST waiting to be sent is kept whole.
        let mut k = 0;
        while k < self.held.len() {
            if let Some(Msg::GlobalRequest { .. }) = self.held.get(k) {
                count += 1;
            }
            k += 1;
        }
        let mut k = 0;
        while k < self.transport_ready.len() {
            if let Some(Msg::GlobalRequest { .. }) = self.transport_ready.get(k) {
                count += 1;
            }
            k += 1;
        }
        count
    }

    /// RFC 4254 section 4: sends the peer a global request.
    #[inline(never)]
    fn on_global_request(&mut self, want_reply: bool, request: GlobalReq<B>) -> Decision {
        if self.closed || !self.connection_active() {
            return Decision::Refused;
        }
        let m = Msg::GlobalRequest {
            want_reply,
            request: Box::new(request),
        };
        if !self.sendable(&m) {
            return Decision::Refused;
        }
        self.hold(m);
        Decision::Accepted
    }

    /// The peer number of the channel at `at` when this side may send it the
    /// request: a confirmed session channel, open both ways.
    fn request_peer(&self, pos: usize, r: &ChanReq<B>) -> Option<u32> {
        let Some(ch) = self.channels.get(pos) else {
            return None;
        };
        let session = crate::connection::is_session(&ch.kind);
        let open = session & !ch.closing & !ch.received_close & ch.confirmed;
        let allowed = open & outgoing_request_allowed(ch.local_session, r);
        let peer = ch.peer;
        if !allowed {
            return None;
        }
        Some(peer)
    }

    /// The peer number of the channel at `at` when `length` bytes fit its
    /// send window and the peer's largest packet.
    fn data_peer(&self, pos: usize, length: usize) -> Option<u32> {
        let Some(ch) = self.channels.get(pos) else {
            return None;
        };
        let fits =
            ch.confirmed & (length <= ch.send_window as usize) & (length <= ch.peer_max as usize);
        let peer = ch.peer;
        if !fits {
            return None;
        }
        Some(peer)
    }

    /// RFC 4254 section 5.4: sends the peer a request on a channel.
    #[inline(never)]
    fn on_channel_request(&mut self, id: u32, want_reply: bool, request: ChanReq<B>) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        let Some(pos) = self.find_channel(id) else {
            return Decision::Refused;
        };
        let Some(peer) = self.request_peer(pos, &request) else {
            return Decision::Refused;
        };
        if crate::connection::is_notice(&request) && want_reply {
            return Decision::Refused;
        }
        if crate::connection::is_program(&request) && !want_reply {
            return Decision::Refused;
        }
        // RFC 4254 section 6.3.1: a fresh fake cookie for X11.
        let (value, real) = match request {
            ChanReq::X11Req {
                single,
                protocol,
                cookie,
                screen,
            } => (
                ChanReq::X11Req {
                    single,
                    protocol: protocol.clone(),
                    cookie: self.world.fake_x11_cookie(self.random_index),
                    screen,
                },
                Some((protocol, cookie)),
            ),
            other => (other, None),
        };
        let m = Msg::ChannelRequest {
            recipient: peer,
            want_reply,
            request: Box::new(value),
        };
        if !self.sendable(&m) {
            return Decision::Refused;
        }
        self.hold(m);
        if let Some((protocol, real)) = real {
            let fake = self.world.fake_x11_cookie(self.random_index);
            self.random_index += 1;
            let _ = self.notices.push(Notice::X11Cookie {
                session: id,
                protocol,
                fake,
                real,
            });
        }
        Decision::Accepted
    }

    /// The place of the first channel numbered `local` that may still send:
    /// confirmed, not closing, not closed by the peer, no EOF sent.
    fn sending_channel(&self, id: u32) -> Option<usize> {
        match self.find_channel(id) {
            Some(pos) => match self.channels.get(pos) {
                Some(ch) => {
                    if may_send(ch) {
                        Some(pos)
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => None,
        }
    }

    /// RFC 4254 section 5.2: sends data that fits the peer's window and
    /// largest packet.
    fn on_send_data(&mut self, id: u32, code: Option<u32>, bytes: B) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        let Some(pos) = self.sending_channel(id) else {
            return Decision::Refused;
        };
        let length = bytes.as_ref().len();
        let Some(peer) = self.data_peer(pos, length) else {
            return Decision::Refused;
        };
        let m = match code {
            None => Msg::ChannelData {
                recipient: peer,
                data: bytes,
            },
            Some(code) => Msg::ChannelExtendedData {
                recipient: peer,
                code,
                data: bytes,
            },
        };
        if !self.sendable(&m) {
            return Decision::Refused;
        }
        if let Some(ch) = self.channels.get_mut(pos) {
            // `length <= send_window`, checked above.
            ch.send_window -= length as u32;
        }
        self.hold(m);
        Decision::Accepted
    }

    /// RFC 4254 section 5.3: sends EOF.
    #[inline(never)]
    fn on_end_output(&mut self, id: u32) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        let Some(pos) = self.sending_channel(id) else {
            return Decision::Refused;
        };
        let peer = match self.channels.get_mut(pos) {
            Some(ch) => {
                ch.sent_eof = true;
                ch.peer
            }
            None => return Decision::Refused,
        };
        let _ = self.ready.push(Ready::Eof { recipient: peer });
        Decision::Accepted
    }

    /// RFC 4254 section 5.3: closes a channel.
    #[inline(never)]
    fn on_close_channel(&mut self, id: u32) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Decision::Refused;
        };
        self.close_channel(pos);
        Decision::Accepted
    }

    /// RFC 4254 section 6.10: reports how the program of a session ended,
    /// once.
    #[inline(never)]
    fn on_program_exit(&mut self, id: u32, exit: ChanReq<B>) -> Decision {
        if self.closed || !is_exit(&exit) {
            return Decision::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Decision::Refused;
        };
        let peer = match self.channels.get(pos) {
            Some(ch) => {
                let session = match &ch.kind {
                    ChanType::Session => true,
                    _ => false,
                };
                if !session || ch.local_session || ch.exit_reported {
                    return Decision::Refused;
                }
                ch.peer
            }
            None => return Decision::Refused,
        };
        let m = Msg::ChannelRequest {
            recipient: peer,
            want_reply: false,
            request: Box::new(exit),
        };
        if !self.sendable(&m) {
            return Decision::Refused;
        }
        if let Some(ch) = self.channels.get_mut(pos) {
            ch.exit_reported = true;
        }
        self.hold(m);
        Decision::Accepted
    }

    /// RFC 4254 section 6.10: closes a session whose program's end is
    /// reported.
    #[inline(never)]
    fn on_close_after_exit(&mut self, id: u32) -> Decision {
        if self.closed {
            return Decision::Disabled;
        }
        let Some(pos) = self.open_channel(id) else {
            return Decision::Disabled;
        };
        if !self.exit_reported_at(pos) {
            return Decision::Disabled;
        }
        self.close_channel(pos);
        Decision::Accepted
    }

    /// Erases a channel closed both ways, with its requests, once the
    /// application has read it to the end.
    #[inline(never)]
    fn on_retire(&mut self, id: u32) -> Decision {
        let Some(key) = self.find_channel(id) else {
            return Decision::Disabled;
        };
        let Some(ch) = self.channels.get(key) else {
            return Decision::Disabled;
        };
        let closed = ch.sent_close && ch.received_close;
        if !closed || !ch.unread.is_empty() {
            return Decision::Disabled;
        }
        // Numbers are unique, so this removes every channel numbered `id`.
        if let Some(ch) = self.channels.remove(key) {
            self.recycle(ch);
        }
        let _ = self.notices.push(Notice::Closed { id });
        Decision::Accepted
    }

    /// RFC 4253 section 11.1: ends the connection.
    #[inline(never)]
    fn on_disconnect(&mut self, reason: u32) -> Decision {
        if self.closed {
            return Decision::Refused;
        }
        if self.identification_sent && !reason_sendable(reason) {
            return Decision::Refused;
        }
        self.disconnect(reason);
        Decision::Accepted
    }
}
