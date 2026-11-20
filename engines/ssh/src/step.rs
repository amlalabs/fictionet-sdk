//! The engine's inputs and its step (`SshSpec.Input`, `SshSpec.EngineStep`
//! and `SshSpec.Transition`). Each input is one handler that checks exactly
//! the premises of its spec step: a step is taken only when the spec
//! allows it, and an application command is refused only when no spec
//! step exists for it.

use alloc::boxed::Box;

use crate::engine::{Ssh, VERSION_NOT_SUPPORTED};
use crate::names;
use crate::types::{ChanReq, ChanType, GlobalReq, Ident, Msg, Notice, Ready, TransportOutput};
use crate::world::{Accounts, Bytes, World};

/// Everything the engine can be asked to do (`SshSpec.Input`).
pub enum Input<B, N> {
    Identify,
    Preamble {
        text: B,
    },
    PeerIdentification(Ident<B>),
    InvalidIdentification,
    /// An authenticated, decoded packet and its payload as received.
    Receive {
        message: Msg<B, N>,
        payload: B,
    },
    TransportError {
        reason: u32,
    },
    TransportLost,
    Process,
    Rekey,
    FlushTransport,
    FlushService,
    Transmitted {
        epoch: u64,
        bytes: u64,
    },
    Tick {
        elapsed: u64,
    },
    Banner {
        text: B,
        lang: B,
    },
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
    GrantWindow {
        id: u32,
        bytes: u32,
    },
    Read {
        id: u32,
        bytes: usize,
    },
    DeliverEof {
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
    DrainTransport,
    DrainNotice,
}

/// What a step shows (`SshSpec.Observation`): a drain gives the oldest
/// output, a refused command says so, any other step shows nothing.
pub enum Observation<B, N, M> {
    None,
    Transport(Option<TransportOutput<B, N, M>>),
    Notice(Option<Notice<B>>),
    Refused,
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

/// RFC 4253 sections 11.2, 11.3 (`SshSpec.genericSend`): IGNORE or DEBUG.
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

/// RFC 4254 section 5.2: the octets of CHANNEL_EXTENDED_DATA besides its data
/// (message number, recipient, code and the data's length); ordinary data
/// has fewer (`SshSpec.Config.DataBounds`).
const DATA_OVERHEAD_BYTES: u64 = 13;

/// `SshSpec.splitCut`: the payload limit less `DATA_OVERHEAD_BYTES`, or 0.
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

/// RFC 4254 sections 6.2-6.10 (`SshSpec.outgoingRequestAllowed`), for a
/// session channel that is open.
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

impl<B: Bytes, W: World<B>, A: Accounts<B>> Ssh<B, W, A> {
    fn output_room(&self) -> bool {
        self.output.len() < self.settings.output_limit
    }

    fn notice_room(&self) -> bool {
        self.notices.len() < self.settings.notice_limit
    }

    fn ready_room(&self) -> bool {
        self.ready.len() < self.settings.ready_limit
    }

    /// `SshSpec.readyBatchRoom`: room for every reply a close can owe.
    fn ready_batch_room(&self) -> bool {
        // `request_limit < ready_limit` since `new`.
        self.ready.len() < self.settings.ready_limit - self.settings.request_limit
    }

    /// `SshSpec.heldRoom`: room for one more waiting message kept whole.
    fn held_room(&self) -> bool {
        self.held.len() < self.settings.held_limit
    }

    /// `SshSpec.heldFull`: the oldest packet is one `process` answers with
    /// a message kept whole (a SERVICE_REQUEST or a USERAUTH_REQUEST) while
    /// `held_limit` such messages wait. Every other packet is answered with
    /// records only, so it never waits for this.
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

    /// `SshSpec.receiveRoom`: room for one more waiting packet, one more
    /// kept whole and one more notice, with the records' payload under its
    /// limit. Admission comes before the packet is taken, so it does not
    /// depend on which packet comes next.
    fn receive_room(&self) -> bool {
        (self.inbox_len() < self.settings.inbox_limit)
            & (self.inbox.len() < self.settings.kept_limit)
            & (self.inbox_payload < self.settings.inbox_payload_limit)
            & self.notice_room()
    }

    fn transport_room(&self) -> bool {
        self.transport_ready.len() < self.settings.transport_limit
    }

    /// `Codec.sendFits` under the current sending keys.
    fn fits(&self, m: &Msg<B, W::Num>) -> bool {
        self.world.encoded_size(m) <= self.world.send_payload_limit(&self.send_material)
    }

    /// Whether `m` may be sent and fits.
    fn sendable(&self, m: &Msg<B, W::Num>) -> bool {
        self.world.send_valid(m) && self.fits(m)
    }

    /// Takes one input (`SshSpec.Transition`). `None` when the spec has no
    /// step for it here; `Refused` for an application command the spec
    /// does not allow now.
    pub fn step(&mut self, input: Input<B, W::Num>) -> Option<Observation<B, W::Num, W::Material>> {
        match input {
            Input::Identify => self.on_identify(),
            Input::Preamble { text } => Some(self.on_preamble(text)),
            Input::PeerIdentification(v) => self.on_peer_identification(v),
            Input::InvalidIdentification => self.on_invalid_identification(),
            Input::Receive { message, payload } => self.on_receive(message, payload),
            Input::TransportError { reason } => self.on_transport_error(reason),
            Input::TransportLost => Some(self.on_transport_lost()),
            Input::Process => self.on_process(),
            Input::Rekey => self.on_rekey(),
            Input::FlushTransport => self.on_flush_transport(),
            Input::FlushService => self.on_flush_service(),
            Input::Transmitted { epoch, bytes } => self.on_transmitted(epoch, bytes),
            Input::Tick { elapsed } => self.on_tick(elapsed),
            Input::Banner { text, lang } => Some(self.on_banner(text, lang)),
            Input::SendGeneric(m) => Some(self.on_send_generic(m)),
            Input::AnswerOpen {
                id,
                accepted,
                reason,
            } => Some(self.on_answer_open(id, accepted, reason)),
            Input::AnswerGlobal {
                accepted,
                allocated,
            } => Some(self.on_answer_global(accepted, allocated)),
            Input::AnswerRequest { id, accepted } => Some(self.on_answer_request(id, accepted)),
            Input::OpenLocal(kind) => Some(self.on_open_local(kind)),
            Input::GlobalRequest {
                want_reply,
                request,
            } => Some(self.on_global_request(want_reply, request)),
            Input::ChannelRequest {
                id,
                want_reply,
                request,
            } => Some(self.on_channel_request(id, want_reply, request)),
            Input::SendData { id, code, bytes } => Some(self.on_send_data(id, code, bytes)),
            Input::EndOutput { id } => Some(self.on_end_output(id)),
            Input::CloseChannel { id } => Some(self.on_close_channel(id)),
            Input::GrantWindow { id, bytes } => Some(self.on_grant_window(id, bytes)),
            Input::Read { id, bytes } => Some(self.on_read(id, bytes)),
            Input::DeliverEof { id } => self.on_deliver_eof(id),
            Input::ProgramExit { id, exit } => Some(self.on_program_exit(id, exit)),
            Input::CloseAfterExit { id } => self.on_close_after_exit(id),
            Input::Retire { id } => self.on_retire(id),
            Input::Disconnect { reason } => Some(self.on_disconnect(reason)),
            Input::DrainTransport => Some(Observation::Transport(self.output.pop())),
            Input::DrainNotice => Some(Observation::Notice(self.notices.pop())),
        }
    }

    /// `EngineStep.identify`.
    #[inline(never)]
    fn on_identify(&mut self) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || self.identification_sent || !self.output_room() {
            return None;
        }
        self.identification_sent = true;
        let v = self.world.identification();
        let _ = self.output.push(TransportOutput::Identification(v));
        Some(Observation::None)
    }

    /// `EngineStep.preamble`.
    #[inline(never)]
    fn on_preamble(&mut self, text: B) -> Observation<B, W::Num, W::Material> {
        if self.closed || self.identification_sent || !self.output_room() {
            return Observation::Refused;
        }
        if !preamble_ok(text.as_ref()) {
            return Observation::Refused;
        }
        let _ = self.output.push(TransportOutput::Preamble(text));
        Observation::None
    }

    /// `EngineStep.peerIdentification`.
    #[inline(never)]
    fn on_peer_identification(
        &mut self,
        v: Ident<B>,
    ) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || self.peer_identification.is_some() {
            return None;
        }
        if !self.world.ident_valid(&v) || !names::is_version_2(v.proto.as_ref()) {
            return None;
        }
        self.peer_identification = Some(v);
        Some(Observation::None)
    }

    /// `EngineStep.invalidIdentification`.
    #[inline(never)]
    fn on_invalid_identification(&mut self) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed {
            return None;
        }
        self.disconnect(VERSION_NOT_SUPPORTED);
        Some(Observation::None)
    }

    /// `EngineStep.receive`: admission needs room for one inbox entry and
    /// one notice (`receive_room`).
    fn on_receive(
        &mut self,
        message: Msg<B, W::Num>,
        payload: B,
    ) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || self.peer_identification.is_none() || !self.identification_sent {
            return None;
        }
        if !self.receive_room() {
            return None;
        }
        self.receive(message, payload);
        Some(Observation::None)
    }

    /// `EngineStep.transportError`.
    #[inline(never)]
    fn on_transport_error(&mut self, reason: u32) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed {
            return None;
        }
        if self.identification_sent && !reason_sendable(reason) {
            return None;
        }
        self.disconnect(reason);
        Some(Observation::None)
    }

    /// `EngineStep.transportLost` and `transportLostClosed`.
    #[inline(never)]
    fn on_transport_lost(&mut self) -> Observation<B, W::Num, W::Material> {
        self.output.clear();
        self.unaccounted = None;
        if self.closed {
            let _ = self.output.push(TransportOutput::Close);
        } else {
            self.stop(crate::engine::CONNECTION_LOST);
        }
        Observation::None
    }

    /// `Input::Process` until it waits: received packets are processed, the
    /// oldest first, while there is room for what each one adds. Returns
    /// the count taken; each is one `EngineStep.process` (or its
    /// excess-data error), and when it returns the spec has no `process`
    /// step. Each step removes one received packet, so this ends.
    ///
    /// Only `process` drains here. A flush waits for the adapter's report
    /// of the last packet's size (`EngineStep.flushTransport` and
    /// `flushService` need `unaccounted = none`), so flushes alternate with
    /// `Input::Transmitted` in the adapter.
    pub fn process_all(&mut self) -> usize {
        let mut taken = 0;
        let mut more = true;
        while more {
            more = self.on_process().is_some();
            if more {
                taken += 1;
            }
        }
        taken
    }

    /// `EngineStep.process`.
    fn on_process(&mut self) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || self.inbox_len() == 0 || self.auth.busy {
            return None;
        }
        if self.transport_room()
            & self.ready_batch_room()
            & self.notice_room()
            & !self.buffer_full()
            & !self.request_full()
            & !self.held_full()
        {
            self.process();
            return Some(Observation::None);
        }
        // `EngineStep.excessError`: data past the receive window is a peer
        // error that needs no room, so the engine takes it whenever
        // `process` waits.
        if self.excess_head() {
            let _ = self.inbox.pop();
            self.kept_taken();
            self.disconnect(crate::engine::PROTOCOL_ERROR);
            return Some(Observation::None);
        }
        None
    }

    /// `EngineStep.rekey`.
    #[inline(never)]
    fn on_rekey(&mut self) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || !self.identification_sent || self.exchange.is_some() {
            return None;
        }
        self.begin_exchange();
        Some(Observation::None)
    }

    /// `EngineStep.flushTransport`, `transportKeysSpent` and
    /// `transportOutputFailure`.
    #[inline(never)]
    fn on_flush_transport(&mut self) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || self.unaccounted.is_some() {
            return None;
        }
        let (number, ok) = match self.transport_ready.front() {
            None => return None,
            Some(m) => (m.number(), self.sendable(m)),
        };
        if self.keys_spent() {
            self.disconnect(crate::engine::KEY_EXCHANGE_FAILED);
            return Some(Observation::None);
        }
        if !ok {
            let reason = if 20 <= number && number <= 49 {
                crate::engine::KEY_EXCHANGE_FAILED
            } else {
                crate::engine::PROTOCOL_ERROR
            };
            self.disconnect(reason);
            return Some(Observation::None);
        }
        if !self.output_room() || !self.notice_room() || !self.transport_send_allowed(number) {
            return None;
        }
        self.flush_transport();
        Some(Observation::None)
    }

    /// `EngineStep.flushService`, `splitData`, `serviceKeysSpent` and
    /// `outputFailure`.
    fn on_flush_service(&mut self) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed {
            return None;
        }
        let (data, ok) = match self.ready.front() {
            None => return None,
            Some(Ready::Held) => match self.held.front() {
                None => return None,
                Some(m) => (is_data(m), self.sendable(m)),
            },
            Some(r) => match self.message(*r) {
                None => return None,
                Some(m) => (false, self.sendable(&m)),
            },
        };
        if self.keys_spent() {
            self.disconnect(crate::engine::KEY_EXCHANGE_FAILED);
            return Some(Observation::None);
        }
        if !ok && !data {
            self.disconnect(crate::engine::PROTOCOL_ERROR);
            return Some(Observation::None);
        }
        self.send_service(ok)
    }

    /// `EngineStep.flushService` when the head is sendable, else
    /// `EngineStep.splitData` (the head is data): both send under the same
    /// conditions.
    fn send_service(&mut self, head_sendable: bool) -> Option<Observation<B, W::Num, W::Material>> {
        if !self.output_room() || !self.notice_room() {
            return None;
        }
        if self.unaccounted.is_some() || !self.may_send_service() {
            return None;
        }
        if head_sendable {
            self.flush_service();
            return Some(Observation::None);
        }
        if self.send_prefix() {
            Some(Observation::None)
        } else {
            None
        }
    }

    /// `EngineStep.splitData` (RFC 4254 section 5.2, owner decision 7): the
    /// oldest data message no longer fits, so its `splitCut` prefix is sent and
    /// the rest stays at the head, in the same slot (no spare slot needed).
    #[inline(never)]
    fn send_prefix(&mut self) -> bool {
        let cut = split_cut(self.world.send_payload_limit(&self.send_material));
        // Data is kept whole, so the oldest message is the oldest of `held`.
        match self.ready.front() {
            Some(Ready::Held) => {}
            _ => return false,
        }
        let first = match self.held.front() {
            Some(m) => match data_prefix(m, cut) {
                Some(first) => first,
                None => return false,
            },
            None => return false,
        };
        if !self.sendable(&first) {
            return false;
        }
        if let Some(m) = self.held.front_mut() {
            drop_data_prefix(m, cut);
        }
        self.emit(first);
        true
    }

    /// `EngineStep.transmitted`.
    fn on_transmitted(
        &mut self,
        epoch: u64,
        bytes: u64,
    ) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || !crate::engine::holds_u64(self.unaccounted, epoch) {
            return None;
        }
        self.transmitted(epoch, bytes);
        Some(Observation::None)
    }

    /// `EngineStep.tick`.
    #[inline(never)]
    fn on_tick(&mut self, elapsed: u64) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed {
            return None;
        }
        self.tick(elapsed);
        Some(Observation::None)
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

    /// `EngineStep.banner`.
    #[inline(never)]
    fn on_banner(&mut self, text: B, lang: B) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.held_room() || self.auth.accepted {
            return Observation::Refused;
        }
        if !self.in_userauth() || self.success_waiting() {
            return Observation::Refused;
        }
        let m = Msg::UserauthBanner { text, lang };
        if !self.sendable(&m) {
            return Observation::Refused;
        }
        self.hold(m);
        Observation::None
    }

    /// `EngineStep.sendGeneric`: IGNORE or DEBUG.
    #[inline(never)]
    fn on_send_generic(&mut self, m: Msg<B, W::Num>) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.identification_sent || !self.transport_room() {
            return Observation::Refused;
        }
        if !is_generic(&m) || !self.sendable(&m) {
            return Observation::Refused;
        }
        let _ = self.transport_ready.push(m);
        Observation::None
    }

    /// The key of the open numbered `id`, when the peer asked for it.
    fn remote_open(&self, id: u32) -> Option<usize> {
        let key = id as usize;
        let Some(o) = self.openings.get(key) else {
            return None;
        };
        if o.peer.is_some() { Some(key) } else { None }
    }

    /// `EngineStep.answerOpen` (`SshSpec.answerOpen`).
    #[inline(never)]
    fn on_answer_open(
        &mut self,
        id: u32,
        accepted: bool,
        reason: u32,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() {
            return Observation::Refused;
        }
        if !open_reason_sendable(reason) {
            return Observation::Refused;
        }
        let Some(key) = self.remote_open(id) else {
            return Observation::Refused;
        };
        // Numbers are unique, so this removes every open numbered `id`.
        let Some(o) = self.openings.remove(key) else {
            return Observation::Refused;
        };
        let Some(peer) = o.peer else {
            return Observation::Refused;
        };
        if accepted && self.world.authorize_open(&self.auth.user, &o.kind) {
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
        Observation::None
    }

    /// `EngineStep.answerGlobal` (`SshSpec.answerGlobal`).
    #[inline(never)]
    fn on_answer_global(
        &mut self,
        accepted: bool,
        allocated: u32,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() {
            return Observation::Refused;
        }
        let Some(q) = self.global_in.pop() else {
            return Observation::Refused;
        };
        let reply = self.forward_result(&q, accepted, allocated);
        if q.want_reply {
            let _ = self.ready.push(reply);
        }
        Observation::None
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

    /// `EngineStep.answerRequest` (`SshSpec.answerRequest`).
    #[inline(never)]
    fn on_answer_request(
        &mut self,
        id: u32,
        accepted: bool,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.notice_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Observation::Refused;
        };
        let pending = match self.channels.get_mut(pos) {
            Some(ch) => match ch.requests_in.pop() {
                Some(q) => Some((ch.peer, q)),
                None => None,
            },
            None => None,
        };
        let Some((peer, q)) = pending else {
            return Observation::Refused;
        };
        let allowed = self.request_allowed_at(pos, &q.request);
        let ok = accepted && allowed && self.world.authorize_request(&self.auth.user, &q.request);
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
        Observation::None
    }

    /// RFC 4254 sections 6.3.2, 7.2 (`SshSpec.outgoingOpenAllowed`).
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

    /// `EngineStep.openLocal` (`SshSpec.openLocal`).
    #[inline(never)]
    fn on_open_local(&mut self, kind: ChanType<B>) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.held_room() || !self.connection_active() {
            return Observation::Refused;
        }
        if !self.channel_room() {
            return Observation::Refused;
        }
        let Some(id) = self.allocate() else {
            return Observation::Refused;
        };
        if !self.outgoing_open_allowed(&kind) || !self.world.authorize_open(&self.auth.user, &kind)
        {
            return Observation::Refused;
        }
        let window = self.settings.receive_window;
        let max_packet = self.settings.receive_max_packet;
        let m = Msg::ChannelOpen {
            sender: id,
            window,
            max_packet,
            kind: Box::new(kind),
        };
        if !self.sendable(&m) {
            return Observation::Refused;
        }
        let Msg::ChannelOpen { kind, .. } = m else {
            return Observation::Refused;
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
        Observation::None
    }

    /// `SshSpec.pendingGlobalReplies`.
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

    /// `EngineStep.globalRequest`.
    #[inline(never)]
    fn on_global_request(
        &mut self,
        want_reply: bool,
        request: GlobalReq<B>,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.held_room() || !self.connection_active() {
            return Observation::Refused;
        }
        if self.pending_global_replies() >= self.settings.global_limit {
            return Observation::Refused;
        }
        let m = Msg::GlobalRequest {
            want_reply,
            request: Box::new(request),
        };
        if !self.sendable(&m) {
            return Observation::Refused;
        }
        self.hold(m);
        Observation::None
    }

    /// The peer number of the channel at `at` when this side may send it
    /// the request: a confirmed session channel, open both ways
    /// (`SshSpec.outgoingRequestAllowed`).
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

    /// `EngineStep.channelRequest` (`SshSpec.localRequest`).
    #[inline(never)]
    fn on_channel_request(
        &mut self,
        id: u32,
        want_reply: bool,
        request: ChanReq<B>,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.held_room() || !self.notice_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.find_channel(id) else {
            return Observation::Refused;
        };
        let Some(peer) = self.request_peer(pos, &request) else {
            return Observation::Refused;
        };
        if crate::connection::is_notice(&request) && want_reply {
            return Observation::Refused;
        }
        if crate::connection::is_program(&request) && !want_reply {
            return Observation::Refused;
        }
        // `SshSpec.localRequestValue`: a fresh fake cookie for X11.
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
            return Observation::Refused;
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
        Observation::None
    }

    /// The place of the first channel numbered `local` that may still send:
    /// confirmed, not closing, not closed by the peer, no EOF sent.
    fn sending_channel(&self, id: u32) -> Option<usize> {
        match self.find_channel(id) {
            Some(pos) => match self.channels.get(pos) {
                Some(ch) => {
                    if ch.closing || ch.received_close || ch.sent_eof {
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

    /// `EngineStep.sendData` (`SshSpec.sendData`).
    fn on_send_data(
        &mut self,
        id: u32,
        code: Option<u32>,
        bytes: B,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.held_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.sending_channel(id) else {
            return Observation::Refused;
        };
        let length = bytes.as_ref().len();
        let Some(peer) = self.data_peer(pos, length) else {
            return Observation::Refused;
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
            return Observation::Refused;
        }
        if let Some(ch) = self.channels.get_mut(pos) {
            // `length <= send_window`, checked above.
            ch.send_window -= length as u32;
        }
        self.hold(m);
        Observation::None
    }

    /// `EngineStep.endOutput`.
    #[inline(never)]
    fn on_end_output(&mut self, id: u32) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.sending_channel(id) else {
            return Observation::Refused;
        };
        let peer = match self.channels.get_mut(pos) {
            Some(ch) => {
                ch.sent_eof = true;
                ch.peer
            }
            None => return Observation::Refused,
        };
        let _ = self.ready.push(Ready::Eof { recipient: peer });
        Observation::None
    }

    /// `EngineStep.closeChannel`.
    #[inline(never)]
    fn on_close_channel(&mut self, id: u32) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_batch_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Observation::Refused;
        };
        self.close_channel(pos);
        Observation::None
    }

    /// `EngineStep.grantWindow`: never above 2^32 - 1.
    #[inline(never)]
    fn on_grant_window(&mut self, id: u32, bytes: u32) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Observation::Refused;
        };
        let peer = match self.channels.get_mut(pos) {
            Some(ch) => {
                if ch.received_close {
                    return Observation::Refused;
                }
                match crate::connection::grant_window(ch.receive_window, bytes) {
                    Some(next) => ch.receive_window = next,
                    None => return Observation::Refused,
                }
                ch.peer
            }
            None => return Observation::Refused,
        };
        let _ = self.ready.push(Ready::WindowAdjust {
            recipient: peer,
            bytes,
        });
        Observation::None
    }

    /// `EngineStep.read` (`SshSpec.readData`): a prefix of the oldest
    /// buffered segment.
    fn on_read(&mut self, id: u32, n: usize) -> Observation<B, W::Num, W::Material> {
        if !self.notice_room() {
            return Observation::Refused;
        }
        let Some(pos) = self.find_channel(id) else {
            return Observation::Refused;
        };
        let taken = match self.channels.get_mut(pos) {
            Some(ch) => {
                let length = match ch.buffered.front() {
                    Some(segment) => segment.bytes.as_ref().len(),
                    None => return Observation::Refused,
                };
                if n == 0 || n > length {
                    return Observation::Refused;
                }
                if n == length {
                    match ch.buffered.pop() {
                        Some(segment) => Some((segment.code, segment.bytes)),
                        None => None,
                    }
                } else {
                    match ch.buffered.front_mut() {
                        Some(segment) => {
                            let first = segment.bytes.part(0, n);
                            segment.bytes = segment.bytes.part(n, length);
                            Some((segment.code, first))
                        }
                        None => None,
                    }
                }
            }
            None => None,
        };
        let Some((code, bytes)) = taken else {
            return Observation::Refused;
        };
        let _ = self.notices.push(Notice::Data { id, code, bytes });
        Observation::None
    }

    /// `EngineStep.deliverEof`.
    #[inline(never)]
    fn on_deliver_eof(&mut self, id: u32) -> Option<Observation<B, W::Num, W::Material>> {
        if !self.notice_room() {
            return None;
        }
        let Some(pos) = self.find_channel(id) else {
            return None;
        };
        let Some(ch) = self.channels.get_mut(pos) else {
            return None;
        };
        if !ch.received_eof || ch.eof_delivered || !ch.buffered.is_empty() {
            return None;
        }
        ch.eof_delivered = true;
        let _ = self.notices.push(Notice::Eof { id });
        Some(Observation::None)
    }

    /// `EngineStep.programExit` (`SshSpec.reportExit`).
    #[inline(never)]
    fn on_program_exit(
        &mut self,
        id: u32,
        exit: ChanReq<B>,
    ) -> Observation<B, W::Num, W::Material> {
        if self.closed || !self.ready_room() || !self.held_room() || !is_exit(&exit) {
            return Observation::Refused;
        }
        let Some(pos) = self.open_channel(id) else {
            return Observation::Refused;
        };
        let peer = match self.channels.get(pos) {
            Some(ch) => {
                let session = match &ch.kind {
                    ChanType::Session => true,
                    _ => false,
                };
                if !session || ch.local_session || ch.exit_reported {
                    return Observation::Refused;
                }
                ch.peer
            }
            None => return Observation::Refused,
        };
        let m = Msg::ChannelRequest {
            recipient: peer,
            want_reply: false,
            request: Box::new(exit),
        };
        if !self.sendable(&m) {
            return Observation::Refused;
        }
        if let Some(ch) = self.channels.get_mut(pos) {
            ch.exit_reported = true;
        }
        self.hold(m);
        Observation::None
    }

    /// `EngineStep.closeAfterExit`.
    #[inline(never)]
    fn on_close_after_exit(&mut self, id: u32) -> Option<Observation<B, W::Num, W::Material>> {
        if self.closed || !self.ready_batch_room() {
            return None;
        }
        let Some(pos) = self.open_channel(id) else {
            return None;
        };
        if !self.exit_reported_at(pos) {
            return None;
        }
        self.close_channel(pos);
        Some(Observation::None)
    }

    /// `EngineStep.retire`: erase the channel and its requests.
    #[inline(never)]
    fn on_retire(&mut self, id: u32) -> Option<Observation<B, W::Num, W::Material>> {
        if !self.notice_room() {
            return None;
        }
        let Some(key) = self.find_channel(id) else {
            return None;
        };
        let Some(ch) = self.channels.get(key) else {
            return None;
        };
        let closed = ch.sent_close && ch.received_close;
        let eof_first = !ch.received_eof || ch.eof_delivered;
        if !closed || !ch.buffered.is_empty() || !eof_first {
            return None;
        }
        // Numbers are unique, so this removes every channel numbered `id`
        // (`Admission.eraseKey`).
        if let Some(ch) = self.channels.remove(key) {
            self.recycle(ch);
        }
        let _ = self.notices.push(Notice::Closed { id });
        Some(Observation::None)
    }

    /// `EngineStep.disconnect`.
    #[inline(never)]
    fn on_disconnect(&mut self, reason: u32) -> Observation<B, W::Num, W::Material> {
        if self.closed {
            return Observation::Refused;
        }
        if self.identification_sent && !reason_sendable(reason) {
            return Observation::Refused;
        }
        self.disconnect(reason);
        Observation::None
    }
}
