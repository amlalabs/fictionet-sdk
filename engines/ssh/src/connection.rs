//! The connection protocol (RFC 4254 sections 4-8): global requests,
//! channel opens, data, windows, requests and closing.

use alloc::vec::Vec;

use fictionet_core::byte_stream::Credit;

use crate::engine::{
    Channel, Opening, PROTOCOL_ERROR, PendingGlobal, PendingRequest, Segment, Spare, Ssh,
};
use crate::names;
use crate::ring::Ring;
use crate::types::{ChanReq, ChanType, GlobalReq, Msg, Notice, Ready, dimension};
use crate::world::{Accounts, Bytes, Forward, World};

/// RFC 4254 section 5.2: the largest window.
pub const WINDOW_LIMIT: u64 = 0xFFFF_FFFF;

/// RFC 4254 section 5.2: `window` grown by `bytes`, or `None` past
/// `WINDOW_LIMIT`. Both window grants, the peer's WINDOW_ADJUST and the
/// application's, go through it, and it is core's flow-control account
/// (`Credit::grant`) with nothing counted against the window.
pub fn grant_window(window: u32, bytes: u32) -> Option<u32> {
    match Credit::new(window as i64).grant(bytes as u64, WINDOW_LIMIT) {
        Some(next) => Some(next.limit() as u32),
        None => None,
    }
}

/// RFC 4254 section 5.1 open failure reasons.
pub const ADMINISTRATIVELY_PROHIBITED: u32 = 1;
pub const UNKNOWN_CHANNEL_TYPE: u32 = 3;
pub const RESOURCE_SHORTAGE: u32 = 4;

/// RFC 4254 section 6.5 (`Ssh.isProgramReq`): shell, exec and subsystem.
pub fn is_program<B>(r: &ChanReq<B>) -> bool {
    match r {
        ChanReq::Shell => true,
        ChanReq::Exec { .. } => true,
        ChanReq::Subsystem { .. } => true,
        _ => false,
    }
}

/// RFC 4254 sections 5.4, 6.7-6.10 (`SshSpec.isNotice`): requests sent
/// with want-reply false.
pub fn is_notice<B>(r: &ChanReq<B>) -> bool {
    match r {
        ChanReq::WindowChange { .. } => true,
        ChanReq::XonXoff { .. } => true,
        ChanReq::Signal { .. } => true,
        ChanReq::ExitStatus { .. } => true,
        ChanReq::ExitSignal { .. } => true,
        _ => false,
    }
}

/// Whether a channel type is "session".
pub fn is_session<B>(kind: &ChanType<B>) -> bool {
    match kind {
        ChanType::Session => true,
        _ => false,
    }
}

/// RFC 4254 section 5.4 (`SshSpec.requestReply`).
fn request_reply(peer: u32, accepted: bool) -> Ready {
    if accepted {
        Ready::Success { recipient: peer }
    } else {
        Ready::Failure { recipient: peer }
    }
}

/// Whether two forwardings are the same address and port.
fn same_forward<B: AsRef<[u8]>>(a: &Forward<B>, address: &B, port: u32) -> bool {
    a.port == port && names::same(a.address.as_ref(), address.as_ref())
}

/// Whether a message is channel data or a channel request for `peer`.
fn owed_to<B, N>(m: &Msg<B, N>, peer: u32) -> bool {
    match m {
        Msg::ChannelData { recipient, .. } => *recipient == peer,
        Msg::ChannelExtendedData { recipient, .. } => *recipient == peer,
        Msg::ChannelRequest { recipient, .. } => *recipient == peer,
        _ => false,
    }
}

impl<B: Bytes, W: World<B>, A: Accounts<B>> Ssh<B, W, A> {
    /// RFC 4254 sections 5.1, 5.3 (`SshSpec.allocate`): the least number
    /// that no channel or open holds, among one more than their count.
    pub(crate) fn allocate(&self) -> Option<u32> {
        let count = self.channels.len() as u64 + self.openings.len() as u64;
        let mut n: u64 = 0;
        while n <= count {
            if n <= u32::MAX as u64 {
                let id = n as u32;
                if !self.number_used(id) {
                    return Some(id);
                }
            }
            n += 1;
        }
        None
    }

    /// RFC 4254 section 5.1 (`SshSpec.channelRoom`): room for one more
    /// channel or pending open.
    pub(crate) fn channel_room(&self) -> bool {
        let limit = self.settings.channel_limit;
        if self.channels.len() >= limit {
            return false;
        }
        self.openings.len() < limit - self.channels.len()
    }

    /// RFC 4254 sections 5.2, 6.6 (`SshSpec.bufferFull`): the oldest packet
    /// is data `process` would append to a channel already holding
    /// `buffer_limit` segments: admitted for the connection service while
    /// it is active, for a confirmed channel that has received neither EOF
    /// nor CLOSE, within the channel's maximum packet, with window left.
    /// Data `process` would refuse as a protocol error never waits.
    pub(crate) fn buffer_full(&self) -> bool {
        // Data is kept whole, so only a kept packet can be data.
        let Some(p) = self.oldest_kept() else {
            return false;
        };
        if !p.service_allowed {
            return false;
        }
        if !self.connection_active() {
            return false;
        }
        match &p.message {
            Msg::ChannelData { recipient, data } => self.buffer_full_for(*recipient, data),
            Msg::ChannelExtendedData {
                recipient, data, ..
            } => self.buffer_full_for(*recipient, data),
            _ => false,
        }
    }

    /// Whether `data` for channel `id` would be appended to its buffer
    /// (`SshSpec.receiveData`) and the buffer holds `buffer_limit` segments.
    fn buffer_full_for(&self, id: u32, data: &B) -> bool {
        let Some(key) = self.find_channel(id) else {
            return false;
        };
        let Some(ch) = self.channels.get(key) else {
            return false;
        };
        let length = data.as_ref().len();
        ch.confirmed
            & !ch.received_eof
            & !ch.received_close
            & (length <= ch.own_max as usize)
            & (0 < length)
            & (0 < ch.receive_window)
            & (self.settings.buffer_limit <= ch.buffered.len())
    }

    /// RFC 4254 sections 4, 5.4 (`SshSpec.requestFull`): the oldest packet
    /// is a request `process` would queue for the application while its
    /// queue is full. Processing waits for the application's answer, so no
    /// request it was shown is replaced before it answers. A request that
    /// is a protocol error never waits: `process` disconnects.
    pub(crate) fn request_full(&self) -> bool {
        // Requests of the connection protocol are kept whole.
        let Some(p) = self.oldest_kept() else {
            return false;
        };
        if !p.service_allowed {
            return false;
        }
        if !self.connection_active() {
            return false;
        }
        match &p.message {
            Msg::GlobalRequest { .. } => {
                let limit = self.settings.global_limit;
                (0 < limit) & (limit <= self.global_in.len())
            }
            Msg::ChannelRequest {
                recipient, request, ..
            } => self.channel_requests_full(*recipient, request),
            _ => false,
        }
    }

    /// Whether channel `id` is confirmed, has neither received nor sent
    /// CLOSE, and holds `request_limit` undecided requests, with `r` a
    /// request that waits for a decision.
    fn channel_requests_full(&self, id: u32, r: &ChanReq<B>) -> bool {
        let Some(key) = self.find_channel(id) else {
            return false;
        };
        let Some(ch) = self.channels.get(key) else {
            return false;
        };
        let limit = self.settings.request_limit;
        !ch.received_close
            & ch.confirmed
            & !ch.closing
            & !is_notice(r)
            & (0 < limit)
            & (limit <= ch.requests_in.len())
    }

    /// `EngineStep.excessError`: the oldest packet is data, admitted for the
    /// connection service while it is active, for a known channel, and
    /// longer than that channel's receive window (RFC 4254 section 5.2).
    pub(crate) fn excess_head(&self) -> bool {
        // Data is kept whole, so only a kept packet can be data.
        let Some(p) = self.oldest_kept() else {
            return false;
        };
        if !p.service_allowed {
            return false;
        }
        if !self.connection_active() {
            return false;
        }
        match &p.message {
            Msg::ChannelData { recipient, data } => self.past_window(*recipient, data),
            Msg::ChannelExtendedData {
                recipient, data, ..
            } => self.past_window(*recipient, data),
            _ => false,
        }
    }

    /// Whether `data` is longer than the receive window of channel `id`.
    fn past_window(&self, id: u32, data: &B) -> bool {
        let Some(key) = self.find_channel(id) else {
            return false;
        };
        let Some(ch) = self.channels.get(key) else {
            return false;
        };
        (ch.receive_window as usize) < data.as_ref().len()
    }

    fn number_used(&self, id: u32) -> bool {
        if self.find_channel(id).is_some() {
            return true;
        }
        self.find_opening(id).is_some()
    }

    /// The key of the open numbered `id`: an open is held at its own number.
    pub(crate) fn find_opening(&self, id: u32) -> Option<usize> {
        let key = id as usize;
        match self.openings.get(key) {
            Some(_) => Some(key),
            None => None,
        }
    }

    /// RFC 4254 sections 5.1, 5.3 (`SshSpec.peerFree`).
    pub(crate) fn peer_free(&self, peer: u32) -> bool {
        if self.live_by_peer(peer).is_some() {
            return false;
        }
        let mut pos = 0;
        while pos < self.openings.len() {
            if let Some(key) = self.openings.key_at(pos) {
                if let Some(o) = self.openings.get(key) {
                    if crate::engine::holds_u32(o.peer, peer) {
                        return false;
                    }
                }
            }
            pos += 1;
        }
        true
    }

    /// RFC 4254 section 6.3 (`SshSpec.x11Grant`): the key of the first
    /// session, in the order of opening, of the given side with an unspent
    /// X11 forwarding.
    pub(crate) fn x11_grant(&self, local_session: bool) -> Option<usize> {
        let mut pos = 0;
        while pos < self.channels.len() {
            if let Some(key) = self.channels.key_at(pos) {
                if self.x11_grant_at(key, local_session) {
                    return Some(key);
                }
            }
            pos += 1;
        }
        None
    }

    /// Whether the channel keyed `key` is a session of the given side,
    /// open, with an X11 forwarding not yet spent.
    fn x11_grant_at(&self, key: usize, local_session: bool) -> bool {
        let Some(ch) = self.channels.get(key) else {
            return false;
        };
        let session = is_session(&ch.kind);
        let (forwarding, single) = match ch.x11 {
            Some(single) => (true, single),
            None => (false, false),
        };
        let spent = single & ch.x11_used;
        session
            & (ch.local_session == local_session)
            & !ch.closing
            & !ch.received_close
            & forwarding
            & !spent
    }

    /// Whether the channel keyed `key` reported its program's exit.
    pub(crate) fn exit_reported_at(&self, key: usize) -> bool {
        let Some(ch) = self.channels.get(key) else {
            return false;
        };
        ch.exit_reported
    }

    /// `SshSpec.requestAllowed` for the channel keyed `key`.
    pub(crate) fn request_allowed_at(&self, key: usize, r: &ChanReq<B>) -> bool {
        let Some(ch) = self.channels.get(key) else {
            return false;
        };
        self.request_allowed(ch, r)
    }

    /// RFC 4254 section 6.3: an X11 open spends the first unspent grant
    /// of a session of the given side (`SshSpec.x11Grant`).
    pub(crate) fn spend_x11(&mut self, kind: &ChanType<B>, local_session: bool) {
        let x11 = match kind {
            ChanType::X11 { .. } => true,
            _ => false,
        };
        if x11 {
            let pos = self.x11_grant(local_session);
            if let Some(ch) = self.channel_at(pos) {
                ch.x11_used = true;
            }
        }
    }

    /// Whether a remote forwarding for `port` was requested.
    fn remote_port(&self, port: u32) -> bool {
        let mut pos = 0;
        while pos < self.remote_forwards.len() {
            if let Some(f) = self.remote_forwards.get(pos) {
                if f.port == port {
                    return true;
                }
            }
            pos += 1;
        }
        false
    }

    /// RFC 4254 sections 6.3.2, 7.2 (`SshSpec.incomingOpenAllowed`).
    fn incoming_open_allowed(&self, kind: &ChanType<B>) -> bool {
        match kind {
            ChanType::X11 { .. } => self.x11_grant(true).is_some(),
            ChanType::ForwardedTcpip { conn_port, .. } => self.remote_port(*conn_port),
            _ => true,
        }
    }

    /// RFC 4254 sections 5.1, 6.1, 6.3.2, 7.2 (`SshSpec.receiveOpen`).
    #[inline(never)]
    fn receive_open(&mut self, peer: u32, window: u32, max_packet: u32, kind: ChanType<B>) {
        if !self.peer_free(peer) {
            self.disconnect(PROTOCOL_ERROR);
        } else if !self.world.supported_channel(&kind) {
            self.open_failure(peer, UNKNOWN_CHANNEL_TYPE);
        } else if !self.incoming_open_allowed(&kind)
            || !self.world.authorize_open(&self.auth.user, &kind)
        {
            self.open_failure(peer, ADMINISTRATIVELY_PROHIBITED);
        } else if !self.channel_room() {
            self.open_failure(peer, RESOURCE_SHORTAGE);
        } else {
            match self.allocate() {
                None => self.open_failure(peer, RESOURCE_SHORTAGE),
                Some(id) => {
                    self.spend_x11(&kind, true);
                    let _ = self.notices.push(Notice::OpenRequested {
                        id,
                        kind: kind.clone(),
                    });
                    let _ = self.openings.insert(
                        id as usize,
                        Opening {
                            id,
                            peer: Some(peer),
                            window,
                            max_packet,
                            kind,
                            sent: false,
                        },
                    );
                }
            }
        }
    }

    fn open_failure(&mut self, peer: u32, reason: u32) {
        let _ = self.ready.push(Ready::OpenFailure {
            recipient: peer,
            reason,
        });
    }

    /// Empty storage for a new channel: a retired channel's, or new storage
    /// while fewer channels have been retired than are open.
    fn channel_storage(&mut self) -> Spare<B> {
        match self.spare.pop() {
            Some(storage) => storage,
            None => Spare {
                buffered: Ring::new(self.settings.buffer_limit),
                requests_in: Ring::new(self.settings.request_limit),
                requests_out: Ring::new(0),
            },
        }
    }

    /// Keeps a retired channel's storage, emptied, for the next channel.
    /// The push fits: every `Spare` is here or in a live channel, at most
    /// `channel_limit` in all, and `ch` was live.
    pub(crate) fn recycle(&mut self, ch: Channel<B>) {
        let mut buffered = ch.buffered;
        let mut requests_in = ch.requests_in;
        let mut requests_out = ch.requests_out;
        buffered.clear();
        requests_in.clear();
        requests_out.clear();
        let _ = self.spare.push(Spare {
            buffered,
            requests_in,
            requests_out,
        });
    }

    /// RFC 4254 sections 5.1-5.2 (`SshSpec.newChannel`).
    pub(crate) fn new_channel(
        &mut self,
        o: Opening<B>,
        peer: u32,
        window: u32,
        max_packet: u32,
    ) -> Channel<B> {
        let storage = self.channel_storage();
        let local_session = o.peer.is_none();
        Channel {
            id: o.id,
            peer,
            send_window: window,
            receive_window: self.settings.receive_window,
            peer_max: max_packet,
            own_max: self.settings.receive_max_packet,
            local_session,
            confirmed: local_session,
            sent_eof: false,
            received_eof: false,
            sent_close: false,
            received_close: false,
            closing: false,
            eof_delivered: false,
            started: false,
            x11_used: false,
            exit_reported: false,
            local_flow: false,
            x11: None,
            buffered: storage.buffered,
            kind: o.kind,
            requests_in: storage.requests_in,
            requests_out: storage.requests_out,
        }
    }

    /// RFC 4254 sections 6.2-6.10 (`SshSpec.requestAllowed`).
    pub(crate) fn request_allowed(&self, ch: &Channel<B>, r: &ChanReq<B>) -> bool {
        let session = is_session(&ch.kind);
        if !session || ch.closing || ch.received_close {
            return false;
        }
        // One success budget for shell, exec and subsystem (section 6.5).
        let spent = is_program(r) & ch.started;
        match r {
            ChanReq::Env { label, .. } => {
                if ch.local_session {
                    return false;
                }
                self.world.privileges_dropped() || self.world.environment_allowed(label)
            }
            ChanReq::PtyReq { .. }
            | ChanReq::X11Req { .. }
            | ChanReq::Shell
            | ChanReq::Exec { .. }
            | ChanReq::Subsystem { .. } => !ch.local_session & !spent,
            ChanReq::WindowChange { .. } | ChanReq::Signal { .. } => !ch.local_session,
            ChanReq::XonXoff { .. } | ChanReq::ExitStatus { .. } | ChanReq::ExitSignal { .. } => {
                ch.local_session
            }
            ChanReq::Other { .. } => false,
        }
    }

    /// RFC 4254 sections 6.2-6.10 (`SshSpec.applyRequest`) on the channel
    /// at place `at`.
    pub(crate) fn apply_request(&mut self, pos: usize, r: &ChanReq<B>) {
        let program = is_program(r);
        let id = match self.channels.get_mut(pos) {
            Some(ch) => {
                ch.started = ch.started || program;
                match r {
                    ChanReq::X11Req { single, .. } => {
                        ch.x11 = Some(*single);
                        ch.x11_used = false;
                    }
                    ChanReq::XonXoff { can_do } => ch.local_flow = *can_do,
                    _ => {}
                }
                ch.id
            }
            None => return,
        };
        match r {
            ChanReq::PtyReq {
                cols,
                rows,
                width,
                height,
                modes,
                ..
            } => {
                let _ = self.notices.push(Notice::Terminal {
                    id,
                    width: dimension(*cols, *width),
                    height: dimension(*rows, *height),
                    modes: self.world.terminal_modes(modes),
                });
            }
            ChanReq::WindowChange {
                cols,
                rows,
                width,
                height,
            } => {
                let _ = self.notices.push(Notice::Terminal {
                    id,
                    width: dimension(*cols, *width),
                    height: dimension(*rows, *height),
                    modes: Vec::new(),
                });
            }
            _ => {}
        }
    }

    /// RFC 4254 sections 5.2, 6.6 (`SshSpec.receiveData`): keep what fits
    /// the window, in order, with its type.
    fn receive_data(&mut self, pos: usize, code: Option<u32>, data: B) {
        let Some(ch) = self.channels.get_mut(pos) else {
            return;
        };
        let length = data.as_ref().len();
        if ch.received_eof || ch.received_close || length > ch.own_max as usize {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        let window = ch.receive_window as usize;
        let taken = if length <= window { length } else { window };
        // `taken <= window`, so the window cannot go below zero.
        ch.receive_window -= taken as u32;
        if taken > 0 {
            let bytes = if taken < length {
                data.part(0, taken)
            } else {
                data
            };
            let _ = ch.buffered.push(Segment { code, bytes });
        }
    }

    /// RFC 4254 sections 5.3-5.4 (`SshSpec.closeChannel`): fail pending
    /// requests in order, then send CLOSE once.
    pub(crate) fn close_channel(&mut self, pos: usize) {
        let Some(ch) = self.channels.get_mut(pos) else {
            return;
        };
        let was_closing = ch.closing;
        let peer = ch.peer;
        ch.closing = true;
        ch.x11 = None;
        let mut more = true;
        while more {
            let pending = match self.channels.get_mut(pos) {
                Some(ch) => ch.requests_in.pop(),
                None => None,
            };
            match pending {
                Some(q) => {
                    if q.want_reply {
                        let _ = self.ready.push(request_reply(peer, false));
                    }
                }
                None => more = false,
            }
        }
        if !was_closing {
            let _ = self.ready.push(Ready::Close { recipient: peer });
        }
    }

    /// RFC 4254 sections 5.3, 6.10 (`SshSpec.receiveClose`).
    #[inline(never)]
    fn receive_close(&mut self, pos: usize) {
        let Some(ch) = self.channels.get_mut(pos) else {
            return;
        };
        ch.received_close = true;
        ch.x11 = None;
        let peer = ch.peer;
        // One turn of the queue. Data and requests are kept whole, so each
        // `Held` is taken with its message and both are put back or dropped.
        let mut left = self.ready.len();
        while left > 0 {
            match self.ready.pop() {
                Some(Ready::Held) => {
                    if let Some(m) = self.held.pop() {
                        if !owed_to(&m, peer) {
                            self.hold(m);
                        }
                    }
                }
                Some(r) => {
                    let _ = self.ready.push(r);
                }
                None => {}
            }
            left -= 1;
        }
        self.close_channel(pos);
    }

    /// Whether the authenticated user is privileged.
    fn privileged(&self) -> bool {
        if !self.auth.accepted {
            return false;
        }
        let who = self.world.normalize_user(&self.auth.user);
        self.accounts.known(&who) && self.accounts.privileged(&who)
    }

    /// The place of a granted listener equal to `address` and `port`.
    fn local_forward(&self, address: &B, port: u32) -> Option<usize> {
        let mut pos = 0;
        while pos < self.local_forwards.len() {
            if let Some(f) = self.local_forwards.get(pos) {
                if same_forward(f, address, port) {
                    return Some(pos);
                }
            }
            pos += 1;
        }
        None
    }

    /// The granted listeners, for `World::port_available`.
    fn granted(&self) -> alloc::vec::Vec<Forward<B>> {
        let mut out = alloc::vec::Vec::with_capacity(self.local_forwards.len());
        let mut pos = 0;
        while pos < self.local_forwards.len() {
            if let Some(f) = self.local_forwards.get(pos) {
                out.push(f.clone());
            }
            pos += 1;
        }
        out
    }

    /// RFC 4254 section 7.1 (`SshSpec.forwardResult`): the reply to the
    /// request, REQUEST_FAILURE or REQUEST_SUCCESS with its response data.
    pub(crate) fn forward_result(
        &mut self,
        q: &PendingGlobal<B>,
        accepted: bool,
        allocated: u32,
    ) -> Ready {
        if !accepted {
            return Ready::RequestFailure;
        }
        match &q.request {
            GlobalReq::TcpipForward { addr, port } => {
                let port = *port;
                let actual = if port == 0 { allocated } else { port };
                let privileged = self.privileged();
                // `SshSpec.forwardAuthorized`. The world is asked even when
                // the port alone refuses; its answer is then unused. The
                // tests are joined without short circuits, so each is made
                // once and the refusal is one branch.
                let may_bind = (port == 0) | (port >= 1024) | privileged;
                let authorized =
                    may_bind & self.world.authorize_forward(&self.auth.user, addr, port);
                // `actual` is a u32 port; 65536 and above are refused.
                let refused = !authorized
                    | (actual == 0)
                    | (actual >= 65536)
                    | ((actual < 1024) & !privileged)
                    | ((port == 0) & q.want_reply & (actual < 1024));
                if refused {
                    return Ready::RequestFailure;
                }
                let granted = self.granted();
                if !self.world.port_available(&granted, addr, actual) {
                    return Ready::RequestFailure;
                }
                if self.local_forward(addr, actual).is_some() {
                    return Ready::RequestFailure;
                }
                self.local_forwards.push(Forward {
                    address: addr.clone(),
                    port: actual,
                });
                if (port == 0) & q.want_reply {
                    Ready::RequestBound { port: actual }
                } else {
                    Ready::RequestSuccess
                }
            }
            GlobalReq::CancelTcpipForward { addr, port } => {
                if self.local_forward(addr, *port).is_some() {
                    self.drop_local_forwards(addr, *port);
                    Ready::RequestSuccess
                } else {
                    Ready::RequestFailure
                }
            }
            GlobalReq::Other { .. } => Ready::RequestFailure,
        }
    }

    /// Removes every granted listener equal to `address` and `port`.
    fn drop_local_forwards(&mut self, address: &B, port: u32) {
        while let Some(pos) = self.local_forward(address, port) {
            let _ = self.local_forwards.remove(pos);
        }
    }

    /// Whether the requested remote forwarding at `at` is `address` and
    /// `port`.
    fn remote_forward_is(&self, pos: usize, address: &B, port: u32) -> bool {
        let Some(f) = self.remote_forwards.get(pos) else {
            return false;
        };
        same_forward(f, address, port)
    }

    /// Removes every requested remote forwarding equal to `address` and
    /// `port`.
    fn drop_remote_forwards(&mut self, address: &B, port: u32) {
        let mut pos = 0;
        while pos < self.remote_forwards.len() {
            if self.remote_forward_is(pos, address, port) {
                let _ = self.remote_forwards.remove(pos);
            } else {
                pos += 1;
            }
        }
    }

    /// Removes the newest requested remote forwarding equal to `address`
    /// and `port` (`SshSpec.eraseNewest`): the record of the request a reply
    /// answers. An equal record granted earlier stays.
    fn drop_newest_remote_forward(&mut self, address: &B, port: u32) {
        let mut pos = self.remote_forwards.len();
        while pos > 0 {
            pos -= 1;
            if self.remote_forward_is(pos, address, port) {
                let _ = self.remote_forwards.remove(pos);
                return;
            }
        }
    }

    /// RFC 4254 sections 4, 7.1 (`SshSpec.receiveGlobalReply`).
    #[inline(never)]
    fn receive_global_reply(&mut self, success: bool, data: B) {
        let Some(q) = self.global_out.pop() else {
            self.disconnect(PROTOCOL_ERROR);
            return;
        };
        let request = q.request;
        let empty = data.as_ref().is_empty();
        let target = match &request {
            GlobalReq::TcpipForward { addr, port } => Some((addr.clone(), *port, true)),
            GlobalReq::CancelTcpipForward { addr, port } => Some((addr.clone(), *port, false)),
            GlobalReq::Other { .. } => None,
        };
        let parsed = self.world.parse_bound_port(&data);
        let _ = self.notices.push(Notice::GlobalResult {
            request,
            accepted: success,
            data,
        });
        let Some((addr, port, forward)) = target else {
            return;
        };
        if forward {
            if !success {
                self.drop_newest_remote_forward(&addr, port);
            } else if port == 0 {
                match parsed {
                    None => self.disconnect(PROTOCOL_ERROR),
                    Some(actual) => {
                        if actual < 1024 || actual >= 65536 {
                            self.disconnect(PROTOCOL_ERROR);
                        } else {
                            self.drop_newest_remote_forward(&addr, port);
                            self.remote_forwards.push(Forward {
                                address: addr,
                                port: actual,
                            });
                        }
                    }
                }
            } else if !empty {
                self.disconnect(PROTOCOL_ERROR);
            }
        } else if !empty {
            self.disconnect(PROTOCOL_ERROR);
        } else if success {
            self.drop_remote_forwards(&addr, port);
        }
    }

    /// RFC 4254 sections 5.1-5.2 (`SshSpec.receiveConfirmation`).
    #[inline(never)]
    fn receive_confirmation(&mut self, id: u32, peer: u32, window: u32, max_packet: u32, data: B) {
        let Some(key) = self.sent_local_open(id) else {
            self.disconnect(PROTOCOL_ERROR);
            return;
        };
        if !self.peer_free(peer) || !data.as_ref().is_empty() {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        // Numbers are unique across opens and channels, so this removes
        // every open numbered `id` (`Admission.eraseKey`).
        let Some(o) = self.openings.remove(key) else {
            return;
        };
        let ch = self.new_channel(o, peer, window, max_packet);
        let _ = self.channels.insert(key, ch);
        let _ = self.notices.push(Notice::Opened { id });
    }

    /// The key of our sent, unanswered open numbered `id`.
    fn sent_local_open(&self, id: u32) -> Option<usize> {
        let key = id as usize;
        let Some(o) = self.openings.get(key) else {
            return None;
        };
        if o.peer.is_none() && o.sent {
            Some(key)
        } else {
            None
        }
    }

    /// Removes the open numbered `id`, the only one: numbers are unique.
    pub(crate) fn drop_openings(&mut self, id: u32) {
        let _ = self.openings.remove(id as usize);
    }

    /// RFC 4254 sections 5.1, 5.3 (`SshSpec.receiveOpenFailure`).
    #[inline(never)]
    fn receive_open_failure(&mut self, id: u32, reason: u32) {
        if self.sent_local_open(id).is_some() {
            self.drop_openings(id);
            let _ = self.notices.push(Notice::OpenFailed { id, reason });
        } else {
            self.disconnect(PROTOCOL_ERROR);
        }
    }

    /// RFC 4254 sections 4, 5.4, 6.5 (`SshSpec.receiveRequestReply`).
    #[inline(never)]
    fn receive_request_reply(&mut self, pos: usize, accepted: bool) {
        let Some(ch) = self.channels.get(pos) else {
            return;
        };
        let refused = match ch.requests_out.front() {
            None => true,
            Some(q) => accepted && is_program(&q.request) && ch.started,
        };
        if refused {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        let taken = match self.channels.get_mut(pos) {
            Some(ch) => match ch.requests_out.pop() {
                Some(q) => Some((ch.id, q.request)),
                None => None,
            },
            None => None,
        };
        let Some((id, request)) = taken else {
            return;
        };
        let _ = self.notices.push(Notice::RequestResult {
            id,
            request: request.clone(),
            accepted,
        });
        let x11 = match &request {
            ChanReq::X11Req { .. } => true,
            _ => false,
        };
        if x11 {
            // RFC 4254 section 6.3.1: the grant was set when the request was
            // sent (`sent_channel_request`), and an X11 open may arrive
            // before this reply. Success leaves the grant, spent or not;
            // failure withdraws it.
            if !accepted {
                if let Some(ch) = self.channels.get_mut(pos) {
                    ch.x11 = None;
                }
            }
        } else if accepted {
            self.apply_request(pos, &request);
        }
    }

    /// RFC 4254 sections 4, 5.4 (`SshSpec.queueChannelRequest`): keep an
    /// undecided request. `process` waits while the queue is full
    /// (`request_full`), so a processed request always finds room.
    #[inline(never)]
    fn queue_channel_request(&mut self, pos: usize, reply: bool, request: ChanReq<B>) {
        let limit = self.settings.request_limit;
        let Some(ch) = self.channels.get_mut(pos) else {
            return;
        };
        let peer = ch.peer;
        let id = ch.id;
        if limit == 0 {
            if reply {
                let _ = self.ready.push(request_reply(peer, false));
            }
            return;
        }
        if ch.requests_in.len() >= limit {
            return;
        }
        let shown = request.clone();
        let _ = ch.requests_in.push(PendingRequest {
            want_reply: reply,
            request,
        });
        let _ = self.notices.push(Notice::Request { id, request: shown });
    }

    /// RFC 4254 sections 5-8 (`SshSpec.receiveChannel`).
    fn receive_channel(&mut self, pos: usize, m: Msg<B, W::Num>) {
        let Some(ch) = self.channels.get_mut(pos) else {
            return;
        };
        if ch.received_close || !ch.confirmed {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        match m {
            Msg::ChannelData { data, .. } => self.receive_data(pos, None, data),
            Msg::ChannelExtendedData { code, data, .. } => self.receive_data(pos, Some(code), data),
            Msg::ChannelWindowAdjust { bytes, .. } => match grant_window(ch.send_window, bytes) {
                Some(next) => ch.send_window = next,
                None => self.disconnect(PROTOCOL_ERROR),
            },
            Msg::ChannelEof { .. } => {
                if ch.received_eof {
                    self.disconnect(PROTOCOL_ERROR);
                } else {
                    ch.received_eof = true;
                }
            }
            Msg::ChannelClose { .. } => self.receive_close(pos),
            Msg::ChannelRequest {
                want_reply,
                request,
                ..
            } => {
                if ch.closing {
                    return;
                }
                if is_notice(&request) {
                    self.channel_notice(pos, want_reply, *request);
                } else {
                    self.queue_channel_request(pos, want_reply, *request);
                }
            }
            Msg::ChannelSuccess { .. } => self.receive_request_reply(pos, true),
            Msg::ChannelFailure { .. } => self.receive_request_reply(pos, false),
            _ => self.disconnect(PROTOCOL_ERROR),
        }
    }

    /// RFC 4254 sections 5.4, 6.7-6.10: a notification request. The
    /// request notice comes before any terminal notice it gives.
    #[inline(never)]
    fn channel_notice(&mut self, pos: usize, want_reply: bool, request: ChanReq<B>) {
        if want_reply {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        let Some(ch) = self.channels.get(pos) else {
            return;
        };
        if !self.request_allowed(ch, &request) {
            return;
        }
        let id = ch.id;
        let signal = match &request {
            ChanReq::Signal { .. } => true,
            _ => false,
        };
        let skip = signal && !self.world.signals_supported();
        let _ = self.notices.push(Notice::Request {
            id,
            request: request.clone(),
        });
        if !skip {
            self.apply_request(pos, &request);
        }
    }

    /// RFC 4254 section 4 (`SshSpec.queueGlobal`).
    #[inline(never)]
    fn queue_global(&mut self, reply: bool, request: GlobalReq<B>) {
        let limit = self.settings.global_limit;
        if limit == 0 {
            if reply {
                let _ = self.ready.push(Ready::RequestFailure);
            }
            return;
        }
        if self.global_in.len() >= limit {
            return;
        }
        let shown = request.clone();
        let _ = self.global_in.push(PendingGlobal {
            want_reply: reply,
            request,
        });
        let _ = self.notices.push(Notice::Global(shown));
    }

    /// RFC 4254 sections 4-7 (`SshSpec.connectionMessage`).
    pub(crate) fn connection_message(&mut self, m: Msg<B, W::Num>) {
        match m {
            Msg::GlobalRequest {
                want_reply,
                request,
            } => self.queue_global(want_reply, *request),
            Msg::RequestSuccess { data } => self.receive_global_reply(true, data),
            Msg::RequestFailure => self.receive_global_reply(false, B::empty()),
            Msg::ChannelOpen {
                sender,
                window,
                max_packet,
                kind,
            } => self.receive_open(sender, window, max_packet, *kind),
            Msg::ChannelOpenConfirmation {
                recipient,
                sender,
                window,
                max_packet,
                data,
            } => self.receive_confirmation(recipient, sender, window, max_packet, data),
            Msg::ChannelOpenFailure {
                recipient, reason, ..
            } => self.receive_open_failure(recipient, reason),
            m => {
                let recipient = match &m {
                    Msg::ChannelWindowAdjust { recipient, .. } => Some(*recipient),
                    Msg::ChannelData { recipient, .. } => Some(*recipient),
                    Msg::ChannelExtendedData { recipient, .. } => Some(*recipient),
                    Msg::ChannelEof { recipient } => Some(*recipient),
                    Msg::ChannelClose { recipient } => Some(*recipient),
                    Msg::ChannelRequest { recipient, .. } => Some(*recipient),
                    Msg::ChannelSuccess { recipient } => Some(*recipient),
                    Msg::ChannelFailure { recipient } => Some(*recipient),
                    _ => None,
                };
                let pos = match recipient {
                    Some(id) => self.find_channel(id),
                    None => None,
                };
                match pos {
                    Some(pos) => self.receive_channel(pos, m),
                    None => self.disconnect(PROTOCOL_ERROR),
                }
            }
        }
    }
}
