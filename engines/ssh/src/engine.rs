//! The engine's state (`SshSpec.State`) and the transport layer of RFC
//! 4253: identification, key exchange, the send and receive gates, packet
//! stamping and failure.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::names;
use crate::ring::{Ordered, Ring, Slab};
use crate::types::{
    ChanReq, ChanType, GlobalReq, Ident, KexInit, Method, Msg, Negotiated, Notice, Packet,
    TransportOutput,
};
use crate::world::{Accounts, Bytes, Field, Forward, Group, World};

/// RFC 4253 section 11.1 reason codes the engine uses.
pub const PROTOCOL_ERROR: u32 = 2;
pub const KEY_EXCHANGE_FAILED: u32 = 3;
pub const SERVICE_NOT_AVAILABLE: u32 = 7;
pub const VERSION_NOT_SUPPORTED: u32 = 8;
pub const CONNECTION_LOST: u32 = 10;
pub const NO_MORE_AUTH_METHODS: u32 = 14;

/// RFC 4253 section 9: rekey after a gigabyte or an hour.
pub const REKEY_BYTES: u64 = 1_073_741_824;
pub const REKEY_MILLISECONDS: u64 = 3_600_000;

/// RFC 4251 section 9.3.2: "rekeying SHOULD happen after 2**28 packets at
/// the very most" (`SshSpec.rekeyPackets`).
pub const REKEY_PACKETS: u64 = 268_435_456;

/// RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the sequence
/// numbers" (`SshSpec.packetLimit`). The packets one set of sending keys may
/// stamp: the next one would repeat a sequence number under them.
pub const PACKET_LIMIT: u64 = 4_294_967_296;

/// The engine's numeric configuration: the spec `Config`'s numbers.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    pub auth_timeout: u64,
    pub max_failures: u64,
    pub receive_window: u32,
    pub receive_max_packet: u32,
    pub inbox_limit: usize,
    pub notice_limit: usize,
    pub transport_limit: usize,
    pub output_limit: usize,
    pub ready_limit: usize,
    pub global_limit: usize,
    pub request_limit: usize,
    /// RFC 4254 section 5.1 (`Config.channelLimit`): channels and pending
    /// opens held at once.
    pub channel_limit: usize,
    /// RFC 4254 sections 5.2, 6.6 (`Config.bufferLimit`): received data
    /// segments held per channel.
    pub buffer_limit: usize,
}

/// The largest limit `Settings` may give any table: 2^20 entries. Every
/// table is allocated at setup with one slot per entry. With entries under
/// 2 KiB (the engine's items are under 200 bytes for a handle-sized `B`),
/// each table stays within `isize::MAX` bytes even on a 32-bit target, so
/// allocating it cannot overflow. This is the spec's documented maximum
/// (`SshSpec.Config.TableBounds`, part of `Config.Valid`), so `Ssh::new`
/// refuses exactly the settings the spec rules out.
pub const LIMIT_MAX: usize = 1048576;

impl Settings {
    /// Whether every table limit is at most `LIMIT_MAX`.
    pub const fn addressable(&self) -> bool {
        (self.inbox_limit <= LIMIT_MAX)
            & (self.notice_limit <= LIMIT_MAX)
            & (self.transport_limit <= LIMIT_MAX)
            & (self.output_limit <= LIMIT_MAX)
            & (self.ready_limit <= LIMIT_MAX)
            & (self.global_limit <= LIMIT_MAX)
            & (self.request_limit <= LIMIT_MAX)
            & (self.channel_limit <= LIMIT_MAX)
            & (self.buffer_limit <= LIMIT_MAX)
    }
}

/// RFC 4253 sections 7.1-7.3, 8-9: the exchange in progress.
pub struct Exchange<B, N, M> {
    pub own: KexInit<B>,
    pub own_sent: bool,
    pub peer: Option<Box<KexInit<B>>>,
    pub peer_payload: B,
    pub negotiated: Option<Negotiated<B>>,
    pub skip_next: bool,
    pub material: Option<M>,
    pub reply_sent: bool,
    pub pending_dh: Option<N>,
    pub sent_newkeys: bool,
    pub received_newkeys: bool,
}

/// RFC 4252 section 5: the authentication of one user and service.
pub struct Authentication<B> {
    pub user: B,
    pub service: B,
    pub completed: Vec<Method>,
    pub busy: bool,
    pub continuation: bool,
    pub accepted: bool,
    pub failures: u64,
}

/// RFC 4254 sections 4, 5.4: a request awaiting its reply.
pub struct PendingGlobal<B> {
    pub want_reply: bool,
    pub request: Box<GlobalReq<B>>,
}

/// RFC 4254 sections 5.1, 5.4: a channel request awaiting its reply.
pub struct PendingRequest<B> {
    pub want_reply: bool,
    pub request: Box<ChanReq<B>>,
}

/// RFC 4254 sections 5.2, 6.6: received data not yet read, with its
/// extended data type.
pub struct Segment<B> {
    pub code: Option<u32>,
    pub bytes: B,
}

/// RFC 4254 sections 5.1-5.4, 6 (`SshSpec.Channel`). Windows are within
/// `0 ..= 2^32 - 1`. The hot fields (numbers, windows, flags) come first.
pub struct Channel<B> {
    pub id: u32,
    pub peer: u32,
    pub send_window: u32,
    pub receive_window: u32,
    pub peer_max: u32,
    pub own_max: u32,
    pub local_session: bool,
    pub confirmed: bool,
    pub sent_eof: bool,
    pub received_eof: bool,
    pub sent_close: bool,
    pub received_close: bool,
    pub closing: bool,
    pub eof_delivered: bool,
    pub started: bool,
    pub x11_used: bool,
    pub exit_reported: bool,
    pub local_flow: bool,
    pub x11: Option<bool>,
    pub buffered: Ring<Segment<B>>,
    pub kind: Box<ChanType<B>>,
    /// `State.requestsIn` and `State.requestsOut` at this channel's number.
    pub requests_in: Ring<PendingRequest<B>>,
    pub requests_out: Ring<PendingRequest<B>>,
}

/// A retired channel's storage, emptied and kept for the next channel, so
/// opening a channel allocates nothing once that many channels have been
/// retired.
pub struct Spare<B> {
    pub buffered: Ring<Segment<B>>,
    pub requests_in: Ring<PendingRequest<B>>,
    pub requests_out: Ring<PendingRequest<B>>,
}

/// RFC 4254 sections 5.1, 7.2: an open in either direction.
pub struct Opening<B> {
    pub id: u32,
    pub peer: Option<u32>,
    pub window: u32,
    pub max_packet: u32,
    pub kind: Box<ChanType<B>>,
    pub sent: bool,
}

/// RFC 4253 sections 7.1, 7.3: a received service packet and whether
/// service traffic was legal when it arrived.
pub struct Inbound<B, N> {
    pub message: Msg<B, N>,
    pub payload: B,
    pub sequence: u32,
    pub service_allowed: bool,
}

/// One SSH server connection (`SshSpec.State`), with the world's services
/// `W` and account store `A`.
pub struct Ssh<B, W: World<B>, A> {
    pub closed: bool,
    pub identification_sent: bool,
    pub send_sequence: u32,
    pub receive_sequence: u32,
    pub unaccounted: Option<u64>,
    pub send_epoch: u64,
    pub receive_epoch: u64,
    pub transmitted: u64,
    /// RFC 4251 section 9.3.3: the packets stamped under the current sending
    /// keys, at most `PACKET_LIMIT`.
    pub sent_under_keys: u64,
    pub now: u64,
    pub key_since: u64,
    pub random_index: u64,
    pub output: Ring<TransportOutput<B, W::Num, W::Material>>,
    pub ready: Ring<Msg<B, W::Num>>,
    pub transport_ready: Ring<Msg<B, W::Num>>,
    pub inbox: Ring<Inbound<B, W::Num>>,
    pub notices: Ring<Notice<B>>,
    pub channels: Slab<Channel<B>>,
    pub send_material: Option<W::Material>,
    pub receive_material: Option<W::Material>,
    pub exchange: Option<Box<Exchange<B, W::Num, W::Material>>>,
    pub session_id: Option<B>,
    pub peer_identification: Option<Ident<B>>,
    pub service: Option<B>,
    pub auth: Authentication<B>,
    pub openings: Slab<Opening<B>>,
    pub local_forwards: Ordered<Forward<B>>,
    pub remote_forwards: Ordered<Forward<B>>,
    pub global_in: Ring<PendingGlobal<B>>,
    pub global_out: Ring<PendingGlobal<B>>,
    /// Storage of retired channels. Each `Spare` is either here or in a
    /// live channel, and no more than `channel_limit` channels are ever
    /// live at once, so this never holds more than `channel_limit`.
    pub spare: Ring<Spare<B>>,
    pub settings: Settings,
    pub world: W,
    pub accounts: A,
}

/// The effects of a sent message, read before the message moves into the
/// output (`SshSpec.sentEffects` reads only these parts of it).
pub enum Sent<B> {
    Nothing,
    Kexinit,
    KexdhReply,
    Newkeys,
    UserauthSuccess,
    UserauthFailure {
        partial_success: bool,
    },
    UserauthPause,
    Disconnect {
        reason: u32,
    },
    GlobalRequest {
        want_reply: bool,
        request: Box<GlobalReq<B>>,
    },
    ChannelRequest {
        peer: u32,
        want_reply: bool,
        request: Box<ChanReq<B>>,
    },
    ChannelClose {
        peer: u32,
    },
    ChannelOpen {
        id: u32,
    },
    ChannelOpenConfirmation {
        peer: u32,
        id: u32,
    },
}

/// A copy of an optional value (`Option::clone`, written out: Aeneas's
/// library has no definition for it).
pub fn cloned<M: Clone>(o: &Option<M>) -> Option<M> {
    let Some(m) = o else {
        return None;
    };
    Some(m.clone())
}

/// Whether `o` is `Some(v)` (`Option`'s `==`, written out).
pub fn holds_u32(o: Option<u32>, v: u32) -> bool {
    match o {
        Some(x) => x == v,
        None => false,
    }
}

/// Whether `o` is `Some(v)`.
pub fn holds_u64(o: Option<u64>, v: u64) -> bool {
    match o {
        Some(x) => x == v,
        None => false,
    }
}

/// RFC 4253 section 8: the server's KEXDH_REPLY and what it commits.
pub struct DhReply<B, N, M> {
    pub host_key: B,
    pub f: N,
    pub signature: B,
    pub session_id: B,
    pub material: M,
}

/// What `sentEffects` will need of `m`.
pub fn sent_of<B: Clone, N>(m: &Msg<B, N>) -> Sent<B> {
    match m {
        Msg::Kexinit(_) => Sent::Kexinit,
        Msg::KexdhReply { .. } => Sent::KexdhReply,
        Msg::Newkeys => Sent::Newkeys,
        Msg::UserauthSuccess => Sent::UserauthSuccess,
        Msg::UserauthFailure {
            partial_success, ..
        } => Sent::UserauthFailure {
            partial_success: *partial_success,
        },
        Msg::UserauthFailureMethods {
            partial_success, ..
        } => Sent::UserauthFailure {
            partial_success: *partial_success,
        },
        Msg::UserauthPkOk { .. } => Sent::UserauthPause,
        Msg::UserauthPasswdChangereq { .. } => Sent::UserauthPause,
        Msg::Disconnect { reason, .. } => Sent::Disconnect { reason: *reason },
        Msg::GlobalRequest {
            want_reply,
            request,
        } => Sent::GlobalRequest {
            want_reply: *want_reply,
            request: request.clone(),
        },
        Msg::ChannelRequest {
            recipient,
            want_reply,
            request,
        } => Sent::ChannelRequest {
            peer: *recipient,
            want_reply: *want_reply,
            request: request.clone(),
        },
        Msg::ChannelClose { recipient } => Sent::ChannelClose { peer: *recipient },
        Msg::ChannelOpen { sender, .. } => Sent::ChannelOpen { id: *sender },
        Msg::ChannelOpenConfirmation {
            recipient, sender, ..
        } => Sent::ChannelOpenConfirmation {
            peer: *recipient,
            id: *sender,
        },
        _ => Sent::Nothing,
    }
}

/// RFC 4253 section 7.1: the first name of `client` that `server` also
/// lists (`Ssh.chooseFirst`), among the client names `keep` admits.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Admit {
    Any,
    /// `Ssh.rfc4253KeyAlgs`.
    HostKey,
    /// `Ssh.dhGroupOf` is some.
    Dh,
}

fn admits(keep: Admit, label: &[u8]) -> bool {
    match keep {
        Admit::Any => true,
        Admit::HostKey => names::is_rfc4253_key(label),
        Admit::Dh => names::is_dh_kex(label),
    }
}

/// Whether `list` holds a name equal to `name`.
pub fn contains<B: AsRef<[u8]>>(list: &[B], label: &[u8]) -> bool {
    let mut pos = 0;
    while pos < list.len() {
        if list[pos].as_ref() == label {
            return true;
        }
        pos += 1;
    }
    false
}

/// The place in `client` of the first admitted name `server` lists.
pub fn choose<B: AsRef<[u8]>>(client: &[B], server: &[B], keep: Admit) -> Option<usize> {
    let mut pos = 0;
    while pos < client.len() {
        let label = client[pos].as_ref();
        if admits(keep, label) {
            if contains(server, label) {
                return Some(pos);
            }
        }
        pos += 1;
    }
    None
}

fn chosen<B: Clone>(list: &[B], pos: Option<usize>) -> Option<B> {
    match pos {
        Some(pos) => match list.get(pos) {
            Some(label) => Some(label.clone()),
            None => None,
        },
        None => None,
    }
}

/// RFC 4253 section 7.1 (`SshSpec.negotiate`): the client's first choice in
/// each category that the server also offers; none if a category has none.
pub fn negotiate<B: Clone + AsRef<[u8]>>(c: &KexInit<B>, s: &KexInit<B>) -> Option<Negotiated<B>> {
    let Some(host_key) = chosen(
        &c.host_key,
        choose(&c.host_key, &s.host_key, Admit::HostKey),
    ) else {
        return None;
    };
    let Some(kex) = chosen(&c.kex, choose(&c.kex, &s.kex, Admit::Dh)) else {
        return None;
    };
    let Some(enc_c2s) = chosen(&c.enc_c2s, choose(&c.enc_c2s, &s.enc_c2s, Admit::Any)) else {
        return None;
    };
    let Some(enc_s2c) = chosen(&c.enc_s2c, choose(&c.enc_s2c, &s.enc_s2c, Admit::Any)) else {
        return None;
    };
    let Some(mac_c2s) = chosen(&c.mac_c2s, choose(&c.mac_c2s, &s.mac_c2s, Admit::Any)) else {
        return None;
    };
    let Some(mac_s2c) = chosen(&c.mac_s2c, choose(&c.mac_s2c, &s.mac_s2c, Admit::Any)) else {
        return None;
    };
    let Some(comp_c2s) = chosen(&c.comp_c2s, choose(&c.comp_c2s, &s.comp_c2s, Admit::Any)) else {
        return None;
    };
    let Some(comp_s2c) = chosen(&c.comp_s2c, choose(&c.comp_s2c, &s.comp_s2c, Admit::Any)) else {
        return None;
    };
    Some(Negotiated {
        kex,
        host_key,
        enc_c2s,
        enc_s2c,
        mac_c2s,
        mac_s2c,
        comp_c2s,
        comp_s2c,
    })
}

/// RFC 4253 sections 7 and 7.1 (`SshSpec.wrongGuess`, for a negotiation
/// that succeeded): the client `c` guessed, and its preferred kex or host
/// key algorithm is not the server's (`s`) preferred one.
pub fn wrong_guess<B: AsRef<[u8]>>(c: &KexInit<B>, s: &KexInit<B>) -> bool {
    if !c.first_kex_follows {
        return false;
    }
    if !same_first(&c.kex, &s.kex) {
        return true;
    }
    !same_first(&c.host_key, &s.host_key)
}

/// Whether two name-lists start with the same name (`a.head? = b.head?`).
fn same_first<B: AsRef<[u8]>>(a: &[B], b: &[B]) -> bool {
    match (a.get(0), b.get(0)) {
        (Some(x), Some(y)) => x.as_ref() == y.as_ref(),
        (None, None) => true,
        _ => false,
    }
}

/// RFC 4253 section 8 (`SshSpec.groupPrime`): group 1 for
/// "diffie-hellman-group1-sha1", group 14 otherwise.
fn group_of(kex: &[u8]) -> Group {
    if names::is_group1(kex) {
        Group::One
    } else {
        Group::Fourteen
    }
}

impl<B: Bytes, W: World<B>, A: Accounts<B>> Ssh<B, W, A> {
    /// RFC 4253 sections 4.2, 6.4 (`SshSpec.initial`): nothing sent or
    /// received, no keys. Refuses settings the spec's `Config.Valid` rules
    /// out: a zero limit, or room for fewer replies than a channel close
    /// can owe, or any limit past `LIMIT_MAX` (`Config.TableBounds`).
    pub fn new(settings: Settings, services: W, store: A) -> Option<Self> {
        if settings.inbox_limit == 0 {
            return None;
        }
        if settings.notice_limit == 0 {
            return None;
        }
        if settings.transport_limit == 0 {
            return None;
        }
        if settings.output_limit == 0 {
            return None;
        }
        if settings.request_limit >= settings.ready_limit {
            return None;
        }
        if settings.channel_limit == 0 {
            return None;
        }
        if settings.buffer_limit == 0 {
            return None;
        }
        // Each table is allocated now, one slot per entry; a limit past
        // `LIMIT_MAX` could not be laid out in memory.
        if !settings.addressable() {
            return None;
        }
        // The reachable bounds of `SshSpec.Memory`: output and notices keep
        // two places for failure, the transport queue three for the
        // exchange.
        let output = settings.output_limit.saturating_add(2);
        let notices = settings.notice_limit.saturating_add(2);
        let transport = settings.transport_limit.saturating_add(3);
        Some(Self {
            closed: false,
            identification_sent: false,
            send_sequence: 0,
            receive_sequence: 0,
            unaccounted: None,
            send_epoch: 0,
            receive_epoch: 0,
            transmitted: 0,
            sent_under_keys: 0,
            now: 0,
            key_since: 0,
            random_index: 0,
            output: Ring::new(output),
            ready: Ring::new(settings.ready_limit),
            transport_ready: Ring::new(transport),
            inbox: Ring::new(settings.inbox_limit),
            notices: Ring::new(notices),
            channels: Slab::new(settings.channel_limit),
            send_material: None,
            receive_material: None,
            exchange: None,
            session_id: None,
            peer_identification: None,
            service: None,
            auth: Authentication {
                user: B::empty(),
                service: B::empty(),
                completed: Vec::new(),
                busy: false,
                continuation: false,
                accepted: false,
                failures: 0,
            },
            openings: Slab::new(settings.channel_limit),
            local_forwards: Ordered::new(0),
            remote_forwards: Ordered::new(0),
            global_in: Ring::new(settings.global_limit),
            global_out: Ring::new(settings.global_limit),
            spare: Ring::new(settings.channel_limit),
            settings,
            world: services,
            accounts: store,
        })
    }

    /// RFC 4253 section 11.1 (`SshSpec.stop`): cease processing, keep what
    /// was committed, close the stream.
    #[inline(never)]
    pub(crate) fn stop(&mut self, reason: u32) {
        self.closed = true;
        self.inbox.clear();
        self.ready.clear();
        self.transport_ready.clear();
        let _ = self.output.push(TransportOutput::Close);
        let _ = self.notices.push(Notice::Disconnected { reason });
    }

    /// RFC 4253 sections 6.4, 7.3 (`SshSpec.emit`): stamp a packet with the
    /// current outgoing sequence, epoch and keys. The sequence wraps after
    /// 2^32 packets; callers stamp only while `sent_under_keys` is below
    /// `PACKET_LIMIT`, so no sequence repeats under one set of keys.
    pub(crate) fn emit(&mut self, message: Msg<B, W::Num>) {
        let packet = Packet {
            message,
            sequence: self.send_sequence,
            epoch: self.send_epoch,
            material: self.material_copy(&self.send_material),
        };
        self.send_sequence = self.send_sequence.wrapping_add(1);
        self.sent_under_keys += 1;
        self.unaccounted = Some(self.send_epoch);
        let _ = self.output.push(TransportOutput::Packet(packet));
    }

    /// RFC 4251 section 9.3.3 (`SshSpec.keysSpent`): only the last sequence
    /// number under the current sending keys is left, and it is kept for
    /// the DISCONNECT.
    pub(crate) fn keys_spent(&self) -> bool {
        self.sent_under_keys >= PACKET_LIMIT - 1
    }

    /// RFC 4253 sections 10, 11.1 (`SshSpec.disconnect`). The farewell is
    /// stamped only while a sequence number is left under the current keys
    /// (RFC 4251 section 9.3.3).
    #[inline(never)]
    pub(crate) fn disconnect(&mut self, reason: u32) {
        if self.identification_sent && self.sent_under_keys < PACKET_LIMIT {
            self.emit(Msg::Disconnect {
                reason,
                description: B::empty(),
                lang: B::empty(),
            });
        }
        self.stop(reason);
    }

    /// RFC 4253 section 7.1 (`SshSpec.freshOffer`).
    fn fresh_offer(&self) -> KexInit<B> {
        let mut offer = self.world.offer(self.send_epoch);
        offer.cookie = self.world.cookie(self.random_index);
        offer.first_kex_follows = false;
        offer.reserved = 0;
        offer
    }

    /// RFC 4253 sections 7.1, 9 (`SshSpec.beginExchange`).
    #[inline(never)]
    pub(crate) fn begin_exchange(&mut self) {
        let offer = self.fresh_offer();
        let sent = offer.clone();
        self.exchange = Some(Box::new(Exchange {
            own: offer,
            own_sent: false,
            peer: None,
            peer_payload: B::empty(),
            negotiated: None,
            skip_next: false,
            material: None,
            reply_sent: false,
            pending_dh: None,
            sent_newkeys: false,
            received_newkeys: false,
        }));
        self.random_index += 1;
        let _ = self.transport_ready.push(Msg::Kexinit(Box::new(sent)));
    }

    /// RFC 4253 section 9, RFC 4251 section 9.3.2 (`SshSpec.rekeyDue`).
    pub(crate) fn rekey_due(&self) -> bool {
        if self.send_material.is_none() {
            return false;
        }
        if self.transmitted >= REKEY_BYTES {
            return true;
        }
        if self.sent_under_keys >= REKEY_PACKETS {
            return true;
        }
        let since = if self.now >= self.key_since {
            self.now - self.key_since
        } else {
            0
        };
        since >= REKEY_MILLISECONDS
    }

    /// RFC 4253 sections 7.1, 7.3, 9 (`SshSpec.maySendService`).
    pub(crate) fn may_send_service(&self) -> bool {
        if self.send_material.is_none() {
            return false;
        }
        match &self.exchange {
            None => true,
            Some(x) => !x.own_sent || x.sent_newkeys,
        }
    }

    /// RFC 4253 section 7.1 (`SshSpec.mayReceiveService`).
    pub(crate) fn may_receive_service(&self) -> bool {
        if self.receive_material.is_none() {
            return false;
        }
        match &self.exchange {
            None => true,
            Some(x) => x.peer.is_none() || x.received_newkeys,
        }
    }

    /// RFC 4253 sections 7.1, 9 (`SshSpec.receiveKexinit`).
    #[inline(never)]
    pub(crate) fn receive_kexinit(&mut self, k: Box<KexInit<B>>, payload: B) {
        if self.exchange.is_none() {
            self.begin_exchange();
        }
        let outcome = match &self.exchange {
            None => Err(KEY_EXCHANGE_FAILED),
            Some(x) => {
                if x.peer.is_some() {
                    Err(PROTOCOL_ERROR)
                } else {
                    match negotiate(&k, &x.own) {
                        None => Err(KEY_EXCHANGE_FAILED),
                        Some(n) => Ok(n),
                    }
                }
            }
        };
        match outcome {
            Err(reason) => self.disconnect(reason),
            Ok(n) => self.accept_kexinit(k, payload, n),
        }
    }

    fn accept_kexinit(&mut self, k: Box<KexInit<B>>, payload: B, n: Negotiated<B>) {
        if let Some(x) = &mut self.exchange {
            let skip = wrong_guess(&k, &x.own);
            x.peer = Some(k);
            x.peer_payload = payload;
            x.negotiated = Some(n);
            x.skip_next = skip;
        }
    }

    /// RFC 4253 section 8 (`SshSpec.receiveDh`).
    #[inline(never)]
    pub(crate) fn receive_dh(&mut self, e: W::Num) {
        let ready = match &self.exchange {
            None => Err(()),
            Some(x) => match &x.negotiated {
                None => Err(()),
                Some(_) => {
                    if x.material.is_some() || x.peer.is_none() || x.pending_dh.is_some() {
                        Err(())
                    } else {
                        Ok(x.own_sent)
                    }
                }
            },
        };
        match ready {
            Err(()) => self.disconnect(PROTOCOL_ERROR),
            Ok(false) => {
                if let Some(x) = &mut self.exchange {
                    x.pending_dh = Some(e);
                }
            }
            Ok(true) => self.answer_dh(e),
        }
    }

    /// RFC 4253 section 8, steps 2-3: the server's reply once its KEXINIT
    /// is sent. Rejects e or f outside [1, p-1].
    #[inline(never)]
    fn answer_dh(&mut self, e: W::Num) {
        match self.dh_reply(e) {
            Err(reason) => self.disconnect(reason),
            Ok(reply) => {
                self.session_id = Some(reply.session_id);
                self.random_index += 1;
                if let Some(x) = &mut self.exchange {
                    x.material = Some(reply.material);
                }
                let _ = self.transport_ready.push(Msg::KexdhReply {
                    host_key: reply.host_key,
                    f: reply.f,
                    signature: reply.signature,
                });
                let _ = self.transport_ready.push(Msg::Newkeys);
            }
        }
    }

    /// The reply's values, or the reason the exchange fails.
    fn dh_reply(&self, e: W::Num) -> Result<DhReply<B, W::Num, W::Material>, u32> {
        let Some(peer_ident) = &self.peer_identification else {
            return Err(PROTOCOL_ERROR);
        };
        let Some(x) = &self.exchange else {
            return Err(PROTOCOL_ERROR);
        };
        let Some(n) = &x.negotiated else {
            return Err(PROTOCOL_ERROR);
        };
        let group = group_of(n.kex.as_ref());
        // RFC 4253 section 8: the peer's e is checked before any
        // exponentiation (`SshSpec.receiveDh`).
        if !self.world.dh_in_range(group, &e) {
            return Err(KEY_EXCHANGE_FAILED);
        }
        let f = self.world.dh_public(group, self.random_index);
        if !self.world.dh_in_range(group, &f) {
            return Err(KEY_EXCHANGE_FAILED);
        }
        let k = self.world.dh_shared(group, self.random_index, &e);
        let host = self.world.host_key(self.send_epoch, &n.host_key);
        let fields = [
            Field::Str(self.world.ident_body(peer_ident)),
            Field::Str(self.world.ident_body(&self.world.identification())),
            Field::Str(x.peer_payload.clone()),
            Field::Str(self.world.kex_payload(&x.own)),
            Field::Str(host.clone()),
            Field::Mpint(e),
            Field::Mpint(self.world.clone_num(&f)),
            Field::Mpint(self.world.clone_num(&k)),
        ];
        let h = self.world.hash(&fields);
        let sid = self.session_or(&h);
        let material = self.world.material(n, &k, &h, &sid);
        let signature = self.world.sign(&n.host_key, &host, &h);
        Ok(DhReply {
            host_key: host,
            f,
            signature,
            session_id: sid,
            material,
        })
    }

    /// A second handle to the exchange's derived material.
    fn exchange_material(&self) -> Option<W::Material> {
        let Some(x) = &self.exchange else {
            return None;
        };
        self.material_copy(&x.material)
    }

    /// A second handle to an optional material.
    fn material_copy(&self, m: &Option<W::Material>) -> Option<W::Material> {
        let Some(m) = m else {
            return None;
        };
        Some(self.world.clone_material(m))
    }

    /// RFC 4253 section 7.2: the session identifier, the first exchange's
    /// hash (`s.sessionId.getD h`).
    fn session_or(&self, h: &B) -> B {
        let Some(sid) = &self.session_id else {
            return h.clone();
        };
        sid.clone()
    }

    /// RFC 4253 sections 7.3, 9 (`SshSpec.finishExchange`).
    pub(crate) fn finish_exchange(&mut self) {
        let done = match &self.exchange {
            Some(x) => x.sent_newkeys && x.received_newkeys,
            None => false,
        };
        if done {
            self.exchange = None;
        }
    }

    /// RFC 4253 section 7.3 (`SshSpec.receiveNewkeys`).
    pub(crate) fn receive_newkeys(&mut self) {
        let keys = match &self.exchange {
            None => None,
            Some(x) => {
                if x.received_newkeys || !x.reply_sent {
                    None
                } else {
                    self.material_copy(&x.material)
                }
            }
        };
        let Some(keys) = keys else {
            self.disconnect(PROTOCOL_ERROR);
            return;
        };
        self.receive_epoch += 1;
        self.receive_material = Some(keys);
        if let Some(x) = &mut self.exchange {
            x.received_newkeys = true;
        }
        self.finish_exchange();
    }

    /// RFC 4253 sections 6.4, 7.1, 11 (`SshSpec.receive`): every packet
    /// advances the receive sequence; the discarded guess does nothing more.
    pub(crate) fn receive(&mut self, message: Msg<B, W::Num>, payload: B) {
        let sequence = self.receive_sequence;
        self.receive_sequence = self.receive_sequence.wrapping_add(1);
        if let Some(x) = &mut self.exchange {
            if x.skip_next {
                x.skip_next = false;
                return;
            }
        }
        self.receive_message(message, payload, sequence);
    }

    fn receive_message(&mut self, message: Msg<B, W::Num>, payload: B, sequence: u32) {
        match message {
            Msg::Disconnect { reason, .. } => self.stop(reason),
            Msg::Ignore { .. } => {}
            Msg::Unimplemented { .. } => {}
            Msg::Debug { always, text, .. } => {
                if always {
                    let text = self.world.filter_display(&text);
                    let _ = self.notices.push(Notice::Display { text });
                }
            }
            Msg::Kexinit(k) => self.receive_kexinit(k, payload),
            Msg::KexdhInit { e } => self.receive_dh(e),
            Msg::Newkeys => self.receive_newkeys(),
            message => self.queue_inbound(message, payload, sequence),
        }
    }

    /// RFC 4253 sections 7.1, 7.3 (`SshSpec.receive`): a service message
    /// waits in the inbox, marked with whether service traffic was allowed
    /// when it arrived.
    fn queue_inbound(&mut self, message: Msg<B, W::Num>, payload: B, sequence: u32) {
        let service_allowed = self.may_receive_service();
        let _ = self.inbox.push(crate::engine::Inbound {
            message,
            payload,
            sequence,
            service_allowed,
        });
    }

    /// RFC 4253 section 7.3 and RFC 4252 section 5.3 (`SshSpec.sentEffects`):
    /// the state changes of a message just stamped.
    pub(crate) fn sent_effects(&mut self, sent: Sent<B>) {
        match sent {
            Sent::Nothing => {}
            Sent::Kexinit => {
                let pending = match &mut self.exchange {
                    Some(x) => {
                        x.own_sent = true;
                        x.pending_dh.take()
                    }
                    None => None,
                };
                if let Some(e) = pending {
                    self.receive_dh(e);
                }
            }
            Sent::KexdhReply => {
                if let Some(x) = &mut self.exchange {
                    x.reply_sent = true;
                }
            }
            Sent::Newkeys => self.sent_newkeys(),
            Sent::UserauthSuccess => {
                self.auth.busy = false;
                self.auth.accepted = true;
                self.auth.continuation = false;
                let _ = self.notices.push(Notice::Authenticated {
                    user: self.auth.user.clone(),
                    service: self.auth.service.clone(),
                });
            }
            Sent::UserauthFailure { partial_success } => {
                self.auth.busy = false;
                self.auth.continuation = false;
                if !partial_success {
                    self.auth.failures += 1;
                }
                if self.auth.failures > self.settings.max_failures {
                    self.disconnect(NO_MORE_AUTH_METHODS);
                }
            }
            Sent::UserauthPause => self.auth.busy = false,
            Sent::Disconnect { reason } => self.stop(reason),
            Sent::GlobalRequest {
                want_reply,
                request,
            } => self.sent_global(want_reply, request),
            Sent::ChannelRequest {
                peer,
                want_reply,
                request,
            } => self.sent_channel_request(peer, want_reply, request),
            Sent::ChannelClose { peer } => {
                let pos = self.live_by_peer(peer);
                if let Some(ch) = self.channel_at(pos) {
                    ch.sent_close = true;
                }
            }
            Sent::ChannelOpen { id } => self.mark_open_sent(id),
            Sent::ChannelOpenConfirmation { peer, id } => {
                let pos = self.find_channel(id);
                let mut confirmed = false;
                if let Some(ch) = self.channel_at(pos) {
                    if ch.peer == peer {
                        ch.confirmed = true;
                        confirmed = true;
                    }
                }
                if confirmed {
                    let _ = self.notices.push(Notice::Opened { id });
                }
            }
        }
    }

    /// RFC 4253 section 7.3: our NEWKEYS switches the sending keys.
    fn sent_newkeys(&mut self) {
        let Some(x) = &mut self.exchange else {
            return;
        };
        x.sent_newkeys = true;
        let material = self.exchange_material();
        self.send_epoch += 1;
        self.send_material = material;
        self.key_since = self.now;
        self.transmitted = 0;
        self.sent_under_keys = 0;
        self.finish_exchange();
    }

    /// RFC 4254 sections 4, 7.1: a sent global request.
    fn sent_global(&mut self, want_reply: bool, request: Box<GlobalReq<B>>) {
        let forward = match &*request {
            GlobalReq::TcpipForward { addr, port } => Some(Forward {
                address: addr.clone(),
                port: *port,
            }),
            _ => None,
        };
        if want_reply {
            let _ = self.global_out.push(crate::engine::PendingGlobal {
                want_reply,
                request,
            });
        }
        if let Some(forward) = forward {
            self.remote_forwards.push(forward);
        }
    }

    /// RFC 4254 sections 5.4, 6.3: a sent channel request.
    fn sent_channel_request(&mut self, peer: u32, want_reply: bool, request: Box<ChanReq<B>>) {
        let pos = self.live_by_peer(peer);
        let x11 = match &*request {
            ChanReq::X11Req { single, .. } => Some(*single),
            _ => None,
        };
        if let Some(ch) = self.channel_at(pos) {
            if want_reply {
                ch.requests_out.push_growing(PendingRequest {
                    want_reply,
                    request,
                });
            }
            if let Some(single) = x11 {
                ch.x11 = Some(single);
                ch.x11_used = false;
            }
        }
    }

    /// RFC 4253 sections 7.1, 7.3, 9 (`SshSpec.flushTransport`): send the
    /// oldest transport message.
    pub(crate) fn flush_transport(&mut self) {
        let Some(m) = self.transport_ready.pop() else {
            return;
        };
        let sent = sent_of(&m);
        self.emit(m);
        self.sent_effects(sent);
    }

    /// RFC 4253 sections 7.1, 7.3 (`SshSpec.flushService`).
    pub(crate) fn flush_service(&mut self) {
        let Some(m) = self.ready.pop() else {
            return;
        };
        let sent = sent_of(&m);
        self.emit(m);
        self.sent_effects(sent);
    }

    /// RFC 4253 section 7.1 (`SshSpec.transportSendAllowed`).
    pub(crate) fn transport_send_allowed(&self, number: u8) -> bool {
        match &self.exchange {
            Some(x) => {
                if x.own_sent && !x.sent_newkeys {
                    let kex = (1 <= number && number <= 4) | (20 <= number && number <= 49);
                    kex & (number != 20)
                } else {
                    true
                }
            }
            None => true,
        }
    }

    /// RFC 4253 section 9, RFC 4252 section 4 (`SshSpec.tick`).
    pub(crate) fn tick(&mut self, elapsed: u64) {
        self.now += elapsed;
        if self.active_is_none() && self.settings.auth_timeout <= self.now {
            self.disconnect(NO_MORE_AUTH_METHODS);
        } else if self.rekey_due() && self.exchange.is_none() {
            self.begin_exchange();
        }
    }

    /// RFC 4253 sections 6.4, 9 (`SshSpec.transmitted`).
    pub(crate) fn transmitted(&mut self, epoch: u64, bytes: u64) {
        self.unaccounted = None;
        if epoch == self.send_epoch {
            self.transmitted += bytes;
        }
        if self.rekey_due() && self.exchange.is_none() {
            self.begin_exchange();
        }
    }

    /// RFC 4253 section 10, RFC 4252 section 5.3 (`SshSpec.activeService`
    /// is none).
    pub(crate) fn active_is_none(&self) -> bool {
        if self.auth.accepted {
            return false;
        }
        match &self.service {
            None => true,
            Some(s) => names::is_userauth(s.as_ref()),
        }
    }

    /// `SshSpec.activeService`.
    pub(crate) fn active_service(&self) -> Option<B> {
        if self.auth.accepted {
            return Some(self.auth.service.clone());
        }
        match &self.service {
            None => None,
            Some(s) => {
                if names::is_userauth(s.as_ref()) {
                    None
                } else {
                    Some(s.clone())
                }
            }
        }
    }

    /// RFC 4254 section 4 (`SshSpec.connectionActive`).
    pub(crate) fn connection_active(&self) -> bool {
        if self.auth.accepted {
            return names::is_connection(self.auth.service.as_ref());
        }
        match &self.service {
            None => false,
            Some(s) => {
                if names::is_userauth(s.as_ref()) {
                    false
                } else {
                    names::is_connection(s.as_ref())
                }
            }
        }
    }

    /// The key of the channel numbered `id` (`SshSpec.channel`). A channel
    /// is held at its own number, so this is one index.
    pub(crate) fn find_channel(&self, id: u32) -> Option<usize> {
        let key = id as usize;
        match self.channels.get(key) {
            Some(_) => Some(key),
            None => None,
        }
    }

    /// The key of the first channel, in the order of opening, with peer
    /// number `peer` not closed both ways.
    pub(crate) fn live_by_peer(&self, peer: u32) -> Option<usize> {
        let mut pos = 0;
        while pos < self.channels.len() {
            if let Some(key) = self.channels.key_at(pos) {
                if let Some(ch) = self.channels.get(key) {
                    if ch.peer == peer && !(ch.sent_close && ch.received_close) {
                        return Some(key);
                    }
                }
            }
            pos += 1;
        }
        None
    }

    /// The channel at a key, to change.
    pub(crate) fn channel_at(&mut self, key: Option<usize>) -> Option<&mut Channel<B>> {
        match key {
            Some(key) => self.channels.get_mut(key),
            None => None,
        }
    }

    /// RFC 4254 section 5.1: our open was sent.
    fn mark_open_sent(&mut self, id: u32) {
        if let Some(o) = self.openings.get_mut(id as usize) {
            o.sent = true;
        }
    }
}
