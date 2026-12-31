//! The engine's state (`SshSpec.State`) and the transport layer of RFC
//! 4253: identification, key exchange, the send and receive gates, packet
//! stamping and failure.

use alloc::boxed::Box;
use alloc::vec::Vec;
use fictionet_core::Time;

use crate::names;
use crate::ring::{Ordered, Ring, Slab};
use crate::types::{
    AuthRequest, ChanReq, ChanType, GlobalReq, Ident, KexInit, Method, Msg, Negotiated, Notice,
    Packet, Ready, TransportOutput, number,
};
use crate::world::{Accounts, Bytes, Field, Forward, World};

fn deadline(start: Time, micros: u64) -> Option<Time> {
    match start.0.checked_add(micros) {
        Some(at) => Some(Time(at)),
        None => None,
    }
}

/// RFC 4253 section 11.1 reason codes the engine uses.
pub const PROTOCOL_ERROR: u32 = 2;
pub const KEY_EXCHANGE_FAILED: u32 = 3;
pub const SERVICE_NOT_AVAILABLE: u32 = 7;
pub const VERSION_NOT_SUPPORTED: u32 = 8;
pub const CONNECTION_LOST: u32 = 10;
pub const NO_MORE_AUTH_METHODS: u32 = 14;

/// RFC 4253 section 9: rekey after a gigabyte or an hour.
pub const REKEY_BYTES: u64 = 1_073_741_824;
const REKEY_MICROSECONDS: u64 = 3_600_000_000;

/// RFC 4251 section 9.3.2: "rekeying SHOULD happen after 2**28 packets at
/// the very most" (`SshSpec.rekeyPackets`).
pub const REKEY_PACKETS: u64 = 268_435_456;

/// RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the sequence
/// numbers" (`SshSpec.packetLimit`). The packets one set of sending keys may
/// stamp: the next one would repeat a sequence number under them.
pub const PACKET_LIMIT: u64 = 4_294_967_296;

/// RFC 4344 section 3.1: "rekey after receiving more than 2**31 packets"
/// under one set of receive keys (`SshSpec.rekeyReceived`).
pub const REKEY_RECEIVED: u32 = 2_147_483_648;

/// RFC 8308 section 2.3: SSH_MSG_EXT_INFO.
pub const EXT_INFO: u8 = 7;

/// Strict key exchange (draft-miller-sshm-strict-kex-01 section 3,
/// `SshSpec.Strict`): on when both first KEXINITs carry the markers.
#[derive(Clone, Copy)]
pub enum Strict {
    Off,
    On,
}

/// RFC 8308 sections 2.2 and 2.4 (`SshSpec.ExtInfo`): whether the client
/// may send SSH_MSG_EXT_INFO, and whether its packet is the next one.
#[derive(Clone, Copy)]
pub enum ExtInfo {
    /// Our first KEXINIT did not list "ext-info-s".
    NotOffered,
    /// It did; the client's first NEWKEYS is still to come.
    Offered,
    /// The next packet is the one after the client's first NEWKEYS.
    Next,
    /// That packet has arrived.
    Past,
}

/// The engine's numeric configuration: the spec `Config`'s numbers.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// Milliseconds allowed for authentication from the opening time, not
    /// 0. If the clock cannot name the moment they end, its last one is the
    /// end.
    pub auth_timeout: u64,
    /// How many login requests may fail. The last of them ends the
    /// connection, and so does the first when this is 0.
    ///
    /// Every request that USERAUTH_FAILURE answers counts, the method "none"
    /// too. One that completes a method while the plan asks for more does
    /// not count, nor does a query for a key that is accepted.
    pub max_failures: u64,
    /// RFC 4254 section 5.2: the octets of data a client may send on a new
    /// channel. With 0 it waits for a [`crate::Command::GrantWindow`].
    pub receive_window: u32,
    /// RFC 4254 section 5.1: the most octets of data in one packet from the
    /// client, not 0.
    pub receive_max_packet: u32,
    /// `Config.inboxLimit` counts both whole service packets waiting to be
    /// processed and authentication requests kept as small records.
    ///
    /// DEVIATION from RFC 4253 section 7.1: during a key re-exchange a party
    /// "MUST be prepared to process an arbitrary number of messages that may
    /// be in-flight". While an authentication reply waits to be sent,
    /// processing waits (RFC 4252 section 5.1), and during the exchange the
    /// reply cannot be sent, so the peer's in-flight packets wait here. With
    /// this many waiting, `kept_limit` kept whole, or `inbox_payload_limit`
    /// octets of the records' payload, no further packet is taken; if the
    /// peer's KEXINIT is behind them, the connection makes no progress until
    /// it is closed. The spec's default is 65536.
    pub inbox_limit: usize,
    /// `Config.keptLimit`: of the waiting received packets, those kept
    /// whole (`Inbound`): every message but a USERAUTH_REQUEST.
    ///
    /// RFC 4253 section 11.4 says that an unknown message MUST be answered,
    /// not when. Strict key exchange (draft-miller-sshm-strict-kex-01)
    /// allows no such answer in the first exchange. So when our first
    /// KEXINIT offers it, an unknown message that arrives before the
    /// client's KEXINIT waits here, and so do the packets behind it. If
    /// that KEXINIT rules strict exchange out, they are processed at once,
    /// in order; if it agrees to it, the connection ends. With `kept_limit`
    /// waiting, the KEXINIT itself is not taken and only `auth_timeout`
    /// ends the connection.
    pub kept_limit: usize,
    /// `Config.inboxPayloadLimit`: the payload octets of the waiting
    /// authentication requests (`Arrival`). A record holds parts of its
    /// packet, so this bounds the peer's bytes the records keep. At most
    /// `u32::MAX`; the spec's default is 1048576.
    pub inbox_payload_limit: u64,
    pub notice_limit: usize,
    pub transport_limit: usize,
    pub output_limit: usize,
    /// `Config.readyLimit`: service messages waiting to be sent, one
    /// twelve-octet record each (`Ready`).
    ///
    /// DEVIATION from RFC 4253 section 7.1: during a key re-exchange a party
    /// "MUST be prepared to process an arbitrary number of messages that may
    /// be in-flight". The answers to those messages wait in this queue until
    /// the exchange ends, so this is the engine's limit on that number.
    /// With fewer than `request_limit + 1` records free, processing waits;
    /// if the peer's KEXINIT is behind the waiting packets, the connection
    /// makes no progress until it is closed. The spec's default is 65536,
    /// under a megabyte of records.
    pub ready_limit: usize,
    /// `Config.heldLimit` counts waiting service messages that carry
    /// byte strings and are kept whole. These include the
    /// application's data, requests and opens, and the authentication
    /// protocol's replies. No answer to a connection-protocol message is
    /// one of them.
    pub held_limit: usize,
    /// RFC 4254 section 4: the global requests that wait for an answer, as
    /// many of the client as of the application. Not 0.
    pub global_limit: usize,
    /// RFC 4254 section 5.4: the requests on one channel that wait for the
    /// application, fewer than `ready_limit`. With 0 each of them fails, so
    /// no command starts, and channels only carry data.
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
/// allocating it cannot overflow.
pub const LIMIT_MAX: usize = 1048576;

impl Settings {
    /// Whether every table limit is at most `LIMIT_MAX`.
    pub const fn addressable(&self) -> bool {
        (self.inbox_limit <= LIMIT_MAX)
            & (self.kept_limit <= LIMIT_MAX)
            & (self.notice_limit <= LIMIT_MAX)
            & (self.transport_limit <= LIMIT_MAX)
            & (self.output_limit <= LIMIT_MAX)
            & (self.ready_limit <= LIMIT_MAX)
            & (self.held_limit <= LIMIT_MAX)
            & (self.global_limit <= LIMIT_MAX)
            & (self.request_limit <= LIMIT_MAX)
            & (self.channel_limit <= LIMIT_MAX)
            & (self.buffer_limit <= LIMIT_MAX)
    }
}

/// RFC 4253 sections 7.1-7.3, 8-9: the exchange in progress.
#[derive(Clone)]
pub struct Exchange<B, N, M> {
    pub own: KexInit<B>,
    pub own_sent: bool,
    pub peer: Option<KexInit<B>>,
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
#[derive(Clone)]
pub struct Authentication<B> {
    /// The user name as the client wrote it.
    pub user: B,
    /// The account it names (`World::normalize_user`).
    pub account: B,
    pub service: B,
    pub completed: Vec<Method>,
    /// The key blobs of the completed methods. None of them counts again.
    pub keys: Vec<B>,
    pub busy: bool,
    pub continuation: bool,
    pub accepted: bool,
    pub failures: u64,
}

/// RFC 4254 sections 4, 5.4: a request awaiting its reply.
#[derive(Clone)]
pub struct PendingGlobal<B> {
    pub want_reply: bool,
    pub request: GlobalReq<B>,
}

/// RFC 4254 sections 5.1, 5.4: a channel request awaiting its reply.
#[derive(Clone)]
pub struct PendingRequest<B> {
    pub want_reply: bool,
    pub request: ChanReq<B>,
}

/// RFC 4254 sections 5.2, 6.6: received data not yet read, with its
/// extended data type.
#[derive(Clone)]
pub struct Segment<B> {
    pub code: Option<u32>,
    pub bytes: B,
}

/// RFC 4254 sections 5.1-5.4, 6 (`SshSpec.Channel`). Windows are within
/// `0 ..= 2^32 - 1`. The hot fields (numbers, windows, flags) come first.
#[derive(Clone)]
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
    pub kind: ChanType<B>,
    /// `State.requestsIn` and `State.requestsOut` at this channel's number.
    pub requests_in: Ring<PendingRequest<B>>,
    pub requests_out: Ring<PendingRequest<B>>,
}

/// A retired channel's storage, emptied and kept for the next channel, so
/// opening a channel allocates nothing once that many channels have been
/// retired.
#[derive(Clone)]
pub struct Spare<B> {
    pub buffered: Ring<Segment<B>>,
    pub requests_in: Ring<PendingRequest<B>>,
    pub requests_out: Ring<PendingRequest<B>>,
}

/// RFC 4254 sections 5.1, 7.2: an open in either direction.
#[derive(Clone)]
pub struct Opening<B> {
    pub id: u32,
    pub peer: Option<u32>,
    pub window: u32,
    pub max_packet: u32,
    pub kind: ChanType<B>,
    pub sent: bool,
}

/// RFC 4253 sections 7.1, 7.3 (`SshSpec.Inbound`): a received service
/// packet kept whole, and whether service traffic was legal when it
/// arrived. Every message but a USERAUTH_REQUEST is kept this way
/// (`SshSpec.Message.kept`).
#[derive(Clone)]
pub struct Inbound<B, N> {
    pub message: Msg<B, N>,
    pub payload: B,
    pub sequence: u32,
    pub service_allowed: bool,
    pub place: Place,
}

/// RFC 4252 section 5 (`SshSpec.Inbound` of a USERAUTH_REQUEST): a received
/// authentication request waiting to be processed, as a small record.
///
/// While an authentication reply waits to be sent, processing waits (RFC
/// 4252 section 5.1), and during a key re-exchange that reply cannot be
/// sent until the exchange ends. The client may have any number of
/// requests in flight then (RFC 4253 section 7.1), so there is room for many
/// (`Settings::inbox_limit`). Processing reads nothing of a request but the
/// request the decoder boxed, so the record keeps that and not the payload.
#[derive(Clone)]
pub struct Arrival<B> {
    pub request: Box<AuthRequest<B>>,
    pub sequence: u32,
    pub service_allowed: bool,
    /// The octets of the payload, counted against
    /// `Settings::inbox_payload_limit` while the record waits; at most
    /// `u32::MAX`, which no limit exceeds.
    pub payload_bytes: u32,
    /// The number of whole packets that arrived between the previous
    /// record and this one. This preserves the order across both queues.
    pub kept_ahead: u32,
}

/// RFC 8308 section 2.4 (`SshSpec.Place`): whether a received message came
/// where the client's SSH_MSG_EXT_INFO may.
#[derive(Clone, Copy)]
pub enum Place {
    /// Message number 7, right after the client's first NEWKEYS, with
    /// "ext-info-s" in our first KEXINIT.
    ExtInfo,
    Other,
}

/// One SSH server connection (`SshSpec.State`), with the world's services
/// `W` and account store `A`.
///
/// Clone snapshots the engine for replay in a separate run. Only one copy
/// may drive the live connection because its packet sequence numbers and
/// key epochs are part of the snapshot.
#[derive(Clone)]
pub struct Ssh<B, W: World<B>, A> {
    pub(crate) closed: bool,
    pub(crate) identification_sent: bool,
    pub(crate) send_sequence: u32,
    pub(crate) receive_sequence: u32,
    pub(crate) unaccounted: Option<u64>,
    pub(crate) send_epoch: u64,
    receive_epoch: u64,
    pub(crate) transmitted: u64,
    /// RFC 4251 section 9.3.3: the packets stamped under the current sending
    /// keys, at most `PACKET_LIMIT`.
    pub(crate) sent_under_keys: u64,
    /// RFC 4344 section 3.1: the receive sequence number of the first packet
    /// under the current receive keys, so `receive_sequence` less this is
    /// the count of packets received under them.
    receive_keys_at: u32,
    /// The lists chosen at identification must also go into our first KEXINIT.
    pub(crate) first_offer: Option<Box<KexInit<B>>>,
    /// Strict key exchange, fixed by the first KEXINITs.
    strict: Strict,
    /// RFC 8308 section 2.4: where the client's EXT_INFO may arrive.
    ext_info: ExtInfo,
    started: Time,
    /// The latest time accepted on the caller's clock.
    pub(crate) now: Time,
    /// When the current sending keys took effect.
    key_since: Time,
    pub(crate) random_index: u64,
    pub(crate) output: Ring<TransportOutput<B, W::Num, W::Material>>,
    /// The service messages waiting to be sent, oldest first
    /// (`SshSpec.State.ready`). A message that is only numbers is its
    /// record; a message kept whole is a `Ready::Held` here and the message
    /// in `held`.
    pub(crate) ready: Ring<Ready>,
    /// The waiting service messages kept whole, oldest first: one for each
    /// `Ready::Held` in `ready`, in the same order.
    pub(crate) held: Ring<Msg<B, W::Num>>,
    pub(crate) transport_ready: Ring<Msg<B, W::Num>>,
    /// The received service packets waiting to be processed
    /// (`SshSpec.State.inbox`) are `inbox` and `arrivals` merged in the
    /// order `Arrival::kept_ahead` gives: the packets of `inbox` past those
    /// counted there arrived after the newest of `arrivals`. This queue
    /// holds those kept whole, oldest first.
    pub(crate) inbox: Ring<Inbound<B, W::Num>>,
    /// The waiting USERAUTH_REQUESTs, oldest first, as small records.
    pub(crate) arrivals: Ring<Arrival<B>>,
    /// The packets of `inbox` that arrived before the newest of `arrivals`:
    /// the sum of their `kept_ahead`, 0 when `arrivals` is empty.
    kept_before: usize,
    /// The payload octets of `arrivals` (`SshSpec.recordPayload`).
    pub(crate) inbox_payload: u64,
    pub(crate) notices: Ring<Notice<B>>,
    pub(crate) channels: Slab<Channel<B>>,
    pub(crate) send_material: Option<W::Material>,
    pub(crate) receive_material: Option<W::Material>,
    pub(crate) exchange: Option<Exchange<B, W::Num, W::Material>>,
    pub(crate) session_id: Option<B>,
    pub(crate) peer_identification: Option<Ident<B>>,
    pub(crate) service: Option<B>,
    pub(crate) auth: Authentication<B>,
    pub(crate) openings: Slab<Opening<B>>,
    pub(crate) local_forwards: Ordered<Forward<B>>,
    pub(crate) remote_forwards: Ordered<Forward<B>>,
    pub(crate) global_in: Ring<PendingGlobal<B>>,
    pub(crate) global_out: Ring<PendingGlobal<B>>,
    /// Storage of retired channels. Each `Spare` is either here or in a
    /// live channel, and no more than `channel_limit` channels are ever
    /// live at once, so this never holds more than `channel_limit`.
    pub(crate) spare: Ring<Spare<B>>,
    pub(crate) settings: Settings,
    pub(crate) world: W,
    pub(crate) accounts: A,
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
        request: GlobalReq<B>,
    },
    ChannelRequest {
        peer: u32,
        want_reply: bool,
        request: ChanReq<B>,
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

/// Borrow an optional value. Aeneas has no definition for `Option::as_ref`.
const fn borrowed<T>(value: &Option<T>) -> Option<&T> {
    match value {
        Some(item) => Some(item),
        None => None,
    }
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
            request: (**request).clone(),
        },
        Msg::ChannelRequest {
            recipient,
            want_reply,
            request,
        } => Sent::ChannelRequest {
            peer: *recipient,
            want_reply: *want_reply,
            request: (**request).clone(),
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
    /// `Ssh.signingKeyAlgs`.
    HostKey,
}

fn admits(keep: Admit, label: &[u8]) -> bool {
    match keep {
        Admit::Any => true,
        Admit::HostKey => names::is_signing_key(label),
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

/// Strict KEX section 3.1 (`SshSpec.strictOf`): on when the client lists
/// "kex-strict-c" and the server "kex-strict-s", or the client
/// "kex-strict-c-v00@openssh.com" and the server
/// "kex-strict-s-v00@openssh.com"; never for one name of each kind.
pub fn strict_of<B: AsRef<[u8]>>(client: &[B], server: &[B]) -> Strict {
    if contains(client, &names::KEX_STRICT_C[..]) && contains(server, &names::KEX_STRICT_S[..]) {
        return Strict::On;
    }
    if contains(client, &names::KEX_STRICT_C_V00[..])
        && contains(server, &names::KEX_STRICT_S_V00[..])
    {
        return Strict::On;
    }
    Strict::Off
}

/// Strict KEX section 3.2. The client sends KEXDH_INIT and the server
/// sends KEXDH_REPLY. Either side can end the connection with DISCONNECT.
fn initial_kex_message(n: u8, method: u8) -> bool {
    n == number::DISCONNECT || n == number::KEXINIT || n == number::NEWKEYS || n == method
}

/// RFC 4253 section 12 (`Ssh.isKexMethodSpecific`): the numbers of key
/// exchange method messages, which a guessed packet carries.
pub fn kex_method_message(number: u8) -> bool {
    30 <= number && number <= 49
}

/// Strict KEX section 3.3 (`SshSpec.restart`): the sequence number after a
/// NEWKEYS, which strict KEX resets to zero.
pub fn restart(strict: Strict, sequence: u32) -> u32 {
    match strict {
        Strict::Off => sequence,
        Strict::On => 0,
    }
}

/// RFC 8308 section 2.4 (`SshSpec.extInfoAfter`): the place after a packet
/// received at `place`.
pub fn ext_info_after(place: ExtInfo) -> ExtInfo {
    match place {
        ExtInfo::Next => ExtInfo::Past,
        other => other,
    }
}

/// RFC 8308 section 2.4 (`SshSpec.extInfoAtNewkeys`): the client's first
/// NEWKEYS makes its next packet the place of its EXT_INFO.
pub fn ext_info_at_newkeys(place: ExtInfo) -> ExtInfo {
    match place {
        ExtInfo::Offered => ExtInfo::Next,
        other => other,
    }
}

/// RFC 8308 sections 2.3, 2.4 (`SshSpec.placeOf`): message number 7 at the
/// place of the client's EXT_INFO is its EXT_INFO.
pub fn place_of(ext_info: ExtInfo, number: u8) -> Place {
    match ext_info {
        ExtInfo::Next => {
            if number == EXT_INFO {
                Place::ExtInfo
            } else {
                Place::Other
            }
        }
        _ => Place::Other,
    }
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
/// The key exchange method is the client's first name the server lists. If
/// that name is not a DH method this server runs, there is no exchange to
/// run: an extension indicator chosen there MUST disconnect (RFC 8308
/// section 2.2), and so does a strict KEX marker or any other name.
pub fn negotiate<B: Clone + AsRef<[u8]>>(c: &KexInit<B>, s: &KexInit<B>) -> Option<Negotiated<B>> {
    let Some(host_key) = chosen(
        &c.host_key,
        choose(&c.host_key, &s.host_key, Admit::HostKey),
    ) else {
        return None;
    };
    let Some(kex) = chosen(&c.kex, choose(&c.kex, &s.kex, Admit::Any)) else {
        return None;
    };
    if names::kex_of(kex.as_ref()).is_none() {
        return None;
    }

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

impl<B: Bytes, W: World<B>, A: Accounts<B>> Ssh<B, W, A> {
    /// RFC 4253 sections 4.2, 6.4 (`SshSpec.initial`): nothing sent or
    /// received, no keys. Refuses room for fewer replies than a channel
    /// close can owe, a table past `LIMIT_MAX`, an `inbox_payload_limit`
    /// past `u32::MAX`, and every 0 but those that [`Settings`] gives a
    /// meaning.
    /// The authentication interval starts at `now` on the caller's microsecond clock.
    pub fn new(now: Time, settings: Settings, services: W, store: A) -> Option<Self> {
        if settings.auth_timeout == 0 {
            return None;
        }
        if settings.receive_max_packet == 0 {
            return None;
        }
        if settings.inbox_limit == 0 {
            return None;
        }
        if settings.kept_limit == 0 {
            return None;
        }
        // A record counts its payload in 32 bits (`Arrival::payload_bytes`).
        if (settings.inbox_payload_limit == 0)
            | (settings.inbox_payload_limit > u64::from(u32::MAX))
        {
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
        if settings.global_limit == 0 {
            return None;
        }
        if settings.request_limit >= settings.ready_limit {
            return None;
        }
        if settings.held_limit == 0 {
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
            receive_keys_at: 0,
            first_offer: None,
            strict: Strict::Off,
            ext_info: ExtInfo::NotOffered,
            started: now,
            now,
            key_since: now,
            random_index: 0,
            output: Ring::new(output),
            ready: Ring::new(settings.ready_limit),
            held: Ring::new(settings.held_limit),
            transport_ready: Ring::new(transport),
            inbox: Ring::new(settings.kept_limit),
            arrivals: Ring::new(settings.inbox_limit),
            kept_before: 0,
            inbox_payload: 0,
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
                account: B::empty(),
                service: B::empty(),
                completed: Vec::new(),
                keys: Vec::new(),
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

    /// Whether the connection has ended, even if its last outputs are still queued.
    pub const fn is_closed(&self) -> bool {
        self.closed
    }

    /// The latest time accepted on the caller's clock.
    pub const fn now(&self) -> Time {
        self.now
    }

    /// The strict exchange decision made from the first offers.
    pub const fn strict(&self) -> Strict {
        self.strict
    }

    /// The number the adapter uses to verify the next incoming packet.
    pub const fn receive_sequence(&self) -> u32 {
        self.receive_sequence
    }

    /// The receive key generation. It changes when the peer's NEWKEYS takes effect.
    pub const fn receive_epoch(&self) -> u64 {
        self.receive_epoch
    }

    /// The keys for the next incoming packet, absent before the peer's first NEWKEYS.
    pub const fn receive_material(&self) -> Option<&W::Material> {
        borrowed(&self.receive_material)
    }

    /// The key generation for new output. Queued packets carry their own generation.
    pub const fn send_epoch(&self) -> u64 {
        self.send_epoch
    }

    /// The number of octets reported sent under the current sending keys.
    pub const fn transmitted_bytes(&self) -> u64 {
        self.transmitted
    }

    /// The exchange in progress, including whether to skip the peer's guessed packet.
    pub const fn exchange(&self) -> Option<&Exchange<B, W::Num, W::Material>> {
        borrowed(&self.exchange)
    }

    /// The session identifier established by the first exchange and kept across rekeys.
    pub const fn session_id(&self) -> Option<&B> {
        borrowed(&self.session_id)
    }

    /// The current authentication attempt and the factors completed so far.
    pub const fn authentication(&self) -> &Authentication<B> {
        &self.auth
    }

    /// Channel opens awaiting a decision, indexed by local channel number.
    pub const fn openings(&self) -> &Slab<Opening<B>> {
        &self.openings
    }

    /// Live channels, including their flow control windows and unread data.
    pub const fn channels(&self) -> &Slab<Channel<B>> {
        &self.channels
    }

    /// The listeners granted on this server for forwarding to the peer.
    pub const fn local_forwards(&self) -> &Ordered<Forward<B>> {
        &self.local_forwards
    }

    /// RFC 4253 section 11.1 (`SshSpec.stop`): cease processing, keep what
    /// was committed, close the stream.
    #[inline(never)]
    pub(crate) fn stop(&mut self, reason: u32) {
        self.closed = true;
        self.inbox.clear();
        self.arrivals.clear();
        self.kept_before = 0;
        self.inbox_payload = 0;
        self.ready.clear();
        self.held.clear();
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
    fn fresh_offer(&mut self) -> Box<KexInit<B>> {
        let mut offer = match self.first_offer.take() {
            Some(first) => first,
            None => Box::new(self.world.offer(self.send_epoch)),
        };
        offer.cookie = self.world.cookie(self.random_index);
        offer.first_kex_follows = false;
        offer.reserved = 0;
        offer
    }

    /// RFC 4253 sections 7.1, 9 (`SshSpec.beginExchange`).
    #[inline(never)]
    pub(crate) fn begin_exchange(&mut self) {
        let sent = self.fresh_offer();
        self.exchange = Some(Exchange {
            own: (*sent).clone(),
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
        });
        self.random_index += 1;
        let _ = self.transport_ready.push(Msg::Kexinit(sent));
    }

    /// RFC 4253 section 9, RFC 4251 sections 9.3.2, 9.3.3, RFC 4344 section
    /// 3.1 (`SshSpec.rekeyDue`).
    pub(crate) fn rekey_deadline(&self) -> Option<Time> {
        if self.send_material.is_none() || self.exchange.is_some() {
            return None;
        }
        if self.transmitted >= REKEY_BYTES
            || self.sent_under_keys >= REKEY_PACKETS
            || self.receive_sequence.wrapping_sub(self.receive_keys_at) > REKEY_RECEIVED
        {
            return Some(Time(0));
        }
        deadline(self.key_since, REKEY_MICROSECONDS)
    }

    pub(crate) fn auth_deadline(&self) -> Option<Time> {
        if !self.active_is_none() {
            return None;
        }
        let Some(micros) = self.settings.auth_timeout.checked_mul(1000) else {
            return Some(Time(u64::MAX));
        };
        Some(Time(self.started.0.saturating_add(micros)))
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
    pub(crate) fn receive_kexinit(&mut self, k: KexInit<B>, payload: B) {
        if self.exchange.is_none() {
            self.begin_exchange();
        }
        if self.first_kexinit_refused(&k) {
            self.disconnect(PROTOCOL_ERROR);
            return;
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

    /// Strict KEX sections 3.1, 3.2 (`SshSpec.firstKexinitRefused`): on the
    /// first exchange, take the markers of both KEXINITs; with strict KEX
    /// on, the peer's KEXINIT must have been the first packet received.
    fn first_kexinit_refused(&mut self, peer: &KexInit<B>) -> bool {
        if self.session_id.is_some() {
            return false;
        }
        self.first_kexinit(peer);
        match self.strict {
            Strict::Off => false,
            Strict::On => self.receive_sequence != 1,
        }
    }

    /// Strict KEX section 3.1, RFC 8308 section 2.1 (`SshSpec.firstKexinit`):
    /// the markers count only in the first KEXINIT of each side.
    fn first_kexinit(&mut self, peer: &KexInit<B>) {
        let Some(x) = &self.exchange else {
            return;
        };
        let strict = strict_of(&peer.kex, &x.own.kex);
        let ext_info = if contains(&x.own.kex, &names::EXT_INFO_S[..]) {
            ExtInfo::Offered
        } else {
            ExtInfo::NotOffered
        };
        self.strict = strict;
        self.ext_info = ext_info;
    }

    fn accept_kexinit(&mut self, k: KexInit<B>, payload: B, n: Negotiated<B>) {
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
        // RFC 4253 section 8, RFC 9142 section 3.2.2: the negotiated method
        // fixes the group and the hash (`SshSpec.kexOf`).
        let Some(kex) = names::kex_of(n.kex.as_ref()) else {
            return Err(KEY_EXCHANGE_FAILED);
        };
        let group = kex.group();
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
        let h = self.world.hash(kex.hash(), &fields);
        let sid = self.session_or(&h);
        let material = self.world.material(kex.hash(), n, &k, &h, &sid);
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
        // Strict KEX section 3.3: the sequence restarts at every NEWKEYS.
        self.receive_sequence = restart(self.strict, self.receive_sequence);
        self.receive_keys_at = self.receive_sequence;
        // RFC 8308 section 2.4: the client's EXT_INFO is the next packet.
        self.ext_info = ext_info_at_newkeys(self.ext_info);
        self.receive_material = Some(keys);
        if let Some(x) = &mut self.exchange {
            x.received_newkeys = true;
        }
        self.finish_exchange();
    }

    /// RFC 4253 sections 6.4, 7.1, 9, 11, RFC 4344 section 3.1
    /// (`SshSpec.receive`): take the packet, then start an exchange if
    /// rekeying is now due, without waiting for a send or a tick.
    pub(crate) fn receive(&mut self, message: Msg<B, W::Num>, payload: B) {
        self.receive_packet(message, payload);
        if !self.closed && Time::due(self.rekey_deadline(), self.now) {
            self.begin_exchange();
        }
    }

    /// RFC 4253 sections 6.4, 7.1, 11 (`SshSpec.receivePacket`): every
    /// packet advances the receive sequence; the discarded guess does
    /// nothing more. Under strict KEX (section 3.2), a message outside the
    /// exchange before the first NEWKEYS ends the connection.
    fn receive_packet(&mut self, message: Msg<B, W::Num>, payload: B) {
        let sequence = self.receive_sequence;
        self.receive_sequence = self.receive_sequence.wrapping_add(1);
        if self.strict_refuses(message.number()) {
            self.disconnect(PROTOCOL_ERROR);
            return;
        }
        let ext_info = self.ext_info;
        self.ext_info = ext_info_after(ext_info);
        if let Some(x) = &mut self.exchange {
            if x.skip_next {
                x.skip_next = false;
                return;
            }
        }
        self.receive_message(message, payload, sequence, ext_info);
    }

    /// Strict KEX section 3.2 (`SshSpec.strictRefuses`): a message outside
    /// the exchange before the first NEWKEYS received. The packet after a
    /// wrong guess is a message of the guessed method (30 to 49); any other
    /// packet is one of the exchange the server runs.
    fn strict_refuses(&self, number: u8) -> bool {
        match self.strict {
            Strict::Off => false,
            Strict::On => {
                let permitted = if self.skipping() {
                    kex_method_message(number)
                } else {
                    initial_kex_message(number, number::KEXDH_INIT)
                };
                self.receive_material.is_none() && !permitted
            }
        }
    }

    /// RFC 4253 section 7.1 (`SshSpec.skipping`): the next received packet
    /// is the discarded wrong guess.
    fn skipping(&self) -> bool {
        match &self.exchange {
            Some(x) => x.skip_next,
            None => false,
        }
    }

    fn receive_message(
        &mut self,
        message: Msg<B, W::Num>,
        payload: B,
        sequence: u32,
        ext_info: ExtInfo,
    ) {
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
            Msg::Kexinit(k) => self.receive_kexinit(*k, payload),
            Msg::KexdhInit { e } => self.receive_dh(e),
            Msg::Newkeys => self.receive_newkeys(),
            Msg::UserauthRequest(request) => self.queue_request(request, &payload, sequence),
            message => self.receive_other(message, payload, sequence, ext_info),
        }
    }

    /// RFC 8308 sections 2.2, 2.4 (`SshSpec.receive`): a message number 7
    /// right after the client's first NEWKEYS, when our first KEXINIT listed
    /// "ext-info-s", is the client's EXT_INFO. Every service message,
    /// that one included, waits in the inbox.
    fn receive_other(
        &mut self,
        message: Msg<B, W::Num>,
        payload: B,
        sequence: u32,
        ext_info: ExtInfo,
    ) {
        let place = place_of(ext_info, message.number());
        self.queue_inbound(message, payload, sequence, place);
    }

    /// RFC 4253 sections 7.1, 7.3 (`SshSpec.receive`): a service message
    /// waits in the inbox, marked with whether service traffic was allowed
    /// when it arrived and whether it came as the client's EXT_INFO. Every
    /// service message but a USERAUTH_REQUEST (`queue_request`) is kept
    /// whole this way (`SshSpec.Message.kept`).
    fn queue_inbound(&mut self, message: Msg<B, W::Num>, payload: B, sequence: u32, place: Place) {
        let service_allowed = self.may_receive_service();
        let _ = self.inbox.push(Inbound {
            message,
            payload,
            sequence,
            service_allowed,
            place,
        });
    }

    /// RFC 4252 section 5 (`SshSpec.receive`): a USERAUTH_REQUEST waits as
    /// a record in `arrivals` (`SshSpec.Message.kept` is false for it),
    /// marked with whether service traffic was allowed when it arrived.
    fn queue_request(&mut self, request: Box<AuthRequest<B>>, payload: &B, sequence: u32) {
        let service_allowed = self.may_receive_service();
        let length = payload.as_ref().len();
        let payload_bytes = if length > u32::MAX as usize {
            u32::MAX
        } else {
            length as u32
        };
        // The packets of `inbox` after those ahead of earlier records;
        // `inbox` holds at most `LIMIT_MAX`, so the count fits.
        let waiting = self.inbox.len();
        let kept_ahead = waiting.saturating_sub(self.kept_before) as u32;
        let pushed = self.arrivals.push(Arrival {
            request,
            sequence,
            service_allowed,
            payload_bytes,
            kept_ahead,
        });
        if pushed {
            self.kept_before = waiting;
            self.inbox_payload = self.inbox_payload.saturating_add(u64::from(payload_bytes));
        }
    }

    /// The count of received service packets waiting
    /// (`SshSpec.State.inbox.length`).
    pub(crate) fn inbox_len(&self) -> usize {
        self.inbox.len() + self.arrivals.len()
    }

    /// Whether the oldest waiting packet, if there is one, is kept whole:
    /// some packet of `inbox` arrived before the oldest of `arrivals`, or
    /// none of `arrivals` waits.
    pub(crate) fn oldest_is_kept(&self) -> bool {
        match self.arrivals.front() {
            Some(a) => a.kept_ahead > 0,
            None => true,
        }
    }

    /// The oldest waiting packet when it is kept whole.
    pub(crate) fn oldest_kept(&self) -> Option<&Inbound<B, W::Num>> {
        if self.oldest_is_kept() {
            self.inbox.front()
        } else {
            None
        }
    }

    /// Keeps the order of the two queues after the oldest packet of `inbox`
    /// was taken out as the oldest waiting packet (`oldest_is_kept`).
    pub(crate) fn kept_taken(&mut self) {
        if let Some(a) = self.arrivals.front_mut() {
            a.kept_ahead = a.kept_ahead.saturating_sub(1);
            self.kept_before = self.kept_before.saturating_sub(1);
        }
    }

    /// Takes the oldest of `arrivals` out. The caller has checked that it
    /// is the oldest waiting packet (`oldest_is_kept` is false).
    pub(crate) fn take_arrival(&mut self) -> Option<Arrival<B>> {
        let Some(a) = self.arrivals.pop() else {
            return None;
        };
        self.inbox_payload = self
            .inbox_payload
            .saturating_sub(u64::from(a.payload_bytes));
        Some(a)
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
                    user: self.auth.account.clone(),
                    service: self.auth.service.clone(),
                });
            }
            Sent::UserauthFailure { partial_success } => {
                self.auth.busy = false;
                self.auth.continuation = false;
                if !partial_success {
                    self.auth.failures += 1;
                    if self.auth.failures >= self.settings.max_failures {
                        self.disconnect(NO_MORE_AUTH_METHODS);
                    }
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
        // Strict KEX section 3.3: the sequence restarts at every NEWKEYS.
        self.send_sequence = restart(self.strict, self.send_sequence);
        self.send_material = material;
        self.key_since = self.now;
        self.transmitted = 0;
        self.sent_under_keys = 0;
        self.finish_exchange();
    }

    /// RFC 4254 sections 4, 7.1: a sent global request.
    fn sent_global(&mut self, want_reply: bool, request: GlobalReq<B>) {
        let forward = match &request {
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
    fn sent_channel_request(&mut self, peer: u32, want_reply: bool, request: ChanReq<B>) {
        let pos = self.live_by_peer(peer);
        let x11 = match &request {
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

    /// Queues a service message that is kept whole (`SshSpec.Message.held`)
    /// after the newest. The caller has checked room in `ready` and in
    /// `held`.
    pub(crate) fn hold(&mut self, m: Msg<B, W::Num>) {
        let _ = self.held.push(m);
        let _ = self.ready.push(Ready::Held);
    }

    /// The message a record stands for. `Ready::Held` stands for a message
    /// of `held`, so there is none to build.
    pub(crate) fn message(&self, r: Ready) -> Option<Msg<B, W::Num>> {
        match r {
            Ready::Held => None,
            Ready::RequestSuccess => Some(Msg::RequestSuccess { data: B::empty() }),
            Ready::RequestBound { port } => Some(Msg::RequestSuccess {
                data: self.world.bound_port_data(port),
            }),
            Ready::RequestFailure => Some(Msg::RequestFailure),
            Ready::OpenConfirmation { recipient, sender } => Some(Msg::ChannelOpenConfirmation {
                recipient,
                sender,
                window: self.settings.receive_window,
                max_packet: self.settings.receive_max_packet,
                data: B::empty(),
            }),
            Ready::OpenFailure { recipient, reason } => Some(Msg::ChannelOpenFailure {
                recipient,
                reason,
                description: B::empty(),
                lang: B::empty(),
            }),
            Ready::WindowAdjust { recipient, bytes } => {
                Some(Msg::ChannelWindowAdjust { recipient, bytes })
            }
            Ready::Eof { recipient } => Some(Msg::ChannelEof { recipient }),
            Ready::Close { recipient } => Some(Msg::ChannelClose { recipient }),
            Ready::Success { recipient } => Some(Msg::ChannelSuccess { recipient }),
            Ready::Failure { recipient } => Some(Msg::ChannelFailure { recipient }),
        }
    }

    /// Takes the oldest waiting service message out.
    fn take_ready(&mut self) -> Option<Msg<B, W::Num>> {
        match self.ready.pop() {
            None => None,
            Some(Ready::Held) => self.held.pop(),
            Some(r) => self.message(r),
        }
    }

    /// RFC 4253 sections 7.1, 7.3 (`SshSpec.flushService`).
    pub(crate) fn flush_service(&mut self) {
        let Some(m) = self.take_ready() else {
            return;
        };
        let sent = sent_of(&m);
        self.emit(m);
        self.sent_effects(sent);
    }

    /// Until the peer's first KEXINIT we must be ready for either of
    /// our strict markers to match. After that only the agreement counts.
    /// Our NEWKEYS ends the restriction on our side alone.
    pub(crate) fn strict_sending(&self) -> bool {
        if self.send_material.is_some() {
            return false;
        }
        let offer = match &self.exchange {
            Some(x) => {
                if x.peer.is_some() {
                    return matches!(self.strict, Strict::On);
                }
                &x.own
            }
            None => match &self.first_offer {
                Some(first) => first,
                None => return false,
            },
        };
        contains(&offer.kex, &names::KEX_STRICT_S[..])
            || contains(&offer.kex, &names::KEX_STRICT_S_V00[..])
    }

    /// RFC 4253 section 7.1 (`SshSpec.transportSendAllowed`).
    pub(crate) fn transport_send_allowed(&self, number: u8) -> bool {
        if self.strict_sending() {
            if let Some(x) = &self.exchange
                && x.own_sent
            {
                return number != number::KEXINIT
                    && initial_kex_message(number, number::KEXDH_REPLY);
            }
            return number == number::DISCONNECT || number == number::KEXINIT;
        }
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
    pub(crate) fn tick(&mut self) -> bool {
        if Time::due(self.auth_deadline(), self.now) {
            self.disconnect(NO_MORE_AUTH_METHODS);
        } else if Time::due(self.rekey_deadline(), self.now) {
            self.begin_exchange();
        } else {
            return false;
        }
        true
    }

    /// RFC 4253 sections 6.4, 9 (`SshSpec.transmitted`).
    pub(crate) fn transmitted(&mut self, epoch: u64, bytes: u64) {
        self.unaccounted = None;
        if epoch == self.send_epoch {
            self.transmitted = self.transmitted.saturating_add(bytes);
        }
        if Time::due(self.rekey_deadline(), self.now) {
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
