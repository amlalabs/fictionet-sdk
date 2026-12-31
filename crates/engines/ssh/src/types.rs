//! The values the engine takes and gives: the SSH messages of RFC 4253, 4252
//! and 4254 as `SshProtoSpec` names them, with every byte field an owned
//! buffer `B` of the world's choosing (in practice a range of a received
//! packet's buffer, so decoding copies no payload). Large, rare parts are
//! boxed so that a message, and so every queue slot, stays small.

use alloc::boxed::Box;
use alloc::vec::Vec;

/// RFC 4253 section 4.2: `SSH-protoversion-softwareversion SP comments`.
pub struct Ident<B> {
    pub proto: B,
    pub software: B,
    pub comments: Option<B>,
}

impl<B: Clone> Clone for Ident<B> {
    // Written out: a derived clone copies the comment through
    // `Option::clone`, which Aeneas's library does not define.
    fn clone(&self) -> Self {
        Ident {
            proto: self.proto.clone(),
            software: self.software.clone(),
            comments: crate::engine::cloned(&self.comments),
        }
    }
}

/// RFC 4253 section 7.1: SSH_MSG_KEXINIT. Each name-list holds its names.
#[derive(Clone)]
pub struct KexInit<B> {
    pub cookie: B,
    pub kex: Vec<B>,
    pub host_key: Vec<B>,
    pub enc_c2s: Vec<B>,
    pub enc_s2c: Vec<B>,
    pub mac_c2s: Vec<B>,
    pub mac_s2c: Vec<B>,
    pub comp_c2s: Vec<B>,
    pub comp_s2c: Vec<B>,
    pub lang_c2s: Vec<B>,
    pub lang_s2c: Vec<B>,
    pub first_kex_follows: bool,
    pub reserved: u32,
}

/// RFC 4253 section 7.1: the algorithms chosen for one exchange.
#[derive(Clone)]
pub struct Negotiated<B> {
    pub kex: B,
    pub host_key: B,
    pub enc_c2s: B,
    pub enc_s2c: B,
    pub mac_c2s: B,
    pub mac_s2c: B,
    pub comp_c2s: B,
    pub comp_s2c: B,
}

/// RFC 4252 sections 5, 7-9: the method-specific part of a request.
#[derive(Clone)]
pub enum AuthMethod<B> {
    None,
    PublickeyQuery {
        alg: B,
        blob: B,
    },
    PublickeySigned {
        alg: B,
        key: B,
        sig: B,
    },
    Password {
        password: B,
    },
    PasswordChange {
        old: B,
        new: B,
    },
    Hostbased {
        alg: B,
        key: B,
        host: B,
        client_user: B,
        sig: B,
    },
    Other {
        label: B,
        fields: B,
    },
}

/// RFC 4252 section 5: SSH_MSG_USERAUTH_REQUEST.
#[derive(Clone)]
pub struct AuthRequest<B> {
    pub user: B,
    pub service: B,
    pub method: AuthMethod<B>,
}

/// RFC 4252 sections 7-9: the methods an authentication plan can require.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    Publickey,
    Password,
    Hostbased,
}

/// The distinct method names of a USERAUTH_FAILURE this server sends, in
/// order. Only the three plan methods can appear, so three places suffice.
#[derive(Clone, Copy, Debug)]
pub struct Methods {
    pub names: [Method; 3],
    pub len: usize,
}

/// RFC 4254 sections 4, 7.1: global requests.
#[derive(Clone)]
pub enum GlobalReq<B> {
    TcpipForward { addr: B, port: u32 },
    CancelTcpipForward { addr: B, port: u32 },
    Other { label: B, data: B },
}

/// RFC 4254 sections 5.1, 6.1, 6.3.2, 7.2: channel types with open data.
#[derive(Clone)]
pub enum ChanType<B> {
    Session,
    X11 {
        addr: B,
        port: u32,
    },
    ForwardedTcpip {
        conn_addr: B,
        conn_port: u32,
        orig_addr: B,
        orig_port: u32,
    },
    DirectTcpip {
        host: B,
        port: u32,
        orig_addr: B,
        orig_port: u32,
    },
    Other {
        label: B,
        data: B,
    },
}

/// RFC 4254 sections 5.4, 6.2-6.10: channel requests.
#[derive(Clone)]
pub enum ChanReq<B> {
    PtyReq {
        term: B,
        cols: u32,
        rows: u32,
        width: u32,
        height: u32,
        modes: B,
    },
    X11Req {
        single: bool,
        protocol: B,
        cookie: B,
        screen: u32,
    },
    Env {
        label: B,
        value: B,
    },
    Shell,
    Exec {
        command: B,
    },
    Subsystem {
        label: B,
    },
    WindowChange {
        cols: u32,
        rows: u32,
        width: u32,
        height: u32,
    },
    XonXoff {
        can_do: bool,
    },
    Signal {
        label: B,
    },
    ExitStatus {
        status: u32,
    },
    ExitSignal {
        label: B,
        core: bool,
        message: B,
        lang: B,
    },
    Other {
        label: B,
        data: B,
    },
}

/// Every message of the three RFCs (`Ssh.Msg`). `N` is the world's
/// multiple-precision integer, the value of an `mpint` field.
/// `UserauthFailure` is a failure as received, with its names as sent;
/// `UserauthFailureMethods` is one this server sends, whose names are plan
/// methods. Both are `Ssh.Msg.userauthFailure`.
#[derive(Clone)]
pub enum Msg<B, N> {
    Disconnect {
        reason: u32,
        description: B,
        lang: B,
    },
    Ignore {
        data: B,
    },
    Unimplemented {
        sequence: u32,
    },
    Debug {
        always: bool,
        text: B,
        lang: B,
    },
    ServiceRequest {
        label: B,
    },
    ServiceAccept {
        label: B,
    },
    Kexinit(Box<KexInit<B>>),
    Newkeys,
    KexdhInit {
        e: N,
    },
    KexdhReply {
        host_key: B,
        f: N,
        signature: B,
    },
    UserauthRequest(Box<AuthRequest<B>>),
    UserauthFailure {
        names: Vec<B>,
        partial_success: bool,
    },
    UserauthFailureMethods {
        methods: Methods,
        partial_success: bool,
    },
    UserauthSuccess,
    UserauthBanner {
        text: B,
        lang: B,
    },
    UserauthPkOk {
        alg: B,
        blob: B,
    },
    UserauthPasswdChangereq {
        prompt: B,
        lang: B,
    },
    GlobalRequest {
        want_reply: bool,
        request: Box<GlobalReq<B>>,
    },
    RequestSuccess {
        data: B,
    },
    RequestFailure,
    ChannelOpen {
        sender: u32,
        window: u32,
        max_packet: u32,
        kind: Box<ChanType<B>>,
    },
    ChannelOpenConfirmation {
        recipient: u32,
        sender: u32,
        window: u32,
        max_packet: u32,
        data: B,
    },
    ChannelOpenFailure {
        recipient: u32,
        reason: u32,
        description: B,
        lang: B,
    },
    ChannelWindowAdjust {
        recipient: u32,
        bytes: u32,
    },
    ChannelData {
        recipient: u32,
        data: B,
    },
    ChannelExtendedData {
        recipient: u32,
        code: u32,
        data: B,
    },
    ChannelEof {
        recipient: u32,
    },
    ChannelClose {
        recipient: u32,
    },
    ChannelRequest {
        recipient: u32,
        want_reply: bool,
        request: Box<ChanReq<B>>,
    },
    ChannelSuccess {
        recipient: u32,
    },
    ChannelFailure {
        recipient: u32,
    },
    Unrecognized {
        number: u8,
        body: B,
    },
}

/// One service message waiting to be sent, as the ready queue holds it: its
/// place in the order of sending, in twelve octets.
///
/// A message that is only numbers is the record itself. These are the
/// answers to the peer's requests, opens and closes, and the window
/// adjustments and EOFs. During a key re-exchange they cannot be sent, and
/// the peer may have any number of requests in flight (RFC 4253 section
/// 7.1), so the queue has room for many of them (`Settings::replies`).
///
/// A message that carries byte strings is kept whole in a separate queue,
/// oldest first. The k-th `Held` here marks the k-th message in that queue.
#[derive(Clone, Copy)]
pub enum Ready {
    /// The oldest whole message not marked by an earlier `Held`.
    Held,
    /// REQUEST_SUCCESS with no data.
    RequestSuccess,
    /// REQUEST_SUCCESS with the port bound for a "tcpip-forward" of port 0
    /// (RFC 4254 section 7.1).
    RequestBound {
        port: u32,
    },
    RequestFailure,
    /// CHANNEL_OPEN_CONFIRMATION with the configured window and maximum
    /// packet and no type-specific data.
    OpenConfirmation {
        recipient: u32,
        sender: u32,
    },
    /// CHANNEL_OPEN_FAILURE with an empty description and language tag.
    OpenFailure {
        recipient: u32,
        reason: u32,
    },
    WindowAdjust {
        recipient: u32,
        bytes: u32,
    },
    Eof {
        recipient: u32,
    },
    Close {
        recipient: u32,
    },
    Success {
        recipient: u32,
    },
    Failure {
        recipient: u32,
    },
}

/// RFC 4253 section 12, RFC 4252 section 6, RFC 4254 section 9: message
/// numbers (`Ssh.msgNum`).
pub mod number {
    pub const DISCONNECT: u8 = 1;
    pub const IGNORE: u8 = 2;
    pub const UNIMPLEMENTED: u8 = 3;
    pub const DEBUG: u8 = 4;
    pub const SERVICE_REQUEST: u8 = 5;
    pub const SERVICE_ACCEPT: u8 = 6;
    pub const KEXINIT: u8 = 20;
    pub const NEWKEYS: u8 = 21;
    pub const KEXDH_INIT: u8 = 30;
    pub const KEXDH_REPLY: u8 = 31;
    pub const USERAUTH_REQUEST: u8 = 50;
    pub const USERAUTH_FAILURE: u8 = 51;
    pub const USERAUTH_SUCCESS: u8 = 52;
    pub const USERAUTH_BANNER: u8 = 53;
    pub const USERAUTH_60: u8 = 60;
    pub const GLOBAL_REQUEST: u8 = 80;
    pub const REQUEST_SUCCESS: u8 = 81;
    pub const REQUEST_FAILURE: u8 = 82;
    pub const CHANNEL_OPEN: u8 = 90;
    pub const CHANNEL_OPEN_CONFIRMATION: u8 = 91;
    pub const CHANNEL_OPEN_FAILURE: u8 = 92;
    pub const CHANNEL_WINDOW_ADJUST: u8 = 93;
    pub const CHANNEL_DATA: u8 = 94;
    pub const CHANNEL_EXTENDED_DATA: u8 = 95;
    pub const CHANNEL_EOF: u8 = 96;
    pub const CHANNEL_CLOSE: u8 = 97;
    pub const CHANNEL_REQUEST: u8 = 98;
    pub const CHANNEL_SUCCESS: u8 = 99;
    pub const CHANNEL_FAILURE: u8 = 100;
}

impl<B, N> Msg<B, N> {
    /// The message number (`Ssh.msgNum`).
    pub fn number(&self) -> u8 {
        match self {
            Msg::Disconnect { .. } => number::DISCONNECT,
            Msg::Ignore { .. } => number::IGNORE,
            Msg::Unimplemented { .. } => number::UNIMPLEMENTED,
            Msg::Debug { .. } => number::DEBUG,
            Msg::ServiceRequest { .. } => number::SERVICE_REQUEST,
            Msg::ServiceAccept { .. } => number::SERVICE_ACCEPT,
            Msg::Kexinit(_) => number::KEXINIT,
            Msg::Newkeys => number::NEWKEYS,
            Msg::KexdhInit { .. } => number::KEXDH_INIT,
            Msg::KexdhReply { .. } => number::KEXDH_REPLY,
            Msg::UserauthRequest(_) => number::USERAUTH_REQUEST,
            Msg::UserauthFailure { .. } => number::USERAUTH_FAILURE,
            Msg::UserauthFailureMethods { .. } => number::USERAUTH_FAILURE,
            Msg::UserauthSuccess => number::USERAUTH_SUCCESS,
            Msg::UserauthBanner { .. } => number::USERAUTH_BANNER,
            Msg::UserauthPkOk { .. } => number::USERAUTH_60,
            Msg::UserauthPasswdChangereq { .. } => number::USERAUTH_60,
            Msg::GlobalRequest { .. } => number::GLOBAL_REQUEST,
            Msg::RequestSuccess { .. } => number::REQUEST_SUCCESS,
            Msg::RequestFailure => number::REQUEST_FAILURE,
            Msg::ChannelOpen { .. } => number::CHANNEL_OPEN,
            Msg::ChannelOpenConfirmation { .. } => number::CHANNEL_OPEN_CONFIRMATION,
            Msg::ChannelOpenFailure { .. } => number::CHANNEL_OPEN_FAILURE,
            Msg::ChannelWindowAdjust { .. } => number::CHANNEL_WINDOW_ADJUST,
            Msg::ChannelData { .. } => number::CHANNEL_DATA,
            Msg::ChannelExtendedData { .. } => number::CHANNEL_EXTENDED_DATA,
            Msg::ChannelEof { .. } => number::CHANNEL_EOF,
            Msg::ChannelClose { .. } => number::CHANNEL_CLOSE,
            Msg::ChannelRequest { .. } => number::CHANNEL_REQUEST,
            Msg::ChannelSuccess { .. } => number::CHANNEL_SUCCESS,
            Msg::ChannelFailure { .. } => number::CHANNEL_FAILURE,
            Msg::Unrecognized { number, .. } => *number,
        }
    }
}

/// RFC 4253 sections 6.4, 7.3: a packet stamped with the send sequence,
/// epoch and keys it is sent under. `M` is the world's handle for an
/// exchange's derived keys; stamping clones the handle, not the keys.
#[derive(Clone)]
pub struct Packet<B, N, M> {
    pub message: Msg<B, N>,
    pub sequence: u32,
    pub epoch: u64,
    pub material: Option<M>,
}

/// RFC 4253 section 4.2 and sections 6-11: what the transport adapter
/// writes, in order.
#[derive(Clone)]
pub enum TransportOutput<B, N, M> {
    Identification(Ident<B>),
    Preamble(B),
    Packet(Packet<B, N, M>),
    Close,
}

/// RFC 4254 sections 6.2, 6.7: a terminal dimension and its unit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dimension {
    Characters(u32),
    Pixels(u32),
}

/// RFC 4254 section 6.2: zero dimensions are unspecified; characters take
/// precedence over pixels (`Ssh.terminalDimension none`).
pub fn dimension(cells: u32, pixels: u32) -> Option<Dimension> {
    if cells != 0 {
        Some(Dimension::Characters(cells))
    } else if pixels != 0 {
        Some(Dimension::Pixels(pixels))
    } else {
        None
    }
}

/// RFC 4254 section 8: one encoded terminal mode, an opcode and its
/// argument.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TerminalMode {
    pub opcode: u8,
    pub argument: u32,
}

/// RFC 4252 sections 5, 8; RFC 4254 sections 4-8: notifications to the
/// application. `Display` holds the DEBUG text as the world's
/// `filter_display` gives it. `Terminal`
/// holds the known terminal modes only, as the world's `terminal_modes`
/// reads them (unknown modes are ignored).
#[derive(Clone)]
pub enum Notice<B> {
    Authenticated {
        user: B,
        service: B,
    },
    ServiceStarted {
        service: B,
    },
    ServiceMessage {
        service: Option<B>,
        payload: B,
    },
    X11Cookie {
        session: u32,
        protocol: B,
        fake: B,
        real: B,
    },
    Global(GlobalReq<B>),
    OpenRequested {
        id: u32,
        kind: ChanType<B>,
    },
    Opened {
        id: u32,
    },
    OpenFailed {
        id: u32,
        reason: u32,
    },
    Request {
        id: u32,
        request: ChanReq<B>,
    },
    RequestResult {
        id: u32,
        request: ChanReq<B>,
        accepted: bool,
    },
    GlobalResult {
        request: GlobalReq<B>,
        accepted: bool,
        data: B,
    },
    /// Data came for a channel that had nothing unread, or the channel's end:
    /// the client sends no more, or it closed the channel. Read it with
    /// [`Server::recv`](crate::Server::recv) until that answers 0 or an error.
    /// Each channel has at most one of these waiting.
    Readable {
        id: u32,
    },
    Closed {
        id: u32,
    },
    Terminal {
        id: u32,
        width: Option<Dimension>,
        height: Option<Dimension>,
        modes: Vec<TerminalMode>,
    },
    Display {
        text: B,
    },
    Disconnected {
        reason: u32,
    },
}
