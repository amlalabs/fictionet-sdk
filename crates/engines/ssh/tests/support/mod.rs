//! The scenario harness every engine test file shares: a toy world whose
//! cryptography and codec are stand-ins, an account store, and helpers that
//! drive the engine through identification, key exchange, authentication and
//! channels. Each test file uses part of it.

mod send;
pub use send::*;

pub use fictionet_core::Time;
pub use fictionet_engine_ssh::{
    Accounts, AuthMethod, AuthRequest, Below, Builder, Bytes, ChanReq, ChanType, ChannelState,
    Command, Field, Forward, GlobalReq, Group, HashAlg, Ident, KexInit, Method, Msg, Negotiated,
    Notice, Ordered, RecvError, Server, TakeError, TerminalMode, TransportOutput, World, number,
};
use std::cell::Cell;
use std::rc::Rc;

/// A shared buffer and a range of it.
#[derive(Clone, Debug)]
pub struct Buf {
    pub data: Rc<[u8]>,
    pub start: usize,
    pub until: usize,
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.data[self.start..self.until]
    }
}

impl Bytes for Buf {
    fn empty() -> Self {
        b(b"")
    }
    fn part(&self, start: usize, until: usize) -> Self {
        Buf {
            data: self.data.clone(),
            start: self.start + start,
            until: self.start + until,
        }
    }
}

pub fn b(bytes: &[u8]) -> Buf {
    Buf {
        data: Rc::from(bytes),
        start: 0,
        until: bytes.len(),
    }
}

pub fn bs(list: &[&[u8]]) -> Vec<Buf> {
    list.iter().map(|x| b(x)).collect()
}

/// A Mersenne prime as the toy group's modulus.
pub const P: u64 = 2_147_483_647;

pub fn power(base: u64, mut exp: u64) -> u64 {
    let mut result = 1u64;
    let mut base = base % P;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * base % P;
        }
        base = base * base % P;
        exp >>= 1;
    }
    result
}

pub fn exponent(draw: u64) -> u64 {
    (draw * 7919 + 13) % (P - 2) + 1
}

pub fn mix(acc: &mut u64, bytes: &[u8]) {
    for &x in bytes {
        *acc = (*acc ^ x as u64).wrapping_mul(0x100_0000_01b3);
    }
    *acc = acc.wrapping_mul(31).wrapping_add(bytes.len() as u64);
}

pub fn digest(fields: &[Field<Buf, u64>]) -> Buf {
    let mut acc = 0xcbf2_9ce4_8422_2325u64;
    for f in fields {
        match f {
            Field::Str(x) | Field::Raw(x) => mix(&mut acc, x.as_ref()),
            Field::Mpint(n) => mix(&mut acc, &n.to_be_bytes()),
            Field::Byte(x) => mix(&mut acc, &[*x]),
            Field::Name(m) => mix(&mut acc, &[*m as u8]),
        }
    }
    let mut out = vec![0u8; 20];
    for (i, o) in out.iter_mut().enumerate() {
        *o = (acc >> ((i % 8) * 8)) as u8 ^ i as u8;
    }
    b(&out)
}

/// The toy hash: 20 octets for SHA-1, 32 for SHA-256 (the SHA-1 stand-in
/// followed by its first 12 octets).
pub fn hashed(alg: HashAlg, fields: &[Field<Buf, u64>]) -> Buf {
    let short = digest(fields);
    match alg {
        HashAlg::Sha1 => short,
        HashAlg::Sha256 => {
            let mut wide = short.as_ref().to_vec();
            wide.extend_from_slice(&short.as_ref()[..12]);
            b(&wide)
        }
    }
}

/// Whether `user` is the name of an account, as the accounts have it.
fn account(user: &Buf) -> bool {
    matches!(user.as_ref(), b"alice" | b"bob")
}

#[derive(Clone)]
pub struct TestWorld {
    pub plans: Vec<Vec<Method>>,
    pub group: Rc<Cell<Option<Group>>>,
    /// How many hold the first granted listener's address while the world is
    /// asked about a port.
    pub holders: Rc<Cell<usize>>,
    pub host_allowed: bool,
    pub login_allowed: bool,
    /// The largest payload that may be sent; a test lowers it to stand for new
    /// framing after a rekey.
    pub payload_limit_bytes: u64,
    /// The server offer and an optional replacement for later exchanges.
    pub offered: KexInit<Buf>,
    pub rekey: Option<KexInit<Buf>>,
    /// Whether every variable is allowed.
    pub environment: bool,
}

pub type Material = Rc<Negotiated<Buf>>;

pub fn offer() -> KexInit<Buf> {
    KexInit {
        cookie: b(&[0; 16]),
        kex: bs(&[
            b"diffie-hellman-group14-sha1",
            b"diffie-hellman-group1-sha1",
        ]),
        host_key: bs(&[b"ssh-rsa", b"ssh-dss"]),
        enc_c2s: bs(&[b"aes128-cbc", b"3des-cbc"]),
        enc_s2c: bs(&[b"aes128-cbc", b"3des-cbc"]),
        mac_c2s: bs(&[b"hmac-sha1", b"hmac-sha1-96"]),
        mac_s2c: bs(&[b"hmac-sha1", b"hmac-sha1-96"]),
        comp_c2s: bs(&[b"none"]),
        comp_s2c: bs(&[b"none"]),
        lang_c2s: Vec::new(),
        lang_s2c: Vec::new(),
        first_kex_follows: false,
        reserved: 0,
    }
}

impl World<Buf> for TestWorld {
    type Num = u64;
    type Material = Material;

    fn identification(&self) -> Ident<Buf> {
        Ident {
            proto: b(b"2.0"),
            software: b(b"fictionet"),
            comments: None,
        }
    }
    fn ident_valid(&self, _: &Ident<Buf>) -> bool {
        true
    }
    fn ident_body(&self, v: &Ident<Buf>) -> Buf {
        let mut line = b"SSH-".to_vec();
        line.extend_from_slice(v.proto.as_ref());
        line.push(b'-');
        line.extend_from_slice(v.software.as_ref());
        b(&line)
    }
    fn offer(&self, epoch: u64) -> KexInit<Buf> {
        if epoch == 0 {
            return self.offered.clone();
        }
        self.rekey.as_ref().unwrap_or(&self.offered).clone()
    }
    fn cookie(&self, draw: u64) -> Buf {
        b(&[draw as u8; 16])
    }
    fn kex_payload(&self, k: &KexInit<Buf>) -> Buf {
        k.cookie.clone()
    }
    fn host_key(&self, epoch: u64, alg: &Buf) -> Buf {
        let mut key = alg.as_ref().to_vec();
        key.push(epoch as u8);
        b(&key)
    }
    fn dh_public(&self, group: Group, draw: u64) -> u64 {
        self.group.set(Some(group));
        power(2, exponent(draw))
    }
    fn dh_shared(&self, _: Group, draw: u64, e: &u64) -> u64 {
        power(*e, exponent(draw))
    }
    fn dh_in_range(&self, _: Group, x: &u64) -> bool {
        1 < *x && *x < P - 1
    }
    fn hash(&self, alg: HashAlg, fields: &[Field<Buf, u64>]) -> Buf {
        hashed(alg, fields)
    }
    fn sign(&self, _: &Buf, key: &Buf, h: &Buf) -> Buf {
        digest(&[Field::Str(key.clone()), Field::Str(h.clone())])
    }
    fn material(&self, _: HashAlg, n: &Negotiated<Buf>, _: &u64, _: &Buf, _: &Buf) -> Material {
        Rc::new(n.clone())
    }
    fn clone_num(&self, n: &u64) -> u64 {
        *n
    }
    fn clone_material(&self, m: &Material) -> Material {
        m.clone()
    }
    fn negotiated(&self, m: &Material) -> Negotiated<Buf> {
        (**m).clone()
    }
    fn verify(&self, _: &Buf, key: &Buf, fields: &[Field<Buf, u64>], sig: &Buf) -> bool {
        let mut signed = fields.to_vec();
        signed.push(Field::Str(key.clone()));
        digest(&signed).as_ref() == sig.as_ref()
    }
    fn service_available(&self, service: &Buf) -> bool {
        service.as_ref() == b"ssh-connection" || service.as_ref() == b"other-service"
    }
    fn plans(&self, user: &Buf, _: &Buf) -> &[Vec<Method>] {
        if account(user) { &self.plans } else { &[] }
    }
    fn normalize_user(&self, user: &Buf) -> Buf {
        b(&user.as_ref().to_ascii_lowercase())
    }
    fn normalize_password(&self, password: &Buf) -> Buf {
        password.clone()
    }
    fn password_acceptable(&self, password: &Buf) -> bool {
        password.as_ref().len() >= 4
    }
    fn password_change_supported(&self) -> bool {
        true
    }
    fn hostbased_supported(&self) -> bool {
        true
    }
    fn host_key_belongs(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        self.host_allowed
    }
    fn host_login_allowed(&self, user: &Buf, _: &Buf, _: &Buf) -> bool {
        self.login_allowed && account(user)
    }
    fn host_address_matches(&self, _: &Buf) -> bool {
        false
    }
    fn host_address_check_possible(&self) -> bool {
        false
    }
    fn auth_algorithm(&self, alg: &Buf) -> bool {
        matches!(alg.as_ref(), b"ssh-rsa" | b"rsa-sha2-256")
    }
    fn change_prompt(&self) -> Buf {
        b(b"change it")
    }
    fn fake_x11_cookie(&self, draw: u64) -> Buf {
        b(&[b'a' + (draw % 6) as u8; 16])
    }
    fn transport_service_permitted(&self, service: &Buf) -> bool {
        service.as_ref() == b"ssh-userauth" || service.as_ref() == b"ssh-connection"
    }
    fn supported_channel(&self, kind: &ChanType<Buf>) -> bool {
        matches!(
            kind,
            ChanType::Session
                | ChanType::DirectTcpip { .. }
                | ChanType::X11 { .. }
                | ChanType::ForwardedTcpip { .. }
        )
    }
    fn authorize_open(&self, user: &Buf, _: &ChanType<Buf>) -> bool {
        account(user)
    }
    fn authorize_request(&self, user: &Buf, _: &ChanReq<Buf>) -> bool {
        account(user)
    }
    /// RFC 4254 section 8: opcode-argument pairs up to TTY_OP_END or an
    /// undefined opcode; this world knows the modes of the RFC's table.
    fn terminal_modes(&self, modes: &Buf) -> Vec<TerminalMode> {
        let known =
            |op: u8| matches!(op, 1..=18 | 30..=41 | 50..=62 | 70..=75 | 90..=93 | 128 | 129);
        let mut out = Vec::new();
        for pair in modes.as_ref().chunks(5) {
            if pair.len() < 5 || pair[0] == 0 || pair[0] >= 160 {
                break;
            }
            if known(pair[0]) {
                out.push(TerminalMode {
                    opcode: pair[0],
                    argument: u32::from_be_bytes([pair[1], pair[2], pair[3], pair[4]]),
                });
            }
        }
        out
    }
    /// RFC 4253 section 11.3: control characters are left out, except
    /// line breaks and tabs.
    fn filter_display(&self, text: &Buf) -> Buf {
        let shown: Vec<u8> = text
            .as_ref()
            .iter()
            .copied()
            .filter(|&c| c >= 0x20 && c != 0x7f || c == b'\n' || c == b'\r' || c == b'\t')
            .collect();
        b(&shown)
    }
    fn environment_allowed(&self, _: &Buf) -> bool {
        self.environment
    }
    fn privileges_dropped(&self) -> bool {
        false
    }
    fn signals_supported(&self) -> bool {
        true
    }
    fn authorize_forward(&self, user: &Buf, _: &Buf, _: u32) -> bool {
        account(user)
    }
    fn listener_matches(&self, bound: &Buf, address: &Buf) -> bool {
        bound.as_ref() == address.as_ref()
    }
    fn port_available(&self, granted: &Ordered<Forward<Buf>>, _: &Buf, port: u32) -> bool {
        if let Some(first) = granted.get(0) {
            self.holders.set(Rc::strong_count(&first.address.data));
        }
        (0..granted.len()).all(|at| granted.get(at).is_none_or(|f| f.port != port))
    }
    fn send_valid(&self, _: &Msg<Buf, u64>) -> bool {
        true
    }
    fn encoded_size(&self, m: &Msg<Buf, u64>) -> u64 {
        match m {
            Msg::ChannelData { data, .. } => 9 + data.as_ref().len() as u64,
            Msg::ChannelExtendedData { data, .. } => 13 + data.as_ref().len() as u64,
            Msg::UserauthBanner { text, lang } => {
                9 + text.as_ref().len() as u64 + lang.as_ref().len() as u64
            }
            _ => 64,
        }
    }
    fn send_payload_limit(&self, _: &Option<Material>) -> u64 {
        self.payload_limit_bytes
    }
    fn bound_port_data(&self, port: u32) -> Buf {
        b(&port.to_be_bytes())
    }
    fn parse_bound_port(&self, data: &Buf) -> Option<u32> {
        let d: [u8; 4] = data.as_ref().try_into().ok()?;
        Some(u32::from_be_bytes(d))
    }
}

/// Every user may log in with the password "secret".
#[derive(Clone, Default)]
pub struct Store {
    pub passwords: Vec<(Vec<u8>, Vec<u8>)>,
    pub keys: bool,
    pub expired: bool,
}

impl Accounts<Buf> for Store {
    fn known(&self, user: &Buf) -> bool {
        account(user)
    }
    fn expired(&self, _: &Buf) -> bool {
        self.expired
    }
    fn privileged(&self, _: &Buf) -> bool {
        false
    }
    fn password_is(&self, user: &Buf, password: &Buf) -> bool {
        match self.passwords.iter().find(|(u, _)| u == user.as_ref()) {
            Some((_, p)) => p == password.as_ref(),
            None => password.as_ref() == b"secret",
        }
    }
    fn key_authorized(&self, _: &Buf, _: &Buf, key: &Buf) -> bool {
        self.keys && matches!(key.as_ref(), b"key" | b"second key" | b"host-key")
    }
    fn set_password(&mut self, user: &Buf, password: Buf) {
        self.expired = false;
        self.passwords
            .push((user.as_ref().to_vec(), password.as_ref().to_vec()));
    }
}

pub type ServerBuilder = Builder<Buf, TestWorld, Store>;

/// Tables of the harness's servers, small enough for a test to fill.
pub const CHANNELS: usize = 4;
pub const CHANNEL_REQUESTS: usize = 4;
pub const RECEIVED_PACKETS: usize = 8;
pub const MESSAGES: usize = 16;
pub const OUTPUTS: usize = 8;

fn small(builder: ServerBuilder) -> ServerBuilder {
    builder
        .window_bytes(64)
        .data_bytes(32)
        .channels(CHANNELS)
        .channel_requests(CHANNEL_REQUESTS)
        .global_requests(4)
        .received_packets(RECEIVED_PACKETS)
        .received_whole(8)
        .notices(8)
        .replies(16)
        .messages(MESSAGES)
        .transport_messages(8)
        .outputs(OUTPUTS)
}

pub type Engine = Server<Buf, TestWorld, Store>;
pub type Out = TransportOutput<Buf, u64, Material>;

pub fn engine() -> Engine {
    engine_at(Time::ZERO)
}

pub fn engine_at(now: Time) -> Engine {
    server().open(now)
}

/// What a test opens a server with.
pub struct Setup {
    /// The settings the test is about, over those of `small`.
    pub set: fn(ServerBuilder) -> ServerBuilder,
    pub world: TestWorld,
    pub accounts: Store,
}

pub fn server() -> Setup {
    Setup {
        set: |builder| builder,
        world: TestWorld {
            plans: vec![vec![Method::Password]],
            group: Rc::new(Cell::new(None)),
            holders: Rc::new(Cell::new(0)),
            host_allowed: true,
            login_allowed: true,
            payload_limit_bytes: 32768,
            offered: offer(),
            rekey: None,
            environment: true,
        },
        accounts: Store::default(),
    }
}

impl Setup {
    pub fn open(self, now: Time) -> Engine {
        let builder = small(Server::builder(self.world, self.accounts));
        (self.set)(builder).build(now).expect("valid settings")
    }

    pub fn identified(self) -> Engine {
        let mut e = self.open(Time::ZERO);
        identify(&mut e);
        e
    }

    pub fn keyed(self) -> Engine {
        let mut e = self.identified();
        exchange(&mut e, offer());
        e
    }

    pub fn auth_started(self) -> Engine {
        let mut e = self.keyed();
        start_auth(&mut e);
        e
    }

    pub fn connected(self) -> Engine {
        let mut e = self.open(Time::ZERO);
        log_in(&mut e);
        e
    }
}

fn identify(e: &mut Engine) {
    accepted(e, Command::Identify);
    assert!(
        e.take_below(
            e.now(),
            Below::PeerIdentification(Ident {
                proto: b(b"2.0"),
                software: b(b"client"),
                comments: None,
            })
        )
        .is_ok()
    );
    flush(e);
}

fn start_auth(e: &mut Engine) {
    process(
        e,
        Msg::ServiceRequest {
            label: b(b"ssh-userauth"),
        },
    );
    assert!(
        messages(e)
            .iter()
            .any(|m| matches!(m, Msg::ServiceAccept { .. }))
    );
}

/// Takes a new engine through everything up to the connection service.
pub fn log_in(e: &mut Engine) {
    identify(e);
    exchange(e, offer());
    start_auth(e);
    assert!(
        auth(e, b"alice", b"ssh-connection", password())
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
    notices(e);
}

/// The sequence numbers of the packets in `out`, with their message numbers.
pub fn sequences(out: &[Out]) -> Vec<(u8, u32)> {
    out.iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) => Some((p.message.number(), p.sequence)),
            _ => None,
        })
        .collect()
}

/// The sequence number the engine sends its next packet under.
pub fn next_send_sequence(e: &mut Engine) -> u32 {
    accepted(e, Command::SendGeneric(Msg::Ignore { data: b(b"") }));
    let out = flush(e);
    let seq = sequences(&out);
    assert_eq!(seq.len(), 1, "one IGNORE is sent");
    seq[0].1
}

pub fn notices(e: &mut Engine) -> Vec<Notice<Buf>> {
    let mut result = Vec::new();
    while let Some(n) = e.give_above() {
        result.push(n);
    }
    result
}

/// Everything channel `id` has to read.
pub fn read(e: &mut Engine, id: u32) -> Vec<u8> {
    let mut data = Vec::new();
    let mut part = [0; 7];
    while let Ok(count @ 1..) = e.recv(id, &mut part) {
        data.extend_from_slice(&part[..count]);
    }
    data
}

pub fn receive(e: &mut Engine, message: Msg<Buf, u64>) {
    assert!(e.take_below(e.now(), (message, b(b"payload"))).is_ok());
}

pub fn process(e: &mut Engine, message: Msg<Buf, u64>) {
    receive(e, message);
    assert_eq!(e.process_all(), 1);
}

pub fn identified() -> Engine {
    server().identified()
}

/// An engine past identification whose world offers `offered`.
pub fn identified_offering(offered: KexInit<Buf>) -> Engine {
    let mut s = server();
    s.world.offered = offered;
    s.identified()
}

pub fn exchange(e: &mut Engine, client: KexInit<Buf>) -> Vec<Out> {
    receive(e, Msg::Kexinit(Box::new(client)));
    let mut out = flush(e);
    receive(e, Msg::KexdhInit { e: power(2, 12345) });
    out.extend(flush(e));
    receive(e, Msg::Newkeys);
    out.extend(flush(e));
    assert!(!e.is_closed());
    out
}

pub fn auth_started() -> Engine {
    server().auth_started()
}

pub fn auth(
    e: &mut Engine,
    user: &[u8],
    service: &[u8],
    method: AuthMethod<Buf>,
) -> Vec<Msg<Buf, u64>> {
    process(
        e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(user),
            service: b(service),
            method,
        })),
    );
    messages(e)
}

pub fn password() -> AuthMethod<Buf> {
    AuthMethod::Password {
        password: b(b"secret"),
    }
}

pub fn connected() -> Engine {
    server().connected()
}

pub fn pending_open(e: &mut Engine, peer: u32, window: u32, max_packet: u32) -> u32 {
    process(
        e,
        Msg::ChannelOpen {
            sender: peer,
            window,
            max_packet,
            kind: Box::new(ChanType::Session),
        },
    );
    notices(e)
        .into_iter()
        .find_map(|n| match n {
            Notice::OpenRequested { id, .. } => Some(id),
            _ => None,
        })
        .expect("application receives the open")
}

pub fn channel(e: &mut Engine, peer: u32, window: u32, max_packet: u32) -> u32 {
    let id = pending_open(e, peer, window, max_packet);
    accepted(
        e,
        Command::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    assert!(messages(e).iter().any(|m| matches!(m,
        Msg::ChannelOpenConfirmation { recipient, sender, .. } if *recipient == peer && *sender == id)));
    notices(e);
    id
}

/// The channel's state; it is there.
pub fn state(e: &Engine, id: u32) -> ChannelState {
    e.channel(id).expect("the channel is there")
}

pub fn request(e: &mut Engine, id: u32, want_reply: bool, request: ChanReq<Buf>) {
    process(
        e,
        Msg::ChannelRequest {
            recipient: id,
            want_reply,
            request: Box::new(request),
        },
    );
}

pub fn global(e: &mut Engine, want_reply: bool, request: GlobalReq<Buf>) {
    process(
        e,
        Msg::GlobalRequest {
            want_reply,
            request: Box::new(request),
        },
    );
}

pub fn failure(out: &[Msg<Buf, u64>], partial: bool) {
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthFailureMethods {
        partial_success, .. } if *partial_success == partial)));
    assert!(!out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
}
