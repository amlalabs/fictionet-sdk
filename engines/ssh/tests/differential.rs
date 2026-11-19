//! Typed protocol scenarios; cryptography and packet decoding use the unit test stand-ins.

use fictionet_engine_ssh::{
    Accounts, AuthMethod, AuthRequest, Bytes, ChanReq, ChanType, Field, Forward, GlobalReq, Group,
    Ident, Input, KexInit, Method, Msg, Negotiated, Notice, Observation, Settings, Ssh,
    TerminalMode, TransportOutput, World,
};
use std::cell::Cell;
use std::rc::Rc;

/// A shared buffer and a range of it.
#[derive(Clone, Debug)]
struct Buf {
    data: Rc<[u8]>,
    start: usize,
    until: usize,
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

fn b(bytes: &[u8]) -> Buf {
    Buf {
        data: Rc::from(bytes),
        start: 0,
        until: bytes.len(),
    }
}

fn bs(list: &[&[u8]]) -> Vec<Buf> {
    list.iter().map(|x| b(x)).collect()
}

/// A Mersenne prime as the toy group's modulus.
const P: u64 = 2_147_483_647;

fn power(base: u64, mut exp: u64) -> u64 {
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

fn exponent(draw: u64) -> u64 {
    (draw * 7919 + 13) % (P - 2) + 1
}

fn mix(acc: &mut u64, bytes: &[u8]) {
    for &x in bytes {
        *acc = (*acc ^ x as u64).wrapping_mul(0x100_0000_01b3);
    }
    *acc = acc.wrapping_mul(31).wrapping_add(bytes.len() as u64);
}

fn digest(fields: &[Field<Buf, u64>]) -> Buf {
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

#[derive(Clone)]
struct TestWorld {
    plans: Vec<Vec<Method>>,
    group: Cell<Option<Group>>,
    host_allowed: bool,
    login_allowed: bool,
    /// `Codec.sendPayloadLimit`; a test lowers it to stand for new framing
    /// after a rekey.
    payload_limit_bytes: u64,
}

type Material = Rc<Negotiated<Buf>>;

fn offer() -> KexInit<Buf> {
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
    fn offer(&self, _: u64) -> KexInit<Buf> {
        offer()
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
    fn hash(&self, fields: &[Field<Buf, u64>]) -> Buf {
        digest(fields)
    }
    fn sign(&self, _: &Buf, key: &Buf, h: &Buf) -> Buf {
        digest(&[Field::Str(key.clone()), Field::Str(h.clone())])
    }
    fn material(&self, n: &Negotiated<Buf>, _: &u64, _: &Buf, _: &Buf) -> Material {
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
        if user.as_ref() == b"alice" || user.as_ref() == b"bob" {
            &self.plans
        } else {
            &[]
        }
    }
    fn normalize_user(&self, user: &Buf) -> Buf {
        user.clone()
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
    fn host_login_allowed(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        self.login_allowed
    }
    fn host_address_matches(&self, _: &Buf) -> bool {
        false
    }
    fn host_address_check_possible(&self) -> bool {
        false
    }
    fn auth_algorithm(&self, alg: &Buf) -> bool {
        alg.as_ref() == b"ssh-rsa"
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
    fn authorize_open(&self, _: &Buf, _: &ChanType<Buf>) -> bool {
        true
    }
    fn authorize_request(&self, _: &Buf, _: &ChanReq<Buf>) -> bool {
        true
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
        true
    }
    fn privileges_dropped(&self) -> bool {
        false
    }
    fn signals_supported(&self) -> bool {
        true
    }
    fn authorize_forward(&self, _: &Buf, _: &Buf, _: u32) -> bool {
        true
    }
    fn listener_matches(&self, bound: &Buf, address: &Buf) -> bool {
        bound.as_ref() == address.as_ref()
    }
    fn port_available(&self, granted: &[Forward<Buf>], _: &Buf, port: u32) -> bool {
        granted.iter().all(|f| f.port != port)
    }
    fn send_valid(&self, _: &Msg<Buf, u64>) -> bool {
        true
    }
    fn encoded_size(&self, m: &Msg<Buf, u64>) -> u64 {
        match m {
            Msg::ChannelData { data, .. } => 9 + data.as_ref().len() as u64,
            Msg::ChannelExtendedData { data, .. } => 13 + data.as_ref().len() as u64,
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
#[derive(Default)]
struct Store {
    passwords: Vec<(Vec<u8>, Vec<u8>)>,
    keys: bool,
    expired: bool,
}

impl Accounts<Buf> for Store {
    fn known(&self, user: &Buf) -> bool {
        user.as_ref() == b"alice" || user.as_ref() == b"bob"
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
        self.keys && key.as_ref() == b"key"
    }
    fn set_password(&mut self, user: &Buf, password: Buf) {
        self.expired = false;
        self.passwords
            .push((user.as_ref().to_vec(), password.as_ref().to_vec()));
    }
}

fn settings() -> Settings {
    Settings {
        auth_timeout: 600_000,
        max_failures: 20,
        receive_window: 64,
        receive_max_packet: 32,
        inbox_limit: 8,
        notice_limit: 8,
        transport_limit: 8,
        output_limit: 8,
        ready_limit: 16,
        global_limit: 4,
        request_limit: 4,
        channel_limit: 4,
        buffer_limit: 4,
    }
}

type Engine = Ssh<Buf, TestWorld, Store>;
type Obs = Observation<Buf, u64, Material>;
type Out = TransportOutput<Buf, u64, Material>;

fn engine() -> Engine {
    Ssh::new(
        settings(),
        TestWorld {
            plans: vec![vec![Method::Password]],
            group: Cell::new(None),
            host_allowed: true,
            login_allowed: true,
            payload_limit_bytes: 32768,
        },
        Store::default(),
    )
    .expect("valid settings")
}

fn step(e: &mut Engine, input: Input<Buf, u64>) -> Obs {
    e.step(input).expect("scenario step is enabled")
}

fn accepted(e: &mut Engine, input: Input<Buf, u64>) {
    assert!(matches!(step(e, input), Observation::None));
}

fn notices(e: &mut Engine) -> Vec<Notice<Buf>> {
    let mut result = Vec::new();
    while let Observation::Notice(Some(n)) = step(e, Input::DrainNotice) {
        result.push(n);
    }
    result
}

fn flush(e: &mut Engine) -> Vec<Out> {
    let mut result = Vec::new();
    loop {
        let sent = e.step(Input::FlushTransport).is_some() || e.step(Input::FlushService).is_some();
        while let Observation::Transport(Some(out)) = step(e, Input::DrainTransport) {
            if let TransportOutput::Packet(p) = &out {
                if !e.closed && e.unaccounted == Some(p.epoch) {
                    accepted(
                        e,
                        Input::Transmitted {
                            epoch: p.epoch,
                            bytes: 64,
                        },
                    );
                }
            }
            result.push(out);
        }
        if !sent {
            return result;
        }
    }
}

fn messages(e: &mut Engine) -> Vec<Msg<Buf, u64>> {
    flush(e)
        .into_iter()
        .filter_map(|out| match out {
            TransportOutput::Packet(p) => Some(p.message),
            _ => None,
        })
        .collect()
}

fn receive(e: &mut Engine, message: Msg<Buf, u64>) {
    accepted(
        e,
        Input::Receive {
            message,
            payload: b(b"payload"),
        },
    );
}

fn process(e: &mut Engine, message: Msg<Buf, u64>) {
    receive(e, message);
    accepted(e, Input::Process);
}

fn identified() -> Engine {
    let mut e = engine();
    accepted(&mut e, Input::Identify);
    accepted(
        &mut e,
        Input::PeerIdentification(Ident {
            proto: b(b"2.0"),
            software: b(b"client"),
            comments: None,
        }),
    );
    flush(&mut e);
    e
}

fn exchange(e: &mut Engine, client: KexInit<Buf>) -> Vec<Out> {
    receive(e, Msg::Kexinit(Box::new(client)));
    let mut out = flush(e);
    receive(e, Msg::KexdhInit { e: power(2, 12345) });
    out.extend(flush(e));
    receive(e, Msg::Newkeys);
    out.extend(flush(e));
    assert!(!e.closed);
    out
}

fn keyed() -> Engine {
    let mut e = identified();
    exchange(&mut e, offer());
    e
}

fn auth_started() -> Engine {
    let mut e = keyed();
    process(
        &mut e,
        Msg::ServiceRequest {
            label: b(b"ssh-userauth"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ServiceAccept { .. }))
    );
    e
}

fn auth(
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

fn password() -> AuthMethod<Buf> {
    AuthMethod::Password {
        password: b(b"secret"),
    }
}

fn connected() -> Engine {
    let mut e = auth_started();
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", password())
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
    notices(&mut e);
    e
}

fn pending_open(e: &mut Engine, peer: u32, window: u32, max_packet: u32) -> u32 {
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

fn channel(e: &mut Engine, peer: u32, window: u32, max_packet: u32) -> u32 {
    let id = pending_open(e, peer, window, max_packet);
    accepted(
        e,
        Input::AnswerOpen {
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

fn request(e: &mut Engine, id: u32, want_reply: bool, request: ChanReq<Buf>) {
    process(
        e,
        Msg::ChannelRequest {
            recipient: id,
            want_reply,
            request: Box::new(request),
        },
    );
}

fn global(e: &mut Engine, want_reply: bool, request: GlobalReq<Buf>) {
    process(
        e,
        Msg::GlobalRequest {
            want_reply,
            request: Box::new(request),
        },
    );
}

fn failure(out: &[Msg<Buf, u64>], partial: bool) {
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthFailureMethods {
        partial_success, .. } if *partial_success == partial)));
    assert!(!out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
}

/// RFC 4253 section 4.2: identification precedes binary transport.
#[test]
fn identification_is_emitted_before_key_exchange() {
    let mut e = engine();
    accepted(&mut e, Input::Identify);
    assert!(matches!(
        step(&mut e, Input::DrainTransport),
        Observation::Transport(Some(TransportOutput::Identification(_)))
    ));
    assert!(e.step(Input::Identify).is_none());
}

/// RFC 4253 section 4.2: preamble lines must not masquerade as identification.
#[test]
fn preamble_cannot_contain_an_identification_or_line_break() {
    let mut e = engine();
    for text in [b"SSH-2.0-other".as_slice(), b"hello\r", b"hello\n"] {
        assert!(matches!(
            step(&mut e, Input::Preamble { text: b(text) }),
            Observation::Refused
        ));
    }
    accepted(
        &mut e,
        Input::Preamble {
            text: b(b"welcome"),
        },
    );
    accepted(&mut e, Input::Identify);
    assert!(matches!(
        step(&mut e, Input::DrainTransport),
        Observation::Transport(Some(TransportOutput::Preamble(_)))
    ));
    assert!(matches!(
        step(&mut e, Input::DrainTransport),
        Observation::Transport(Some(TransportOutput::Identification(_)))
    ));
}

/// RFC 4253 section 11.1: the adapter reports an unsupported protocol version.
#[test]
fn unsupported_version_disconnect_reason() {
    let mut e = identified();
    accepted(&mut e, Input::InvalidIdentification);
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Disconnect { reason: 8, .. }))
    );
    assert!(e.closed);
}

/// RFC 4253 section 7.1: every algorithm category needs a common choice.
#[test]
fn missing_algorithm_in_each_category_disconnects() {
    for category in 0..8 {
        let mut e = identified();
        let mut k = offer();
        let lists = [
            &mut k.kex,
            &mut k.host_key,
            &mut k.enc_c2s,
            &mut k.enc_s2c,
            &mut k.mac_c2s,
            &mut k.mac_s2c,
            &mut k.comp_c2s,
            &mut k.comp_s2c,
        ];
        *lists.into_iter().nth(category).unwrap() = bs(&[b"unknown@example.org"]);
        receive(&mut e, Msg::Kexinit(Box::new(k)));
        assert!(
            messages(&mut e)
                .iter()
                .any(|m| matches!(m, Msg::Disconnect { reason: 3, .. }))
        );
        assert!(e.closed);
    }
}

/// RFC 4253 section 7.1: differing client preferences still negotiate common algorithms.
#[test]
fn client_preferences_can_differ_from_server_preferences() {
    let mut e = identified();
    let mut k = offer();
    k.kex.reverse();
    k.host_key.reverse();
    k.enc_c2s.reverse();
    k.mac_s2c.reverse();
    let out = exchange(&mut e, k);
    assert_eq!(e.world.group.get(), Some(Group::One));
    assert!(out.iter().any(
        |o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::KexdhReply { .. }))
    ));
}

/// russh src/negotiation.rs:tests::wrong_guess_for_unknown_kex_is_ignored; RFC 4253 section 7.1.
#[test]
fn wrong_guess_discards_exactly_one_packet() {
    let mut e = identified();
    let mut k = offer();
    k.kex.insert(0, b(b"unknown@example.org"));
    k.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: 0 });
    assert!(messages(&mut e).is_empty());
    assert!(!e.closed);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// RFC 4253 sections 7 and 7.1: a host key preference mismatch also invalidates a guess.
#[test]
fn wrong_host_key_guess_is_discarded() {
    let mut e = identified();
    let mut k = offer();
    k.host_key.reverse();
    k.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: 0 });
    assert!(!e.closed);
    assert!(messages(&mut e).is_empty());
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// russh src/negotiation.rs:tests::correct_guess_is_not_ignored; RFC 4253 section 7.1.
#[test]
fn correct_guess_is_processed() {
    let mut e = identified();
    let mut k = offer();
    k.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// RFC 4253 section 7.1: no guessed packet is discarded when the flag is false.
#[test]
fn differing_preferences_without_guess_process_first_packet() {
    let mut e = identified();
    let mut k = offer();
    k.kex.reverse();
    receive(&mut e, Msg::Kexinit(Box::new(k)));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::KexdhReply { .. }))
    );
}

/// RFC 4253 sections 7.3 and 9: NEWKEYS uses old keys, subsequent packets use new keys.
#[test]
fn newkeys_switches_each_direction_separately() {
    let mut e = identified();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    assert!(
        flush(&mut e)
            .iter()
            .any(|o| matches!(o, TransportOutput::Packet(p)
        if matches!(p.message, Msg::Newkeys) && p.epoch == 0 && p.material.is_none()))
    );
    assert_eq!(e.send_epoch, 1);
    assert_eq!(e.receive_epoch, 0);
    receive(&mut e, Msg::Newkeys);
    assert_eq!(e.receive_epoch, 1);
    accepted(&mut e, Input::SendGeneric(Msg::Ignore { data: b(b"") }));
    assert!(
        flush(&mut e)
            .iter()
            .any(|o| matches!(o, TransportOutput::Packet(p)
        if p.epoch == 1 && p.material.is_some()))
    );
}

/// russh src/tests.rs:rekey_under_load::client_traffic_in_flight_during_server_rekey_survives; RFC 4253 section 7.1.
#[test]
fn in_flight_service_data_survives_local_rekey() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(&mut e, Input::Rekey);
    messages(&mut e);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"data"),
        },
    );
    assert_eq!(e.channels.get(id as usize).unwrap().receive_window, 60);
    exchange(&mut e, offer());
    accepted(&mut e, Input::Read { id, bytes: 4 });
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Data { .. }))
    );
}

/// OpenSSH regress/rekey.sh; RFC 4253 sections 7.1 and 9: queue service traffic until our NEWKEYS is sent.
#[test]
fn rekey_blocks_service_output_then_resumes() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(&mut e, Input::Rekey);
    messages(&mut e);
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: None,
            bytes: b(b"data"),
        },
    );
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelData { .. }))
    );
    let out = exchange(&mut e, offer());
    let newkeys = out
        .iter()
        .position(|o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::Newkeys)))
        .unwrap();
    let data = out.iter().position(|o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::ChannelData { .. }))).unwrap();
    assert!(newkeys < data);
    assert_eq!(e.channels.get(id as usize).unwrap().send_window, 60);
}

/// russh src/tests.rs:raw_no_crypto::ignore_after_peer_kexinit_during_rekey_is_allowed; RFC 4253 section 7.1.
#[test]
fn generic_messages_remain_allowed_during_rekey() {
    let mut e = connected();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(
        &mut e,
        Msg::Ignore {
            data: b(b"ignored"),
        },
    );
    accepted(
        &mut e,
        Input::SendGeneric(Msg::Ignore {
            data: b(b"ignored"),
        }),
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Ignore { .. }))
    );
    assert!(!e.closed);
}

/// RFC 4253 section 10: an unavailable transport service requires disconnection.
#[test]
fn unavailable_service_disconnects() {
    let mut e = keyed();
    process(
        &mut e,
        Msg::ServiceRequest {
            label: b(b"unknown@example.org"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Disconnect { reason: 7, .. }))
    );
    assert!(e.closed);
}

/// RFC 4253 section 11: unknown messages receive UNIMPLEMENTED with the received sequence.
#[test]
fn unknown_message_returns_unimplemented() {
    let mut e = connected();
    let sequence = e.receive_sequence;
    process(
        &mut e,
        Msg::Unrecognized {
            number: 200,
            body: b(b""),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Unimplemented { sequence: s } if *s == sequence))
    );
}

/// RFC 4253 section 11.1: a peer disconnect closes without a reciprocal disconnect.
#[test]
fn peer_disconnect_stops_processing() {
    let mut e = connected();
    receive(
        &mut e,
        Msg::Disconnect {
            reason: 11,
            description: b(b"done"),
            lang: b(b""),
        },
    );
    assert!(e.closed);
    assert!(messages(&mut e).is_empty());
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Disconnected { reason: 11 }))
    );
}

/// RFC 4252 sections 4 and 5.2: none fails when authentication is required.
#[test]
fn none_lists_methods_without_authenticating() {
    let mut e = auth_started();
    let out = auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None);
    failure(&out, false);
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthFailureMethods { methods, .. } if methods.has(Method::Password))));
}

/// RFC 4252 section 5.2: none succeeds when local policy requires no authentication.
#[test]
fn none_succeeds_for_an_empty_authentication_plan() {
    let mut e = auth_started();
    e.world.plans = vec![vec![]];
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4252 section 5: nonexistent users and services must never authenticate.
#[test]
fn nonexistent_principals_never_authenticate() {
    for (user, service) in [
        (b"absent".as_slice(), b"ssh-connection".as_slice()),
        (b"alice", b"absent"),
    ] {
        let mut e = auth_started();
        failure(&auth(&mut e, user, service, password()), false);
        assert!(!e.auth.accepted);
    }
}

/// RFC 4252 section 5.1: successful factors produce partial success until the plan completes.
#[test]
fn successful_factor_is_partial_until_plan_completes() {
    let mut e = auth_started();
    e.world.plans = vec![vec![Method::Password, Method::Publickey]];
    let out = auth(&mut e, b"alice", b"ssh-connection", password());
    failure(&out, true);
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthFailureMethods { methods, .. } if methods.has(Method::Publickey) && !methods.has(Method::Password))));
}

/// russh tests/auth_partial_success.rs:plain_rejection_after_partial_success; RFC 4252 section 5.1.
#[test]
fn rejected_factor_after_partial_success_has_false_flag() {
    let mut e = auth_started();
    e.world.plans = vec![vec![Method::Password, Method::Publickey]];
    failure(&auth(&mut e, b"alice", b"ssh-connection", password()), true);
    failure(
        &auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::Other {
                label: b(b"unknown@example.org"),
                fields: b(b""),
            },
        ),
        false,
    );
}

/// russh tests/auth_state_reset.rs:auth_does_not_carry_remaining_methods_across_username_change; RFC 4252 section 5.
#[test]
fn changing_principal_resets_completed_factors() {
    for (user, service) in [
        (b"absent".as_slice(), b"ssh-connection".as_slice()),
        (b"alice", b"absent"),
    ] {
        let mut e = auth_started();
        e.world.plans = vec![vec![Method::Password, Method::Publickey]];
        failure(&auth(&mut e, b"alice", b"ssh-connection", password()), true);
        failure(&auth(&mut e, user, service, AuthMethod::None), false);
        assert!(e.auth.completed.is_empty());
        failure(
            &auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None),
            false,
        );
        assert!(e.auth.completed.is_empty());
    }
}

/// RFC 4252 section 5.1: failed pipelined requests are acknowledged before the next request.
#[test]
fn pipelined_authentication_waits_for_failure_acknowledgement() {
    let mut e = auth_started();
    process(
        &mut e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(b"alice"),
            service: b(b"ssh-connection"),
            method: AuthMethod::None,
        })),
    );
    receive(
        &mut e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(b"alice"),
            service: b(b"ssh-connection"),
            method: password(),
        })),
    );
    assert!(e.step(Input::Process).is_none());
    failure(&messages(&mut e), false);
    accepted(&mut e, Input::Process);
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4252 sections 5.1 and 5.3: success occurs once despite later authentication requests.
#[test]
fn authentication_success_is_not_repeated() {
    let mut e = connected();
    assert!(auth(&mut e, b"alice", b"ssh-connection", password()).is_empty());
}

/// RFC 4252 section 5.4: banners may precede success but may not follow it.
#[test]
fn banner_is_limited_to_authentication() {
    let mut e = auth_started();
    accepted(
        &mut e,
        Input::Banner {
            text: b(b"welcome"),
            lang: b(b""),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::UserauthBanner { .. }))
    );
    auth(&mut e, b"alice", b"ssh-connection", password());
    assert!(matches!(
        step(
            &mut e,
            Input::Banner {
                text: b(b"late"),
                lang: b(b"")
            }
        ),
        Observation::Refused
    ));
}

/// RFC 4252 section 7: a public key query is a probe, not proof of possession.
#[test]
fn public_key_probe_does_not_complete_a_factor() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    let out = auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthPkOk { .. })));
    assert!(!e.auth.accepted);
    assert!(e.auth.completed.is_empty());
    failure(
        &auth(&mut e, b"alice", b"ssh-connection", AuthMethod::None),
        false,
    );
}

/// RFC 4252 section 7: a signed request still needs a valid signature after a probe.
#[test]
fn public_key_signature_is_checked_after_probe() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    failure(
        &auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PublickeySigned {
                alg: b(b"ssh-rsa"),
                key: b(b"key"),
                sig: b(b"invalid"),
            },
        ),
        false,
    );
}

/// RFC 4252 section 8: an expired password requires a change before success.
#[test]
fn expired_password_requires_change() {
    let mut e = auth_started();
    e.accounts.expired = true;
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", password())
            .iter()
            .any(|m| matches!(m, Msg::UserauthPasswdChangereq { .. }))
    );
    assert!(!e.auth.accepted);
    assert!(
        auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PasswordChange {
                old: b(b"secret"),
                new: b(b"replacement")
            }
        )
        .iter()
        .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4254 section 4: unsupported global requests fail only when a reply was requested.
#[test]
fn unknown_global_obeys_want_reply() {
    for want_reply in [true, false] {
        let mut e = connected();
        global(
            &mut e,
            want_reply,
            GlobalReq::Other {
                label: b(b"unknown@example.org"),
                data: b(b""),
            },
        );
        accepted(
            &mut e,
            Input::AnswerGlobal {
                accepted: true,
                allocated: 0,
            },
        );
        let out = messages(&mut e);
        assert_eq!(
            out.iter().any(|m| matches!(m, Msg::RequestFailure)),
            want_reply
        );
        assert!(!out.iter().any(|m| matches!(m, Msg::RequestSuccess { .. })));
    }
}

/// RFC 4254 section 4: global responses follow request order, omitting no-reply requests.
#[test]
fn global_replies_keep_request_order() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    global(
        &mut e,
        false,
        GlobalReq::Other {
            label: b(b"unknown@example.org"),
            data: b(b""),
        },
    );
    global(
        &mut e,
        true,
        GlobalReq::Other {
            label: b(b"unknown@example.org"),
            data: b(b""),
        },
    );
    for _ in 0..3 {
        accepted(
            &mut e,
            Input::AnswerGlobal {
                accepted: true,
                allocated: 0,
            },
        );
    }
    let out = messages(&mut e);
    let success = out
        .iter()
        .position(|m| matches!(m, Msg::RequestSuccess { .. }))
        .unwrap();
    let failure = out
        .iter()
        .position(|m| matches!(m, Msg::RequestFailure))
        .unwrap();
    assert!(success < failure);
}

/// RFC 4254 section 7.1: a zero-port request reports the allocated unprivileged port.
#[test]
fn dynamic_forward_reports_allocated_port() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 0,
        },
    );
    accepted(
        &mut e,
        Input::AnswerGlobal {
            accepted: true,
            allocated: 2222,
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::RequestSuccess { data }
        if e.world.parse_bound_port(data) == Some(2222)))
    );
    assert!(e.local_forwards.get(0).is_some_and(|f| f.port == 2222));
}

/// RFC 4254 section 7.1: allocating a reserved port for a zero-port reply is forbidden.
#[test]
fn dynamic_forward_does_not_allocate_a_privileged_port() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 0,
        },
    );
    accepted(
        &mut e,
        Input::AnswerGlobal {
            accepted: true,
            allocated: 22,
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::RequestFailure))
    );
    assert_eq!(e.local_forwards.len(), 0);
}

/// RFC 4254 section 7.1: cancellation removes the matching listener.
#[test]
fn cancelling_forward_removes_listener() {
    let mut e = connected();
    global(
        &mut e,
        true,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    accepted(
        &mut e,
        Input::AnswerGlobal {
            accepted: true,
            allocated: 0,
        },
    );
    messages(&mut e);
    notices(&mut e);
    global(
        &mut e,
        true,
        GlobalReq::CancelTcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    accepted(
        &mut e,
        Input::AnswerGlobal {
            accepted: true,
            allocated: 0,
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::RequestSuccess { .. }))
    );
    assert_eq!(e.local_forwards.len(), 0);
}

fn forwarded(port: u32) -> ChanType<Buf> {
    ChanType::ForwardedTcpip {
        conn_addr: b(b"localhost"),
        conn_port: port,
        orig_addr: b(b"127.0.0.1"),
        orig_port: 40000,
    }
}

fn ask_remote_forward(e: &mut Engine, request: GlobalReq<Buf>) {
    accepted(
        e,
        Input::GlobalRequest {
            want_reply: true,
            request: Box::new(request),
        },
    );
    messages(e);
}

/// RFC 4254 sections 7.1 and 7.2: a refused duplicate forward leaves the earlier
/// granted one. OpenSSH's sshd keeps the first listener when a second bind of the
/// same port fails, so its forwarded opens must still be offered.
#[test]
fn duplicate_forward_failure_preserves_existing_grant() {
    let mut e = connected();
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestFailure);
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelOpenFailure { .. }))
    );
}

/// RFC 4254 section 7.1: failed cancellation leaves the earlier forwarding active.
#[test]
fn failed_cancellation_preserves_remote_forward() {
    let mut e = connected();
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    ask_remote_forward(
        &mut e,
        GlobalReq::CancelTcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestFailure);
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4254 section 7.2: reject forwarded connections for ports never requested.
#[test]
fn unsolicited_forwarded_channel_is_rejected() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 1,
            ..
        }
    )));
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4254 section 5.1: unknown channel types fail with the registered reason.
#[test]
fn unknown_channel_type_has_open_failure_reason() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::Other {
                label: b(b"unknown@example.org"),
                data: b(b""),
            }),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 3,
            ..
        }
    )));
    assert_eq!(e.channels.len(), 0);
    assert_eq!(e.openings.len(), 0);
}

/// RFC 4254 section 5.1: the application may reject an open without creating a channel.
#[test]
fn rejected_channel_open_releases_pending_state() {
    let mut e = connected();
    let id = pending_open(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Input::AnswerOpen {
            id,
            accepted: false,
            reason: 1,
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 1,
            ..
        }
    )));
    assert!(e.openings.get(id as usize).is_none());
    assert!(e.channels.get(id as usize).is_none());
}

/// RFC 4254 section 5.1: a local open becomes a channel on peer confirmation.
#[test]
fn local_open_confirmation_installs_peer_limits() {
    let mut e = connected();
    accepted(&mut e, Input::OpenLocal(Box::new(ChanType::Session)));
    let id = messages(&mut e)
        .into_iter()
        .find_map(|m| match m {
            Msg::ChannelOpen { sender, .. } => Some(sender),
            _ => None,
        })
        .unwrap();
    process(
        &mut e,
        Msg::ChannelOpenConfirmation {
            recipient: id,
            sender: 17,
            window: 23,
            max_packet: 11,
            data: b(b""),
        },
    );
    let ch = e.channels.get(id as usize).unwrap();
    assert_eq!(ch.peer, 17);
    assert_eq!(ch.send_window, 23);
    assert_eq!(ch.peer_max, 11);
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Opened { id: opened } if *opened == id))
    );
}

/// RFC 4254 section 5.1: a failed local open leaves no channel and reports the reason.
#[test]
fn local_open_failure_releases_number() {
    let mut e = connected();
    accepted(&mut e, Input::OpenLocal(Box::new(ChanType::Session)));
    let id = messages(&mut e)
        .into_iter()
        .find_map(|m| match m {
            Msg::ChannelOpen { sender, .. } => Some(sender),
            _ => None,
        })
        .unwrap();
    process(
        &mut e,
        Msg::ChannelOpenFailure {
            recipient: id,
            reason: 4,
            description: b(b"busy"),
            lang: b(b""),
        },
    );
    assert!(e.channels.get(id as usize).is_none());
    assert!(e.openings.get(id as usize).is_none());
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenFailed { id: failed, reason: 4 } if *failed == id))
    );
}

/// RFC 4254 section 5.2: normal and extended data consume the same receive window.
#[test]
fn ordinary_and_extended_data_share_window() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[0; 32]),
        },
    );
    process(
        &mut e,
        Msg::ChannelExtendedData {
            recipient: id,
            code: 1,
            data: b(&[0; 32]),
        },
    );
    assert_eq!(e.channels.get(id as usize).unwrap().receive_window, 0);
    accepted(&mut e, Input::Read { id, bytes: 32 });
    accepted(&mut e, Input::Read { id, bytes: 32 });
    let out = notices(&mut e);
    assert!(out.iter().any(
        |n| matches!(n, Notice::Data { code: None, bytes, .. } if bytes.as_ref().len() == 32)
    ));
    assert!(out.iter().any(
        |n| matches!(n, Notice::Data { code: Some(1), bytes, .. } if bytes.as_ref().len() == 32)
    ));
    accepted(&mut e, Input::GrantWindow { id, bytes: 64 });
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelWindowAdjust {
            recipient: 17,
            bytes: 64
        }
    )));
    assert_eq!(e.channels.get(id as usize).unwrap().receive_window, 64);
}

/// RFC 4254 section 5.2: queued normal and extended output both reserve peer window.
#[test]
fn outgoing_data_respects_window_and_maximum_packet() {
    let mut e = connected();
    let id = channel(&mut e, 17, 40, 24);
    assert!(matches!(
        step(
            &mut e,
            Input::SendData {
                id,
                code: None,
                bytes: b(&[0; 25])
            }
        ),
        Observation::Refused
    ));
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: None,
            bytes: b(&[0; 24]),
        },
    );
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: Some(1),
            bytes: b(&[0; 16]),
        },
    );
    assert_eq!(e.channels.get(id as usize).unwrap().send_window, 0);
    assert!(matches!(
        step(
            &mut e,
            Input::SendData {
                id,
                code: None,
                bytes: b(b"x")
            }
        ),
        Observation::Refused
    ));
    let out = messages(&mut e);
    assert!(
        out.iter()
            .any(|m| matches!(m, Msg::ChannelData { data, .. } if data.as_ref().len() == 24))
    );
    assert!(
        out.iter().any(
            |m| matches!(m, Msg::ChannelExtendedData { data, .. } if data.as_ref().len() == 16)
        )
    );
    process(
        &mut e,
        Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: 8,
        },
    );
    assert_eq!(e.channels.get(id as usize).unwrap().send_window, 8);
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: None,
            bytes: b(&[0; 8]),
        },
    );
}

/// RFC 4254 section 5.2: local grants cannot increase a receive window past the uint32 limit.
#[test]
fn window_grants_do_not_wrap() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Input::GrantWindow {
            id,
            bytes: u32::MAX - 64,
        },
    );
    messages(&mut e);
    assert!(matches!(
        step(&mut e, Input::GrantWindow { id, bytes: 1 }),
        Observation::Refused
    ));
    assert_eq!(
        e.channels.get(id as usize).unwrap().receive_window,
        u32::MAX
    );
}

/// RFC 4254 section 5.3: EOF consumes no window and reverse data is still permitted.
#[test]
fn peer_eof_preserves_reverse_direction_at_zero_window() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[0; 32]),
        },
    );
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&[0; 32]),
        },
    );
    process(&mut e, Msg::ChannelEof { recipient: id });
    assert!(e.step(Input::DeliverEof { id }).is_none());
    accepted(&mut e, Input::Read { id, bytes: 32 });
    accepted(&mut e, Input::Read { id, bytes: 32 });
    accepted(&mut e, Input::DeliverEof { id });
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Eof { id: eof } if *eof == id))
    );
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: None,
            bytes: b(b"reverse"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelData { recipient: 17, .. }))
    );
}

/// RFC 4254 section 5.3: once local EOF is sent, normal and extended output must stop.
#[test]
fn local_eof_stops_output_but_keeps_input() {
    let mut e = connected();
    let id = channel(&mut e, 17, 0, 32);
    accepted(&mut e, Input::EndOutput { id });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelEof { recipient: 17 }))
    );
    for code in [None, Some(1)] {
        assert!(matches!(
            step(
                &mut e,
                Input::SendData {
                    id,
                    code,
                    bytes: b(b"x")
                }
            ),
            Observation::Refused
        ));
    }
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"reverse"),
        },
    );
    accepted(&mut e, Input::Read { id, bytes: 7 });
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::Data { .. }))
    );
}

/// RFC 4254 section 5.3: peer CLOSE requires a response even without preceding EOF.
#[test]
fn peer_close_without_eof_is_answered_and_retires() {
    let mut e = connected();
    let id = channel(&mut e, 17, 0, 32);
    process(&mut e, Msg::ChannelClose { recipient: id });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelClose { recipient: 17 }))
    );
    accepted(&mut e, Input::Retire { id });
    assert!(e.channels.get(id as usize).is_none());
}

/// RFC 4254 section 5.3: crossed close messages need no second response.
#[test]
fn crossed_close_is_not_sent_twice() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(&mut e, Input::CloseChannel { id });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelClose { .. }))
    );
    assert!(e.step(Input::Retire { id }).is_none());
    process(&mut e, Msg::ChannelClose { recipient: id });
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelClose { .. }))
    );
    accepted(&mut e, Input::Retire { id });
    assert!(e.channels.get(id as usize).is_none());
}

/// RFC 4254 section 5.3: CLOSE must terminate local channel output.
#[test]
fn local_close_stops_output_and_preserves_queued_data_order() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: None,
            bytes: b(b"data"),
        },
    );
    accepted(&mut e, Input::CloseChannel { id });
    assert!(matches!(
        step(
            &mut e,
            Input::SendData {
                id,
                code: None,
                bytes: b(b"late")
            }
        ),
        Observation::Refused
    ));
    let out = messages(&mut e);
    let data = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelData { .. }))
        .unwrap();
    let close = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelClose { .. }))
        .unwrap();
    assert!(data < close);
}

/// RFC 4254 section 5.4: unsupported requests fail only when want-reply is true.
#[test]
fn channel_requests_obey_want_reply() {
    for want_reply in [true, false] {
        let mut e = connected();
        let id = channel(&mut e, 17, 64, 32);
        request(
            &mut e,
            id,
            want_reply,
            ChanReq::Other {
                label: b(b"unknown@example.org"),
                data: b(b""),
            },
        );
        accepted(&mut e, Input::AnswerRequest { id, accepted: true });
        let out = messages(&mut e);
        assert_eq!(
            out.iter()
                .any(|m| matches!(m, Msg::ChannelFailure { recipient: 17 })),
            want_reply
        );
        assert!(!out.iter().any(|m| matches!(m, Msg::ChannelSuccess { .. })));
    }
}

/// RFC 4254 section 5.4: replies are ordered per channel while separate channels may interleave.
#[test]
fn channel_request_reply_order_is_per_channel() {
    let mut e = connected();
    let a = channel(&mut e, 17, 64, 32);
    let c = channel(&mut e, 29, 64, 32);
    request(&mut e, a, true, ChanReq::Shell);
    request(
        &mut e,
        a,
        true,
        ChanReq::Other {
            label: b(b"unknown@example.org"),
            data: b(b""),
        },
    );
    request(&mut e, c, true, ChanReq::Shell);
    for id in [c, a, a] {
        accepted(&mut e, Input::AnswerRequest { id, accepted: true });
    }
    let out = messages(&mut e);
    let independent = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelSuccess { recipient: 29 }))
        .unwrap();
    let success = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelSuccess { recipient: 17 }))
        .unwrap();
    let failure = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelFailure { recipient: 17 }))
        .unwrap();
    assert!(independent < success && success < failure);
}

/// RFC 4254 section 6.5: one successful shell, exec or subsystem is allowed per session.
#[test]
fn program_start_success_is_shared_across_request_kinds() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    request(&mut e, id, true, ChanReq::Shell);
    accepted(&mut e, Input::AnswerRequest { id, accepted: true });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelSuccess { .. }))
    );
    for r in [
        ChanReq::Exec {
            command: b(b"true"),
        },
        ChanReq::Subsystem { label: b(b"sftp") },
    ] {
        request(&mut e, id, true, r);
        accepted(&mut e, Input::AnswerRequest { id, accepted: true });
        assert!(
            messages(&mut e)
                .iter()
                .any(|m| matches!(m, Msg::ChannelFailure { .. }))
        );
    }
}

/// RFC 4254 section 6.5: a rejected start does not prevent a later successful start.
#[test]
fn failed_program_start_can_be_retried() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    request(
        &mut e,
        id,
        true,
        ChanReq::Subsystem {
            label: b(b"absent"),
        },
    );
    accepted(
        &mut e,
        Input::AnswerRequest {
            id,
            accepted: false,
        },
    );
    messages(&mut e);
    request(&mut e, id, true, ChanReq::Shell);
    accepted(&mut e, Input::AnswerRequest { id, accepted: true });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelSuccess { .. }))
    );
}

/// RFC 4254 section 6.10: exit status is sent without a reply request, before CLOSE.
#[test]
fn exit_status_precedes_close() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    accepted(
        &mut e,
        Input::ProgramExit {
            id,
            exit: Box::new(ChanReq::ExitStatus { status: 0 }),
        },
    );
    accepted(&mut e, Input::CloseAfterExit { id });
    let out = messages(&mut e);
    let status = out.iter().position(|m| matches!(m, Msg::ChannelRequest { want_reply: false, request, .. } if matches!(**request, ChanReq::ExitStatus { .. }))).unwrap();
    let close = out
        .iter()
        .position(|m| matches!(m, Msg::ChannelClose { .. }))
        .unwrap();
    assert!(status < close);
}

fn x11() -> ChanType<Buf> {
    ChanType::X11 {
        addr: b(b"127.0.0.1"),
        port: 40000,
    }
}

/// RFC 4254 section 6.3.2: unsolicited X11 channels must be rejected.
#[test]
fn unsolicited_x11_is_rejected() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(x11()),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 17,
            reason: 1,
            ..
        }
    )));
}

/// RFC 4254 section 6.3.1: "No more connections will be forwarded after the first."
/// A single-connection grant spent by an X11 open that arrives before the request's
/// CHANNEL_SUCCESS stays spent.
#[test]
fn x11_success_reply_does_not_restore_spent_single_grant() {
    let mut e = connected();
    accepted(&mut e, Input::OpenLocal(Box::new(ChanType::Session)));
    let session = messages(&mut e)
        .into_iter()
        .find_map(|m| match m {
            Msg::ChannelOpen { sender, .. } => Some(sender),
            _ => None,
        })
        .unwrap();
    process(
        &mut e,
        Msg::ChannelOpenConfirmation {
            recipient: session,
            sender: 17,
            window: 64,
            max_packet: 32,
            data: b(b""),
        },
    );
    notices(&mut e);
    accepted(
        &mut e,
        Input::ChannelRequest {
            id: session,
            want_reply: true,
            request: Box::new(ChanReq::X11Req {
                single: true,
                protocol: b(b"MIT-MAGIC-COOKIE-1"),
                cookie: b(b"cookie"),
                screen: 0,
            }),
        },
    );
    messages(&mut e);
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 29,
            window: 64,
            max_packet: 32,
            kind: Box::new(x11()),
        },
    );
    let first = notices(&mut e)
        .into_iter()
        .find_map(|n| match n {
            Notice::OpenRequested { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    accepted(
        &mut e,
        Input::AnswerOpen {
            id: first,
            accepted: true,
            reason: 1,
        },
    );
    messages(&mut e);
    notices(&mut e);
    process(&mut e, Msg::ChannelSuccess { recipient: session });
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 31,
            window: 64,
            max_packet: 32,
            kind: Box::new(x11()),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 31,
            reason: 1,
            ..
        }
    )));
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4253 section 8: an out-of-range peer DH value aborts key exchange.
#[test]
fn invalid_dh_value_aborts_key_exchange() {
    let mut e = identified();
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    messages(&mut e);
    receive(&mut e, Msg::KexdhInit { e: 0 });
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Disconnect { reason: 3, .. }))
    );
    assert!(e.closed);
}

/// RFC 4253 sections 6.4 and 9: packet sequence numbers continue across a rekey.
#[test]
fn sequence_numbers_continue_across_rekey() {
    let mut e = connected();
    let send = e.send_sequence;
    let receive = e.receive_sequence;
    let out = exchange(&mut e, offer());
    let mut expected = send;
    for o in out {
        if let TransportOutput::Packet(p) = o {
            assert_eq!(p.sequence, expected);
            expected = expected.wrapping_add(1);
        }
    }
    assert!(e.receive_sequence > receive);
    assert_eq!(e.send_sequence, expected);
}

fn signed_key(e: &Engine, key: &[u8]) -> AuthMethod<Buf> {
    let fields = [
        Field::Str(e.session_id.clone().unwrap()),
        Field::Byte(50),
        Field::Str(b(b"alice")),
        Field::Str(b(b"ssh-connection")),
        Field::Name(Method::Publickey),
        Field::Byte(1),
        Field::Str(b(b"ssh-rsa")),
        Field::Str(b(key)),
        Field::Str(b(key)),
    ];
    AuthMethod::PublickeySigned {
        alg: b(b"ssh-rsa"),
        key: b(key),
        sig: digest(&fields),
    }
}

/// RFC 4252 section 7: authorized signed public keys can complete authentication without a probe.
#[test]
fn signed_public_key_can_authenticate_without_probe() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    let method = signed_key(&e, b"key");
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// russh src/server/encrypted.rs:tests::signed_publickey_request_cannot_reuse_pk_ok_for_a_different_key; RFC 4252 section 7.
#[test]
fn public_key_probe_does_not_authorize_another_key() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    let method = signed_key(&e, b"unauthorized");
    failure(&auth(&mut e, b"alice", b"ssh-connection", method), false);
}

/// RFC 4252 section 5.1: a later request abandons a public key continuation without an extra failure.
#[test]
fn password_can_replace_public_key_continuation() {
    let mut e = auth_started();
    e.accounts.keys = true;
    auth(
        &mut e,
        b"alice",
        b"ssh-connection",
        AuthMethod::PublickeyQuery {
            alg: b(b"ssh-rsa"),
            blob: b(b"key"),
        },
    );
    let out = auth(&mut e, b"alice", b"ssh-connection", password());
    assert!(out.iter().any(|m| matches!(m, Msg::UserauthSuccess)));
    assert!(
        !out.iter()
            .any(|m| matches!(m, Msg::UserauthFailureMethods { .. }))
    );
}

/// RFC 4252 section 7: accepted public key probes are not failed authentication attempts.
#[test]
fn public_key_probes_do_not_consume_failure_budget() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.settings.max_failures = 1;
    for _ in 0..3 {
        let out = auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PublickeyQuery {
                alg: b(b"ssh-rsa"),
                blob: b(b"key"),
            },
        );
        assert!(out.iter().any(|m| matches!(m, Msg::UserauthPkOk { .. })));
        assert!(!e.closed);
    }
}

/// RFC 4254 section 5.3: receipt of CLOSE stops all local output on the channel.
#[test]
fn peer_close_stops_normal_and_extended_output() {
    let mut e = connected();
    let id = channel(&mut e, 17, 64, 32);
    process(&mut e, Msg::ChannelClose { recipient: id });
    messages(&mut e);
    for code in [None, Some(1)] {
        assert!(matches!(
            step(
                &mut e,
                Input::SendData {
                    id,
                    code,
                    bytes: b(b"late")
                }
            ),
            Observation::Refused
        ));
    }
    assert!(matches!(
        step(&mut e, Input::EndOutput { id }),
        Observation::Refused
    ));
}

/// RFC 4254 section 7.1: incoming forwarded opens remain permitted until cancellation is acknowledged.
#[test]
fn pending_cancellation_preserves_in_flight_forwarded_opens() {
    let mut e = connected();
    ask_remote_forward(
        &mut e,
        GlobalReq::TcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    ask_remote_forward(
        &mut e,
        GlobalReq::CancelTcpipForward {
            addr: b(b"localhost"),
            port: 2222,
        },
    );
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
    process(&mut e, Msg::RequestSuccess { data: b(b"") });
    notices(&mut e);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 29,
            window: 64,
            max_packet: 32,
            kind: Box::new(forwarded(2222)),
        },
    );
    assert!(messages(&mut e).iter().any(|m| matches!(
        m,
        Msg::ChannelOpenFailure {
            recipient: 29,
            reason: 1,
            ..
        }
    )));
}

/// OpenSSH regress/forwarding.sh; RFC 4254 section 7.2: direct TCP channels do not require a prior forwarding request.
#[test]
fn direct_tcp_channel_needs_no_global_forward_request() {
    let mut e = connected();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::DirectTcpip {
                host: b(b"localhost"),
                port: 2222,
                orig_addr: b(b"127.0.0.1"),
                orig_port: 40000,
            }),
        },
    );
    assert!(
        notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4252 section 6: connection messages before authentication require disconnection.
#[test]
fn connection_messages_before_authentication_disconnect() {
    let mut e = auth_started();
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 17,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::Session),
        },
    );
    assert!(e.closed);
    assert!(
        !notices(&mut e)
            .iter()
            .any(|n| matches!(n, Notice::OpenRequested { .. }))
    );
}

/// RFC 4252 section 7: unsupported public key algorithms must be rejected.
#[test]
fn unsupported_public_key_algorithm_is_rejected() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    failure(
        &auth(
            &mut e,
            b"alice",
            b"ssh-connection",
            AuthMethod::PublickeyQuery {
                alg: b(b"unknown@example.org"),
                blob: b(b"key"),
            },
        ),
        false,
    );
}

/// RFC 4252 section 7: a signature is bound to the user and service fields of its request.
#[test]
fn public_key_signature_cannot_cross_request_principals() {
    for (user, service) in [
        (b"bob".as_slice(), b"ssh-connection".as_slice()),
        (b"alice", b"other-service"),
    ] {
        let mut e = auth_started();
        e.accounts.keys = true;
        e.world.plans = vec![vec![Method::Publickey]];
        let method = signed_key(&e, b"key");
        failure(&auth(&mut e, user, service, method), false);
    }
}

/// RFC 4253 sections 7.2 and 9: authentication after rekey keeps the original session identifier.
#[test]
fn authentication_after_rekey_uses_first_session_identifier() {
    let mut e = auth_started();
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    let method = signed_key(&e, b"key");
    exchange(&mut e, offer());
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// RFC 4253 section 7.1: responding to crossed rekey offers sends no additional KEXINIT.
#[test]
fn crossed_rekey_does_not_repeat_kexinit() {
    let mut e = connected();
    accepted(&mut e, Input::Rekey);
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    receive(&mut e, Msg::KexdhInit { e: power(2, 12345) });
    messages(&mut e);
    receive(&mut e, Msg::Newkeys);
    assert!(!e.closed);
}

/// RFC 4253 sections 7.1 and 9: peer-initiated rekey gets an offer and new keys.
#[test]
fn peer_rekey_gets_a_server_offer() {
    let mut e = connected();
    let epoch = e.send_epoch;
    let out = exchange(&mut e, offer());
    assert!(
        out.iter().any(
            |o| matches!(o, TransportOutput::Packet(p) if matches!(p.message, Msg::Kexinit(_)))
        )
    );
    assert_eq!(e.send_epoch, epoch + 1);
    assert_eq!(e.receive_epoch, epoch + 1);
}

/// RFC 4253 section 11.4: unknown message replies retain order and the original packet sequence.
#[test]
fn unknown_message_replies_keep_sequences_across_ignored_packets() {
    let mut e = connected();
    let first = e.receive_sequence;
    process(
        &mut e,
        Msg::Unrecognized {
            number: 200,
            body: b(b""),
        },
    );
    receive(
        &mut e,
        Msg::Ignore {
            data: b(b"ignored"),
        },
    );
    let second = e.receive_sequence;
    process(
        &mut e,
        Msg::Unrecognized {
            number: 201,
            body: b(b""),
        },
    );
    let out = messages(&mut e);
    let a = out
        .iter()
        .position(|m| matches!(m, Msg::Unimplemented { sequence } if *sequence == first))
        .unwrap();
    let c = out
        .iter()
        .position(|m| matches!(m, Msg::Unimplemented { sequence } if *sequence == second))
        .unwrap();
    assert!(a < c);
}

/// RFC 4252 section 7: user authentication algorithms are independent of transport host-key choice.
#[test]
fn public_key_authentication_is_independent_of_transport_host_key() {
    let mut e = identified();
    let mut k = offer();
    k.host_key = bs(&[b"ssh-dss"]);
    exchange(&mut e, k);
    process(
        &mut e,
        Msg::ServiceRequest {
            label: b(b"ssh-userauth"),
        },
    );
    messages(&mut e);
    e.accounts.keys = true;
    e.world.plans = vec![vec![Method::Publickey]];
    let method = signed_key(&e, b"key");
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

fn hostbased(e: &Engine, valid_signature: bool) -> AuthMethod<Buf> {
    let fields = [
        Field::Str(e.session_id.clone().unwrap()),
        Field::Byte(50),
        Field::Str(b(b"alice")),
        Field::Str(b(b"ssh-connection")),
        Field::Name(Method::Hostbased),
        Field::Str(b(b"ssh-rsa")),
        Field::Str(b(b"host-key")),
        Field::Str(b(b"client.example.org")),
        Field::Str(b(b"client-user")),
        Field::Str(b(b"host-key")),
    ];
    AuthMethod::Hostbased {
        alg: b(b"ssh-rsa"),
        key: b(b"host-key"),
        host: b(b"client.example.org"),
        client_user: b(b"client-user"),
        sig: if valid_signature {
            digest(&fields)
        } else {
            b(b"invalid")
        },
    }
}

/// RFC 4252 section 9: hostbased authentication requires host ownership, login permission and signature.
#[test]
fn hostbased_checks_each_authorization_and_signature() {
    for (host_allowed, login_allowed, signature) in [
        (false, true, true),
        (true, false, true),
        (true, true, false),
    ] {
        let mut e = auth_started();
        e.world.plans = vec![vec![Method::Hostbased]];
        e.world.host_allowed = host_allowed;
        e.world.login_allowed = login_allowed;
        let method = hostbased(&e, signature);
        failure(&auth(&mut e, b"alice", b"ssh-connection", method), false);
    }
    let mut e = auth_started();
    e.world.plans = vec![vec![Method::Hostbased]];
    let method = hostbased(&e, true);
    assert!(
        auth(&mut e, b"alice", b"ssh-connection", method)
            .iter()
            .any(|m| matches!(m, Msg::UserauthSuccess))
    );
}

/// OpenSSH regress/forwarding.sh; RFC 4254 section 7.2: forwarded TCP channels survive session closure.
#[test]
fn closing_session_does_not_close_direct_tcp_channel() {
    let mut e = connected();
    let session = channel(&mut e, 17, 64, 32);
    process(
        &mut e,
        Msg::ChannelOpen {
            sender: 29,
            window: 64,
            max_packet: 32,
            kind: Box::new(ChanType::DirectTcpip {
                host: b(b"localhost"),
                port: 2222,
                orig_addr: b(b"127.0.0.1"),
                orig_port: 40000,
            }),
        },
    );
    let id = notices(&mut e)
        .into_iter()
        .find_map(|n| match n {
            Notice::OpenRequested { id, .. } => Some(id),
            _ => None,
        })
        .unwrap();
    accepted(
        &mut e,
        Input::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    messages(&mut e);
    notices(&mut e);
    process(&mut e, Msg::ChannelClose { recipient: session });
    messages(&mut e);
    accepted(&mut e, Input::Retire { id: session });
    notices(&mut e);
    accepted(
        &mut e,
        Input::SendData {
            id,
            code: None,
            bytes: b(b"data"),
        },
    );
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::ChannelData { recipient: 29, .. }))
    );
    process(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"reply"),
        },
    );
    accepted(&mut e, Input::Read { id, bytes: 5 });
    assert!(notices(&mut e).iter().any(|n| matches!(n, Notice::Data { id: channel, bytes, .. } if *channel == id && bytes.as_ref().len() == 5)));
}

/// RFC 4251 section 9.3.3: sequence numbers must not wrap without changing keys.
#[test]
fn stalled_rekey_cannot_wrap_sequence_under_unchanged_keys() {
    let mut e = connected();
    accepted(&mut e, Input::Rekey);
    messages(&mut e);
    // Seed a sequence already used under these keys, compressing the preceding packets.
    let compressed = (1u64 << 32) - u64::from(e.send_sequence);
    e.transmitted += compressed * 64;
    e.sent_under_keys += compressed;
    e.send_sequence = 0;
    accepted(&mut e, Input::SendGeneric(Msg::Ignore { data: b(b"") }));
    let epoch = e.send_epoch;
    assert!(
        flush(&mut e).iter().any(
            |o| matches!(o, TransportOutput::Packet(p) if p.sequence == 0 && p.epoch == epoch)
        )
    );
    // Compress a full cycle of generic packets while the peer withholds its KEXINIT.
    // Accounting cannot start another exchange while this one remains active.
    let compressed = u64::from(u32::MAX) - u64::from(e.send_sequence);
    e.transmitted += compressed * 64;
    e.sent_under_keys += compressed;
    e.send_sequence = u32::MAX;
    let mut out = Vec::new();
    for _ in 0..2 {
        e.step(Input::SendGeneric(Msg::Ignore { data: b(b"") }));
        out.extend(flush(&mut e));
    }
    assert!(
        !out.iter().any(
            |o| matches!(o, TransportOutput::Packet(p) if p.sequence == 0 && p.epoch == epoch)
        )
    );
}

/// RFC 4251 section 9.3.3: while the peer withholds its KEXINIT, the last sequence
/// number left under the current keys carries DISCONNECT KEY_EXCHANGE_FAILED (RFC 4253
/// section 11.1), and no packet repeats a sequence number under those keys.
#[test]
fn stalled_rekey_spends_last_sequence_on_disconnect() {
    let mut e = connected();
    accepted(&mut e, Input::Rekey);
    messages(&mut e);
    let epoch = e.send_epoch;
    // The first sequence number stamped under these keys.
    let first = e.send_sequence.wrapping_sub(e.sent_under_keys as u32);
    // Compress generic packets until two sequence numbers are left under these keys.
    let compressed = (1u64 << 32) - 2 - e.sent_under_keys;
    e.transmitted += compressed * 64;
    e.sent_under_keys += compressed;
    e.send_sequence = e.send_sequence.wrapping_add(compressed as u32);
    let mut out = Vec::new();
    for _ in 0..3 {
        e.step(Input::SendGeneric(Msg::Ignore { data: b(b"") }));
        out.extend(flush(&mut e));
    }
    let sent: Vec<_> = out
        .iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) if p.epoch == epoch => Some(p),
            _ => None,
        })
        .collect();
    assert!(sent.iter().all(|p| p.sequence != first));
    assert!(
        sent.windows(2)
            .all(|w| w[1].sequence == w[0].sequence.wrapping_add(1))
    );
    assert!(matches!(
        sent.last().map(|p| &p.message),
        Some(Msg::Disconnect { reason: 3, .. })
    ));
    assert!(e.closed);
}

/// RFC 4251 section 9.3.2: "rekeying SHOULD happen after 2**28 packets at the very
/// most". The seed adds packets but no bytes, so only the packet count can start the
/// exchange.
#[test]
fn rekey_begins_after_two_to_the_28_packets() {
    let mut e = connected();
    let compressed = (1u64 << 28) - 2 - e.sent_under_keys;
    e.sent_under_keys += compressed;
    e.send_sequence = e.send_sequence.wrapping_add(compressed as u32);
    accepted(&mut e, Input::SendGeneric(Msg::Ignore { data: b(b"") }));
    assert!(
        !messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
    accepted(&mut e, Input::SendGeneric(Msg::Ignore { data: b(b"") }));
    assert!(
        messages(&mut e)
            .iter()
            .any(|m| matches!(m, Msg::Kexinit(_)))
    );
}
