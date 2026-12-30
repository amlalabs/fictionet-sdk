//! Property tests. The world here is a stand-in: its hash, signature and
//! Diffie-Hellman group are small deterministic functions, not
//! cryptography. They exist to drive the engine through whole exchanges.

use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec;
use alloc::vec::Vec;
use std::collections::VecDeque;

use crate::engine::{
    CONNECTION_LOST, KEY_EXCHANGE_FAILED, NO_MORE_AUTH_METHODS, Settings, Ssh, negotiate,
};
use crate::ring::{Ordered, Ring, Slab};
use crate::step::{Below, Command, TakeError, preamble_ok};
use crate::types::{
    AuthMethod, AuthRequest, ChanReq, ChanType, GlobalReq, Ident, KexInit, Method, Msg, Negotiated,
    Notice, Ready, TerminalMode, TransportOutput,
};
use crate::world::{Accounts, Bytes, Field, Forward, Group, HashAlg, World};
use fictionet_core::Time;

mod limits;
#[path = "../tests/support/send.rs"]
mod send;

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
    fn dh_public(&self, _: Group, draw: u64) -> u64 {
        power(2, exponent(draw))
    }
    fn dh_shared(&self, _: Group, draw: u64, e: &u64) -> u64 {
        power(*e, exponent(draw))
    }
    fn dh_in_range(&self, _: Group, x: &u64) -> bool {
        1 < *x && *x < P - 1
    }
    fn hash(&self, alg: HashAlg, fields: &[Field<Buf, u64>]) -> Buf {
        // A 20-octet stand-in for SHA-1, and a 32-octet one for SHA-256:
        // the first followed by its first 12 octets.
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
        service.as_ref() == b"ssh-connection"
    }
    fn plans(&self, user: &Buf, _: &Buf) -> &[Vec<Method>] {
        if user.as_ref() == b"alice" {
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
        false
    }
    fn host_key_belongs(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }
    fn host_login_allowed(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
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
        matches!(kind, ChanType::Session | ChanType::DirectTcpip { .. })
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
    fn port_available(&self, granted: &Ordered<Forward<Buf>>, _: &Buf, port: u32) -> bool {
        (0..granted.len()).all(|at| granted.get(at).is_none_or(|f| f.port != port))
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
#[derive(Clone, Default)]
struct Store {
    passwords: Vec<(Vec<u8>, Vec<u8>)>,
}

impl Accounts<Buf> for Store {
    fn known(&self, user: &Buf) -> bool {
        user.as_ref() == b"alice"
    }
    fn expired(&self, _: &Buf) -> bool {
        false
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
    fn key_authorized(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }
    fn set_password(&mut self, user: &Buf, password: Buf) {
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
        kept_limit: 8,
        inbox_payload_limit: 1_048_576,
        notice_limit: 8,
        transport_limit: 8,
        output_limit: 8,
        ready_limit: 16,
        held_limit: 16,
        global_limit: 4,
        request_limit: 4,
        channel_limit: 4,
        buffer_limit: 4,
    }
}

type Engine = Ssh<Buf, TestWorld, Store>;
type Out = TransportOutput<Buf, u64, Material>;

fn engine() -> Engine {
    Ssh::new(
        Time(0),
        settings(),
        TestWorld {
            plans: vec![vec![Method::Password]],
            payload_limit_bytes: 32768,
        },
        Store::default(),
    )
    .expect("valid settings")
}

fn builds(s: Settings) -> bool {
    let world = TestWorld {
        plans: vec![],
        payload_limit_bytes: 32768,
    };
    Ssh::<Buf, TestWorld, Store>::new(Time(0), s, world, Store::default()).is_some()
}

#[test]
fn new_refuses_a_zero_channel_or_buffer_limit() {
    assert!(builds(settings()));
    assert!(!builds(Settings {
        channel_limit: 0,
        ..settings()
    }));
    assert!(!builds(Settings {
        buffer_limit: 0,
        ..settings()
    }));
    assert!(!builds(Settings {
        held_limit: 0,
        ..settings()
    }));
    assert!(!builds(Settings {
        kept_limit: 0,
        ..settings()
    }));
    assert!(!builds(Settings {
        inbox_payload_limit: 0,
        ..settings()
    }));
    // A record counts its payload in 32 bits.
    assert!(builds(Settings {
        inbox_payload_limit: u64::from(u32::MAX),
        ..settings()
    }));
    assert!(!builds(Settings {
        inbox_payload_limit: u64::from(u32::MAX) + 1,
        ..settings()
    }));
}

/// Every table is allocated by `new`; a limit no table could be laid out
/// with is refused instead of panicking in `Vec::with_capacity`.
#[test]
fn new_refuses_limits_past_limit_max() {
    let over: [fn(usize) -> Settings; 11] = [
        |n| Settings {
            inbox_limit: n,
            ..settings()
        },
        |n| Settings {
            kept_limit: n,
            ..settings()
        },
        |n| Settings {
            notice_limit: n,
            ..settings()
        },
        |n| Settings {
            transport_limit: n,
            ..settings()
        },
        |n| Settings {
            output_limit: n,
            ..settings()
        },
        |n| Settings {
            ready_limit: n,
            ..settings()
        },
        |n| Settings {
            held_limit: n,
            ..settings()
        },
        |n| Settings {
            global_limit: n,
            ..settings()
        },
        |n| Settings {
            request_limit: n,
            ..settings()
        },
        |n| Settings {
            channel_limit: n,
            ..settings()
        },
        |n| Settings {
            buffer_limit: n,
            ..settings()
        },
    ];
    for with in over {
        assert!(!builds(with(usize::MAX)));
        assert!(!builds(with(crate::engine::LIMIT_MAX + 1)));
    }
}

/// Drains every committed output.
fn drain(e: &mut Engine) -> Vec<Out> {
    let mut out = Vec::new();
    while let Some(o) = e.give_below() {
        out.push(o);
    }
    out
}

/// Drains every notice.
fn notices(e: &mut Engine) -> Vec<Notice<Buf>> {
    let mut out = Vec::new();
    while let Some(n) = e.give_above() {
        out.push(n);
    }
    out
}

/// Flushes every message the engine may send now.
fn flush(e: &mut Engine) -> Vec<Out> {
    let mut sent = Vec::new();
    loop {
        let did = e.flush_one();
        let out = drain(e);
        for o in out {
            if let TransportOutput::Packet(p) = &o {
                let epoch = p.epoch;
                let unaccounted = e.unaccounted;
                if unaccounted == Some(epoch) {
                    assert!(
                        e.take_below(e.now(), Below::Transmitted { epoch, bytes: 64 })
                            .is_ok()
                    );
                }
            }
            sent.push(o);
        }
        if !did {
            return sent;
        }
    }
}

fn receive(e: &mut Engine, m: Msg<Buf, u64>) {
    assert!(e.take_below(e.now(), (m, b(b"payload"))).is_ok());
}

fn packets(out: &[Out]) -> Vec<(u32, u64, bool, u8)> {
    out.iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) => Some((
                p.sequence,
                p.epoch,
                p.material.is_some(),
                p.message.number(),
            )),
            _ => None,
        })
        .collect()
}

/// Identification and one key exchange, from the client's side. Returns
/// every packet the server sent.
fn keyed(e: &mut Engine) -> Vec<Out> {
    assert!(e.take_above(e.now(), Command::Identify).is_ok());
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
    let mut sent = drain(e);
    let mut client = offer();
    client.kex = bs(&[b"diffie-hellman-group1-sha1"]);
    receive(e, Msg::Kexinit(Box::new(client)));
    sent.extend(flush(e));
    receive(e, Msg::KexdhInit { e: power(2, 12345) });
    sent.extend(flush(e));
    receive(e, Msg::Newkeys);
    sent.extend(flush(e));
    sent
}

#[test]
fn ring_matches_a_queue() {
    let mut seed = 7u64;
    for capacity in 0..5 {
        let mut ring = Ring::new(capacity);
        let mut model = VecDeque::new();
        for n in 0..400u32 {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let full = model.len() >= capacity;
            match (seed >> 33) % 6 {
                0 | 1 => {
                    assert_eq!(ring.push(n), !full);
                    if !full {
                        model.push_back(n);
                    }
                }
                2 => {
                    assert_eq!(ring.push_front(n), !full);
                    if !full {
                        model.push_front(n);
                    }
                }
                3 | 4 => assert_eq!(ring.pop(), model.pop_front()),
                _ => {
                    if n % 50 == 0 {
                        ring.clear();
                        model.clear();
                    }
                }
            }
            assert_eq!(ring.len(), model.len());
            assert_eq!(ring.front(), model.front());
            for k in 0..model.len() + 1 {
                assert_eq!(ring.get(k), model.get(k));
            }
        }
    }
}

#[test]
fn growing_ring_matches_a_queue() {
    let mut seed = 5u64;
    for capacity in 0..4 {
        let mut ring = Ring::new(capacity);
        let mut model = VecDeque::new();
        for n in 0..400u32 {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            if (seed >> 33).is_multiple_of(3) {
                assert_eq!(ring.pop(), model.pop_front());
            } else {
                ring.push_growing(n);
                model.push_back(n);
            }
            assert_eq!(ring.len(), model.len());
            for k in 0..model.len() + 1 {
                assert_eq!(ring.get(k), model.get(k));
            }
        }
    }
}

#[test]
fn ordered_matches_a_list() {
    let mut seed = 11u64;
    for capacity in 0..4 {
        let mut list = Ordered::new(capacity);
        let mut model = Vec::new();
        for n in 0..400u32 {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            if !(seed >> 33).is_multiple_of(3) || model.is_empty() {
                list.push(n);
                model.push(n);
            } else {
                let at = ((seed >> 40) as usize) % (model.len() + 1);
                let expected = if at < model.len() {
                    Some(model.remove(at))
                } else {
                    None
                };
                assert_eq!(list.remove(at), expected);
            }
            assert_eq!(list.len(), model.len());
            for k in 0..model.len() + 1 {
                assert_eq!(list.get(k), model.get(k));
            }
        }
    }
}

/// A slab against a list of (key, item) pairs: inserts at random keys
/// (refused when the key is held or out of range), removes by key, and the
/// order of adding is kept.
#[test]
fn slab_matches_a_keyed_list() {
    let mut seed = 5u64;
    for capacity in 0..5usize {
        let mut slab = Slab::new(capacity);
        let mut model: Vec<(usize, u32)> = Vec::new();
        for n in 0..600u32 {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let key = ((seed >> 40) as usize) % (capacity + 2);
            let held = model.iter().position(|&(k, _)| k == key);
            if (seed >> 33).is_multiple_of(2) {
                let fits = key < capacity && held.is_none();
                assert_eq!(slab.insert(key, n), fits);
                if fits {
                    model.push((key, n));
                }
            } else {
                let expected = held.map(|at| model.remove(at).1);
                assert_eq!(slab.remove(key), expected);
            }
            assert_eq!(slab.len(), model.len());
            for (pos, &(k, item)) in model.iter().enumerate() {
                assert_eq!(slab.key_at(pos), Some(k));
                assert_eq!(slab.get(k), Some(&item));
            }
            assert_eq!(slab.key_at(model.len()), None);
            for k in 0..capacity + 2 {
                let item = model.iter().find(|&&(m, _)| m == k).map(|(_, item)| item);
                assert_eq!(slab.get(k), item);
            }
        }
    }
}

#[test]
fn preamble_rule_is_utf8_without_line_ends_or_ssh_prefix() {
    let interesting: [u8; 18] = [
        0x00, 0x0a, 0x0d, b'S', b'H', b'-', 0x7f, 0x80, 0xbf, 0xc0, 0xc2, 0xdf, 0xe0, 0xed, 0xef,
        0xf0, 0xf4, 0xf5,
    ];
    let mut cases: Vec<Vec<u8>> = vec![b"SSH-".to_vec(), b"SSH-2.0-x".to_vec(), b"SSH".to_vec()];
    for &x in &interesting {
        for &y in &interesting {
            for &z in &interesting {
                cases.push(vec![x, y, z]);
                cases.push(vec![x, y]);
            }
        }
    }
    for x in 0x80u8..=0xff {
        for y in [0x80u8, 0x8f, 0x90, 0x9f, 0xa0, 0xbf] {
            cases.push(vec![0xf0 | (x & 0x07), x, y, 0x80]);
            cases.push(vec![x, y, 0x80]);
        }
    }
    for text in cases {
        let expected = core::str::from_utf8(&text).is_ok()
            && !text.contains(&10)
            && !text.contains(&13)
            && !text.starts_with(b"SSH-");
        assert_eq!(preamble_ok(&text), expected, "{text:?}");
    }
}

#[test]
fn negotiation_takes_the_clients_first_common_choice() {
    let server = offer();
    let mut client = offer();
    client.kex = bs(&[b"curve25519-sha256", b"diffie-hellman-group1-sha1"]);
    client.enc_c2s = bs(&[b"chacha20", b"3des-cbc", b"aes128-cbc"]);
    client.host_key = bs(&[b"ssh-ed25519", b"ssh-dss"]);
    let n = negotiate(&client, &server).expect("common algorithms");
    assert_eq!(n.kex.as_ref(), b"diffie-hellman-group1-sha1");
    assert_eq!(n.enc_c2s.as_ref(), b"3des-cbc");
    assert_eq!(n.host_key.as_ref(), b"ssh-dss");
    client.mac_s2c = bs(&[b"umac-64"]);
    assert!(negotiate(&client, &server).is_none());
}

#[test]
fn exchange_switches_each_direction_at_its_newkeys() {
    let mut e = engine();
    let sent = keyed(&mut e);
    let packets = packets(&sent);
    // Sequence numbers count every packet from zero, one each.
    for (k, p) in packets.iter().enumerate() {
        assert_eq!(p.0 as usize, k);
    }
    // KEXINIT, KEXDH_REPLY and NEWKEYS go out under no keys; NEWKEYS is
    // the last packet of epoch 0.
    let newkeys = packets
        .iter()
        .position(|p| p.3 == 21)
        .expect("NEWKEYS sent");
    assert!(packets[..=newkeys].iter().all(|p| p.1 == 0 && !p.2));
    assert!(packets[newkeys + 1..].iter().all(|p| p.1 == 1 && p.2));
    assert_eq!(e.send_epoch(), 1);
    assert_eq!(e.receive_epoch(), 1);
    assert!(e.exchange().is_none());
    assert!(e.session_id().is_some());
    // The receive sequence counts the three packets received.
    assert_eq!(e.receive_sequence(), 3);
}

#[test]
fn a_wrong_guess_discards_exactly_the_next_packet() {
    let mut e = engine();
    assert!(e.take_above(e.now(), Command::Identify).is_ok());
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
    let mut client = offer();
    client.kex = bs(&[b"ecdh-sha2-nistp256", b"diffie-hellman-group1-sha1"]);
    client.first_kex_follows = true;
    receive(&mut e, Msg::Kexinit(Box::new(client)));
    flush(&mut e);
    // The guessed packet is ignored, whatever it is.
    receive(&mut e, Msg::Newkeys);
    assert!(!e.is_closed());
    assert_eq!(e.receive_epoch(), 0);
    // The real exchange then proceeds.
    receive(&mut e, Msg::KexdhInit { e: power(2, 99) });
    flush(&mut e);
    receive(&mut e, Msg::Newkeys);
    assert_eq!(e.receive_epoch(), 1);
    assert_eq!(e.receive_sequence(), 4);
}

/// Identifies both sides and receives the client's KEXINIT.
fn guessed(e: &mut Engine, client: KexInit<Buf>) {
    assert!(e.take_above(e.now(), Command::Identify).is_ok());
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
    receive(e, Msg::Kexinit(Box::new(client)));
    flush(e);
}

#[test]
fn a_guess_is_wrong_when_the_preferred_algorithms_differ() {
    // RFC 4253 section 7: both sides support both groups, in different
    // orders. Negotiation picks the client's first, so the client's guess
    // matches the chosen algorithm, but the server prefers the other one:
    // the guess is wrong and the next packet is ignored.
    let mut e = engine();
    let mut client = offer();
    client.kex.swap(0, 1);
    client.first_kex_follows = true;
    guessed(&mut e, client);
    receive(&mut e, Msg::Newkeys);
    assert!(!e.is_closed());
    assert_eq!(e.receive_epoch(), 0);
    assert_eq!(e.receive_sequence(), 2);
    receive(&mut e, Msg::KexdhInit { e: power(2, 99) });
    flush(&mut e);
    receive(&mut e, Msg::Newkeys);
    assert!(!e.is_closed());
    assert_eq!(e.receive_epoch(), 1);
    assert_eq!(e.receive_sequence(), 4);
}

#[test]
fn a_guess_is_right_when_the_preferred_algorithms_match() {
    let mut e = engine();
    let mut client = offer();
    client.first_kex_follows = true;
    guessed(&mut e, client);
    // The guessed KEXDH_INIT is the real one.
    receive(&mut e, Msg::KexdhInit { e: power(2, 99) });
    flush(&mut e);
    receive(&mut e, Msg::Newkeys);
    assert!(!e.is_closed());
    assert_eq!(e.receive_epoch(), 1);
    assert_eq!(e.receive_sequence(), 3);
}

fn userauth(e: &mut Engine, password: &[u8]) {
    receive(
        e,
        Msg::ServiceRequest {
            label: b(b"ssh-userauth"),
        },
    );
    assert!(e.process_one());
    flush(e);
    receive(
        e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(b"alice"),
            service: b(b"ssh-connection"),
            method: AuthMethod::Password {
                password: b(password),
            },
        })),
    );
    assert!(e.process_one());
}

#[test]
fn debug_text_is_filtered_before_display() {
    let mut e = engine();
    keyed(&mut e);
    notices(&mut e);
    receive(
        &mut e,
        Msg::Debug {
            always: true,
            text: b(b"ok\x1b[2Jdone"),
            lang: b(b""),
        },
    );
    receive(
        &mut e,
        Msg::Debug {
            always: false,
            text: b(b"hidden"),
            lang: b(b""),
        },
    );
    let shown: Vec<Vec<u8>> = notices(&mut e)
        .iter()
        .filter_map(|n| match n {
            Notice::Display { text } => Some(text.as_ref().to_vec()),
            _ => None,
        })
        .collect();
    assert_eq!(shown, vec![b"ok[2Jdone".to_vec()]);
}

#[test]
fn a_correct_password_authenticates_once() {
    let mut e = engine();
    keyed(&mut e);
    notices(&mut e);
    userauth(&mut e, b"secret");
    let sent = packets(&flush(&mut e));
    assert!(sent.iter().any(|p| p.3 == 52), "USERAUTH_SUCCESS sent");
    assert!(e.authentication().accepted);
    let n = notices(&mut e);
    let authenticated = n
        .iter()
        .filter(|n| matches!(n, Notice::Authenticated { .. }))
        .count();
    assert_eq!(authenticated, 1);
    assert!(e.connection_active());
}

#[test]
fn a_wrong_password_fails_and_counts() {
    let mut e = engine();
    keyed(&mut e);
    userauth(&mut e, b"guess");
    let sent = packets(&flush(&mut e));
    assert!(sent.iter().any(|p| p.3 == 51), "USERAUTH_FAILURE sent");
    assert!(!e.authentication().accepted);
    assert_eq!(e.authentication().failures, 1);
    assert!(!e.authentication().busy);
}

/// Logs in and opens one session channel from the client.
fn session(e: &mut Engine) -> u32 {
    keyed(e);
    userauth(e, b"secret");
    flush(e);
    notices(e);
    receive(
        e,
        Msg::ChannelOpen {
            sender: 7,
            window: 1000,
            max_packet: 500,
            kind: Box::new(ChanType::Session),
        },
    );
    assert!(e.process_one());
    let id = match notices(e).as_slice() {
        [Notice::OpenRequested { id, .. }] => *id,
        _ => panic!("one open requested"),
    };
    let r = e.take_above(
        e.now(),
        Command::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    assert!(matches!(r, Ok(())));
    flush(e);
    id
}

fn buffered(e: &Engine, id: u32) -> usize {
    let pos = e.find_channel(id).expect("channel");
    let ch = e.channels().get(pos).expect("channel");
    let mut total = 0;
    for k in 0..ch.buffered.len() {
        total += ch.buffered.get(k).expect("segment").bytes.as_ref().len();
    }
    total
}

#[test]
fn received_data_never_exceeds_the_window() {
    let mut e = engine();
    let id = session(&mut e);
    let window = settings().receive_window as usize;
    let mut offered = 0;
    for size in [10usize, 25, 0, 31, 30] {
        let data = vec![b'x'; size];
        receive(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(&data),
            },
        );
        assert!(e.process_one());
        offered += size;
        let pos = e.find_channel(id).expect("channel");
        let ch = e.channels().get(pos).expect("channel");
        // Bytes held plus window left is the window granted.
        assert_eq!(buffered(&e, id) + ch.receive_window as usize, window);
        assert_eq!(buffered(&e, id), offered.min(window));
    }
    // Reading a prefix leaves the rest, in order.
    let r = e.take_above(e.now(), Command::Read { id, bytes: 4 });
    assert!(matches!(r, Ok(())));
    assert_eq!(buffered(&e, id), window - 4);
    let read: usize = notices(&mut e)
        .iter()
        .map(|n| match n {
            Notice::Data { bytes, .. } => bytes.as_ref().len(),
            _ => 0,
        })
        .sum();
    assert_eq!(read, 4);
}

#[test]
fn peer_opens_past_the_channel_limit_fail_for_resource_shortage() {
    let mut e = engine();
    session(&mut e);
    let limit = settings().channel_limit;
    for peer in 0..limit as u32 {
        receive(
            &mut e,
            Msg::ChannelOpen {
                sender: 100 + peer,
                window: 1000,
                max_packet: 500,
                kind: Box::new(ChanType::Session),
            },
        );
        assert!(e.process_one());
    }
    // One channel and limit - 1 pending opens hold every slot; the last
    // open failed with reason 4 and no opening was added for it.
    assert_eq!(e.channels().len() + e.openings().len(), limit);
    let last = e.ready.get(e.ready.len() - 1).expect("a reply");
    assert!(matches!(
        last,
        Ready::OpenFailure {
            recipient,
            reason: 4,
        } if *recipient == 100 + limit as u32 - 1
    ));
    // A local open waits for room too.
    let r = e.take_above(e.now(), Command::OpenLocal(ChanType::Session));
    assert!(matches!(
        r,
        Err(TakeError::Busy(Command::OpenLocal(ChanType::Session)))
    ));
}

#[test]
fn small_data_waits_at_the_buffer_limit_until_read() {
    let mut e = engine();
    let id = session(&mut e);
    let limit = settings().buffer_limit;
    let one = |e: &mut Engine| {
        receive(
            e,
            Msg::ChannelData {
                recipient: id,
                data: b(b"x"),
            },
        )
    };
    for _ in 0..limit {
        one(&mut e);
        assert!(e.process_one());
    }
    one(&mut e);
    let segments = |e: &Engine| {
        let pos = e.find_channel(id).expect("channel");
        e.channels().get(pos).expect("channel").buffered.len()
    };
    assert_eq!(segments(&e), limit);
    assert!(!e.process_one());
    assert_eq!(e.inbox.len(), 1);
    let r = e.take_above(e.now(), Command::Read { id, bytes: 1 });
    assert!(matches!(r, Ok(())));
    assert!(e.process_one());
    assert_eq!(segments(&e), limit);
    assert!(e.inbox.is_empty());
}

/// `process_all` takes every received packet that has room, oldest first,
/// and stops at the first that waits.
#[test]
fn process_all_stops_at_the_first_packet_that_waits() {
    let mut e = engine();
    let id = session(&mut e);
    let limit = settings().buffer_limit;
    for _ in 0..=limit {
        receive(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(b"x"),
            },
        );
    }
    assert_eq!(e.process_all(), limit);
    assert_eq!(e.inbox.len(), 1);
    assert_eq!(buffered(&e, id), limit);
    assert!(!e.process_one());
    let r = e.take_above(e.now(), Command::Read { id, bytes: 1 });
    assert!(matches!(r, Ok(())));
    assert_eq!(e.process_all(), 1);
    assert!(e.inbox.is_empty());
    assert_eq!(e.process_all(), 0);
}

#[test]
fn data_larger_than_the_advertised_packet_disconnects() {
    let mut e = engine();
    let id = session(&mut e);
    let size = settings().receive_max_packet as usize + 1;
    receive(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(&vec![0; size]),
        },
    );
    assert!(e.process_one());
    assert!(e.is_closed());
}

#[test]
fn a_window_adjust_past_two_to_the_thirty_two_disconnects() {
    let mut e = engine();
    let id = session(&mut e);
    receive(
        &mut e,
        Msg::ChannelWindowAdjust {
            recipient: id,
            bytes: u32::MAX,
        },
    );
    assert!(e.process_one());
    assert!(e.is_closed());
}

#[test]
fn a_window_adjust_up_to_the_limit_is_taken() {
    let mut e = engine();
    let id = session(&mut e);
    let adjust = |e: &mut Engine, bytes| {
        receive(
            e,
            Msg::ChannelWindowAdjust {
                recipient: id,
                bytes,
            },
        );
        assert!(e.process_one());
    };
    // The peer's window was 1000: this reaches 2^32 - 1 exactly.
    adjust(&mut e, u32::MAX - 1000);
    assert!(!e.is_closed());
    assert_eq!(e.channels().get(id as usize).unwrap().send_window, u32::MAX);
    adjust(&mut e, 0);
    assert!(!e.is_closed());
    assert_eq!(e.channels().get(id as usize).unwrap().send_window, u32::MAX);
    adjust(&mut e, 1);
    assert!(e.is_closed());
}

#[test]
fn a_local_grant_of_zero_at_the_limit_is_taken() {
    let mut e = engine();
    let id = session(&mut e);
    let grant = |e: &mut Engine, bytes| e.take_above(e.now(), Command::GrantWindow { id, bytes });
    let at = e.channels().get(id as usize).unwrap().receive_window;
    assert!(matches!(grant(&mut e, u32::MAX - at), Ok(())));
    assert!(matches!(grant(&mut e, 0), Ok(())));
    assert_eq!(
        e.channels().get(id as usize).unwrap().receive_window,
        u32::MAX
    );
    assert!(matches!(grant(&mut e, 1), Err(TakeError::Refused)));
    assert_eq!(
        e.channels().get(id as usize).unwrap().receive_window,
        u32::MAX
    );
}

#[test]
fn a_refused_command_changes_nothing() {
    let mut e = engine();
    let id = session(&mut e);
    let ready = e.ready.len();
    let output = e.output.len();
    let r = e.take_above(
        e.now(),
        Command::SendData {
            id: id + 1,
            code: None,
            bytes: b(b"hi"),
        },
    );
    assert!(matches!(r, Err(TakeError::Refused)));
    // More than the peer's window is refused too.
    let r = e.take_above(
        e.now(),
        Command::SendData {
            id,
            code: None,
            bytes: b(&vec![0; 501]),
        },
    );
    assert!(matches!(r, Err(TakeError::Refused)));
    assert_eq!(e.ready.len(), ready);
    assert_eq!(e.output.len(), output);
}

#[test]
fn sent_data_spends_the_peers_window() {
    let mut e = engine();
    let id = session(&mut e);
    for size in [100usize, 400, 300] {
        let r = e.take_above(
            e.now(),
            Command::SendData {
                id,
                code: None,
                bytes: b(&vec![1; size]),
            },
        );
        assert!(matches!(r, Ok(())));
    }
    let pos = e.find_channel(id).expect("channel");
    assert_eq!(e.channels().get(pos).expect("channel").send_window, 200);
    let r = e.take_above(
        e.now(),
        Command::SendData {
            id,
            code: None,
            bytes: b(&vec![1; 201]),
        },
    );
    assert!(matches!(r, Err(TakeError::Refused)));
}

/// The data of every CHANNEL_DATA and CHANNEL_EXTENDED_DATA packet sent, in order.
fn sent_data(out: &[Out]) -> Vec<(Option<u32>, Vec<u8>)> {
    out.iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) => match &p.message {
                Msg::ChannelData { data, .. } => Some((None, data.as_ref().to_vec())),
                Msg::ChannelExtendedData { code, data, .. } => {
                    Some((Some(*code), data.as_ref().to_vec()))
                }
                _ => None,
            },
            _ => None,
        })
        .collect()
}

#[test]
fn data_that_no_longer_fits_is_sent_in_pieces() {
    let mut e = engine();
    let id = session(&mut e);
    let ordinary: Vec<u8> = (0..400u32).map(|i| i as u8).collect();
    let extended: Vec<u8> = (0..300u32).map(|i| (i * 7) as u8).collect();
    for (code, bytes) in [(None, &ordinary), (Some(1), &extended)] {
        let r = e.take_above(
            e.now(),
            Command::SendData {
                id,
                code,
                bytes: b(bytes),
            },
        );
        assert!(matches!(r, Ok(())));
    }
    // The new framing carries 213 payload octets: the cut is 200, and the
    // ready queue has no spare entry for a second piece.
    e.world.payload_limit_bytes = 213;
    let sent = sent_data(&flush(&mut e));
    assert_eq!(e.ready.len(), 0);
    let ordinary_pieces: Vec<Vec<u8>> = sent
        .iter()
        .filter(|(c, _)| c.is_none())
        .map(|(_, d)| d.clone())
        .collect();
    let extended_pieces: Vec<Vec<u8>> = sent
        .iter()
        .filter(|(c, _)| *c == Some(1))
        .map(|(_, d)| d.clone())
        .collect();
    assert_eq!(ordinary_pieces.len(), 2);
    assert_eq!(ordinary_pieces[0].len() as u64, 213 - 13);
    assert_eq!(extended_pieces.len(), 2);
    assert_eq!(extended_pieces[0].len() as u64, 213 - 13);
    assert_eq!(ordinary_pieces.concat(), ordinary);
    assert_eq!(extended_pieces.concat(), extended);
}

#[test]
fn split_needs_no_spare_ready_entry() {
    let mut e = Ssh::new(
        Time(0),
        Settings {
            held_limit: 5,
            ..settings()
        },
        TestWorld {
            plans: vec![vec![Method::Password]],
            payload_limit_bytes: 32768,
        },
        Store::default(),
    )
    .expect("valid settings");
    let id = session(&mut e);
    let mut expected: Vec<u8> = (0..450u32).map(|i| (i * 3) as u8).collect();
    let mut queued = vec![b(&expected)];
    for i in 0..4u8 {
        queued.push(b(&[i]));
        expected.push(i);
    }
    for bytes in queued {
        let r = e.take_above(
            e.now(),
            Command::SendData {
                id,
                code: None,
                bytes,
            },
        );
        assert!(matches!(r, Ok(())));
    }
    assert_eq!(e.held.len(), e.settings.held_limit);
    e.world.payload_limit_bytes = 113;
    let pieces: Vec<Vec<u8>> = sent_data(&flush(&mut e))
        .into_iter()
        .map(|(_, d)| d)
        .collect();
    assert!(pieces.len() > 5);
    assert!(pieces.iter().all(|p| 9 + p.len() <= 113));
    assert_eq!(pieces.concat(), expected);
}

#[test]
fn closing_both_ways_and_retiring_frees_the_number() {
    let mut e = engine();
    let id = session(&mut e);
    assert!(e.take_above(e.now(), Command::CloseChannel { id }).is_ok());
    flush(&mut e);
    receive(&mut e, Msg::ChannelClose { recipient: id });
    assert!(e.process_one());
    assert!(e.take_above(e.now(), Command::Retire { id }).is_ok());
    assert!(e.find_channel(id).is_none());
    assert_eq!(e.allocate(), Some(id));
    // The retired channel's storage is kept, and the next channel takes it.
    assert_eq!(e.spare.len(), 1);
    notices(&mut e);
    receive(
        &mut e,
        Msg::ChannelOpen {
            sender: 9,
            window: 1000,
            max_packet: 500,
            kind: Box::new(ChanType::Session),
        },
    );
    assert!(e.process_one());
    let r = e.take_above(
        e.now(),
        Command::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    assert!(matches!(r, Ok(())));
    assert!(e.find_channel(id).is_some());
    assert!(e.spare.is_empty());
}

/// RFC 8268 section 4: e = 1 and e = p - 1 fail the exchange; 2 and p - 2 do not.
#[test]
fn dh_values_outside_the_open_range_fail() {
    for (value, fails) in [(1, true), (P - 1, true), (2, false), (P - 2, false)] {
        let mut e = engine();
        assert!(e.take_above(e.now(), Command::Identify).is_ok());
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
        drain(&mut e);
        let mut client = offer();
        client.kex = bs(&[b"diffie-hellman-group1-sha1"]);
        receive(&mut e, Msg::Kexinit(Box::new(client)));
        flush(&mut e);
        receive(&mut e, Msg::KexdhInit { e: value });
        assert_eq!(e.is_closed(), fails);
        let failed = notices(&mut e).iter().any(
            |n| matches!(n, Notice::Disconnected { reason } if *reason == KEY_EXCHANGE_FAILED),
        );
        assert_eq!(failed, fails);
    }
}

#[test]
fn authentication_times_out() {
    let mut e = engine();
    keyed(&mut e);
    drain(&mut e);
    notices(&mut e);
    assert!(e.step(Time(600_000_000)));
    assert!(e.is_closed());
    let n = notices(&mut e);
    assert!(
        n.iter().any(
            |n| matches!(n, Notice::Disconnected { reason } if *reason == NO_MORE_AUTH_METHODS)
        )
    );
    let out = drain(&mut e);
    assert!(matches!(out.last(), Some(TransportOutput::Close)));
    let disconnects = packets(&out).iter().filter(|p| p.3 == 1).count();
    assert_eq!(disconnects, 1);
}

#[test]
fn a_lost_transport_keeps_nothing_to_write() {
    let mut e = engine();
    keyed(&mut e);
    assert!(e.take_below(e.now(), Below::TransportLost).is_ok());
    let out = drain(&mut e);
    assert!(matches!(out.as_slice(), [TransportOutput::Close]));
    let n = notices(&mut e);
    assert!(
        n.iter()
            .any(|n| matches!(n, Notice::Disconnected { reason } if *reason == CONNECTION_LOST))
    );
}

#[test]
fn a_full_request_queue_waits_for_the_applications_answer() {
    let mut e = engine();
    let id = session(&mut e);
    let limit = settings().request_limit;
    let exec = |e: &mut Engine, command: &[u8]| {
        receive(
            e,
            Msg::ChannelRequest {
                recipient: id,
                want_reply: true,
                request: Box::new(ChanReq::Exec {
                    command: b(command),
                }),
            },
        );
    };
    notices(&mut e);
    for k in 0..limit {
        exec(&mut e, &[b'a' + k as u8]);
        assert!(e.process_one());
    }
    let shown = notices(&mut e).len();
    assert_eq!(shown, limit);
    // A request past the limit waits in the inbox: nothing the application
    // was shown is replaced.
    exec(&mut e, b"late");
    assert!(!e.process_one());
    assert_eq!(e.inbox.len(), 1);
    let held = |e: &Engine| {
        let pos = e.find_channel(id).expect("channel");
        e.channels().get(pos).expect("channel").requests_in.len()
    };
    assert_eq!(held(&e), limit);
    // The answer decides the oldest request shown; then the late one is
    // taken and shown.
    let r = e.take_above(
        e.now(),
        Command::AnswerRequest {
            id,
            accepted: false,
        },
    );
    assert!(matches!(r, Ok(())));
    assert!(e.process_one());
    assert!(e.inbox.is_empty());
    assert_eq!(held(&e), limit);
    let late = notices(&mut e);
    assert!(matches!(
        late.as_slice(),
        [Notice::Request { request, .. }]
            if matches!(request, ChanReq::Exec { command } if command.as_ref() == b"late")
    ));
}

#[test]
fn a_full_global_queue_waits_for_the_applications_answer() {
    let mut e = engine();
    session(&mut e);
    let limit = settings().global_limit;
    let global = |e: &mut Engine| {
        receive(
            e,
            Msg::GlobalRequest {
                want_reply: true,
                request: Box::new(GlobalReq::Other {
                    label: b(b"x@example"),
                    data: b(b""),
                }),
            },
        );
    };
    for _ in 0..limit {
        global(&mut e);
        assert!(e.process_one());
    }
    global(&mut e);
    assert!(!e.process_one());
    assert_eq!(e.global_in.len(), limit);
    let r = e.take_above(
        e.now(),
        Command::AnswerGlobal {
            accepted: false,
            allocated: 0,
        },
    );
    assert!(matches!(r, Ok(())));
    assert!(e.process_one());
    assert_eq!(e.global_in.len(), limit);
    assert!(e.inbox.is_empty());
}

/// RFC 4253 section 7.1: a GLOBAL_REQUEST after the peer's KEXINIT is a
/// protocol error. It never waits on a full global queue: `process` takes
/// the disconnect without the application's answer.
#[test]
fn a_request_during_an_exchange_disconnects_even_with_a_full_queue() {
    let mut e = engine();
    session(&mut e);
    let limit = settings().global_limit;
    let global = |e: &mut Engine| {
        receive(
            e,
            Msg::GlobalRequest {
                want_reply: true,
                request: Box::new(GlobalReq::Other {
                    label: b(b"x@example"),
                    data: b(b""),
                }),
            },
        );
    };
    for _ in 0..limit {
        global(&mut e);
        assert!(e.process_one());
    }
    assert_eq!(e.global_in.len(), limit);
    receive(&mut e, Msg::Kexinit(Box::new(offer())));
    global(&mut e);
    assert!(!e.request_full());
    assert!(e.process_one());
    assert!(e.is_closed());
    assert_eq!(e.global_in.len(), limit);
}

/// Fills every segment of channel `id` and spends its whole window, each
/// packet within the advertised maximum.
fn fill_window(e: &mut Engine, id: u32) {
    let limit = settings().buffer_limit;
    let window = settings().receive_window as usize;
    let sizes = [32, window - 34, 1, 1];
    assert_eq!(sizes.len(), limit);
    for size in sizes {
        receive(
            e,
            Msg::ChannelData {
                recipient: id,
                data: b(&vec![b'x'; size]),
            },
        );
        assert!(e.process_one());
    }
    assert_eq!(buffered(e, id), window);
}

/// RFC 4254 sections 5.2, 6.6 (`SshSpec.bufferFull`): a full buffer makes
/// `process` wait only for data it would append. Data past a spent window
/// adds no segment, so `process` takes it and ignores the excess.
#[test]
fn data_past_the_window_is_processed_while_the_buffer_is_full() {
    let mut e = engine();
    let id = session(&mut e);
    fill_window(&mut e, id);
    receive(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"y"),
        },
    );
    assert!(!e.buffer_full());
    assert!(e.process_one());
    assert!(!e.is_closed());
    assert!(e.inbox.is_empty());
    assert_eq!(buffered(&e, id), settings().receive_window as usize);
}

/// RFC 4254 section 5.3: data after EOF is a protocol error, and a full
/// buffer does not make `process` wait for it.
#[test]
fn data_after_eof_disconnects_while_the_buffer_is_full() {
    let mut e = engine();
    let id = session(&mut e);
    let limit = settings().buffer_limit;
    for _ in 0..limit {
        receive(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(b"x"),
            },
        );
        assert!(e.process_one());
    }
    receive(&mut e, Msg::ChannelEof { recipient: id });
    assert!(e.process_one());
    assert!(!e.is_closed());
    receive(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"y"),
        },
    );
    assert!(!e.buffer_full());
    assert!(e.process_one());
    assert!(e.is_closed());
}

/// RFC 4254 section 5.2: data longer than the window left is a peer error
/// even while a full buffer makes `process` wait (`EngineStep.excessError`).
#[test]
fn data_past_the_window_disconnects_while_process_waits() {
    let mut e = engine();
    let id = session(&mut e);
    let limit = settings().buffer_limit;
    let window = settings().receive_window as usize;
    // Fill every segment and leave 6 octets of window, each packet within
    // the advertised maximum.
    let sizes = [32, window - 40, 1, 1];
    assert_eq!(sizes.len(), limit);
    for size in sizes {
        receive(
            &mut e,
            Msg::ChannelData {
                recipient: id,
                data: b(&vec![b'x'; size]),
            },
        );
        assert!(e.process_one());
    }
    assert_eq!(buffered(&e, id), window - 6);
    receive(
        &mut e,
        Msg::ChannelData {
            recipient: id,
            data: b(b"seven.."),
        },
    );
    assert!(e.buffer_full());
    assert!(e.process_one());
    assert!(e.is_closed());
    assert!(e.inbox.is_empty());
}

/// Sends our KEXINIT for a key re-exchange. From here no service message
/// may be sent until our NEWKEYS.
fn begin_rekey(e: &mut Engine) {
    assert!(matches!(e.take_above(e.now(), Command::Rekey), Ok(())));
    let sent = packets(&flush(e));
    assert!(sent.iter().any(|p| p.3 == 20), "our KEXINIT sent");
}

/// The peer's side of a key re-exchange, after `begin_rekey`. Returns every
/// packet the server sent.
fn finish_rekey(e: &mut Engine) -> Vec<Out> {
    let mut client = offer();
    client.kex = bs(&[b"diffie-hellman-group1-sha1"]);
    receive(e, Msg::Kexinit(Box::new(client)));
    let mut sent = flush(e);
    receive(e, Msg::KexdhInit { e: power(2, 4321) });
    sent.extend(flush(e));
    receive(e, Msg::Newkeys);
    sent.extend(flush(e));
    assert!(e.exchange().is_none());
    sent
}

/// The peer's want-reply request on channel `id`, processed and answered
/// by the application.
fn request_and_answer(e: &mut Engine, id: u32, accepted: bool) {
    receive(
        e,
        Msg::ChannelRequest {
            recipient: id,
            want_reply: true,
            request: Box::new(ChanReq::Env {
                label: b(b"NAME"),
                value: b(b"value"),
            }),
        },
    );
    assert!(e.process_one());
    notices(e);
    let r = e.take_above(e.now(), Command::AnswerRequest { id, accepted });
    assert!(matches!(r, Ok(())));
}

/// RFC 4253 section 7.1: after our KEXINIT the peer's in-flight requests
/// are processed, however many more there are than messages kept whole,
/// and the peer's KEXINIT behind them is reached. The application has
/// filled `held` with its own data first; the answers are records and need
/// none of that room. Every waiting message is then sent in the order it
/// was queued.
#[test]
fn requests_in_flight_during_a_rekey_reach_the_peers_kexinit() {
    let held_limit = 4;
    let requests = 40;
    let mut e = Ssh::new(
        Time(0),
        Settings {
            ready_limit: 64,
            held_limit,
            ..settings()
        },
        TestWorld {
            plans: vec![vec![Method::Password]],
            payload_limit_bytes: 32768,
        },
        Store::default(),
    )
    .expect("valid settings");
    let id = session(&mut e);
    begin_rekey(&mut e);
    // What waits, in order: 94 for CHANNEL_DATA, 99 for CHANNEL_SUCCESS, 100 for
    // CHANNEL_FAILURE.
    let mut queued: Vec<u8> = Vec::new();
    for k in 0..requests {
        // The application's data takes its turn in the same queue until
        // the messages kept whole are full.
        let r = e.take_above(
            e.now(),
            Command::SendData {
                id,
                code: None,
                bytes: b(&[k as u8]),
            },
        );
        if k < held_limit {
            assert!(matches!(r, Ok(())));
            queued.push(94);
        } else {
            assert!(matches!(r, Err(TakeError::Busy(Command::SendData { .. }))));
        }
        let accepted = k % 3 == 0;
        request_and_answer(&mut e, id, accepted);
        queued.push(if accepted { 99 } else { 100 });
        // Nothing of the service leaves during the exchange.
        assert!(flush(&mut e).is_empty());
    }
    assert_eq!(e.held.len(), held_limit);
    assert_eq!(e.ready.len(), queued.len());
    assert!(e.inbox.is_empty());
    let sent = packets(&finish_rekey(&mut e));
    let newkeys = sent.iter().position(|p| p.3 == 21).expect("NEWKEYS sent");
    let after: Vec<u8> = sent[newkeys + 1..].iter().map(|p| p.3).collect();
    assert_eq!(after, queued);
    assert_eq!(e.ready.len(), 0);
    assert_eq!(e.held.len(), 0);
    assert!(!e.is_closed());
}

/// The engine's limit on RFC 4253 section 7.1's in-flight messages
/// (`Settings::ready_limit`): with no room for the answers one more packet
/// can add, processing waits and the packet stays in the inbox. Nothing is
/// dropped or refused, and processing goes on once the exchange has ended
/// and the answers have left.
#[test]
fn processing_waits_at_the_ready_limit_during_a_rekey() {
    let mut e = Ssh::new(
        Time(0),
        Settings {
            ready_limit: 8,
            ..settings()
        },
        TestWorld {
            plans: vec![vec![Method::Password]],
            payload_limit_bytes: 32768,
        },
        Store::default(),
    )
    .expect("valid settings");
    let id = session(&mut e);
    begin_rekey(&mut e);
    // A close can owe `request_limit` replies and a CLOSE, so processing
    // needs that many free records.
    let room = e.settings.ready_limit - e.settings.request_limit;
    for _ in 0..room {
        request_and_answer(&mut e, id, false);
    }
    assert_eq!(e.ready.len(), room);
    let late = Msg::ChannelRequest {
        recipient: id,
        want_reply: true,
        request: Box::new(ChanReq::Env {
            label: b(b"LATE"),
            value: b(b"value"),
        }),
    };
    receive(&mut e, late);
    assert!(!e.process_one());
    assert_eq!(e.inbox.len(), 1);
    assert!(!e.is_closed());
    let sent = packets(&finish_rekey(&mut e));
    assert_eq!(sent.iter().filter(|p| p.3 == 100).count(), room);
    assert!(e.process_one());
    assert!(e.inbox.is_empty());
    assert!(matches!(
        notices(&mut e).as_slice(),
        [Notice::Request { request, .. }]
            if matches!(request, ChanReq::Env { label, .. } if label.as_ref() == b"LATE")
    ));
}

/// A reply the peer is owed for a port it asked the server to choose
/// carries that port, built when the reply is sent.
#[test]
fn a_bound_port_reply_waits_as_a_record() {
    let mut e = engine();
    session(&mut e);
    begin_rekey(&mut e);
    receive(
        &mut e,
        Msg::GlobalRequest {
            want_reply: true,
            request: Box::new(GlobalReq::TcpipForward {
                addr: b(b"0.0.0.0"),
                port: 0,
            }),
        },
    );
    assert!(e.process_one());
    let r = e.take_above(
        e.now(),
        Command::AnswerGlobal {
            accepted: true,
            allocated: 40000,
        },
    );
    assert!(matches!(r, Ok(())));
    assert_eq!(e.held.len(), 0);
    let sent = finish_rekey(&mut e);
    let data: Vec<Vec<u8>> = sent
        .iter()
        .filter_map(|o| match o {
            TransportOutput::Packet(p) => match &p.message {
                Msg::RequestSuccess { data } => Some(data.as_ref().to_vec()),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(data, vec![e.world.bound_port_data(40000).as_ref().to_vec()]);
}

fn engine_with(settings: Settings) -> Engine {
    Ssh::new(
        Time(0),
        settings,
        TestWorld {
            plans: vec![vec![Method::Password]],
            payload_limit_bytes: 32768,
        },
        Store::default(),
    )
    .expect("valid settings")
}

/// The client's password request, as `userauth` sends it.
fn password_request(password: &[u8]) -> Msg<Buf, u64> {
    Msg::UserauthRequest(Box::new(AuthRequest {
        user: b(b"alice"),
        service: b(b"ssh-connection"),
        method: AuthMethod::Password {
            password: b(password),
        },
    }))
}

/// RFC 4253 section 7.1 and RFC 4252 section 5.1: while an authentication
/// reply waits for the end of a key re-exchange, processing waits, and the
/// client's further requests in flight wait in the inbox as records.
/// However many more there are than packets kept whole, the peer's KEXINIT
/// behind them is reached, and the requests are then answered in order.
#[test]
fn authentication_requests_in_flight_during_a_rekey_reach_the_peers_kexinit() {
    let requests = 16;
    let mut e = engine_with(Settings {
        inbox_limit: 64,
        kept_limit: 4,
        ..settings()
    });
    keyed(&mut e);
    // The reply to this one cannot be sent before the exchange ends.
    userauth(&mut e, b"guess");
    assert!(e.authentication().busy);
    begin_rekey(&mut e);
    for k in 0..requests {
        let password: &[u8] = if k + 1 == requests {
            b"secret"
        } else {
            b"guess"
        };
        receive(&mut e, password_request(password));
    }
    assert!(!e.process_one());
    assert_eq!(e.arrivals.len(), requests);
    assert!(e.inbox.is_empty());
    let mut sent = packets(&finish_rekey(&mut e));
    for _ in 0..requests {
        assert!(e.process_one());
        sent.extend(packets(&flush(&mut e)));
    }
    let newkeys = sent.iter().position(|p| p.3 == 21).expect("NEWKEYS sent");
    let after: Vec<u8> = sent[newkeys + 1..].iter().map(|p| p.3).collect();
    // 51 for USERAUTH_FAILURE, 52 for USERAUTH_SUCCESS.
    let mut answered = vec![51; requests];
    answered.push(52);
    assert_eq!(after, answered);
    assert!(e.authentication().accepted);
    assert_eq!(e.inbox_len(), 0);
    assert!(!e.is_closed());
}

/// The limit on the payload the waiting authentication requests keep
/// (`Settings::inbox_payload_limit`): at it no further packet is taken.
/// Nothing is dropped, and once the waiting reply has been sent and a
/// record processed, packets are taken again.
#[test]
fn receiving_waits_at_the_inbox_payload_limit() {
    // Each packet `receive` gives has a payload of seven octets.
    let mut e = engine_with(Settings {
        inbox_payload_limit: 20,
        ..settings()
    });
    keyed(&mut e);
    userauth(&mut e, b"guess");
    for _ in 0..3 {
        receive(&mut e, password_request(b"guess"));
    }
    let late = (password_request(b"secret"), b(b"payload"));
    let Err(TakeError::Busy(late)) = e.take_below(e.now(), late) else {
        panic!("the inbox is full");
    };
    assert_eq!(e.arrivals.len(), 3);
    assert!(!e.is_closed());
    flush(&mut e);
    assert!(e.process_one());
    assert!(e.take_below(e.now(), late).is_ok());
    assert_eq!(e.arrivals.len(), 3);
    for _ in 0..3 {
        flush(&mut e);
        assert!(e.process_one());
    }
    flush(&mut e);
    assert!(e.authentication().accepted);
    assert!(!e.is_closed());
}

/// Authentication requests waiting as records and packets kept whole are
/// processed in the order they arrived.
#[test]
fn records_and_kept_packets_are_processed_in_arrival_order() {
    let mut e = engine();
    keyed(&mut e);
    userauth(&mut e, b"guess");
    let unknown = || Msg::Unrecognized {
        number: 70,
        body: b(b""),
    };
    receive(&mut e, password_request(b"guess"));
    receive(&mut e, unknown());
    receive(&mut e, password_request(b"guess"));
    receive(&mut e, unknown());
    assert_eq!(e.arrivals.len(), 2);
    assert_eq!(e.inbox.len(), 2);
    let mut sent = Vec::new();
    for _ in 0..4 {
        sent.extend(packets(&flush(&mut e)));
        assert!(e.process_one());
    }
    sent.extend(packets(&flush(&mut e)));
    // 51 for USERAUTH_FAILURE, 3 for UNIMPLEMENTED.
    let answers: Vec<u8> = sent
        .iter()
        .map(|p| p.3)
        .filter(|n| *n == 51 || *n == 3)
        .collect();
    assert_eq!(answers, vec![51, 51, 3, 51, 3]);
    assert_eq!(e.inbox_len(), 0);
    assert!(!e.is_closed());
}

/// The packets kept whole have their own limit (`Settings::kept_limit`):
/// at it no further packet is taken, a USERAUTH_REQUEST included, until
/// one is processed.
#[test]
fn receiving_waits_at_the_kept_limit() {
    let mut e = engine_with(Settings {
        kept_limit: 2,
        ..settings()
    });
    keyed(&mut e);
    userauth(&mut e, b"guess");
    let unknown = || Msg::Unrecognized {
        number: 70,
        body: b(b""),
    };
    receive(&mut e, unknown());
    receive(&mut e, unknown());
    assert_eq!(e.inbox.len(), 2);
    let late = (password_request(b"secret"), b(b"payload"));
    let Err(TakeError::Busy(late)) = e.take_below(e.now(), late) else {
        panic!("the inbox is full");
    };
    flush(&mut e);
    assert!(e.process_one());
    assert_eq!(e.inbox.len(), 1);
    assert!(e.take_below(e.now(), late).is_ok());
    assert!(!e.is_closed());
}

/// A waiting record is twelve octets, so the spec's default of 65536
/// records (`SshSpec.Config.readyLimit`) is under a megabyte.
#[test]
fn a_ready_record_is_twelve_octets() {
    use core::mem::size_of;
    assert!(size_of::<Option<Ready>>() <= 12);
    assert!(65536 * size_of::<Option<Ready>>() < 1_000_000);
}

/// A waiting authentication request is a record of 24 octets whatever the
/// buffer handle, so the spec's default of 65536 (`SshSpec.Config.inboxLimit`)
/// takes 1.5 MiB.
#[test]
fn an_authentication_request_record_is_24_octets() {
    use core::mem::size_of;
    assert!(size_of::<Option<crate::engine::Arrival<Buf>>>() <= 24);
    assert!(65536 * size_of::<Option<crate::engine::Arrival<Buf>>>() <= 1_572_864);
}

/// Every queued item stays under 128 bytes with a 32-byte buffer handle,
/// so a push or pop moves at most two cache lines.

#[test]
fn queued_items_are_small() {
    use core::mem::size_of;
    assert_eq!(size_of::<Buf>(), 32);
    assert!(size_of::<Msg<Buf, u64>>() < 128);
    assert!(size_of::<Command<Buf, u64>>() < 128);
    assert!(size_of::<Below<Buf, u64>>() < 128);
    assert!(size_of::<crate::engine::Inbound<Buf, u64>>() < 128);
    assert!(size_of::<Out>() < 128);
    assert!(size_of::<Notice<Buf>>() < 128);
    assert!(size_of::<crate::engine::Segment<Buf>>() < 128);
}

#[test]
fn a_fork_finishes_an_exchange_already_in_progress() {
    fn reply(outputs: &[Out]) -> (&[u8], u64, &[u8]) {
        outputs
            .iter()
            .find_map(|output| {
                let TransportOutput::Packet(packet) = output else {
                    return None;
                };
                match &packet.message {
                    Msg::KexdhReply {
                        host_key,
                        f,
                        signature,
                    } => Some((host_key.as_ref(), *f, signature.as_ref())),
                    _ => None,
                }
            })
            .expect("the exchange sends a reply")
    }

    let mut original = engine();
    keyed(&mut original);
    begin_rekey(&mut original);
    let mut fork = original.clone();

    let sent = finish_rekey(&mut original);
    let copied = finish_rekey(&mut fork);
    let frames = packets(&sent);
    assert!(frames.iter().any(|packet| packet.3 == 21));
    assert_eq!(frames, packets(&copied));
    assert_eq!(reply(&sent), reply(&copied));
    assert_eq!(original.send_epoch(), 2);
    assert_eq!(original.send_epoch(), fork.send_epoch());
    assert_eq!(original.receive_epoch(), fork.receive_epoch());
}
