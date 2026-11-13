//! Behaviors of `verification/ssh-layer/tla/Transport.tla`, replayed on
//! the production [`Transport`] against a client written from RFC 4253,
//! strict KEX and RFC 8308, with real keys and ciphers.
//!
//! A trace is the list of the model's actions, one per line, as TLC
//! printed them for a configuration named in the README. Each action is
//! one step here: `ServerRecv` hands the server the client's next packet,
//! `ClientRecv` opens the server's next packet, and so on. The model's
//! checks are made on the real bytes: every packet opens under the
//! receiver's own sequence number and key (the AEAD fails otherwise), the
//! server's exchange messages come in order, EXT_INFO comes right after
//! the first NEWKEYS, no application message comes while the server is
//! in an exchange, and the server signs the exchange hash the client
//! computed. Without strict KEX every sequence number starts just short
//! of 2^32, so they wrap during the run.

use super::super::Mpint;
use super::*;
use crate::cost::{Charged, Costs, Linear};
use ring::signature;
use std::collections::VecDeque;

/// What the client put on the wire, so the replay knows which packet
/// breaks strict KEX.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sent {
    Proper,
    Injected,
}

const CIPHER: &str = "chacha20-poly1305@openssh.com";

struct Client {
    id: Identification,
    server_id: Identification,
    strict: bool,
    ext: bool,
    out: Direction,
    inc: Direction,
    rng: ChaCha20Rng,
    wire: VecDeque<(Vec<u8>, Sent)>,
    /// Our KEXINIT and the server's, for the exchange hash.
    ours: Vec<u8>,
    theirs: Vec<u8>,
    secret: Option<x25519_dalek::StaticSecret>,
    round: u8,
    session_id: Vec<u8>,
    next_out: Option<Direction>,
    next_in: Option<Direction>,
    /// The client's side of the current exchange.
    idle: bool,
    sent30: bool,
    got_reply: bool,
    sent_newkeys: bool,
    got_newkeys: bool,
    server_in_kex: bool,
    newkeys_seen: bool,
    after_first_newkeys: bool,
    ext_info: bool,
    buffer: Vec<u8>,
    version_read: bool,
}

impl Client {
    fn send(&mut self, payload: &[u8], sent: Sent) {
        let mut bytes = Vec::new();
        self.out.write(payload, &mut self.rng, &mut bytes).unwrap();
        self.wire.push_back((bytes, sent));
    }

    /// Our KEXINIT. A wrong guess names first a method the server does
    /// not run, so the server's choice differs from it.
    fn kexinit(&mut self, guess: Option<bool>) {
        let mut kex = Vec::new();
        if guess == Some(false) {
            kex.push("diffie-hellman-group1-sha1".to_owned());
        }
        kex.push("curve25519-sha256".to_owned());
        if self.strict {
            kex.push(STRICT_CLIENT.to_owned());
        }
        if self.ext {
            kex.push("ext-info-c".to_owned());
        }
        let names = |n: &str| vec![n.to_owned()];
        self.ours = Message::KexInit(KexInit {
            cookie: [self.round; 16],
            kex_algorithms: kex,
            server_host_key_algorithms: names("ssh-ed25519"),
            encryption_client_to_server: names(CIPHER),
            encryption_server_to_client: names(CIPHER),
            mac_client_to_server: names("hmac-sha2-256"),
            mac_server_to_client: names("hmac-sha2-256"),
            compression_client_to_server: names("none"),
            compression_server_to_client: names("none"),
            first_kex_packet_follows: guess.is_some(),
            ..KexInit::default()
        })
        .to_bytes()
        .unwrap();
        let payload = self.ours.clone();
        self.send(&payload, Sent::Proper);
        self.idle = false;
    }

    fn ecdh(&mut self) {
        self.round += 1;
        let secret = x25519_dalek::StaticSecret::from([self.round.wrapping_mul(29) | 1; 32]);
        let public = x25519_dalek::PublicKey::from(&secret);
        self.secret = Some(secret);
        self.sent30 = true;
        let mut payload = vec![30];
        put_string(&mut payload, public.as_bytes());
        self.send(&payload, Sent::Proper);
    }

    /// ECDH_REPLY: check the host signature over the exchange hash and
    /// derive the next keys of both directions (RFC 4253 sections 7.2, 8).
    fn reply(&mut self, payload: &[u8]) {
        let mut reader = Reader::new(&payload[1..]);
        let host = reader.string().unwrap();
        let server_public = reader.string().unwrap();
        let signature = reader.string().unwrap();
        reader.finish().unwrap();
        let secret = self.secret.take().expect("we sent ECDH_INIT");
        let ours = x25519_dalek::PublicKey::from(&secret);
        let peer: [u8; 32] = server_public.try_into().unwrap();
        let shared = secret.diffie_hellman(&x25519_dalek::PublicKey::from(peer));
        let k = Mpint::from_unsigned_bytes(shared.as_bytes())
            .unwrap()
            .to_bytes()
            .unwrap();
        let mut transcript = Vec::new();
        put_string(&mut transcript, self.id.text());
        put_string(&mut transcript, self.server_id.text());
        put_string(&mut transcript, &self.ours);
        put_string(&mut transcript, &self.theirs);
        put_string(&mut transcript, host);
        put_string(&mut transcript, ours.as_bytes());
        put_string(&mut transcript, server_public);
        transcript.extend_from_slice(&k);
        let hash = digest::digest(&digest::SHA256, &transcript);
        let mut blob = Reader::new(signature);
        assert_eq!(blob.string().unwrap(), b"ssh-ed25519");
        let raw = blob.string().unwrap();
        let mut key = Reader::new(host);
        assert_eq!(key.string().unwrap(), b"ssh-ed25519");
        signature::UnparsedPublicKey::new(&signature::ED25519, key.string().unwrap())
            .verify(hash.as_ref(), raw)
            .expect("the server signs the exchange hash the client computed");
        if self.session_id.is_empty() {
            self.session_id = hash.as_ref().to_vec();
        }
        let derive = |letter, length| {
            derive_key(
                &digest::SHA256,
                &k,
                hash.as_ref(),
                &self.session_id,
                letter,
                length,
            )
        };
        self.next_out = Some(
            Direction::encrypted(Cipher::Chacha20Poly1305, None, &derive(b'C', 64), &[], &[])
                .unwrap(),
        );
        self.next_in = Some(
            Direction::encrypted(Cipher::Chacha20Poly1305, None, &derive(b'D', 64), &[], &[])
                .unwrap(),
        );
        self.got_reply = true;
    }

    /// The round is over once NEWKEYS has gone both ways.
    fn end_round(&mut self) {
        if self.sent_newkeys && self.got_newkeys {
            self.idle = true;
            self.sent30 = false;
            self.got_reply = false;
            self.sent_newkeys = false;
            self.got_newkeys = false;
        }
    }

    /// Opens the server's next packet and makes the model's checks.
    fn receive(&mut self, server_out: &mut Vec<u8>) {
        self.buffer.append(server_out);
        if !self.version_read {
            let end = self.buffer.windows(2).position(|w| w == b"\r\n").unwrap() + 2;
            assert_eq!(&self.buffer[..end], self.server_id.to_bytes().unwrap());
            self.buffer.drain(..end);
            self.version_read = true;
            return;
        }
        let Step::Item(TransportEvent::Packet { payload, .. }, used) = self
            .inc
            .read(&self.buffer, &Limits::default())
            .expect("the packet opens under our sequence number and key")
        else {
            panic!("the server's next packet is incomplete");
        };
        self.buffer.drain(..used);
        let after_first_newkeys = std::mem::take(&mut self.after_first_newkeys);
        match payload[0] {
            20 => {
                self.theirs = payload;
                self.server_in_kex = true;
                // Section 7.1: a KEXINIT while idle is answered with ours.
                if self.idle {
                    self.kexinit(None);
                }
            }
            31 => {
                assert!(self.sent30, "ECDH_REPLY before ECDH_INIT");
                self.reply(&payload);
            }
            21 => {
                assert!(self.got_reply, "NEWKEYS before ECDH_REPLY");
                let mut inc = self.next_in.take().unwrap();
                inc.sequence = if self.strict { 0 } else { self.inc.sequence };
                self.inc = inc;
                self.server_in_kex = false;
                self.after_first_newkeys = !self.newkeys_seen;
                self.newkeys_seen = true;
                self.got_newkeys = true;
                self.end_round();
            }
            7 => {
                assert!(
                    self.ext && after_first_newkeys && !self.ext_info,
                    "EXT_INFO once, right after the first NEWKEYS, when asked for"
                );
                self.ext_info = true;
            }
            _ => assert!(
                !self.server_in_kex && self.newkeys_seen,
                "no application message while the server is in an exchange"
            ),
        }
    }

    fn newkeys(&mut self) {
        self.send(&[21], Sent::Proper);
        let mut out = self.next_out.take().expect("keys from the reply");
        out.sequence = if self.strict { 0 } else { self.out.sequence };
        self.out = out;
        self.sent_newkeys = true;
        self.end_round();
    }
}

/// Nothing allowed per input byte or beyond what a step is charged: every
/// byte a server step asks for is charged (verification/ssh-layer/README.md,
/// "Resource properties").
const CHARGED_ONLY: Linear = Linear {
    num: 0,
    den: 1,
    fixed: 0,
};

/// Runs one server step on `input` bytes, costed (crate::cost). No moment
/// of the step may hold more than what the transport says it holds before
/// it (`held()`), what the layer charges the step itself (`own`: the copy
/// decoding makes, or a packet's payload and `scratch()`), and what the
/// transport says it keeps after it beyond that. The step may ask for no
/// more than that and, since an exchange replaces the state it held (new
/// keys for old, a proposal for none), the state it held before. The
/// transport never says it holds more than its `most_held()`, which the
/// layer charges for it.
fn costed<T>(
    costs: &mut Costs,
    server: &mut Transport,
    input: usize,
    own: usize,
    step: impl FnOnce(&mut Transport) -> T,
) -> T {
    let held = server.held();
    let replaced = Linear {
        num: 0,
        den: 1,
        fixed: held,
    };
    let value = costs.step(input, held, replaced, || {
        let value = step(server);
        let kept = server.held().saturating_sub(held);
        Charged::new(value, own + kept)
    });
    assert!(
        server.held() <= server.most_held(),
        "the transport holds {} bytes, past its most_held() of {}",
        server.held(),
        server.most_held()
    );
    value
}

/// Replays `trace`, the client asking for strict KEX and EXT_INFO as
/// given. Without strict KEX, sequence numbers start at `u32::MAX - 1`.
///
/// Every server step is costed ([`costed`]), each packet as the layer
/// charges it: first the copy decoding makes, then its payload and
/// `scratch()` before it is handled.
fn replay(trace: &str, strict: bool, ext: bool, costs: &mut Costs) -> bool {
    let host = Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap()));
    let server_id = Identification::new("2.0", "server", None).unwrap();
    // What the server writes goes into storage made outside its steps,
    // as the layer's output is paid for apart from the transport.
    let mut out = Vec::with_capacity(1 << 16);
    // Making the transport is charged what the layer charges for its state
    // once, its most_held(); every later step is held to what it says it
    // holds.
    let mut server = costs.step(0, 0, CHARGED_ONLY, || {
        let mut server = Transport::new(host, server_id.clone());
        server.seed([19; 32]).unwrap();
        let charged = server.most_held();
        Charged::new(server, charged)
    });
    let mut client = Client::new(server_id, strict, ext);
    if !strict {
        let start = u32::MAX - 1;
        server.outgoing.sequence = start;
        server.incoming.sequence = start;
        client.out.sequence = start;
        client.inc.sequence = start;
    }
    let mut s2c = Vec::new();
    costed(costs, &mut server, 0, 0, |server| server.start(&mut out)).unwrap();
    s2c.append(&mut out);
    let version = client.id.to_bytes().unwrap();
    client.wire.push_back((version, Sent::Proper));
    let mut steps = 0;
    for action in trace.lines().map(str::trim).filter(|l| !l.is_empty()) {
        steps += 1;
        match action {
            "ServerRecv" => {
                let (bytes, sent) = client.wire.pop_front().expect("a client packet to read");
                // The layer charges the copy decoding makes before it
                // decodes.
                let copy = bytes.len().min(MAX_PACKET + mac::MAX_TAG);
                let decoded = costed(costs, &mut server, bytes.len(), copy, |server| {
                    server.decode(&bytes, false)
                });
                let handled = decoded.and_then(|step| match step {
                    Step::Item(event, used) => {
                        assert_eq!(used, bytes.len());
                        // Then what the packet holds and what handling it
                        // takes, before it is handled.
                        let need = match &event {
                            TransportEvent::Version(version) => 2 * version.heap(),
                            TransportEvent::Packet { payload, .. } => {
                                payload.capacity() + server.scratch(payload)
                            }
                        };
                        let handled = costed(costs, &mut server, 0, need, |server| {
                            server.handle(event, &mut out).map(drop)
                        });
                        s2c.append(&mut out);
                        handled
                    }
                    _ => panic!("one whole packet decodes"),
                });
                if sent == Sent::Injected {
                    assert!(
                        matches!(handled, Err(TransportError::StrictKex(_))),
                        "strict KEX refuses it: {handled:?}"
                    );
                    return true;
                }
                handled.unwrap_or_else(|e| panic!("step {steps} {action}: {e}"));
            }
            "ClientRecv" => client.receive(&mut s2c),
            "ClientKexInit" => client.kexinit(None),
            "ClientGuessRight" => {
                client.kexinit(Some(true));
                client.ecdh();
            }
            "ClientGuessWrong" => {
                client.kexinit(Some(false));
                client.ecdh();
                // The server ignores it; the real one follows.
                client.sent30 = false;
                client.secret = None;
            }
            "ClientEcdh" => client.ecdh(),
            "ClientNewKeys" => client.newkeys(),
            "ClientApp" => client.send(&[94, 0, 0, 0, 0, 1], Sent::Proper),
            "ClientIgnore" | "ClientInject" => {
                let sent = if action == "ClientInject" {
                    Sent::Injected
                } else {
                    Sent::Proper
                };
                client.send(&Message::Ignore(vec![1]).to_bytes().unwrap(), sent)
            }
            "ServerApp" | "ServerHandleReply" => {
                costed(costs, &mut server, 0, 0, |server| {
                    server.write_packet(&[94, 0, 0, 0, 0, 2], &mut out)
                })
                .unwrap_or_else(|e| panic!("step {steps} {action}: {e}"));
                s2c.append(&mut out);
            }
            "ServerHandleQuiet" => {}
            "ServerRekey" => {
                costed(costs, &mut server, 0, 0, |server| server.rekey(&mut out)).unwrap();
                s2c.append(&mut out);
            }
            other => panic!("unknown action {other}"),
        }
    }
    assert!(steps > 0);
    assert!(client.wire.is_empty() && s2c.is_empty() && client.buffer.is_empty());
    assert!(server.is_established() && !server.is_rekeying());
    false
}

impl Client {
    fn new(server_id: Identification, strict: bool, ext: bool) -> Client {
        Client {
            id: Identification::new("2.0", "client", None).unwrap(),
            server_id,
            strict,
            ext,
            out: Direction::plain(),
            inc: Direction::plain(),
            rng: ChaCha20Rng::from_seed([23; 32]),
            wire: VecDeque::new(),
            ours: Vec::new(),
            theirs: Vec::new(),
            secret: None,
            round: 0,
            session_id: Vec::new(),
            next_out: None,
            next_in: None,
            idle: true,
            sent30: false,
            got_reply: false,
            sent_newkeys: false,
            got_newkeys: false,
            server_in_kex: false,
            newkeys_seen: false,
            after_first_newkeys: false,
            ext_info: false,
            buffer: Vec::new(),
            version_read: false,
        }
    }
}

#[test]
fn transport_traces_replay_on_the_production_transport() {
    let trace = |name: &str| match name {
        "loose" => include_str!("../../../../../verification/ssh-layer/traces/loose.txt"),
        "strict" => include_str!("../../../../../verification/ssh-layer/traces/strict.txt"),
        "wrong" => include_str!("../../../../../verification/ssh-layer/traces/wrong.txt"),
        "inject" => include_str!("../../../../../verification/ssh-layer/traces/inject.txt"),
        _ => unreachable!(),
    };
    let mut all = Costs::new("ssh transport traces");
    for (name, strict, ext) in [
        ("loose", false, true),
        ("strict", true, true),
        ("wrong", false, false),
    ] {
        let mut costs = Costs::new(format!("ssh trace {name}"));
        assert!(!replay(trace(name), strict, ext, &mut costs));
        all.absorb(&costs);
    }
    let mut costs = Costs::new("ssh trace inject");
    assert!(
        replay(trace("inject"), true, false, &mut costs),
        "the injected IGNORE ends it"
    );
    all.absorb(&costs);
    all.print();
}

/// Hands the server one whole client packet, or the version line.
fn deliver(
    server: &mut Transport,
    bytes: &[u8],
    out: &mut Vec<u8>,
) -> Result<Option<Vec<u8>>, TransportError> {
    let Step::Item(event, used) = server.decode(bytes, false)? else {
        panic!("one whole packet decodes");
    };
    assert_eq!(used, bytes.len());
    server.handle(event, out)
}

/// A server and a client past the first exchange, strict and with
/// EXT_INFO, the client's EXT_INFO from the server read.
fn established() -> (Transport, Client) {
    established_with(|_| {})
}

/// [`established`], with `configure` run on the server before it starts.
fn established_with(configure: impl FnOnce(&mut Transport)) -> (Transport, Client) {
    established_as(true, configure)
}

/// [`established_with`], the client asking for strict KEX or not.
fn established_as(strict: bool, configure: impl FnOnce(&mut Transport)) -> (Transport, Client) {
    let host = Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap()));
    let server_id = Identification::new("2.0", "server", None).unwrap();
    let mut server = Transport::new(host, server_id.clone());
    configure(&mut server);
    server.seed([19; 32]).unwrap();
    let mut client = Client::new(server_id, strict, true);
    let mut out = Vec::new();
    server.start(&mut out).unwrap();
    let mut s2c = std::mem::take(&mut out);
    deliver(&mut server, &client.id.to_bytes().unwrap(), &mut out).unwrap();
    client.receive(&mut s2c);
    // The server's KEXINIT, which the client answers with its own.
    client.receive(&mut s2c);
    client.ecdh();
    for (bytes, _) in std::mem::take(&mut client.wire) {
        deliver(&mut server, &bytes, &mut out).unwrap();
    }
    s2c.append(&mut out);
    for _ in 0..3 {
        client.receive(&mut s2c);
    }
    assert!(client.ext_info);
    client.newkeys();
    for (bytes, _) in std::mem::take(&mut client.wire) {
        deliver(&mut server, &bytes, &mut out).unwrap();
    }
    assert!(server.is_established() && out.is_empty() && s2c.is_empty());
    (server, client)
}

/// Opens the server's next packet with the client's keys.
fn opened(client: &mut Client, out: &mut Vec<u8>) -> Vec<u8> {
    let Step::Item(TransportEvent::Packet { payload, .. }, used) =
        client.inc.read(out, &Limits::default()).unwrap()
    else {
        panic!("a whole packet from the server");
    };
    out.drain(..used);
    payload
}

/// After the exchange: the client's EXT_INFO is taken once, and a second
/// goes up, to be answered UNIMPLEMENTED; asking with
/// `ext-info-in-auth@openssh.com` brings `server-sig-algs` again, alone,
/// once authentication starts, and only once, written into the output
/// with nothing else allocated, as the client caused it; a PING is
/// answered with a PONG of the same data. An EXT_INFO naming 1024
/// extensions is refused.
#[test]
fn client_extensions_and_ping_after_the_exchange() {
    let (mut server, mut client) = established();
    let mut out = Vec::new();
    let mut ext_info = vec![7, 0, 0, 0, 1];
    put_string(&mut ext_info, b"ext-info-in-auth@openssh.com");
    put_string(&mut ext_info, b"0");
    let mut send = |client: &mut Client, payload: &[u8], out: &mut Vec<u8>| {
        client.send(payload, Sent::Proper);
        let (bytes, _) = client.wire.pop_front().unwrap();
        deliver(&mut server, &bytes, out)
    };
    assert_eq!(send(&mut client, &ext_info, &mut out), Ok(None));
    assert_eq!(
        send(&mut client, &ext_info, &mut out),
        Ok(Some(ext_info.clone()))
    );
    assert!(out.is_empty());

    let mut ping = vec![192];
    put_string(&mut ping, b"chaff");
    assert_eq!(send(&mut client, &ping, &mut out), Ok(None));
    let mut pong = vec![193];
    put_string(&mut pong, b"chaff");
    assert_eq!(opened(&mut client, &mut out), pong);

    let request = [50, 0, 0, 0, 1, b'u'];
    assert_eq!(
        send(&mut client, &request, &mut out),
        Ok(Some(request.to_vec()))
    );
    out.reserve(1 << 16);
    let (sent, stats) = crate::alloc::measuring(|| server.authentication_requested(&mut out));
    sent.unwrap();
    assert_eq!(stats.allocations, 0);
    let again = opened(&mut client, &mut out);
    let mut reader = Reader::new(&again);
    assert_eq!(reader.byte().unwrap(), 7);
    assert_eq!(reader.uint32().unwrap(), 1);
    assert_eq!(reader.string().unwrap(), b"server-sig-algs");
    reader.string().unwrap();
    reader.finish().unwrap();
    server.authentication_requested(&mut out).unwrap();
    assert!(out.is_empty());

    let (mut server, mut client) = established();
    client.send(&[7, 0, 0, 4, 0], Sent::Proper);
    let (bytes, _) = client.wire.pop_front().unwrap();
    assert_eq!(
        deliver(&mut server, &bytes, &mut out),
        Err(TransportError::State)
    );
}

/// Sends `payload` from the client and hands it to the server.
fn sent(
    server: &mut Transport,
    client: &mut Client,
    payload: &[u8],
    out: &mut Vec<u8>,
) -> Result<Option<Vec<u8>>, TransportError> {
    client.send(payload, Sent::Proper);
    let (bytes, _) = client.wire.pop_front().unwrap();
    deliver(server, &bytes, out)
}

/// IGNORE, UNIMPLEMENTED, DEBUG, PING and PONG are read as far as the
/// fields they are defined with, and no further: IGNORE without its
/// string, and each of them with bytes after its fields, is taken and the
/// connection goes on, a PING answered with its own data. One that lacks
/// a field it is defined with is refused.
#[test]
fn transport_messages_are_read_only_as_far_as_their_fields() {
    let (mut server, mut client) = established();
    let mut out = Vec::new();
    for taken in [
        &[2][..],
        &[2, 0, 0, 0, 0, 0xff],
        &[3, 0, 0, 0, 1, 0xff],
        &[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff],
        &[193, 0, 0, 0, 1, b'a', 0xff],
    ] {
        assert_eq!(
            sent(&mut server, &mut client, taken, &mut out),
            Ok(None),
            "{taken:?}"
        );
        assert!(out.is_empty(), "{taken:?}");
    }
    let ping = [192, 0, 0, 0, 4, b'a', b'b', b'c', b'd', 0xff];
    assert_eq!(sent(&mut server, &mut client, &ping, &mut out), Ok(None));
    let mut pong = opened(&mut client, &mut out);
    assert_eq!(pong.remove(0), PONG);
    assert_eq!(pong, ping[1..ping.len() - 1]);
    for refused in [
        &[3][..],
        &[3, 0, 0, 0],
        &[4],
        &[4, 1, 0, 0, 0, 1, b'a'],
        &[192],
        &[193, 0, 0, 0, 2, b'a'],
    ] {
        let (mut server, mut client) = established();
        assert!(
            sent(&mut server, &mut client, refused, &mut out).is_err(),
            "{refused:?}"
        );
    }
}

/// With [`Pong::AfterAuthentication`] a PING is read and dropped until
/// USERAUTH_SUCCESS goes out, and answered after it; with
/// [`Pong::Always`] it is answered as soon as the exchange is done.
#[test]
fn pong_after_authentication_waits_for_login() {
    let ping = [192, 0, 0, 0, 3, b'a', b'b', b'c'];
    let mut out = Vec::new();
    for (pong, before) in [(Pong::AfterAuthentication, false), (Pong::Always, true)] {
        let (mut server, mut client) = established_with(|server| {
            server
                .set_extensions(Extensions {
                    ping: Some(pong),
                    ..Extensions::default()
                })
                .unwrap();
        });
        assert_eq!(sent(&mut server, &mut client, &ping, &mut out), Ok(None));
        assert_eq!(!out.is_empty(), before, "{pong:?}");
        if before {
            assert_eq!(opened(&mut client, &mut out)[0], PONG);
        }
        server.write_packet(&[USERAUTH_SUCCESS], &mut out).unwrap();
        assert_eq!(opened(&mut client, &mut out), [USERAUTH_SUCCESS]);
        assert_eq!(sent(&mut server, &mut client, &ping, &mut out), Ok(None));
        let mut pong = opened(&mut client, &mut out);
        assert_eq!(pong.remove(0), PONG);
        assert_eq!(pong, ping[1..]);
    }
}

/// A host key proof longer than a payload RFC 4253 has every peer read,
/// as a client naming one key hundreds of times asks for, is made in
/// one packet, which fits the room [`Transport::proof_cost`] gives it;
/// a proof naming a key the server does not hold costs and makes
/// nothing.
#[test]
fn a_proof_longer_than_a_payload_goes_in_one_packet() {
    /// An Ed25519 key blob, read as the server writes them.
    fn read(blob: &[u8]) -> Option<PublicKey<'_>> {
        let key = blob.strip_prefix(b"\0\0\0\x0bssh-ed25519\0\0\0\x20")?;
        (key.len() == 32).then_some(PublicKey::Ed25519(key))
    }
    let (mut server, _client) = established();
    let key = HostKey::ed25519_from_seed([7; 32]).unwrap();
    let mut keys = Vec::new();
    for _ in 0..400 {
        put_string(&mut keys, key.public_key());
    }
    let cost = server.proof_cost(&keys, &read);
    let mut out = Vec::new();
    assert_eq!(server.prove_host_keys(&keys, &read, &mut out), Ok(true));
    assert!(out.len() > MAX_PAYLOAD && out.len() <= cost.packet);

    let mut other = Vec::new();
    put_string(
        &mut other,
        &[&b"\0\0\0\x0bssh-ed25519\0\0\0\x20"[..], &[1u8; 32]].concat(),
    );
    let refused = server.proof_cost(&other, &read);
    assert_eq!((refused.scratch, refused.packet), (0, 0));
    out.clear();
    assert_eq!(server.prove_host_keys(&other, &read, &mut out), Ok(false));
    assert!(out.is_empty());
}

/// The UNIMPLEMENTED the server sent next, and the sequence number it
/// names.
fn unimplemented(client: &mut Client, out: &mut Vec<u8>) -> u32 {
    let reply = opened(client, out);
    let mut reader = Reader::new(&reply);
    assert_eq!(reader.byte().unwrap(), super::super::msg::UNIMPLEMENTED);
    let sequence = reader.uint32().unwrap();
    reader.finish().unwrap();
    sequence
}

/// The client's KEXINIT, handed to the server.
fn client_kexinit(
    server: &mut Transport,
    client: &mut Client,
    out: &mut Vec<u8>,
) -> Result<Option<Vec<u8>>, TransportError> {
    client.kexinit(None);
    let (bytes, _) = client.wire.pop_front().unwrap();
    deliver(server, &bytes, out)
}

/// A key exchange message that no exchange expects ends the connection
/// under RFC 4253's dispatch. Under [`Misplaced::Unimplemented`] it is
/// answered with UNIMPLEMENTED naming its sequence number (RFC 4253
/// section 11.4), and the connection goes on. Under strict KEX a NEWKEYS
/// out of place still sets the incoming sequence number back to zero:
/// the client's next packet is read only if the client counts from zero
/// too, with the keys it had.
#[test]
fn messages_out_of_place_are_answered_as_the_dispatch_says() {
    let mut share = vec![KEX_INIT];
    put_string(&mut share, &[9; 32]);
    let newkeys = vec![super::super::msg::NEWKEYS];
    let unimplemented_dispatch = |server: &mut Transport| {
        server
            .set_dispatch(Dispatch {
                misplaced: Misplaced::Unimplemented,
                ..Dispatch::default()
            })
            .unwrap();
    };
    let mut out = Vec::new();
    for strict in [true, false] {
        for message in [&share, &newkeys] {
            let (mut server, mut client) = established_as(strict, |_| {});
            assert_eq!(
                sent(&mut server, &mut client, message, &mut out),
                Err(TransportError::State)
            );

            // The client goes on counting, as one that does not know the
            // NEWKEYS was out of place.
            let (mut server, mut client) = established_as(strict, unimplemented_dispatch);
            let sequence = client.out.sequence;
            assert_eq!(sent(&mut server, &mut client, message, &mut out), Ok(None));
            assert_eq!(unimplemented(&mut client, &mut out), sequence);
            assert!(out.is_empty() && !server.is_rekeying());
            client.send(&[2], Sent::Proper);
            let (bytes, _) = client.wire.pop_front().unwrap();
            let read = matches!(
                server.decode(&bytes, false),
                Ok(Step::Item(TransportEvent::Packet { .. }, _))
            );
            assert_eq!(read, !(strict && *message == newkeys), "strict {strict}");

            // The client counts from zero after it.
            if strict && *message == newkeys {
                let (mut server, mut client) = established_as(strict, unimplemented_dispatch);
                assert_eq!(sent(&mut server, &mut client, message, &mut out), Ok(None));
                unimplemented(&mut client, &mut out);
                client.out.sequence = 0;
                assert_eq!(sent(&mut server, &mut client, &[2], &mut out), Ok(None));
            }
        }
    }
}

/// Under [`Rekeying::AfterAuthentication`] a client's KEXINIT before
/// USERAUTH_SUCCESS goes out starts no exchange: it is a message out of
/// place, answered here with UNIMPLEMENTED. After it, and at any time
/// under [`Rekeying::Always`], it starts one, and the server answers with
/// its own KEXINIT.
#[test]
fn a_client_starts_an_exchange_when_rekeying_allows_it() {
    let mut out = Vec::new();
    for rekeying in [Rekeying::Always, Rekeying::AfterAuthentication] {
        let (mut server, mut client) = established_with(|server| {
            server
                .set_dispatch(Dispatch {
                    rekeying,
                    misplaced: Misplaced::Unimplemented,
                })
                .unwrap();
        });
        if rekeying == Rekeying::AfterAuthentication {
            let sequence = client.out.sequence;
            assert_eq!(client_kexinit(&mut server, &mut client, &mut out), Ok(None));
            assert!(!server.is_rekeying());
            assert_eq!(unimplemented(&mut client, &mut out), sequence);
            server.write_packet(&[USERAUTH_SUCCESS], &mut out).unwrap();
            assert_eq!(opened(&mut client, &mut out), [USERAUTH_SUCCESS]);
        }
        assert_eq!(client_kexinit(&mut server, &mut client, &mut out), Ok(None));
        assert!(server.is_rekeying(), "{rekeying:?}");
        assert_eq!(opened(&mut client, &mut out)[0], super::super::msg::KEXINIT);
    }
}

/// PING, PONG and IGNORE are read during an exchange after the first as
/// at any other time, under either dispatch, and no PONG goes out while
/// the exchange is under way.
#[test]
fn transport_messages_are_read_during_a_later_exchange() {
    let mut out = Vec::new();
    for misplaced in [Misplaced::Close, Misplaced::Unimplemented] {
        let (mut server, mut client) = established_with(|server| {
            server
                .set_extensions(Extensions {
                    ping: Some(Pong::Always),
                    ..Extensions::default()
                })
                .unwrap();
            server
                .set_dispatch(Dispatch {
                    misplaced,
                    ..Dispatch::default()
                })
                .unwrap();
        });
        assert_eq!(client_kexinit(&mut server, &mut client, &mut out), Ok(None));
        assert_eq!(opened(&mut client, &mut out)[0], super::super::msg::KEXINIT);
        for message in [
            &[PING, 0, 0, 0, 3, b'a', b'b', b'c'][..],
            &[PONG, 0, 0, 0, 1, b'a'],
            &[2],
        ] {
            assert_eq!(
                sent(&mut server, &mut client, message, &mut out),
                Ok(None),
                "{misplaced:?} {message:?}"
            );
            assert!(out.is_empty() && server.is_rekeying(), "{misplaced:?}");
        }
    }
}

/// RFC 4253's packet of 35000 bytes is the longest read by default. With
/// longer [`Limits`] a longer packet is read, and one past them is
/// refused. Limits below RFC 4253's, or set once the transport has
/// started, are refused.
#[test]
fn packets_are_read_within_the_limits() {
    let ignore = |len: usize| {
        let mut payload = vec![2];
        put_string(&mut payload, &vec![0; len]);
        payload
    };
    let sealed = |client: &mut Client, payload: &[u8]| {
        let mut bytes = Vec::new();
        client
            .out
            .write_long(payload, &mut client.rng, &mut bytes)
            .unwrap();
        bytes
    };
    let longer = Limits {
        packet: 256 * 1024 + 4,
        payload: 256 * 1024,
    };
    let mut out = Vec::new();

    let (mut server, mut client) = established();
    let bytes = sealed(&mut client, &ignore(40_000));
    assert!(server.decode(&bytes, false).is_err());

    let (mut server, mut client) = established_with(|server| {
        for short in [
            Limits {
                packet: MAX_PACKET - 1,
                ..Limits::default()
            },
            Limits {
                payload: MAX_PAYLOAD - 1,
                ..Limits::default()
            },
        ] {
            assert!(server.set_limits(short).is_err(), "{short:?}");
        }
        server.set_limits(longer).unwrap();
    });
    assert_eq!(server.set_limits(longer), Err(TransportError::State));
    for len in [40_000, 262_000] {
        let bytes = sealed(&mut client, &ignore(len));
        assert_eq!(deliver(&mut server, &bytes, &mut out), Ok(None), "{len}");
    }
    let bytes = sealed(&mut client, &ignore(262_200));
    assert!(server.decode(&bytes, false).is_err());
}
