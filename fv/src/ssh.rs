//! Fictionet's SSH server (`stdlib::services::ssh`: the standard
//! transport, authentication and connection layers, with sessions) against
//! a client the input steers: a client written here from the RFCs, which
//! holds the keys of every exchange it makes, so that the input can make it
//! send any message, well formed or not, under the right keys or the wrong
//! ones, in any order.
//!
//! The client offers one algorithm of each kind, so that the exchange is
//! `curve25519-sha256` (RFC 8731) with an `ssh-ed25519` host key (RFC 8709)
//! and `chacha20-poly1305@openssh.com` packets (OpenSSH's
//! PROTOCOL.chacha20poly1305). It computes the exchange hash and the keys
//! itself (RFC 4253 sections 7.2 and 8) with ring, and reads every packet
//! the server sends with them. The properties, from RFC 4253, 4252, 4254 and
//! 8308, and the `ssh-layer` models (`Transport.tla`, `Auth.tla`,
//! `Close.tla`, `Window.tla`):
//!
//! * **Packets** (RFC 4253 section 6): every packet the server sends has
//!   at least four bytes of padding, is at least 16 bytes with its length
//!   field, is at most 35,000 bytes, and is a multiple of eight bytes long.
//!   In clear the length field counts toward the multiple of eight. Under
//!   the AEAD cipher it is sealed apart and left out of it, as OpenSSH
//!   frames it.
//! * **Sequence numbers under the MAC** (section 6.4, strict KEX):
//!   every packet the server sends opens under the client's own count of
//!   the packets it has read, reset to zero at each NEWKEYS only when both
//!   sides offered strict KEX (`SequenceAgreement`).
//! * **The exchange** (sections 7, 7.1, 7.3, 8; RFC 8731): the server's
//!   first packet is its KEXINIT; between its KEXINIT and its NEWKEYS it
//!   sends only transport and key exchange messages (only key exchange
//!   messages under strict KEX); its ECDH reply carries its host key and a
//!   signature of the exchange hash the client computed; it sends NEWKEYS
//!   only after that reply (`ExchangeOrder`, `NoApplicationInExchange`,
//!   `KeyAgreement`, `StrictEnforced`).
//! * **EXT_INFO** (RFC 8308 section 2.4): only to a client that offered
//!   `ext-info-c`, and only as the first packet after the server's first
//!   NEWKEYS or just before its USERAUTH_SUCCESS (`ExtInfoPlacement`).
//! * **Authentication before service** (RFC 4252 sections 5 and 5.1): no
//!   connection message before USERAUTH_SUCCESS (`NoServiceBeforeSuccess`);
//!   SUCCESS only for a request that proves the user, here the password the
//!   world's policy takes (`NoSuccessWithoutProof`); each answer answers
//!   the oldest request not yet answered, and none comes after SUCCESS
//!   (`AnsweredInOrder`). SERVICE_ACCEPT answers a SERVICE_REQUEST.
//! * **Channels** (RFC 4254 sections 5.1 to 5.3): one OPEN_CONFIRMATION or
//!   OPEN_FAILURE per CHANNEL_OPEN, for the channel it names
//!   (`OneOpenReply`); data never past the window the client granted nor
//!   longer than its maximum packet (`SendWindow`); nothing at all after
//!   its CLOSE (`NothingAfterClose`).
//!
//! What the run cannot reach: a sequence number wrapping past 2^32 (RFC
//! 4253 section 6.4) needs four billion packets, and the server's count
//! starts at zero with no way to start it elsewhere.

use std::sync::Arc;
use std::time::Duration;

use fictionet::Seed as Entropy;
use fictionet::stdlib::layer::{Harness, ScopeSource};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::ssh::Identification;
use fictionet::stdlib::protocols::ssh::auth::Method;
use fictionet::stdlib::protocols::ssh::transport::{HostKey, HostKeys};
use fictionet::stdlib::services::ssh::{
    AuthAttempt, AuthDecision, AuthMethod, Config, Context, Handler, Output, Session, SessionEvent,
    SessionRequest, Sessions, Ssh as SshServer,
};
use ring::aead::chacha20_poly1305_openssh::{OpeningKey, SealingKey, TAG_LEN};
use ring::{agreement, digest, signature};

use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{Spec, Why};

/// The client's version line, without its CRLF.
const V_C: &[u8] = b"SSH-2.0-fv_client";
/// The seed of the server's Ed25519 host key.
const HOST_SEED: [u8; 32] = [7; 32];
const USER: &[u8] = b"guest";
const PASSWORD: &[u8] = b"secret";
/// The most steps one input takes, and the most bytes in one message.
const STEPS: usize = 48;
const BYTES: usize = 1024;
/// RFC 4253 section 6.1.
const MAX_PACKET: usize = 35_000;

// Message numbers (RFC 4250 section 4.1).
const DISCONNECT: u8 = 1;
const IGNORE: u8 = 2;
const SERVICE_REQUEST: u8 = 5;
const SERVICE_ACCEPT: u8 = 6;
const EXT_INFO: u8 = 7;
const KEXINIT: u8 = 20;
const NEWKEYS: u8 = 21;
const ECDH_INIT: u8 = 30;
const ECDH_REPLY: u8 = 31;
const USERAUTH_REQUEST: u8 = 50;
const USERAUTH_FAILURE: u8 = 51;
const USERAUTH_SUCCESS: u8 = 52;
const USERAUTH_60: u8 = 60;
const CHANNEL_OPEN: u8 = 90;
const OPEN_CONFIRMATION: u8 = 91;
const OPEN_FAILURE: u8 = 92;
const WINDOW_ADJUST: u8 = 93;
const CHANNEL_DATA: u8 = 94;
const EXTENDED_DATA: u8 = 95;
const CHANNEL_EOF: u8 = 96;
const CHANNEL_CLOSE: u8 = 97;
const CHANNEL_REQUEST: u8 = 98;
const CHANNEL_FAILURE: u8 = 100;

// ---------------------------------------------------------------------------
// The world's side: a policy that takes one password, and echo sessions.

struct Policy;

impl Handler for Policy {
    type Session = Echo;

    fn authenticate(&self, _: &Context<'_>, attempt: &AuthAttempt<'_>) -> AuthDecision {
        match &attempt.request.method {
            Method::Password { password, .. }
                if attempt.request.user == USER && password == PASSWORD =>
            {
                AuthDecision::Accept
            }
            _ => AuthDecision::Reject {
                methods: vec![AuthMethod::Password],
                partial_success: false,
                delay: Duration::ZERO,
            },
        }
    }

    fn open(&self, _: &Context<'_>, _: &SessionRequest, _: &mut Output) -> Option<Echo> {
        Some(Echo)
    }
}

/// A session that writes back what it reads.
struct Echo;

impl Session for Echo {
    fn input(&mut self, _: &Context<'_>, bytes: &[u8], output: &mut Output) {
        let _ = output.write(bytes);
    }

    /// The client's EOF ends the program: the server sends its exit
    /// status, EOF and CLOSE first.
    fn event(&mut self, _: &Context<'_>, event: &SessionEvent, output: &mut Output) {
        if matches!(event, SessionEvent::Eof) {
            output.exit(0);
        }
    }
}

type Server = Sessions<Policy>;

fn server() -> Harness<Server> {
    let config = Config::new(
        Arc::new(HostKeys::from(
            HostKey::ed25519_from_seed(HOST_SEED).expect("a host key"),
        )),
        Identification::new("2.0", "fv", None).expect("an identification"),
    );
    let layer = SshServer::new(
        &ScopeSource::default(),
        Arc::new(config),
        Arc::new(Policy),
        Arc::new(ConnInfo::new(
            1,
            "10.0.0.1:22".parse().expect("an address"),
            "10.0.0.2:40000".parse().expect("an address"),
        )),
    )
    .sessions();
    Harness::new(Entropy::from_u64(1), layer)
}

// ---------------------------------------------------------------------------
// Wire encoding (RFC 4251 section 5), written here.

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_be_bytes());
}

fn put_string(out: &mut Vec<u8>, s: &[u8]) {
    put_u32(out, s.len() as u32);
    out.extend_from_slice(s);
}

/// `mpint` of an unsigned big-endian number.
fn put_mpint(out: &mut Vec<u8>, n: &[u8]) {
    let n: Vec<u8> = n.iter().copied().skip_while(|b| *b == 0).collect();
    if n.first().is_some_and(|b| b & 0x80 != 0) {
        put_u32(out, n.len() as u32 + 1);
        out.push(0);
    } else {
        put_u32(out, n.len() as u32);
    }
    out.extend_from_slice(&n);
}

/// Reads fields from the front of a payload.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn u32(&mut self) -> Option<u32> {
        let (b, rest) = self.0.split_first_chunk::<4>()?;
        self.0 = rest;
        Some(u32::from_be_bytes(*b))
    }

    fn string(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()? as usize;
        if n > self.0.len() {
            return None;
        }
        let (s, rest) = self.0.split_at(n);
        self.0 = rest;
        Some(s)
    }
}

/// The algorithms a KEXINIT names (RFC 4253 section 7.1): its first
/// name-list, of key exchange methods, read whole.
fn kex_names(payload: &[u8]) -> Option<Vec<Vec<u8>>> {
    let mut r = Reader(payload.get(17..)?);
    let list = r.string()?;
    Some(list.split(|b| *b == b',').map(<[u8]>::to_vec).collect())
}

fn sha256(parts: &[&[u8]]) -> Vec<u8> {
    let mut ctx = digest::Context::new(&digest::SHA256);
    for p in parts {
        ctx.update(p);
    }
    ctx.finish().as_ref().to_vec()
}

/// The host key's blob (RFC 8709 section 4).
fn host_blob() -> Vec<u8> {
    let pair = signature::Ed25519KeyPair::from_seed_unchecked(&HOST_SEED).expect("a key");
    let mut blob = Vec::new();
    put_string(&mut blob, b"ssh-ed25519");
    put_string(&mut blob, signature::KeyPair::public_key(&pair).as_ref());
    blob
}

// ---------------------------------------------------------------------------
// The client

/// A channel the client opened.
#[derive(Clone, Debug)]
struct Channel {
    /// The server's number for it, once confirmed.
    server: Option<u32>,
    /// What the server may still send on it (RFC 4254 section 5.2).
    window: u64,
    /// The most data in one message the client takes.
    max: u32,
    /// The server sent CLOSE.
    server_closed: bool,
}

/// One authentication request the client sent, by whether it proves the
/// user to the world's policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Asked {
    Proof,
    NoProof,
}

/// What the client keeps of one key exchange in flight.
#[derive(Default)]
struct Exchange {
    /// The client's KEXINIT payload, once sent.
    i_c: Option<Vec<u8>>,
    /// The server's.
    i_s: Option<Vec<u8>>,
    /// The client's ephemeral key and its public value, once sent.
    ephemeral: Option<agreement::EphemeralPrivateKey>,
    q_c: Vec<u8>,
    /// The keys the exchange gave: client to server, server to client.
    keys: Option<([u8; 64], [u8; 64])>,
    /// The server's KEXINIT and ECDH reply arrived.
    replied: bool,
}

pub struct State {
    server: Harness<Server>,
    /// The server stopped: its stack ended or failed.
    stopped: bool,
    /// Server bytes not yet read.
    rx: Vec<u8>,
    v_s: Option<Vec<u8>>,
    session_id: Option<Vec<u8>>,
    kex: Exchange,
    /// Keys in use each way, and whether each side offered strict KEX in
    /// the first exchange.
    sealing: Option<SealingKey>,
    opening: Option<OpeningKey>,
    strict_c: bool,
    s_strict: bool,
    strict: bool,
    ext_info_c: bool,
    /// Sequence numbers (RFC 4253 section 6.4): the next packet each way.
    c_seq: u32,
    s_seq: u32,
    /// The server's packets so far, and whether its KEXINIT is out with
    /// no NEWKEYS after it yet.
    s_packets: u64,
    s_in_kex: bool,
    /// The server's NEWKEYS count, and the message before the last.
    s_newkeys: u32,
    last: Option<u8>,
    /// An EXT_INFO that came neither right after the first NEWKEYS, so it
    /// must come just before USERAUTH_SUCCESS.
    ext_info_waiting: bool,
    services: u32,
    asked: Vec<Asked>,
    authenticated: bool,
    channels: Vec<Channel>,
    /// Lab time moved by the input.
    clock: u64,
    trace: Vec<u8>,
    /// The first property broken.
    broken: Option<Why>,
}

impl State {
    fn fail(&mut self, why: Why) {
        if self.broken.is_none() {
            self.broken = Some(why);
        }
    }

    /// Sends one packet with `payload` under the current keys and the
    /// given sequence number.
    fn send_packet(&mut self, payload: &[u8], seq: u32) {
        let aead = self.sealing.is_some();
        // RFC 4253 section 6: at least four bytes of padding, the whole a
        // multiple of eight, the length field left out under the AEAD.
        let framed = 1 + payload.len() + if aead { 0 } else { 4 };
        let mut pad = 8 - framed % 8;
        if pad < 4 {
            pad += 8;
        }
        let len = 1 + payload.len() + pad;
        let mut packet = Vec::with_capacity(4 + len + TAG_LEN);
        put_u32(&mut packet, len as u32);
        packet.push(pad as u8);
        packet.extend_from_slice(payload);
        packet.resize(4 + len, 0);
        if let Some(key) = &self.sealing {
            let mut tag = [0; TAG_LEN];
            key.seal_in_place(seq, &mut packet, &mut tag);
            packet.extend_from_slice(&tag);
        }
        self.push(&packet);
    }

    fn send(&mut self, payload: &[u8]) {
        let seq = self.c_seq;
        self.c_seq = self.c_seq.wrapping_add(1);
        self.send_packet(payload, seq);
        if payload.first() == Some(&NEWKEYS) {
            self.newkeys_out();
        }
    }

    /// The client's NEWKEYS went out: its packets go under the new keys.
    fn newkeys_out(&mut self) {
        match self.kex.keys {
            Some((c2s, _)) => self.sealing = Some(SealingKey::new(&c2s)),
            // NEWKEYS before the keys: the client's packets from now on
            // are under no key the server holds, and the model stops.
            None => self.stopped = true,
        }
        if self.strict {
            self.c_seq = 0;
        }
    }

    /// The client's bytes reach the server, and what it sends back is read.
    fn push(&mut self, bytes: &[u8]) {
        if self.stopped {
            return;
        }
        if self.server.push(bytes).is_err() || self.server.ended() {
            self.stopped = true;
        }
        self.read();
    }

    /// Reads what the server sent.
    fn read(&mut self) {
        let out = self.server.take_output();
        self.rx.extend_from_slice(&out);
        if self.v_s.is_none() {
            // RFC 4253 section 4.2: lines before the version line may come.
            while let Some(end) = self.rx.iter().position(|b| *b == b'\n') {
                let line: Vec<u8> = self.rx.drain(..=end).collect();
                let line = line.strip_suffix(b"\n").unwrap_or(&line);
                let line = line.strip_suffix(b"\r").unwrap_or(line);
                if line.starts_with(b"SSH-") {
                    self.v_s = Some(line.to_vec());
                    break;
                }
            }
            if self.v_s.is_none() {
                return;
            }
        }
        while let Some(payload) = self.next_packet() {
            self.heard(&payload);
            if self.broken.is_some() {
                return;
            }
        }
    }

    /// The next whole packet the server sent, opened and checked.
    fn next_packet(&mut self) -> Option<Vec<u8>> {
        let seq = self.s_seq;
        let (len, body) = match &self.opening {
            None => {
                let len = u32::from_be_bytes(*self.rx.first_chunk::<4>()?) as usize;
                if len > MAX_PACKET {
                    self.fail(why!("RFC 4253 section 6.1: a packet of {len} bytes"));
                    return None;
                }
                if self.rx.len() < 4 + len {
                    return None;
                }
                let body = self.rx[4..4 + len].to_vec();
                self.rx.drain(..4 + len);
                (len, body)
            }
            Some(key) => {
                let first = *self.rx.first_chunk::<4>()?;
                let len = u32::from_be_bytes(key.decrypt_packet_length(seq, first)) as usize;
                if len > MAX_PACKET {
                    // Sequence numbers under the MAC: a packet sealed under
                    // another number gives a length that is noise.
                    // mutant: src/stdlib/protocols/ssh/transport/packet.rs:Direction::advance `self.sequence.wrapping_add(1)` -> `self.sequence.wrapping_add(2)`
                    // input: seed-1
                    // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::finish `let sequence = if self.strict {` -> `let sequence = if false {`
                    // input: seed-1
                    self.fail(why!(
                        "RFC 4253 section 6.4: the packet at sequence number {seq} does not open"
                    ));
                    return None;
                }
                if self.rx.len() < 4 + len + TAG_LEN {
                    return None;
                }
                let mut packet: Vec<u8> = self.rx.drain(..4 + len + TAG_LEN).collect();
                let tag: [u8; TAG_LEN] = packet[4 + len..].try_into().expect("a tag");
                packet.truncate(4 + len);
                match key.open_in_place(seq, &mut packet, &tag) {
                    Ok(body) => (len, body.to_vec()),
                    Err(_) => {
                        // mutant: src/stdlib/protocols/ssh/transport/packet.rs:Direction::advance `self.sequence.wrapping_add(1)` -> `self.sequence.wrapping_add(2)`
                        // input: seed-1
                        // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::finish `let sequence = if self.strict {` -> `let sequence = if false {`
                        // input: seed-1
                        self.fail(why!(
                            "RFC 4253 section 6.4: the packet at sequence number {seq} does not open"
                        ));
                        return None;
                    }
                }
            }
        };
        self.s_seq = self.s_seq.wrapping_add(1);
        let pad = usize::from(body.first().copied().unwrap_or(0));
        let framed = len + if self.opening.is_some() { 0 } else { 4 };
        // Packets (RFC 4253 section 6): four bytes of padding at least, the
        // whole packet with its length field at least 16 bytes under every
        // cipher, and what the cipher frames a multiple of eight. In clear
        // the frame is the whole packet. Under chacha20-poly1305@openssh.com
        // the length field is sealed apart from the rest
        // (PROTOCOL.chacha20poly1305), so the frame leaves it out, as
        // OpenSSH frames it. This judges what the server sends, so the
        // minimum holds whatever the cipher.
        // mutant: src/stdlib/protocols/ssh/transport/packet.rs:padding `4 + (block` -> `3 + (block`
        // input: seed-1
        // mutant: src/stdlib/protocols/ssh/transport/packet.rs:padding `if 5 + len + padding < 16 {` -> `if false {`
        // input: seed-6
        let short = len + 4 < 16;
        if pad < 4 || pad >= len || short || framed % 8 != 0 {
            self.fail(why!(
                "RFC 4253 section 6: a packet of {len} bytes with {pad} of padding"
            ));
            return None;
        }
        Some(body[1..len - pad].to_vec())
    }

    /// Checks one message the server sent, and follows it.
    fn heard(&mut self, payload: &[u8]) {
        let Some(&msg) = payload.first() else {
            self.fail(why!("RFC 4253 section 6: a packet with no message"));
            return;
        };
        let first = self.s_packets == 0;
        self.s_packets += 1;
        let last = self.last.replace(msg);
        // The exchange: the server's first packet is its KEXINIT, unless it
        // disconnects, which it may do at any time (RFC 4253 section 11.1).
        // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::send_proposal `self.send(&payload, out)?;` -> `self.send(&[2], out)?; self.send(&payload, out)?;`
        // input: seed-1
        if first && msg != KEXINIT && msg != DISCONNECT {
            self.fail(why!(
                "RFC 4253 section 7: the first packet is message {msg}"
            ));
            return;
        }
        if self.s_in_kex {
            let allowed = if self.strict {
                matches!(msg, DISCONNECT | KEXINIT | NEWKEYS | ECDH_REPLY)
            } else {
                matches!(msg, 1..=4 | 20..=49)
            };
            // Between KEXINIT and NEWKEYS only transport and exchange
            // messages, only exchange messages under strict KEX.
            // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::finish `self.send(&[super::msg::NEWKEYS], out)?;` -> `self.send(&[50], out)?; self.send(&[super::msg::NEWKEYS], out)?;`
            // input: seed-1
            if !allowed || msg == KEXINIT {
                self.fail(why!(
                    "RFC 4253 section 7.1: message {msg} during the key exchange"
                ));
                return;
            }
        }
        if self.ext_info_waiting && msg != USERAUTH_SUCCESS {
            // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::finish `if !self.established && self.ext_info {` -> `if self.ext_info {`
            // input: seed-3
            self.fail(why!(
                "RFC 8308 section 2.4: EXT_INFO, then message {msg} and not USERAUTH_SUCCESS"
            ));
            return;
        }
        self.ext_info_waiting = false;
        match msg {
            KEXINIT => {
                self.s_in_kex = true;
                self.kex.i_s = Some(payload.to_vec());
                if self.session_id.is_none() {
                    self.s_strict = kex_names(payload).is_some_and(|names| {
                        names.iter().any(|n| n == b"kex-strict-s-v00@openssh.com")
                    });
                    self.update_strict();
                }
            }
            ECDH_REPLY => self.ecdh_reply(payload),
            NEWKEYS => {
                // NEWKEYS only after the exchange's reply.
                // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::finish `out.push(reply_number);` -> `out.push(super::msg::NEWKEYS);`
                // input: seed-1
                if !self.kex.replied {
                    self.fail(why!("RFC 4253 section 7.3: NEWKEYS before the ECDH reply"));
                    return;
                }
                let (_, s2c) = self.kex.keys.expect("the reply gave keys");
                self.opening = Some(OpeningKey::new(&s2c));
                if self.strict {
                    self.s_seq = 0;
                }
                self.s_in_kex = false;
                self.s_newkeys += 1;
                self.kex.replied = false;
                self.kex.i_s = None;
            }
            EXT_INFO => {
                let right_after = self.s_newkeys == 1 && last == Some(NEWKEYS);
                // EXT_INFO only to a client that asked, after the first
                // NEWKEYS or just before USERAUTH_SUCCESS.
                // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::negotiate `self.ext_info = client.kex_algorithms.iter().any(|s| s == EXT_INFO_CLIENT);` -> `self.ext_info = true;`
                // input: seed-1
                if !self.ext_info_c {
                    self.fail(why!(
                        "RFC 8308 section 2.4: EXT_INFO to a client that did not ask"
                    ));
                    return;
                }
                if !right_after {
                    self.ext_info_waiting = true;
                }
            }
            SERVICE_ACCEPT => {
                // mutant: src/stdlib/services/ssh.rs:Ssh::packet `self.send(&ssh::Message::ServiceAccept(service))?;` -> `self.send(&ssh::Message::ServiceAccept(service.clone()))?; self.send(&ssh::Message::ServiceAccept(service))?;`
                // input: seed-1
                if self.services == 0 {
                    self.fail(why!("RFC 4253 section 10: SERVICE_ACCEPT with no request"));
                    return;
                }
                self.services -= 1;
            }
            USERAUTH_FAILURE | USERAUTH_SUCCESS | USERAUTH_60 => self.auth_answer(msg),
            80..=127 => self.connection(msg, payload),
            _ => {}
        }
    }

    fn ecdh_reply(&mut self, payload: &[u8]) {
        let mut r = Reader(&payload[1..]);
        let (Some(k_s), Some(q_s), Some(sig)) = (r.string(), r.string(), r.string()) else {
            self.fail(why!("RFC 5656 section 4: a malformed ECDH reply"));
            return;
        };
        let (Some(i_c), Some(i_s), Some(ephemeral)) = (
            self.kex.i_c.clone(),
            self.kex.i_s.clone(),
            self.kex.ephemeral.take(),
        ) else {
            // A reply the client has no key for: a second reply, or one
            // to an init the client sent as raw bytes. The model stops.
            self.stopped = true;
            return;
        };
        let peer = agreement::UnparsedPublicKey::new(&agreement::X25519, q_s);
        let Ok(k) = agreement::agree_ephemeral(ephemeral, &peer, |k| k.to_vec()) else {
            self.fail(why!(
                "RFC 8731 section 3: the server's public value is not on the curve"
            ));
            return;
        };
        // RFC 8731 section 3.1: K is the shared secret as an unsigned
        // number in network byte order.
        let mut k_mpint = Vec::new();
        put_mpint(&mut k_mpint, &k);
        let mut hashed = Vec::new();
        put_string(&mut hashed, V_C);
        put_string(&mut hashed, self.v_s.as_deref().unwrap_or_default());
        put_string(&mut hashed, &i_c);
        put_string(&mut hashed, &i_s);
        put_string(&mut hashed, k_s);
        put_string(&mut hashed, &self.kex.q_c);
        put_string(&mut hashed, q_s);
        hashed.extend_from_slice(&k_mpint);
        let h = sha256(&[&hashed]);
        let mut s = Reader(sig);
        let (name, blob) = (s.string(), s.string());
        let key = host_blob();
        let signed = name == Some(b"ssh-ed25519".as_slice())
            && blob.is_some_and(|blob| {
                signature::UnparsedPublicKey::new(&signature::ED25519, &key[19..])
                    .verify(&h, blob)
                    .is_ok()
            });
        // The exchange: the reply carries the host key, signed over the
        // exchange hash (RFC 4253 section 8, RFC 8709 section 6).
        // mutant: src/stdlib/protocols/ssh/transport.rs:Transport::finish `exchange_hash.as_ref(), rng` -> `&exchange_hash.as_ref()[1..], rng`
        // input: seed-1
        if k_s != key.as_slice() || !signed {
            self.fail(why!(
                "RFC 4253 section 8: the host key does not sign the exchange hash"
            ));
            return;
        }
        let session_id = self.session_id.get_or_insert_with(|| h.clone()).clone();
        // RFC 4253 section 7.2, and 64 bytes for the AEAD by its rule for
        // longer keys.
        let derive = |letter: u8| -> [u8; 64] {
            let k1 = sha256(&[&k_mpint, &h, &[letter], &session_id]);
            let k2 = sha256(&[&k_mpint, &h, &k1]);
            let mut key = [0; 64];
            key[..32].copy_from_slice(&k1);
            key[32..].copy_from_slice(&k2);
            key
        };
        self.kex.keys = Some((derive(b'C'), derive(b'D')));
        self.kex.replied = true;
    }

    fn auth_answer(&mut self, msg: u8) {
        // Each answer answers the oldest request, and none comes after
        // SUCCESS.
        // mutant: src/stdlib/services/ssh.rs:Ssh::packet `50 if self.user.is_none() && self.service_requested =>` -> `50 if self.service_requested =>`
        // input: seed-3
        if self.authenticated || self.asked.is_empty() {
            self.fail(why!(
                "RFC 4252 section 5.1: authentication answer {msg} to no request"
            ));
            return;
        }
        let asked = self.asked.remove(0);
        if msg == USERAUTH_SUCCESS {
            // SUCCESS only for a request that proves the user.
            // mutant: src/stdlib/services/ssh.rs:Ssh::authentication `match decision {` -> `match AuthDecision::Accept {`
            // input: seed-1
            if asked != Asked::Proof {
                self.fail(why!(
                    "RFC 4252 section 5.1: SUCCESS for a request with no proof"
                ));
                return;
            }
            self.authenticated = true;
        }
    }

    fn channel(&mut self, mine: u32) -> Option<&mut Channel> {
        self.channels.get_mut(mine as usize)
    }

    fn connection(&mut self, msg: u8, payload: &[u8]) {
        // No connection message before USERAUTH_SUCCESS.
        // mutant: src/stdlib/services/ssh.rs:Ssh::authentication `self.send(&auth::Message::Success)?;` -> `();`
        // input: seed-1
        if !self.authenticated {
            self.fail(why!(
                "RFC 4252 section 5: connection message {msg} before USERAUTH_SUCCESS"
            ));
            return;
        }
        if !(OPEN_CONFIRMATION..=CHANNEL_FAILURE).contains(&msg) {
            return;
        }
        let mut r = Reader(&payload[1..]);
        let Some(mine) = r.u32() else {
            self.fail(why!("RFC 4254: message {msg} names no channel"));
            return;
        };
        let Some(channel) = self.channel(mine).cloned() else {
            self.fail(why!(
                "RFC 4254: message {msg} for channel {mine}, never opened"
            ));
            return;
        };
        // Nothing after the server's CLOSE.
        // mutant: src/stdlib/services/ssh.rs:Ssh::connection_message `if !channel.closed {` -> `if true {`
        // input: seed-1
        if channel.server_closed {
            self.fail(why!(
                "RFC 4254 section 5.3: message {msg} on channel {mine} after its CLOSE"
            ));
            return;
        }
        match msg {
            OPEN_CONFIRMATION | OPEN_FAILURE => {
                // One reply per open (RFC 4254 section 5.1).
                // mutant: src/stdlib/services/ssh.rs:Ssh::connection_message `self.send(&wire::Message::Close(channel.peer))?;` -> `self.refuse(channel.peer, Closing::Failed)?;`
                // input: seed-7
                if channel.server.is_some() {
                    self.fail(why!(
                        "RFC 4254 section 5.1: a second reply to the open of channel {mine}"
                    ));
                    return;
                }
                let c = self.channel(mine).expect("looked up");
                if msg == OPEN_CONFIRMATION {
                    c.server = r.u32();
                } else {
                    c.server = Some(u32::MAX);
                    c.server_closed = true;
                }
            }
            CHANNEL_DATA | EXTENDED_DATA => {
                if msg == EXTENDED_DATA {
                    r.u32();
                }
                let len = r.string().map_or(0, <[u8]>::len) as u64;
                // Data within the window the client granted, and within
                // its maximum packet.
                // mutant: src/stdlib/services/ssh.rs:Channel::consume_send `self.window -= bytes as u32;` -> `self.window -= 0;`
                // input: seed-4
                if len > channel.window || len > u64::from(channel.max) {
                    self.fail(why!(
                        "RFC 4254 section 5.2: {len} bytes on channel {mine}, with a window of {} and a maximum of {}",
                        channel.window, channel.max
                    ));
                    return;
                }
                self.channel(mine).expect("looked up").window -= len;
            }
            CHANNEL_CLOSE => self.channel(mine).expect("looked up").server_closed = true,
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// What the client may do

#[derive(Clone, Debug)]
pub enum Choice {
    /// The version line.
    Version,
    /// A KEXINIT offering strict KEX and EXT_INFO or not.
    KexInit {
        strict: bool,
        ext: bool,
    },
    /// The ECDH init, from a key the input chooses.
    EcdhInit([u8; 32]),
    NewKeys,
    Service,
    /// A password request, with the right password or not.
    Password(bool),
    /// The `none` method.
    None,
    /// A session channel with this window and maximum packet.
    Open {
        window: u32,
        max: u32,
    },
    /// An exec request on a channel the client opened.
    Exec(u8),
    Data {
        channel: u8,
        len: u16,
    },
    Adjust {
        channel: u8,
        bytes: u32,
    },
    Eof(u8),
    Close(u8),
    /// Any message, under the current keys.
    Message(Vec<u8>),
    /// Any bytes on the wire.
    Raw(Vec<u8>),
    /// The next message, sealed under the wrong sequence number.
    WrongNumber(Vec<u8>),
    /// Time passes.
    Wait(u16),
}

impl Choice {
    fn tag(&self) -> u8 {
        match self {
            Choice::Version => 0,
            Choice::KexInit { .. } => 1,
            Choice::EcdhInit(_) => 2,
            Choice::NewKeys => 3,
            Choice::Service => 4,
            Choice::Password(_) => 5,
            Choice::None => 6,
            Choice::Open { .. } => 7,
            Choice::Exec(_) => 8,
            Choice::Data { .. } => 9,
            Choice::Adjust { .. } => 10,
            Choice::Eof(_) => 11,
            Choice::Close(_) => 12,
            Choice::Message(_) => 13,
            Choice::Raw(_) => 14,
            Choice::WrongNumber(_) => 15,
            Choice::Wait(_) => 16,
        }
    }
}

/// A KEXINIT payload (RFC 4253 section 7.1) offering one algorithm of
/// each kind.
fn kexinit(strict: bool, ext: bool) -> Vec<u8> {
    let mut kex = b"curve25519-sha256".to_vec();
    if ext {
        kex.extend_from_slice(b",ext-info-c");
    }
    if strict {
        kex.extend_from_slice(b",kex-strict-c-v00@openssh.com");
    }
    let mut p = vec![KEXINIT];
    p.extend_from_slice(&[0x5a; 16]);
    for list in [
        kex.as_slice(),
        b"ssh-ed25519",
        b"chacha20-poly1305@openssh.com",
        b"chacha20-poly1305@openssh.com",
        b"hmac-sha2-256",
        b"hmac-sha2-256",
        b"none",
        b"none",
        b"",
        b"",
    ] {
        put_string(&mut p, list);
    }
    p.push(0);
    put_u32(&mut p, 0);
    p
}

fn userauth(method: &[u8], password: Option<&[u8]>) -> Vec<u8> {
    let mut p = vec![USERAUTH_REQUEST];
    put_string(&mut p, USER);
    put_string(&mut p, b"ssh-connection");
    put_string(&mut p, method);
    if let Some(password) = password {
        p.push(0);
        put_string(&mut p, password);
    }
    p
}

/// The specification.
pub struct Ssh;

impl Spec for Ssh {
    type State = State;
    type Choice = Choice;
    type Key = Vec<u8>;

    fn start(&self) -> State {
        let mut state = State {
            server: server(),
            stopped: false,
            rx: Vec::new(),
            v_s: None,
            session_id: None,
            kex: Exchange::default(),
            sealing: None,
            opening: None,
            strict_c: false,
            s_strict: false,
            strict: false,
            ext_info_c: false,
            c_seq: 0,
            s_seq: 0,
            s_packets: 0,
            s_in_kex: false,
            s_newkeys: 0,
            last: None,
            ext_info_waiting: false,
            services: 0,
            asked: Vec::new(),
            authenticated: false,
            channels: Vec::new(),
            clock: 0,
            trace: Vec::new(),
            broken: None,
        };
        if state.server.settle().is_err() {
            state.stopped = true;
        }
        state.read();
        state
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.stopped || state.trace.len() >= STEPS {
            return;
        }
        let sent = |tag: u8| state.trace.contains(&tag);
        if !sent(0) {
            out.push(Choice::Version);
            return;
        }
        if state.kex.i_c.is_none() && state.session_id.is_none() {
            out.push(Choice::KexInit {
                strict: true,
                ext: true,
            });
            out.push(Choice::KexInit {
                strict: false,
                ext: false,
            });
            return;
        }
        if state.kex.i_c.is_some() && state.kex.ephemeral.is_none() && state.kex.keys.is_none() {
            out.push(Choice::EcdhInit([3; 32]));
        }
        if state.kex.keys.is_some() && state.sealing.is_none() {
            out.push(Choice::NewKeys);
        }
        if state.sealing.is_some() {
            if state.services == 0 && !sent(4) {
                out.push(Choice::Service);
            }
            if !state.authenticated {
                out.push(Choice::Password(true));
                out.push(Choice::Password(false));
            } else {
                if state.channels.len() < 2 {
                    out.push(Choice::Open { window: 16, max: 8 });
                }
                if !state.channels.is_empty() {
                    out.push(Choice::Exec(0));
                    out.push(Choice::Data {
                        channel: 0,
                        len: 12,
                    });
                    out.push(Choice::Adjust {
                        channel: 0,
                        bytes: 8,
                    });
                    out.push(Choice::Close(0));
                }
            }
            out.push(Choice::WrongNumber(vec![IGNORE]));
        }
        out.push(Choice::Message(vec![IGNORE]));
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() || state.trace.len() >= STEPS {
            return None;
        }
        Some(match input.u8() % 17 {
            0 => Choice::Version,
            1 => Choice::KexInit {
                strict: input.bool(),
                ext: input.bool(),
            },
            2 => {
                let mut key = [0; 32];
                for b in &mut key {
                    *b = input.u8();
                }
                Choice::EcdhInit(key)
            }
            3 => Choice::NewKeys,
            4 => Choice::Service,
            5 => Choice::Password(input.bool()),
            6 => Choice::None,
            7 => Choice::Open {
                window: input.u32() % (1 << 20),
                max: input.u32() % (1 << 16),
            },
            8 => Choice::Exec(input.u8()),
            9 => Choice::Data {
                channel: input.u8(),
                len: input.u16() % 2049,
            },
            10 => Choice::Adjust {
                channel: input.u8(),
                bytes: input.u32(),
            },
            11 => Choice::Eof(input.u8()),
            12 => Choice::Close(input.u8()),
            13 => Choice::Message(input.bytes(BYTES).to_vec()),
            14 => Choice::Raw(input.bytes(BYTES).to_vec()),
            15 => Choice::WrongNumber(input.bytes(BYTES).to_vec()),
            _ => Choice::Wait(input.u16()),
        })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.trace.push(choice.tag());
        if state.broken.is_some() {
            return;
        }
        // The server's channel number for one the client opened.
        let theirs = |state: &State, c: u8| -> Option<u32> {
            let c = state
                .channels
                .get(usize::from(c) % state.channels.len().max(1))?;
            c.server.filter(|s| *s != u32::MAX)
        };
        match choice {
            Choice::Version => {
                let mut line = V_C.to_vec();
                line.extend_from_slice(b"\r\n");
                state.push(&line);
            }
            Choice::KexInit { strict, ext } => {
                let p = kexinit(strict, ext);
                if state.session_id.is_none() {
                    state.strict_c = strict;
                    state.ext_info_c = ext;
                    state.update_strict();
                }
                if state.kex.keys.is_some() {
                    // A new exchange after one that ended.
                    state.kex.keys = None;
                    state.kex.replied = false;
                    state.kex.ephemeral = None;
                }
                state.kex.i_c = Some(p.clone());
                state.send(&p);
            }
            Choice::EcdhInit(key) => {
                #[allow(deprecated)]
                let rng = ring::test::rand::FixedSliceRandom { bytes: &key };
                let ephemeral = agreement::EphemeralPrivateKey::generate(&agreement::X25519, &rng)
                    .expect("an X25519 key");
                let q_c = ephemeral.compute_public_key().expect("a public value");
                state.kex.q_c = q_c.as_ref().to_vec();
                state.kex.ephemeral = Some(ephemeral);
                let mut p = vec![ECDH_INIT];
                put_string(&mut p, q_c.as_ref());
                state.send(&p);
            }
            Choice::NewKeys => state.send(&[NEWKEYS]),
            Choice::Service => {
                state.services += 1;
                let mut p = vec![SERVICE_REQUEST];
                put_string(&mut p, b"ssh-userauth");
                state.send(&p);
            }
            Choice::Password(right) => {
                state
                    .asked
                    .push(if right { Asked::Proof } else { Asked::NoProof });
                let password: &[u8] = if right { PASSWORD } else { b"wrong" };
                state.send(&userauth(b"password", Some(password)));
            }
            Choice::None => {
                state.asked.push(Asked::NoProof);
                state.send(&userauth(b"none", None));
            }
            Choice::Open { window, max } => {
                let mine = state.channels.len() as u32;
                state.channels.push(Channel {
                    server: None,
                    window: u64::from(window),
                    max,
                    server_closed: false,
                });
                let mut p = vec![CHANNEL_OPEN];
                put_string(&mut p, b"session");
                put_u32(&mut p, mine);
                put_u32(&mut p, window);
                put_u32(&mut p, max);
                state.send(&p);
            }
            Choice::Exec(c) => {
                if let Some(theirs) = theirs(state, c) {
                    let mut p = vec![CHANNEL_REQUEST];
                    put_u32(&mut p, theirs);
                    put_string(&mut p, b"exec");
                    p.push(1);
                    put_string(&mut p, b"echo");
                    state.send(&p);
                }
            }
            Choice::Data { channel, len } => {
                if let Some(theirs) = theirs(state, channel) {
                    let mut p = vec![CHANNEL_DATA];
                    put_u32(&mut p, theirs);
                    put_string(&mut p, &vec![b'x'; usize::from(len)]);
                    state.send(&p);
                }
            }
            Choice::Adjust { channel, bytes } => {
                if let Some(theirs) = theirs(state, channel) {
                    let n = state.channels.len();
                    let c = &mut state.channels[usize::from(channel) % n];
                    // RFC 4254 section 5.2: a window is at most 2^32 - 1.
                    let bytes = bytes.min(u32::MAX - c.window.min(u64::from(u32::MAX)) as u32);
                    c.window += u64::from(bytes);
                    let mut p = vec![WINDOW_ADJUST];
                    put_u32(&mut p, theirs);
                    put_u32(&mut p, bytes);
                    state.send(&p);
                }
            }
            Choice::Eof(c) | Choice::Close(c) => {
                if let Some(theirs) = theirs(state, c) {
                    let close = matches!(choice, Choice::Close(_));
                    let mut p = vec![if close { CHANNEL_CLOSE } else { CHANNEL_EOF }];
                    put_u32(&mut p, theirs);
                    state.send(&p);
                }
            }
            Choice::Message(payload) => {
                if !payload.is_empty() {
                    // A message the model reads like the client's own.
                    match payload[0] {
                        NEWKEYS
                        | KEXINIT
                        | ECDH_INIT
                        | SERVICE_REQUEST
                        | 50..=79
                        | CHANNEL_OPEN
                        | WINDOW_ADJUST => {
                            // Their effects on the model are the named
                            // choices'; under any other bytes the client
                            // stops reading the server's answers.
                            state.spoiled_model();
                        }
                        _ => {}
                    }
                    state.send(&payload);
                }
            }
            Choice::Raw(bytes) => {
                state.spoiled_model();
                state.push(&bytes);
            }
            Choice::WrongNumber(payload) => {
                if state.sealing.is_some() && !payload.is_empty() {
                    let seq = state.c_seq.wrapping_add(1);
                    state.c_seq = state.c_seq.wrapping_add(1);
                    state.send_packet(&payload, seq);
                }
            }
            Choice::Wait(ms) => {
                state.clock += u64::from(ms);
                if !state.stopped {
                    if state
                        .server
                        .advance(Duration::from_millis(u64::from(ms)))
                        .is_err()
                        || state.server.ended()
                    {
                        state.stopped = true;
                    }
                    state.read();
                }
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        state.broken.clone().map_or(Ok(()), Err)
    }

    fn key(&self, state: &State) -> Vec<u8> {
        state.trace.clone()
    }

    fn clock(&self, state: &State) -> u64 {
        state.clock
    }
}

impl State {
    /// Strict KEX holds when both sides offered it in their first KEXINIT
    /// (OpenSSH's PROTOCOL, "kex-strict").
    fn update_strict(&mut self) {
        self.strict = self.strict_c && self.s_strict;
    }

    /// The client sent bytes the model does not follow: from now on the
    /// server may answer in ways the model cannot read, so it reads
    /// nothing more, and the properties already checked stand.
    fn spoiled_model(&mut self) {
        self.stopped = true;
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let handshake = |s: &mut Seed, strict: bool, ext: bool| {
        s.u8(0);
        s.u8(1).bool(strict).bool(ext);
        s.u8(2).raw(&[3; 32]);
        s.u8(3);
        s.u8(4);
    };
    let mut seeds = vec![Vec::new()];
    // seed-1: the whole exchange with strict KEX, a wrong password and the
    // right one, a channel, exec, data echoed, EOF and CLOSE.
    let mut s = Seed::new();
    handshake(&mut s, true, false);
    s.u8(5).bool(false);
    s.u8(5).bool(true);
    s.u8(7).u32(4096).u32(1024);
    s.u8(8).u8(0);
    s.u8(9).u8(0).u16(100);
    s.u8(11).u8(0);
    s.u8(12).u8(0);
    s.u8(16).u16(100);
    seeds.push(s.take());
    // seed-2: the exchange, then a message under the wrong number.
    let mut s = Seed::new();
    handshake(&mut s, false, false);
    s.u8(15).bytes(&[IGNORE]);
    s.u8(5).bool(true);
    seeds.push(s.take());
    // seed-3: the exchange with EXT_INFO asked for, authentication, a
    // request after SUCCESS, a second exchange, and a channel after it.
    let mut s = Seed::new();
    handshake(&mut s, false, true);
    s.u8(6);
    s.u8(5).bool(true);
    s.u8(5).bool(true);
    s.u8(1).bool(false).bool(true);
    s.u8(2).raw(&[4; 32]);
    s.u8(3);
    s.u8(7).u32(4096).u32(1024);
    seeds.push(s.take());
    // seed-4: a channel with a small window and packet, more data than it
    // allows echoed, and an adjustment.
    let mut s = Seed::new();
    handshake(&mut s, true, true);
    s.u8(5).bool(true);
    s.u8(7).u32(10).u32(4);
    s.u8(8).u8(0);
    s.u8(9).u8(0).u16(30);
    s.u8(10).u8(0).u32(6);
    s.u8(16).u16(10);
    seeds.push(s.take());
    // seed-5: a channel opened before authentication, then the password.
    let mut s = Seed::new();
    handshake(&mut s, false, false);
    s.u8(7).u32(4096).u32(1024);
    s.u8(16).u16(10);
    s.u8(5).bool(true);
    seeds.push(s.take());
    // seed-6: the exchange with strict KEX, then the right password at
    // once: USERAUTH_SUCCESS is a one-byte message under the AEAD.
    let mut s = Seed::new();
    handshake(&mut s, true, false);
    s.u8(5).bool(true);
    seeds.push(s.take());
    // seed-7: a channel the client closes first, before any EOF.
    let mut s = Seed::new();
    handshake(&mut s, true, false);
    s.u8(5).bool(true);
    s.u8(7).u32(4096).u32(1024);
    s.u8(12).u8(0);
    seeds.push(s.take());
    seeds
}

pub fn run(data: &[u8]) {
    crate::spec::run(&Ssh, data);
}
