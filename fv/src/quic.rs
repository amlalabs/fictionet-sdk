//! QUIC (RFC 9000, RFC 9001) as the vendored quinn-proto speaks it: a
//! server endpoint and a real client, joined by datagrams the input
//! controls.
//!
//! The input chooses every step: which side sends, which datagram in
//! flight is delivered, dropped, delivered twice, corrupted, or delivered
//! from another address than its sender's, what the input itself sends
//! to the server and from where, when time moves, and what the
//! applications open, write, finish and read.
//!
//! The specification is stated over what each side puts on the wire and
//! what its application reads, each independent of quinn-proto's state:
//!
//! * Every packet key and header protection key either side's key
//!   schedule makes passes through a QUIC algorithm written here around
//!   rustls's, which keeps the key's bytes and a fork of rustls's key.
//!   Every datagram either side sends is read here: each packet's header
//!   protection is removed with *ring* (RFC 9001 section 5.4), its packet
//!   number decoded (RFC 9000 appendix A.3), and the packet opened with
//!   *ring* under the nonce of RFC 9001 section 5.3. Every packet number
//!   used in each space and under each key is kept, and the plaintext is
//!   parsed as RFC 9000 section 19 frames. From the frames it keeps what
//!   each side allowed its peer (MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS,
//!   on top of the windows the peer's configuration sets) and what each
//!   side sent (STREAM frames, final sizes, PATH_CHALLENGE). Every packet
//!   of every datagram either side receives is opened under each of its
//!   keys with *ring* and with the fork of rustls's key, so an authentic
//!   packet rustls refuses, or plaintext from one that does not
//!   authenticate, is caught. Handshake packets and PATH_RESPONSE frames
//!   that reach a server connection and open under its keys are what this
//!   harness counts as address validation.
//! * The bytes the server sends to and receives from each address are
//!   counted here, as are Version Negotiation and Retry packets, read
//!   from the long headers.
//! * Stream data each application reads is compared with what the other
//!   side's application wrote.
//!
//! The properties are those of `verification/quic` (`RfcAmplification`,
//! `RfcFinalSize`, `VersionNegotiation`, the stream and flow-control
//! harnesses), stated as the RFCs state them: before the client's address
//! is validated, a server connection sends at most three times what it
//! took (RFC 9000 section 8.1); on a path it moved to, at most three times
//! what came from that address until the path is validated (section
//! 9.3); what the endpoint sends without a connection is smaller than
//! three times the datagram it answers; no Version Negotiation or Retry
//! in answer to either, and only for datagrams that could start a
//! connection; only a server sends them; stream data read exactly as
//! written, in order, once; flow-control and stream limits never
//! exceeded; final sizes never change; packet numbers only go up and no
//! (key, nonce) pair is used twice; frames only where RFC 9000 section
//! 12.4 allows them, and NEW_TOKEN and HANDSHAKE_DONE only from a server.
//!
//! The run is deterministic but for one thing: quinn-proto's API takes
//! `std::time::Instant` (quinn-proto/src/lib.rs), whose only constructor
//! is `Instant::now()`, so the run reads the clock once for an epoch and
//! uses only times relative to it. Its random numbers come from seeds in
//! the input, rustls's through the run state of `tls.rs`, and the wall
//! clock its tokens use is fixed.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use bytes::BytesMut;
use fictionet_buf::Fork;
use quinn_proto::crypto::rustls::{QuicClientConfig, QuicServerConfig};
use quinn_proto::{
    ClientConfig, Connection, ConnectionHandle, DatagramEvent, Dir, Endpoint, EndpointConfig,
    ServerConfig, StreamId, TimeSource, TransportConfig, VarInt,
};
use ring::aead;
use rustls::crypto::CipherSuiteCommon;
use rustls::crypto::cipher::{AeadKey, Iv};
use rustls::quic::{Algorithm, HeaderProtectionKey, PacketKey};
use rustls::{RunState, SupportedCipherSuite, Tls13CipherSuite};

use crate::input::Input;
use crate::tls::{Group, NOW, Random, nonce, provider, roots, run_state, server_chain};

// ---------------------------------------------------------------------
// The configuration both sides run with: the windows here are what each
// side allows its peer before any MAX_* frame (RFC 9000 section 4.1,
// 18.2), as quinn-proto's TransportConfig documents them.

/// Bytes a peer may send on one stream.
const STREAM_WINDOW: u64 = 4096;
/// Bytes a peer may send across all streams.
const WINDOW: u64 = 10_000;
/// Streams of each direction a peer may open.
const STREAMS: u64 = 3;

const V1: u32 = 1;
const V2: u32 = 0x6b33_43cf;

/// The length of the connection IDs both endpoints issue, which a short
/// header does not carry: `EndpointConfig::new` gives each endpoint
/// quinn-proto's `HashedConnectionIdGenerator`, whose IDs are 8 bytes.
const CID_LEN: usize = 8;

fn addr(last: u8, port: u16) -> SocketAddr {
    SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, last), port))
}

/// The server, the client's own address, and two addresses only the
/// input sends from.
fn server_addr() -> SocketAddr {
    addr(1, 443)
}

fn addresses() -> [SocketAddr; 3] {
    [addr(2, 5000), addr(3, 5000), addr(2, 5001)]
}

#[derive(Debug)]
struct FixedWallClock;

impl TimeSource for FixedWallClock {
    fn now(&self) -> SystemTime {
        UNIX_EPOCH + Duration::from_secs(NOW)
    }
}

fn transport() -> Arc<TransportConfig> {
    let mut t = TransportConfig::default();
    t.stream_receive_window(VarInt::from_u64(STREAM_WINDOW).expect("small"))
        .receive_window(VarInt::from_u64(WINDOW).expect("small"))
        .max_concurrent_bidi_streams(VarInt::from_u64(STREAMS).expect("small"))
        .max_concurrent_uni_streams(VarInt::from_u64(STREAMS).expect("small"))
        .mtu_discovery_config(None);
    Arc::new(t)
}

// ---------------------------------------------------------------------
// RFC 9000 section 16 and 19: variable-length integers and frames.

fn varint(b: &mut &[u8]) -> Option<u64> {
    let first = *b.first()?;
    let len = 1usize << (first >> 6);
    let bytes = b.get(..len)?;
    let mut v = u64::from(first & 0x3f);
    for &x in &bytes[1..] {
        v = v << 8 | u64::from(x);
    }
    *b = &b[len..];
    Some(v)
}

fn take<'a>(b: &mut &'a [u8], n: u64) -> Option<&'a [u8]> {
    let n = usize::try_from(n).ok()?;
    let taken = b.get(..n)?;
    *b = &b[n..];
    Some(taken)
}

#[derive(Debug)]
enum Frame {
    Stream {
        id: u64,
        offset: u64,
        len: u64,
        fin: bool,
    },
    MaxData(u64),
    MaxStreamData(u64, u64),
    MaxStreams {
        uni: bool,
        n: u64,
    },
    PathChallenge([u8; 8]),
    PathResponse([u8; 8]),
    /// Any other frame of section 19, by type.
    Other(u64),
}

/// The payload as a sequence of section 19 frames, or `None` if it is
/// not one.
fn frames(mut b: &[u8]) -> Option<Vec<Frame>> {
    let mut out = Vec::new();
    while !b.is_empty() {
        let typ = varint(&mut b)?;
        let frame = match typ {
            0x00 | 0x01 | 0x1e => Frame::Other(typ),
            0x04 => {
                for _ in 0..3 {
                    varint(&mut b)?;
                }
                Frame::Other(typ)
            }
            0x02 | 0x03 => {
                varint(&mut b)?;
                varint(&mut b)?;
                let ranges = varint(&mut b)?;
                varint(&mut b)?;
                for _ in 0..ranges {
                    varint(&mut b)?;
                    varint(&mut b)?;
                }
                if typ == 0x03 {
                    for _ in 0..3 {
                        varint(&mut b)?;
                    }
                }
                Frame::Other(typ)
            }
            0x05 | 0x15 => {
                varint(&mut b)?;
                varint(&mut b)?;
                Frame::Other(typ)
            }
            0x06 => {
                varint(&mut b)?;
                let len = varint(&mut b)?;
                take(&mut b, len)?;
                Frame::Other(typ)
            }
            0x07 => {
                let len = varint(&mut b)?;
                take(&mut b, len)?;
                Frame::Other(typ)
            }
            0x08..=0x0f => {
                let id = varint(&mut b)?;
                let offset = if typ & 4 != 0 { varint(&mut b)? } else { 0 };
                let len = if typ & 2 != 0 {
                    varint(&mut b)?
                } else {
                    b.len() as u64
                };
                take(&mut b, len)?;
                Frame::Stream {
                    id,
                    offset,
                    len,
                    fin: typ & 1 != 0,
                }
            }
            0x10 => Frame::MaxData(varint(&mut b)?),
            0x11 => {
                let id = varint(&mut b)?;
                Frame::MaxStreamData(id, varint(&mut b)?)
            }
            0x12 | 0x13 => Frame::MaxStreams {
                uni: typ == 0x13,
                n: varint(&mut b)?,
            },
            0x14 | 0x16 | 0x17 | 0x19 => {
                varint(&mut b)?;
                Frame::Other(typ)
            }
            0x18 => {
                varint(&mut b)?;
                varint(&mut b)?;
                let len = *b.first()?;
                take(&mut b, 1 + u64::from(len) + 16)?;
                Frame::Other(typ)
            }
            0x1a | 0x1b => {
                let data: [u8; 8] = take(&mut b, 8)?.try_into().ok()?;
                if typ == 0x1a {
                    Frame::PathChallenge(data)
                } else {
                    Frame::PathResponse(data)
                }
            }
            0x1c | 0x1d => {
                varint(&mut b)?;
                if typ == 0x1c {
                    varint(&mut b)?;
                }
                let len = varint(&mut b)?;
                take(&mut b, len)?;
                Frame::Other(typ)
            }
            // draft-ietf-quic-ack-frequency, which quinn-proto offers
            // through its min_ack_delay transport parameter: IMMEDIATE_ACK
            // and ACK_FREQUENCY.
            0x1f => Frame::Other(typ),
            0xaf => {
                for _ in 0..4 {
                    varint(&mut b)?;
                }
                Frame::Other(typ)
            }
            0x30 => {
                b = &[];
                Frame::Other(typ)
            }
            0x31 => {
                let len = varint(&mut b)?;
                take(&mut b, len)?;
                Frame::Other(typ)
            }
            _ => return None,
        };
        out.push(frame);
    }
    Some(out)
}

/// A packet's kind, from its first byte and version (RFC 9000 section
/// 17, RFC 9369 section 3.2).
#[derive(Debug, Clone, Copy, PartialEq)]
enum Kind {
    Initial,
    ZeroRtt,
    Handshake,
    Retry,
    VersionNegotiation,
    /// A long header of a version this harness does not know.
    Unknown,
    Short,
}

fn kind(packet: &[u8]) -> Kind {
    let Some(&first) = packet.first() else {
        return Kind::Unknown;
    };
    if first & 0x80 == 0 {
        return Kind::Short;
    }
    let Some(version) = packet.get(1..5) else {
        return Kind::Unknown;
    };
    let bits = first >> 4 & 3;
    match u32::from_be_bytes(version.try_into().expect("4 bytes")) {
        0 => Kind::VersionNegotiation,
        V1 => [Kind::Initial, Kind::ZeroRtt, Kind::Handshake, Kind::Retry][usize::from(bits)],
        V2 => [Kind::Retry, Kind::Initial, Kind::ZeroRtt, Kind::Handshake][usize::from(bits)],
        _ => Kind::Unknown,
    }
}

/// A packet number space (RFC 9000 section 12.3).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Space {
    Initial,
    Handshake,
    Data,
}

fn space(kind: Kind) -> Option<Space> {
    match kind {
        Kind::Initial => Some(Space::Initial),
        Kind::Handshake => Some(Space::Handshake),
        Kind::ZeroRtt | Kind::Short => Some(Space::Data),
        Kind::Retry | Kind::VersionNegotiation | Kind::Unknown => None,
    }
}

/// One packet of a datagram.
struct Packet<'a> {
    kind: Kind,
    /// The token of an Initial.
    token: &'a [u8],
    /// A packet with packet protection: all its bytes, and where its
    /// Packet Number field starts.
    protected: Option<(&'a [u8], usize)>,
}

/// The packets of a datagram, in order (RFC 9000 sections 12.2 and 17).
/// A short header runs to the end of the datagram. Stops at a long header
/// of an unknown version or at bytes that do not parse.
fn packets(mut d: &[u8]) -> Vec<Packet<'_>> {
    let mut out = Vec::new();
    while !d.is_empty() {
        let k = kind(d);
        match k {
            Kind::Unknown => break,
            Kind::Short => {
                out.push(Packet {
                    kind: k,
                    token: &[],
                    protected: (d.len() > 1 + CID_LEN).then_some((d, 1 + CID_LEN)),
                });
                break;
            }
            _ => {}
        }
        let whole = d;
        let Some((token, pn_offset, rest)) = (|| {
            let mut b = whole.get(5..)?;
            let dcid = *b.first()?;
            take(&mut b, 1 + u64::from(dcid))?;
            let scid = *b.first()?;
            take(&mut b, 1 + u64::from(scid))?;
            if matches!(k, Kind::VersionNegotiation | Kind::Retry) {
                return Some((&[][..], None, &[][..]));
            }
            let token = if k == Kind::Initial {
                let len = varint(&mut b)?;
                take(&mut b, len)?
            } else {
                &[]
            };
            let len = varint(&mut b)?;
            let pn_offset = whole.len() - b.len();
            take(&mut b, len)?;
            Some((token, Some(pn_offset), b))
        })() else {
            out.push(Packet {
                kind: k,
                token: &[],
                protected: None,
            });
            break;
        };
        let protected = pn_offset.map(|at| (&whole[..whole.len() - rest.len()], at));
        out.push(Packet {
            kind: k,
            token,
            protected,
        });
        d = rest;
    }
    out
}

/// RFC 9001 section 5.4: removes header protection under `hp`, giving
/// the header as it was protected (the associated data of section 5.3),
/// the truncated packet number, and its length in bits.
fn unprotect(
    hp: &aead::quic::HeaderProtectionKey,
    packet: &[u8],
    pn_offset: usize,
) -> Option<(Vec<u8>, u64, u32)> {
    // Section 5.4.2: the sample starts four bytes after the start of the
    // Packet Number field.
    let start = pn_offset + 4;
    let sample = packet.get(start..start + hp.algorithm().sample_len())?;
    let mask = hp.new_mask(sample).ok()?;
    let mut header = packet[..start].to_vec();
    // Section 5.4.1: four bits of a long header's first byte are masked,
    // five of a short header's; the packet number length is in the
    // unmasked byte.
    header[0] ^= mask[0] & if header[0] & 0x80 != 0 { 0x0f } else { 0x1f };
    let len = usize::from(header[0] & 3) + 1;
    header.truncate(pn_offset + len);
    let mut truncated = 0;
    for (b, m) in header[pn_offset..].iter_mut().zip(&mask[1..]) {
        *b ^= m;
        truncated = truncated << 8 | u64::from(*b);
    }
    Some((header, truncated, 8 * len as u32))
}

/// RFC 9000 appendix A.3: the full packet number, from its truncated
/// bits and the largest packet number before it in its space.
fn decode_pn(largest: Option<u64>, truncated: u64, bits: u32) -> u64 {
    let expected = largest.map_or(0, |l| l + 1);
    let win = 1u64 << bits;
    let hwin = win / 2;
    let candidate = (expected & !(win - 1)) | truncated;
    if candidate + hwin <= expected && candidate < (1 << 62) - win {
        candidate + win
    } else if candidate > expected + hwin && candidate >= win {
        candidate - win
    } else {
        candidate
    }
}

// ---------------------------------------------------------------------
// Packet protection, watched.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Side {
    Client = 0,
    Server = 1,
}

/// Who put a datagram on the wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Sender {
    Client,
    /// A server connection.
    Server(usize),
    /// An endpoint without a connection: Version Negotiation, Retry, a
    /// stateless reset, a refusal.
    Endpoint(Side),
}

impl Sender {
    fn side(self) -> Side {
        match self {
            Sender::Client => Side::Client,
            Sender::Server(_) => Side::Server,
            Sender::Endpoint(side) => side,
        }
    }
}

/// A packet key one side's key schedule made.
struct Key {
    side: Side,
    /// The server connection it was made for.
    conn: Option<usize>,
    key: Vec<u8>,
    iv: [u8; 12],
    alg: &'static aead::Algorithm,
    /// A fork of the key rustls made, which opens as rustls's does.
    rustls: PacketKey,
}

impl Key {
    /// RFC 9001 section 5.3: opens `sealed` (ciphertext and tag) with
    /// *ring* under the nonce for `pn`, with the header as associated
    /// data.
    fn open(&self, pn: u64, header: &[u8], sealed: &[u8]) -> Option<Vec<u8>> {
        let key = aead::LessSafeKey::new(aead::UnboundKey::new(self.alg, &self.key).ok()?);
        let mut buf = sealed.to_vec();
        let plain = key
            .open_in_place(
                aead::Nonce::assume_unique_for_key(nonce(&self.iv, pn)),
                aead::Aad::from(header),
                &mut buf,
            )
            .ok()?;
        Some(plain.to_vec())
    }

    /// What rustls's key opens `sealed` to.
    fn rustls_open(&self, pn: u64, header: &[u8], sealed: &[u8]) -> Option<Vec<u8>> {
        let mut buf = sealed.to_vec();
        let plain = self.rustls.decrypt_in_place(pn, header, &mut buf).ok()?;
        Some(plain.to_vec())
    }
}

/// A header protection key one side's key schedule made, as *ring* makes
/// it from the same bytes.
struct HeaderKey {
    side: Side,
    key: aead::quic::HeaderProtectionKey,
}

/// A packet one side sent, opened: the key that opened it (an index in
/// `Log::keys`), its packet number, header and plaintext.
struct Opened {
    kind: Kind,
    key: usize,
    pn: u64,
    header: Vec<u8>,
    plain: Vec<u8>,
}

/// A packet one side received that opens under one of its keys: the
/// server connection the key was made for, and the plaintext.
struct Arrived {
    kind: Kind,
    conn: Option<usize>,
    plain: Vec<u8>,
}

#[derive(Default)]
struct SideLog {
    /// What the peer allows this side: MAX_DATA, MAX_STREAM_DATA by
    /// stream, MAX_STREAMS (bidirectional, unidirectional).
    max_data: u64,
    max_stream_data: BTreeMap<u64, u64>,
    max_streams: [u64; 2],
    /// The highest offset this side sent on each stream, and the final
    /// sizes it set.
    stream_end: BTreeMap<u64, u64>,
    final_size: BTreeMap<u64, u64>,
}

#[derive(Default)]
struct Log {
    sides: [SideLog; 2],
    /// Every packet key and header protection key made, in order.
    keys: Vec<Key>,
    header_keys: Vec<HeaderKey>,
    /// The server connection whose code is running, which the keys made
    /// meanwhile belong to.
    serving: Option<usize>,
    /// The last packet number each sender sent in each space.
    last_pn: BTreeMap<(Sender, Space), u64>,
    /// The header protection key and packet key that last opened a
    /// packet of each sender and space: where the next search starts.
    last_keys: BTreeMap<(Sender, Space), (usize, usize)>,
    /// Every packet sent, by its bytes on the wire, with the packet number
    /// and header it was sealed with.
    sealed: BTreeMap<Vec<u8>, (u64, Vec<u8>)>,
    /// The largest packet number each side received in each space, of
    /// packets that open.
    largest_received: BTreeMap<(Side, Space), u64>,
    /// (key, nonce) pairs used under Handshake and 1-RTT keys.
    nonces: BTreeSet<(Vec<u8>, [u8; 12])>,
    /// The paths (connection, address) each PATH_CHALLENGE went on.
    challenged: BTreeMap<[u8; 8], BTreeSet<(usize, SocketAddr)>>,
    /// Server connections whose client address is validated (RFC 9000
    /// section 8.1).
    validated: BTreeSet<usize>,
    /// Paths that a PATH_RESPONSE validated (section 8.2.3).
    paths: BTreeSet<(usize, SocketAddr)>,
}

thread_local! {
    static LOG: RefCell<Log> = RefCell::new(Log::default());
}

fn with_log<R>(f: impl FnOnce(&mut Log) -> R) -> R {
    LOG.with(|log| f(&mut log.borrow_mut()))
}

/// Keys made from here on belong to server connection `conn`.
fn serving(conn: Option<usize>) {
    with_log(|log| log.serving = conn);
}

fn fresh_side() -> SideLog {
    SideLog {
        max_data: WINDOW,
        max_streams: [STREAMS, STREAMS],
        ..SideLog::default()
    }
}

struct WatchedAlgorithm {
    side: Side,
    inner: &'static dyn Algorithm,
    alg: &'static aead::Algorithm,
    header_alg: &'static aead::quic::Algorithm,
}

impl Algorithm for WatchedAlgorithm {
    fn packet_key(&self, key: AeadKey, iv: Iv) -> PacketKey {
        let bytes = key.as_ref().to_vec();
        let ivb: [u8; 12] = iv.as_ref().try_into().expect("a 12-byte IV");
        let made = self.inner.packet_key(key, iv);
        let rustls = made.fork();
        with_log(|log| {
            let conn = log.serving.filter(|_| self.side == Side::Server);
            log.keys.push(Key {
                side: self.side,
                conn,
                key: bytes,
                iv: ivb,
                alg: self.alg,
                rustls,
            });
        });
        made
    }

    fn header_protection_key(&self, key: AeadKey) -> HeaderProtectionKey {
        let ring = aead::quic::HeaderProtectionKey::new(self.header_alg, key.as_ref())
            .expect("a key of the suite's length");
        with_log(|log| {
            log.header_keys.push(HeaderKey {
                side: self.side,
                key: ring,
            })
        });
        self.inner.header_protection_key(key)
    }

    fn aead_key_len(&self) -> usize {
        self.inner.aead_key_len()
    }
}

impl Log {
    /// Finds the keys `side` sealed `packet` with: its header protection
    /// removed under each of the side's header protection keys, its
    /// packet number decoded after `largest`, it is opened under each of
    /// the side's packet keys. `first` is tried first.
    fn open_sent(
        &self,
        side: Side,
        packet: &[u8],
        pn_offset: usize,
        largest: Option<u64>,
        first: Option<(usize, usize)>,
    ) -> Option<(usize, usize, Opened)> {
        let hps = newest_first(self.header_keys.len(), first.map(|f| f.0), |i| {
            self.header_keys[i].side == side
        });
        let keys = newest_first(self.keys.len(), first.map(|f| f.1), |i| {
            self.keys[i].side == side
        });
        for &h in &hps {
            let Some((header, truncated, bits)) =
                unprotect(&self.header_keys[h].key, packet, pn_offset)
            else {
                continue;
            };
            let pn = decode_pn(largest, truncated, bits);
            let sealed = &packet[header.len()..];
            for &k in &keys {
                if let Some(plain) = self.keys[k].open(pn, &header, sealed) {
                    let kind = kind(&header);
                    return Some((
                        h,
                        k,
                        Opened {
                            kind,
                            key: k,
                            pn,
                            header,
                            plain,
                        },
                    ));
                }
            }
        }
        None
    }
}

/// The indices below `n` that `mine` holds for, `first` first, then the
/// newest first.
fn newest_first(n: usize, first: Option<usize>, mine: impl Fn(usize) -> bool) -> Vec<usize> {
    first
        .into_iter()
        .chain((0..n).rev().filter(|&i| mine(i) && Some(i) != first))
        .collect()
}

/// Whether `side` opened the stream (RFC 9000 section 2.1: bit 0 of the
/// ID is the initiator, 0 for the client).
fn initiated_by(id: u64, side: Side) -> bool {
    (id & 1 == 1) == (side == Side::Server)
}

/// A datagram `sender` put on the wire. Returns the PATH_CHALLENGE data
/// in it.
fn sent(sender: Sender, datagram: &[u8]) -> Vec<[u8; 8]> {
    let side = sender.side();
    let mut challenges = Vec::new();
    for packet in packets(datagram) {
        let Some((bytes, pn_offset)) = packet.protected else {
            continue;
        };
        // RFC 9000 section 10.3: a stateless reset looks like a short
        // header and has no packet protection.
        if matches!(sender, Sender::Endpoint(_)) && packet.kind == Kind::Short {
            continue;
        }
        let space = space(packet.kind).expect("a protected packet has a space");
        with_log(|log| {
            // An endpoint without a connection answers one datagram, with
            // keys of its own.
            let context = (!matches!(sender, Sender::Endpoint(_))).then_some((sender, space));
            let largest = context.and_then(|c| log.last_pn.get(&c).copied());
            let first = context.and_then(|c| log.last_keys.get(&c).copied());
            // RFC 9001 sections 5.3 and 5.4: once its header protection is
            // removed, a packet opens under a key its side's key schedule
            // made, at the nonce of its packet number: the IV XORed with
            // the packet number, with the header as associated data.
            let opened = log.open_sent(side, bytes, pn_offset, largest, first);
            // mutant: rustls/src/crypto/ring/quic.rs:PacketKey::encrypt_in_place `Nonce::new(&self.iv, packet_number)` -> `Nonce::new(&self.iv, packet_number + 1)`
            // input: seed-0
            let Some((h, k, opened)) = opened else {
                panic!(
                    "a packet does not open under the RFC 9001 nonce: a {:?} packet {side:?} sent",
                    packet.kind
                );
            };
            let Opened {
                kind,
                key,
                pn,
                header,
                plain,
            } = opened;
            // RFC 9000 section 12.3: packet numbers in a space only go up,
            // so under one key too.
            if let Some(c) = context {
                let last = log.last_pn.insert(c, pn);
                // mutant: quinn-proto/src/connection/spaces.rs:get_tx_number `self.next_packet_number += 1;` -> `self.next_packet_number += 0;`
                // input: seed-0
                assert!(
                    last.is_none_or(|l| l < pn),
                    "a packet number does not go up: {sender:?} {space:?} {kind:?} {last:?} then {pn}"
                );
                log.last_keys.insert(c, (h, k));
            }
            // RFC 9001 section 5.3: no (key, nonce) pair protects two
            // packets. Initial keys come from the connection ID and are the
            // same for every connection that uses it, so they are left
            // out.
            if kind != Kind::Initial {
                let k = &log.keys[key];
                let used = (k.key.clone(), nonce(&k.iv, pn));
                // mutant: rustls/src/quic.rs:DirectionalKeys::new `KeyBuilder::new(secret,` -> `KeyBuilder::new(&OkmBlock::new(&[7; 32]),`
                // input: seed-0
                assert!(log.nonces.insert(used), "a (key, nonce) pair is used twice");
            }
            log.sealed.insert(bytes.to_vec(), (pn, header));
            // RFC 9000 sections 12.4 and 19: a payload is one or more frames.
            let parsed = frames(&plain);
            let Some(parsed) = parsed.filter(|f| !f.is_empty()) else {
                // mutant: quinn-proto/src/frame.rs:132 `HANDSHAKE_DONE = 0x1e,` -> `HANDSHAKE_DONE = 0x5e,`
                // input: seed-0
                panic!("a packet's payload is not RFC 9000 frames: an {kind:?} packet");
            };
            let peer = 1 - side as usize;
            for frame in parsed {
                // Section 12.4, table 3: Initial and Handshake packets carry
                // only PADDING, PING, ACK, CRYPTO and CONNECTION_CLOSE of
                // type 0x1c.
                if matches!(kind, Kind::Initial | Kind::Handshake) {
                    // mutant: quinn-proto/src/connection/mod.rs:poll_transmit `space == SpaceId::Data && self.peer_supports_ack_frequency();` -> `self.peer_supports_ack_frequency();`
                    // input: seed-2
                    assert!(
                        matches!(frame, Frame::Other(0x00..=0x03 | 0x06 | 0x1c)),
                        "a frame not allowed in an {kind:?} packet: {frame:?}"
                    );
                }
                // Sections 19.7 and 19.20: only a server sends NEW_TOKEN and
                // HANDSHAKE_DONE.
                if side == Side::Client {
                    // mutant: quinn-proto/src/connection/mod.rs:2948 `self.issue_first_cids(now);` -> `self.issue_first_cids(now); self.spaces[SpaceId::Data].pending.handshake_done = true;`
                    // input: seed-0
                    assert!(
                        !matches!(frame, Frame::Other(0x07 | 0x1e)),
                        "a client sends {frame:?}"
                    );
                }
                let me = &mut log.sides[side as usize];
                match frame {
                    Frame::Stream {
                        id,
                        offset,
                        len,
                        fin,
                    } => {
                        let end = offset + len;
                        // Section 4.1: no more on a stream than its
                        // MAX_STREAM_DATA allows.
                        let limit = me
                            .max_stream_data
                            .get(&id)
                            .copied()
                            .unwrap_or(STREAM_WINDOW);
                        // mutant: quinn-proto/src/connection/streams/send.rs:write `let budget = self.max_data - self.pending.offset();` -> `let budget = self.max_data + 100 - self.pending.offset();`
                        // input: seed-0
                        assert!(end <= limit, "stream data past MAX_STREAM_DATA");
                        let high = me.stream_end.entry(id).or_default();
                        *high = (*high).max(end);
                        let high = *high;
                        // Section 4.1: the sum of the highest offsets sent on
                        // all streams stays within MAX_DATA.
                        let total: u64 = me.stream_end.values().sum();
                        // mutant: quinn-proto/src/connection/streams/state.rs:write_limit `(self.max_data - self.data_sent)` -> `(self.max_data + 3000 - self.data_sent)`
                        // input: seed-10
                        assert!(total <= me.max_data, "stream data past MAX_DATA");
                        // Section 4.6: a stream is opened only within
                        // MAX_STREAMS.
                        if initiated_by(id, side) {
                            let uni = usize::from(id & 2 != 0);
                            // mutant: quinn-proto/src/connection/streams/mod.rs:open `>= self.state.max[dir as usize]` -> `> self.state.max[dir as usize]`
                            // input: seed-8
                            assert!(id >> 2 < me.max_streams[uni], "a stream past MAX_STREAMS");
                        }
                        // Section 4.5: once known, a final size does not
                        // change, and no data goes past it.
                        if fin {
                            me.final_size.entry(id).or_insert(end);
                        }
                        let fixed = me
                            .final_size
                            .get(&id)
                            .is_none_or(|&f| high <= f && (!fin || end == f));
                        // mutant: quinn-proto/src/frame.rs:StreamMeta::encode `if self.fin {` -> `if true {`
                        // input: seed-0
                        assert!(fixed, "the final size changes or data goes past it");
                    }
                    Frame::MaxData(n) => {
                        let p = &mut log.sides[peer];
                        p.max_data = p.max_data.max(n);
                    }
                    Frame::MaxStreamData(id, n) => {
                        let p = &mut log.sides[peer];
                        let m = p.max_stream_data.entry(id).or_insert(STREAM_WINDOW);
                        *m = (*m).max(n);
                    }
                    Frame::MaxStreams { uni, n } => {
                        let p = &mut log.sides[peer];
                        let m = &mut p.max_streams[usize::from(uni)];
                        *m = (*m).max(n);
                    }
                    Frame::PathChallenge(data) if side == Side::Server => {
                        challenges.push(data);
                    }
                    _ => {}
                }
            }
        });
    }
    challenges
}

/// A datagram `side` received. Every packet in it is opened under each of
/// the side's keys, with *ring* and with rustls's key: under the packet
/// number and header it was sealed with if it was sent, else under each
/// of the side's header protection keys. Returns the packets that open.
fn received(side: Side, datagram: &[u8]) -> Vec<Arrived> {
    let mut out = Vec::new();
    for packet in packets(datagram) {
        let Some((bytes, pn_offset)) = packet.protected else {
            continue;
        };
        let Some(space) = space(packet.kind) else {
            continue;
        };
        with_log(|log| {
            let largest = log.largest_received.get(&(side, space)).copied();
            let tries: Vec<(u64, Vec<u8>)> = match log.sealed.get(bytes) {
                Some((pn, header)) => vec![(*pn, header.clone())],
                None => log
                    .header_keys
                    .iter()
                    .filter(|h| h.side == side)
                    .filter_map(|h| unprotect(&h.key, bytes, pn_offset))
                    .map(|(header, truncated, bits)| (decode_pn(largest, truncated, bits), header))
                    .collect(),
            };
            for (pn, header) in tries {
                let sealed = &bytes[header.len()..];
                for key in &log.keys {
                    if key.side != side {
                        continue;
                    }
                    let reference = key.open(pn, &header, sealed);
                    let rustls = key.rustls_open(pn, &header, sealed);
                    // An authentic packet is not refused.
                    // mutant: rustls/src/crypto/ring/quic.rs:PacketKey::decrypt_in_place `Nonce::new(&self.iv, packet_number)` -> `Nonce::new(&self.iv, packet_number + 1)`
                    // input: seed-0
                    assert!(
                        reference.is_none() || rustls.is_some(),
                        "an authentic packet is refused"
                    );
                    // RFC 9001 section 5.3: plaintext only from a packet
                    // that authenticates under the key and the nonce of
                    // its packet number.
                    // mutant: rustls/src/crypto/ring/quic.rs:PacketKey::decrypt_in_place `.map_err(|_| Error::DecryptError)?;` -> `.ok();`
                    // input: seed-0
                    assert!(
                        rustls.is_none() || rustls == reference,
                        "plaintext from a packet that does not authenticate"
                    );
                    if let Some(plain) = reference {
                        let l = log.largest_received.entry((side, space)).or_insert(pn);
                        *l = (*l).max(pn);
                        out.push(Arrived {
                            kind: packet.kind,
                            conn: key.conn,
                            plain,
                        });
                    }
                }
            }
        });
    }
    out
}

/// rustls's TLS 1.3 suites with their QUIC keys watched, for one side.
fn watched_suites(side: Side) -> &'static [SupportedCipherSuite] {
    static SUITES: [OnceLock<Vec<SupportedCipherSuite>>; 2] = [OnceLock::new(), OnceLock::new()];
    SUITES[side as usize].get_or_init(|| {
        use rustls::crypto::ring::cipher_suite as ring;
        [
            (
                ring::TLS13_AES_128_GCM_SHA256,
                &aead::AES_128_GCM,
                &aead::quic::AES_128,
            ),
            (
                ring::TLS13_AES_256_GCM_SHA384,
                &aead::AES_256_GCM,
                &aead::quic::AES_256,
            ),
            (
                ring::TLS13_CHACHA20_POLY1305_SHA256,
                &aead::CHACHA20_POLY1305,
                &aead::quic::CHACHA20,
            ),
        ]
        .into_iter()
        .map(|(suite, alg, header_alg)| {
            let inner = suite.tls13().expect("a TLS 1.3 suite");
            let quic: &'static WatchedAlgorithm = Box::leak(Box::new(WatchedAlgorithm {
                side,
                inner: inner.quic.expect("a QUIC suite"),
                alg,
                header_alg,
            }));
            SupportedCipherSuite::Tls13(Box::leak(Box::new(Tls13CipherSuite {
                common: CipherSuiteCommon {
                    suite: inner.common.suite,
                    hash_provider: inner.common.hash_provider,
                    confidentiality_limit: inner.common.confidentiality_limit,
                },
                hkdf_provider: inner.hkdf_provider,
                aead_alg: inner.aead_alg,
                quic: Some(quic),
            })))
        })
        .collect()
    })
}

// ---------------------------------------------------------------------
// The two endpoints and the datagrams between them.

/// What one side's application wrote on a stream, and what the other
/// side's read.
#[derive(Default)]
struct Flow {
    written: Vec<u8>,
    finished: bool,
    read: Vec<u8>,
    ended: bool,
}

struct Peer {
    side: Side,
    endpoint: Endpoint,
    conns: BTreeMap<ConnectionHandle, Connection>,
    /// Streams this side may write, and may read.
    send: Vec<StreamId>,
    recv: Vec<StreamId>,
}

struct World {
    epoch: Instant,
    /// The run state both endpoints' TLS sessions draw on: random numbers
    /// from the input's seed, and a fixed time.
    shared: RunState,
    /// Milliseconds since the epoch.
    now: u64,
    retry: bool,
    server: Peer,
    client: Peer,
    /// Datagrams in flight to the server, with the address they come
    /// from, and to the client.
    to_server: VecDeque<(SocketAddr, Vec<u8>)>,
    to_client: VecDeque<Vec<u8>>,
    /// Every datagram the server sent, with its address.
    server_sent: Vec<(SocketAddr, Vec<u8>)>,
    /// Bytes each server connection took from and sent to each address,
    /// and the address it started from.
    received: BTreeMap<usize, BTreeMap<SocketAddr, u64>>,
    sent: BTreeMap<usize, BTreeMap<SocketAddr, u64>>,
    origin: BTreeMap<usize, SocketAddr>,
    /// Addresses a Retry went to.
    retried: BTreeSet<SocketAddr>,
    /// Stream data, by the writer's side and the stream.
    flows: BTreeMap<(usize, StreamId), Flow>,
}

const MAX_STEPS: usize = 256;
const MAX_QUEUE: usize = 64;
const MAX_WRITE: usize = 20_000;
const MAX_INJECT: usize = 1400;
const ROUNDS: usize = 64;
const MAX_DATAGRAM: usize = 1500;

fn pattern(side: usize, id: StreamId, at: usize) -> u8 {
    let x = (at as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ u64::from(VarInt::from(id)) << 9
        ^ (side as u64) << 7;
    (x >> 53) as u8
}

impl World {
    fn time(&self) -> Instant {
        self.epoch + Duration::from_millis(self.now)
    }

    /// The client sends what it has.
    fn client_send(&mut self) {
        let now = self.time();
        let mut buf = Vec::new();
        let conns: Vec<ConnectionHandle> = self.client.conns.keys().copied().collect();
        for ch in conns {
            for _ in 0..ROUNDS {
                buf.clear();
                let conn = self.client.conns.get_mut(&ch).expect("present");
                let Some(t) = conn.poll_transmit(now, 1, &mut buf) else {
                    break;
                };
                let datagram = buf[..t.size].to_vec();
                client_sends(Sender::Client, &datagram);
                if self.to_server.len() < MAX_QUEUE {
                    self.to_server.push_back((addresses()[0], datagram));
                }
            }
        }
        self.service(Side::Client);
    }

    /// A datagram the server sent to `to`: from connection `conn`, or
    /// from the endpoint itself in answer to a datagram of `answers`
    /// bytes.
    fn server_sends(
        &mut self,
        conn: Option<usize>,
        answers: usize,
        to: SocketAddr,
        datagram: Vec<u8>,
    ) {
        let challenges = sent(
            conn.map_or(Sender::Endpoint(Side::Server), Sender::Server),
            &datagram,
        );
        match conn {
            Some(c) => {
                let (validated, path_ok) = with_log(|log| {
                    for d in challenges {
                        log.challenged.entry(d).or_default().insert((c, to));
                    }
                    (log.validated.contains(&c), log.paths.contains(&(c, to)))
                });
                *self.sent.entry(c).or_default().entry(to).or_default() += datagram.len() as u64;
                let sent = &self.sent[&c];
                let received = self.received.get(&c);
                let from = |a: &SocketAddr| received.and_then(|r| r.get(a)).copied().unwrap_or(0);
                let total_sent: u64 = sent.values().sum();
                let total_received: u64 = received.map_or(0, |r| r.values().sum());
                // RFC 9000 section 8.1, RfcAmplification.tla: before the
                // client's address is validated, the server sends at most
                // three times the bytes of the datagrams it took for the
                // connection, discarded ones included.
                if !validated {
                    // mutant: quinn-proto/src/connection/paths.rs:322 `* 3)` -> `* 4)`
                    // input: seed-16
                    assert!(
                        total_sent <= 3 * total_received,
                        "more than three times what the server took, before validating the client: connection {c} sends {total_sent} bytes after receiving {total_received}"
                    );
                }
                // Section 9.3: on a path other than the one the
                // connection started on, until the path is validated, at
                // most three times what came from that address.
                if self.origin.get(&c) != Some(&to) && !path_ok {
                    // mutant: quinn-proto/src/connection/mod.rs:handle_event `if remote == self.path.remote {` -> `if true {`
                    // input: seed-17
                    assert!(
                        sent[&to] <= 3 * from(&to),
                        "more than three times what came from a path, before validating the path: connection {c} sends {} bytes to {to} after receiving {} from it",
                        sent[&to],
                        from(&to)
                    );
                }
            }
            None => {
                // Sections 8.1 and 10.3: what the endpoint sends without a
                // connection (Version Negotiation, Retry, a stateless
                // reset, a refusal) is less than three times the datagram
                // it answers.
                // mutant: quinn-proto/src/endpoint.rs:handle_buffer `if datagram_len < MIN_INITIAL_SIZE as usize {` -> `if false {`
                // input: seed-11
                assert!(
                    datagram.len() < 3 * answers,
                    "the endpoint answers {answers} bytes with {}",
                    datagram.len()
                );
            }
        }
        if packets(&datagram)
            .first()
            .is_some_and(|p| p.kind == Kind::Retry)
        {
            self.retried.insert(to);
        }
        if to == addresses()[0] && self.to_client.len() < MAX_QUEUE {
            self.to_client.push_back(datagram.clone());
        }
        self.server_sent.push((to, datagram));
    }

    /// The server takes a datagram from `from`.
    fn server_receive(&mut self, from: SocketAddr, datagram: Vec<u8>) {
        let now = self.time();
        let size = datagram.len();
        let parsed = packets(&datagram);
        // A Retry token is bound to the address the Retry went to (RFC
        // 9000 section 8.1.2): an Initial from there with a token is a
        // validated address.
        let token = parsed
            .iter()
            .any(|p| p.kind == Kind::Initial && !p.token.is_empty())
            && self.retried.contains(&from);
        let first = parsed.first().map(|p| p.kind);
        let before = self.server_sent.len();
        let keys_before = with_log(|log| log.keys.len());
        // The server connection that handles the datagram, if any.
        let mut handled = None;
        let mut buf = Vec::new();
        let event = self.server.endpoint.handle(
            now,
            from,
            None,
            None,
            BytesMut::from(&datagram[..]),
            &mut buf,
        );
        let took = |world: &mut World, c: usize| {
            *world
                .received
                .entry(c)
                .or_default()
                .entry(from)
                .or_default() += size as u64;
        };
        match event {
            Some(DatagramEvent::NewConnection(incoming)) => {
                let mut out = Vec::new();
                if self.retry && !incoming.remote_address_validated() && incoming.may_retry() {
                    if let Ok(t) = self.server.endpoint.retry(incoming, &mut out) {
                        self.server_sends(None, size, t.destination, out[..t.size].to_vec());
                    }
                } else {
                    match self.server.endpoint.accept(
                        incoming,
                        now,
                        &mut out,
                        None,
                        None,
                        &mut self.shared,
                    ) {
                        Ok((ch, conn)) => {
                            // The keys the endpoint made for the datagram
                            // and the connection made from it are the
                            // connection's. quinn-proto reuses the handle
                            // of a connection that is gone, and a new
                            // connection's packet numbers start again.
                            with_log(|log| {
                                for key in &mut log.keys[keys_before..] {
                                    if key.side == Side::Server {
                                        key.conn = Some(ch.0);
                                    }
                                }
                                let this = Sender::Server(ch.0);
                                log.last_pn.retain(|(s, _), _| *s != this);
                                log.last_keys.retain(|(s, _), _| *s != this);
                            });
                            self.server.conns.insert(ch, conn);
                            self.origin.insert(ch.0, from);
                            took(self, ch.0);
                            if token {
                                with_log(|log| log.validated.insert(ch.0));
                            }
                        }
                        Err(e) => {
                            if let Some(t) = e.response {
                                self.server_sends(
                                    None,
                                    size,
                                    t.destination,
                                    out[..t.size].to_vec(),
                                );
                            }
                        }
                    }
                }
            }
            Some(DatagramEvent::ConnectionEvent(ch, ev)) => {
                took(self, ch.0);
                if let Some(conn) = self.server.conns.get_mut(&ch) {
                    serving(Some(ch.0));
                    conn.handle_event(ev, &mut self.shared);
                    serving(None);
                    handled = Some(ch.0);
                }
            }
            Some(DatagramEvent::Response(t)) => {
                self.server_sends(None, size, t.destination, buf[..t.size].to_vec());
            }
            None => {}
        }
        let arrived = received(Side::Server, &datagram);
        if let Some(c) = handled {
            let origin = self.origin.get(&c).copied();
            with_log(|log| {
                for a in arrived.iter().filter(|a| a.conn == Some(c)) {
                    // RFC 9000 section 8.1: once the server has processed
                    // a Handshake packet from the client, the client's
                    // address is validated. Before the handshake completes
                    // the connection takes packets only from the address
                    // it started from (section 9: no migration before
                    // then), and once it completes the address is
                    // validated already.
                    if a.kind == Kind::Handshake && origin == Some(from) {
                        log.validated.insert(c);
                    }
                    // Section 8.2.3: a PATH_RESPONSE, on any path,
                    // validates the path its challenge was sent on.
                    for frame in frames(&a.plain).unwrap_or_default() {
                        if let Frame::PathResponse(data) = frame
                            && let Some(paths) = log.challenged.get(&data)
                        {
                            let paths: Vec<_> =
                                paths.iter().filter(|(p, _)| *p == c).copied().collect();
                            log.paths.extend(paths);
                        }
                    }
                }
            });
        }
        self.service(Side::Server);
        let answers: Vec<Kind> = self.server_sent[before..]
            .iter()
            .filter_map(|(_, d)| packets(d).first().map(|p| p.kind))
            .collect();
        // RFC 9000 section 17.2.1: a Version Negotiation packet is never
        // answered with one; section 17.2.5: nor is a Retry, which only a
        // client may receive.
        if matches!(first, Some(Kind::VersionNegotiation | Kind::Retry)) {
            // mutant: quinn-proto/src/packet.rs:ProtectedHeader::decode `if version == 0 {` -> `if false {`
            // input: seed-14
            assert!(
                !answers
                    .iter()
                    .any(|k| matches!(k, Kind::VersionNegotiation | Kind::Retry)),
                "the server answers a {first:?} with {answers:?}"
            );
        }
        // Sections 5.2.2 and 14.1: Version Negotiation and Retry answer
        // only a datagram that could start a connection, of 1200 bytes or
        // more.
        if answers
            .iter()
            .any(|k| matches!(k, Kind::VersionNegotiation | Kind::Retry))
        {
            // mutant: quinn-proto/src/endpoint.rs:handle_buffer `if datagram_len < MIN_INITIAL_SIZE as usize {` -> `if false {`
            // input: seed-13
            assert!(
                datagram.len() >= 1200,
                "a Version Negotiation or Retry for a datagram of {} bytes",
                datagram.len()
            );
        }
    }

    fn client_receive(&mut self, datagram: Vec<u8>) {
        let now = self.time();
        let mut buf = Vec::new();
        let event = self.client.endpoint.handle(
            now,
            server_addr(),
            None,
            None,
            BytesMut::from(&datagram[..]),
            &mut buf,
        );
        match event {
            Some(DatagramEvent::ConnectionEvent(ch, ev)) => {
                if let Some(conn) = self.client.conns.get_mut(&ch) {
                    conn.handle_event(ev, &mut self.shared);
                }
            }
            Some(DatagramEvent::Response(t)) => {
                // A stateless reset or the like; it goes to the server.
                let response = buf[..t.size].to_vec();
                client_sends(Sender::Endpoint(Side::Client), &response);
                if self.to_server.len() < MAX_QUEUE {
                    self.to_server.push_back((addresses()[0], response));
                }
            }
            _ => {}
        }
        received(Side::Client, &datagram);
        self.service(Side::Client);
    }

    /// Endpoint events, new streams, and (for the server) what each
    /// connection has to send.
    fn service(&mut self, side: Side) {
        let now = self.time();
        let peer = match side {
            Side::Client => &mut self.client,
            Side::Server => &mut self.server,
        };
        let mut out = Vec::new();
        let handles: Vec<ConnectionHandle> = peer.conns.keys().copied().collect();
        for ch in handles {
            serving((side == Side::Server).then_some(ch.0));
            for _ in 0..ROUNDS {
                let conn = peer.conns.get_mut(&ch).expect("present");
                let Some(ev) = conn.poll_endpoint_events() else {
                    break;
                };
                if let Some(back) = peer.endpoint.handle_event(ch, ev) {
                    conn.handle_event(back, &mut self.shared);
                }
            }
            let conn = peer.conns.get_mut(&ch).expect("present");
            for _ in 0..ROUNDS {
                if conn.poll().is_none() {
                    break;
                }
            }
            for dir in [Dir::Bi, Dir::Uni] {
                for _ in 0..ROUNDS {
                    let Some(id) = conn.streams().accept(dir) else {
                        break;
                    };
                    peer.recv.push(id);
                    if dir == Dir::Bi {
                        peer.send.push(id);
                    }
                }
            }
            if side == Side::Server {
                let mut buf = Vec::new();
                for _ in 0..ROUNDS {
                    buf.clear();
                    let Some(t) = conn.poll_transmit(now, 1, &mut buf) else {
                        break;
                    };
                    out.push((ch.0, t.destination, buf[..t.size].to_vec()));
                }
            }
            if conn.is_drained() {
                peer.conns.remove(&ch);
            }
            serving(None);
        }
        for (c, to, d) in out {
            self.server_sends(Some(c), 0, to, d);
        }
    }

    fn advance(&mut self, ms: u64) {
        self.now += ms;
        let now = self.time();
        for peer in [&mut self.client, &mut self.server] {
            for (ch, conn) in &mut peer.conns {
                if conn.poll_timeout().is_some_and(|t| t <= now) {
                    serving((peer.side == Side::Server).then_some(ch.0));
                    conn.handle_timeout(now);
                    serving(None);
                }
            }
        }
        self.service(Side::Server);
        self.client_send();
    }

    /// Moves time to the next timer of either side, if any.
    fn next_timer(&mut self) {
        let epoch = self.epoch;
        let next = [&mut self.client, &mut self.server]
            .into_iter()
            .flat_map(|p| p.conns.values_mut().filter_map(|c| c.poll_timeout()))
            .min();
        if let Some(t) = next {
            let at = t.saturating_duration_since(epoch).as_millis() as u64;
            let ms = at.saturating_sub(self.now) + 1;
            self.advance(ms.min(60_000));
        }
    }

    fn side(&mut self, side: usize) -> &mut Peer {
        if side == 0 {
            &mut self.client
        } else {
            &mut self.server
        }
    }

    fn open(&mut self, side: usize, uni: bool) {
        let dir = if uni { Dir::Uni } else { Dir::Bi };
        let peer = self.side(side);
        let Some(conn) = peer.conns.values_mut().next() else {
            return;
        };
        if let Some(id) = conn.streams().open(dir) {
            peer.send.push(id);
            if !uni {
                peer.recv.push(id);
            }
        }
    }

    fn write(&mut self, side: usize, pick: usize, len: usize, finish: bool) {
        let peer = if side == 0 {
            &mut self.client
        } else {
            &mut self.server
        };
        let Some(&id) = peer.send.get(pick % peer.send.len().max(1)) else {
            return;
        };
        let Some(conn) = peer.conns.values_mut().next() else {
            return;
        };
        let flow = self.flows.entry((side, id)).or_default();
        let at = flow.written.len();
        let data: Vec<u8> = (at..at + len).map(|i| pattern(side, id, i)).collect();
        let mut stream = conn.send_stream(id);
        if let Ok(n) = stream.write(&data) {
            flow.written.extend_from_slice(&data[..n]);
        }
        if finish && stream.finish().is_ok() {
            flow.finished = true;
        }
    }

    /// The side's application reads every stream it can, in order.
    fn read(&mut self, side: usize) {
        let writer = 1 - side;
        let peer = if side == 0 {
            &mut self.client
        } else {
            &mut self.server
        };
        let Some(conn) = peer.conns.values_mut().next() else {
            return;
        };
        for &id in &peer.recv {
            let flow = self.flows.entry((writer, id)).or_default();
            let mut stream = conn.recv_stream(id);
            let Ok(mut chunks) = stream.read(true) else {
                continue;
            };
            for _ in 0..ROUNDS {
                match chunks.next(usize::MAX) {
                    Ok(Some(chunk)) => {
                        // RFC 9000 section 2.2: stream data reaches the
                        // application in order, each byte once.
                        // mutant: quinn-proto/src/connection/assembler.rs:read `self.bytes_read += chunk.bytes.len() as u64;` -> `self.bytes_read += chunk.bytes.len() as u64 + 1;`
                        // input: seed-0
                        assert_eq!(
                            chunk.offset,
                            flow.read.len() as u64,
                            "an ordered read does not continue the stream"
                        );
                        flow.read.extend_from_slice(&chunk.bytes);
                        // mutant: quinn-proto/src/frame.rs:try_next `self.bytes.get_var()? }` -> `self.bytes.get_var()? - 1 }`
                        // input: seed-0
                        assert!(
                            flow.written.starts_with(&flow.read),
                            "stream data read is not what the peer wrote"
                        );
                    }
                    Ok(None) => {
                        // The end of the stream is the end the writer set.
                        // mutant: quinn-proto/src/connection/streams/recv.rs:next `if size == Some(rs.end) && rs.assembler.bytes_read() == rs.end {` -> `if size == Some(rs.end) {`
                        // input: seed-15
                        assert!(
                            flow.finished && flow.read == flow.written,
                            "a stream ends before what the peer wrote"
                        );
                        flow.ended = true;
                        break;
                    }
                    Err(_) => break,
                }
            }
            let _ = chunks.finalize();
        }
    }

    fn flush(&mut self) {
        for _ in 0..ROUNDS {
            self.client_send();
            if self.to_server.is_empty() && self.to_client.is_empty() {
                break;
            }
            while let Some((from, d)) = self.to_server.pop_front() {
                self.server_receive(from, d);
            }
            while let Some(d) = self.to_client.pop_front() {
                self.client_receive(d);
            }
            self.read(0);
            self.read(1);
        }
    }
}

/// RFC 9000 sections 17.2.1 and 17.2.5: only a server sends Version
/// Negotiation and Retry packets.
fn client_sends(sender: Sender, datagram: &[u8]) {
    sent(sender, datagram);
    for k in packets(datagram).iter().map(|p| p.kind) {
        // mutant: quinn-proto/src/endpoint.rs:handle_buffer `if self.server_config.is_none() {` -> `if false {`
        // input: seed-12
        assert!(
            !matches!(k, Kind::VersionNegotiation | Kind::Retry),
            "the client sends a {k:?} packet"
        );
    }
}

/// One step of the input.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Op {
    /// The client sends what it has.
    ClientSend,
    /// A datagram to the server, chosen by index, arrives from the
    /// address it was sent from.
    ToServer,
    /// The same, from an address the input chooses.
    ToServerFrom,
    ToClient,
    Drop,
    Duplicate,
    Corrupt,
    /// Bytes from the input reach the server from an address it chooses.
    Inject,
    /// A datagram the server sent comes back to it from where it went.
    Reflect,
    /// Time moves forward by the input's milliseconds, or to the next
    /// timer.
    Advance,
    NextTimer,
    Open,
    Write,
    Read,
    /// Everything in flight is delivered until nothing is left.
    Flush,
}

const OPS: u8 = Op::Flush as u8 + 1;

/// Input layout: 8 bytes of seed, a config byte (bit 0: the server
/// answers a new address with Retry; bit 1: the client offers QUIC
/// version 2 first), then steps: an op byte, a side byte (bit 0: the
/// server's side, or towards the client), and the op's arguments.
pub fn run(data: &[u8]) {
    with_log(|log| {
        *log = Log {
            sides: [fresh_side(), fresh_side()],
            ..Log::default()
        }
    });
    let mut input = Input::new(data);
    let seed = input.u64();
    let config = input.u8();
    let mut random = Random::new(seed);
    let mut endpoint_seed = [0u8; 32];
    random.bytes(&mut endpoint_seed);

    let server_tls = rustls::ServerConfig::builder_with_provider(Arc::new(provider(
        watched_suites(Side::Server).to_vec(),
        &[Group::X25519],
    )))
    .with_protocol_versions(&[&rustls::version::TLS13])
    .expect("TLS 1.3")
    .with_no_client_auth();
    let (chain, key) = server_chain();
    let server_tls = server_tls
        .with_single_cert(chain, key)
        .expect("the key fits");
    let mut server_config = ServerConfig::new(
        Arc::new(QuicServerConfig::try_from(server_tls).expect("a QUIC server")),
        Arc::new(ring::hkdf::Prk::new_less_safe(
            ring::hkdf::HKDF_SHA256,
            &[7; 32],
        )),
    );
    server_config
        .transport_config(transport())
        .time_source(Arc::new(FixedWallClock));
    let endpoint_config = Arc::new(EndpointConfig::new(Arc::new(ring::hmac::Key::new(
        ring::hmac::HMAC_SHA256,
        &[9; 32],
    ))));
    let server = Endpoint::new(
        endpoint_config.clone(),
        Some(Arc::new(server_config)),
        false,
        Some(endpoint_seed),
    );

    let client_tls = rustls::ClientConfig::builder_with_provider(Arc::new(provider(
        watched_suites(Side::Client).to_vec(),
        &[Group::X25519],
    )))
    .with_protocol_versions(&[&rustls::version::TLS13])
    .expect("TLS 1.3")
    .with_root_certificates(roots())
    .with_no_client_auth();
    let mut client_config = ClientConfig::new(Arc::new(
        QuicClientConfig::try_from(client_tls).expect("a QUIC client"),
    ));
    client_config.transport_config(transport());
    client_config.version(if config & 2 != 0 { V2 } else { V1 });
    random.bytes(&mut endpoint_seed);
    let mut client = Endpoint::new(endpoint_config, None, false, Some(endpoint_seed));
    let mut shared = run_state(random);

    let epoch = Instant::now();
    let mut conns = BTreeMap::new();
    if let Ok((ch, conn)) = client.connect(
        epoch,
        client_config,
        server_addr(),
        crate::tls::NAME,
        &mut shared,
    ) {
        conns.insert(ch, conn);
    }
    let mut world = World {
        epoch,
        shared,
        now: 0,
        retry: config & 1 == 1,
        server: Peer {
            side: Side::Server,
            endpoint: server,
            conns: BTreeMap::new(),
            send: Vec::new(),
            recv: Vec::new(),
        },
        client: Peer {
            side: Side::Client,
            endpoint: client,
            conns,
            send: Vec::new(),
            recv: Vec::new(),
        },
        to_server: VecDeque::new(),
        to_client: VecDeque::new(),
        server_sent: Vec::new(),
        received: BTreeMap::new(),
        sent: BTreeMap::new(),
        origin: BTreeMap::new(),
        retried: BTreeSet::new(),
        flows: BTreeMap::new(),
    };
    debug_assert!(world.server.side == Side::Server && world.client.side == Side::Client);

    for _ in 0..MAX_STEPS {
        if input.is_empty() {
            break;
        }
        let op = input.u8() % OPS;
        let side = usize::from(input.u8() & 1);
        match op {
            o if o == Op::ClientSend as u8 => world.client_send(),
            o if o == Op::ToServer as u8 || o == Op::ToServerFrom as u8 => {
                let n = world.to_server.len();
                let i = if n > 0 { input.below(n) } else { 0 };
                let from = (o == Op::ToServerFrom as u8).then(|| input.below(3));
                if let Some((sender, d)) = world.to_server.remove(i) {
                    let from = from.map_or(sender, |a| addresses()[a]);
                    world.server_receive(from, d);
                }
            }
            o if o == Op::ToClient as u8 => {
                let n = world.to_client.len();
                let i = if n > 0 { input.below(n) } else { 0 };
                if let Some(d) = world.to_client.remove(i) {
                    world.client_receive(d);
                }
            }
            o if o == Op::Drop as u8 || o == Op::Duplicate as u8 || o == Op::Corrupt as u8 => {
                let at = usize::from(input.u16());
                let xor = input.u8().max(1);
                let queue: &mut dyn QueueOf = if side == 0 {
                    &mut world.to_server
                } else {
                    &mut world.to_client
                };
                let n = queue.count();
                if n > 0 {
                    let i = at % n;
                    if o == Op::Drop as u8 {
                        queue.drop_at(i);
                    } else if o == Op::Duplicate as u8 {
                        if n < MAX_QUEUE {
                            queue.copy_at(i);
                        }
                    } else {
                        let pos = usize::from(input.u16());
                        queue.flip(i, pos, xor);
                    }
                }
            }
            o if o == Op::Inject as u8 => {
                let from = addresses()[input.below(3)];
                let mut d = input.bytes(MAX_INJECT).to_vec();
                // Optionally padded to 1200 bytes, the size that may
                // start a connection.
                if input.bool() {
                    d.resize(d.len().max(1200), 0);
                }
                d.truncate(MAX_DATAGRAM);
                if world.to_server.len() < MAX_QUEUE {
                    world.to_server.push_back((from, d));
                }
            }
            o if o == Op::Reflect as u8 => {
                let n = world.server_sent.len();
                if n > 0 {
                    let (to, d) = world.server_sent[input.below(n)].clone();
                    if world.to_server.len() < MAX_QUEUE {
                        world.to_server.push_back((to, d));
                    }
                }
            }
            o if o == Op::Advance as u8 => {
                let ms = u64::from(input.u16());
                world.advance(ms);
            }
            o if o == Op::NextTimer as u8 => world.next_timer(),
            o if o == Op::Open as u8 => {
                let uni = input.bool();
                world.open(side, uni);
            }
            o if o == Op::Write as u8 => {
                let pick = usize::from(input.u8());
                let len = usize::from(input.u16()) % (MAX_WRITE + 1);
                let finish = input.bool();
                world.write(side, pick, len, finish);
            }
            o if o == Op::Read as u8 => world.read(side),
            _ => world.flush(),
        }
    }
    world.flush();
    for _ in 0..8 {
        world.next_timer();
        world.flush();
    }
}

/// The two queues of datagrams in flight, for the ops on either.
trait QueueOf {
    fn count(&self) -> usize;
    fn drop_at(&mut self, i: usize);
    fn copy_at(&mut self, i: usize);
    fn flip(&mut self, i: usize, pos: usize, xor: u8);
}

impl QueueOf for VecDeque<(SocketAddr, Vec<u8>)> {
    fn count(&self) -> usize {
        self.len()
    }
    fn drop_at(&mut self, i: usize) {
        self.remove(i);
    }
    fn copy_at(&mut self, i: usize) {
        let copy = self[i].clone();
        self.push_back(copy);
    }
    fn flip(&mut self, i: usize, pos: usize, xor: u8) {
        let d = &mut self[i].1;
        if !d.is_empty() {
            let at = pos % d.len();
            d[at] ^= xor;
        }
    }
}

impl QueueOf for VecDeque<Vec<u8>> {
    fn count(&self) -> usize {
        self.len()
    }
    fn drop_at(&mut self, i: usize) {
        self.remove(i);
    }
    fn copy_at(&mut self, i: usize) {
        let copy = self[i].clone();
        self.push_back(copy);
    }
    fn flip(&mut self, i: usize, pos: usize, xor: u8) {
        let d = &mut self[i];
        if !d.is_empty() {
            let at = pos % d.len();
            d[at] ^= xor;
        }
    }
}

// ---------------------------------------------------------------------
// Seeds.

struct Script(Vec<u8>);

impl Script {
    fn new(config: u8) -> Script {
        let mut s = Script(11u64.to_be_bytes().to_vec());
        s.0.push(config);
        s
    }

    fn op(mut self, op: Op, side: u8, args: &[u8]) -> Script {
        self.0.push(op as u8);
        self.0.push(side);
        self.0.extend_from_slice(args);
        self
    }

    fn flush(self) -> Script {
        self.op(Op::Flush, 0, &[])
    }

    fn open(self, side: u8, uni: bool) -> Script {
        self.op(Op::Open, side, &[u8::from(uni)])
    }

    fn write(self, side: u8, pick: u8, len: u16, finish: bool) -> Script {
        let [a, b] = len.to_be_bytes();
        self.op(Op::Write, side, &[pick, a, b, u8::from(finish)])
    }

    fn read(self, side: u8) -> Script {
        self.op(Op::Read, side, &[])
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    // A long-header packet of an unknown version, padded to 1200 bytes:
    // the server answers it with Version Negotiation.
    let unknown_version = {
        let mut d = vec![0xc0, 0x1a, 0x2a, 0x3a, 0x4a, 8, 1, 2, 3, 4, 5, 6, 7, 8, 0];
        d.resize(1200, 0);
        d
    };
    // A Version Negotiation packet listing two versions, padded to 1200
    // bytes.
    let version_negotiation = {
        let mut d = vec![0xc0, 0, 0, 0, 0, 8, 1, 2, 3, 4, 5, 6, 7, 8, 8];
        d.extend_from_slice(&[9, 9, 9, 9, 9, 9, 9, 9]);
        d.extend_from_slice(&V1.to_be_bytes());
        d.extend_from_slice(&V2.to_be_bytes());
        d.resize(1200, 0);
        d
    };
    let inject = |from: u8, d: &[u8], pad: bool| {
        let mut args = vec![0, from];
        args.extend_from_slice(&(d.len() as u16).to_be_bytes());
        args.extend_from_slice(d);
        args.push(u8::from(pad));
        args
    };
    vec![
        // 0: a handshake, then streams both ways past the windows, read
        // as they come, finished.
        Script::new(0)
            .flush()
            .open(0, false)
            .open(0, true)
            .write(0, 0, 9000, true)
            .write(0, 1, 5000, true)
            .flush()
            .read(1)
            .flush()
            .read(1)
            .write(1, 0, 6000, true)
            .flush()
            .read(0)
            .flush()
            .read(0)
            .read(1)
            .flush()
            .0,
        // 1: Retry first, then the same.
        Script::new(1)
            .flush()
            .open(0, false)
            .write(0, 0, 3000, true)
            .flush()
            .read(1)
            .flush()
            .0,
        // 2: the client's first datagram arrives from another address as
        // well, so the server answers an address it cannot validate.
        Script::new(0)
            .op(Op::ClientSend, 0, &[])
            .op(Op::Duplicate, 0, &[0, 0, 1])
            .op(Op::ToServerFrom, 0, &[0, 1, 0, 1])
            .op(Op::Advance, 0, &[3, 0])
            .op(Op::Advance, 0, &[10, 0])
            .flush()
            .0,
        // 3: a Version Negotiation, then the server's answer reflected
        // back to it.
        Script::new(0)
            .op(Op::Inject, 0, &inject(1, &unknown_version, true))
            .op(Op::ToServer, 0, &[0, 0])
            .op(Op::Reflect, 0, &[0, 0])
            .op(Op::ToServer, 0, &[0, 0])
            .flush()
            .0,
        // 4: Retry, reflected back to the server.
        Script::new(1)
            .op(Op::ClientSend, 0, &[])
            .op(Op::ToServer, 0, &[0, 0])
            .op(Op::Reflect, 0, &[0, 0])
            .op(Op::ToServer, 0, &[0, 0])
            .flush()
            .0,
        // 5: datagrams lost, duplicated, reordered and corrupted during
        // the handshake and the data.
        Script::new(0)
            .op(Op::ClientSend, 0, &[])
            .op(Op::Drop, 0, &[0, 0, 1])
            .op(Op::NextTimer, 0, &[])
            .op(Op::ToServer, 0, &[0, 0])
            .op(Op::Duplicate, 1, &[0, 0, 1])
            .op(Op::Corrupt, 1, &[0, 0, 0x20, 0, 50])
            .op(Op::ToClient, 1, &[0, 1])
            .op(Op::ToClient, 1, &[0, 0])
            .flush()
            .open(0, false)
            .write(0, 0, 4000, false)
            .op(Op::ClientSend, 0, &[])
            .op(Op::ClientSend, 0, &[])
            .op(Op::Duplicate, 0, &[0, 0, 1])
            .op(Op::Drop, 0, &[0, 0, 1])
            .op(Op::ToServer, 0, &[0, 1])
            .flush()
            .read(1)
            .write(0, 0, 100, true)
            .op(Op::NextTimer, 0, &[])
            .flush()
            .read(1)
            .flush()
            .0,
        // 6: after the handshake, client datagrams arrive from a new
        // address: the server validates the path.
        Script::new(0)
            .flush()
            .open(0, false)
            .write(0, 0, 500, false)
            .op(Op::ClientSend, 0, &[])
            .op(Op::ToServerFrom, 0, &[0, 0, 0, 2])
            .flush()
            .write(0, 0, 500, true)
            .op(Op::ClientSend, 0, &[])
            .op(Op::ToServerFrom, 0, &[0, 0, 0, 1])
            .op(Op::NextTimer, 0, &[])
            .flush()
            .read(1)
            .flush()
            .0,
        // 7: QUIC version 2 offered first.
        Script::new(2)
            .flush()
            .open(1, false)
            .open(0, true)
            .write(0, 0, 70, true)
            .flush()
            .read(1)
            .flush()
            .0,
        // 8: many streams, more than the peer allows at first.
        Script::new(0)
            .flush()
            .open(0, true)
            .open(0, true)
            .open(0, true)
            .open(0, true)
            .write(0, 0, 10, true)
            .write(0, 1, 10, true)
            .write(0, 2, 10, true)
            .flush()
            .read(1)
            .flush()
            .open(0, true)
            .write(0, 3, 10, true)
            .flush()
            .read(1)
            .flush()
            .0,
        // 9: injected garbage of each size from each address.
        Script::new(0)
            .op(Op::Inject, 0, &inject(0, &[0x40, 1, 2, 3], false))
            .op(
                Op::Inject,
                0,
                &inject(1, &[0xc3, 0, 0, 0, 1, 4, 1, 2, 3, 4], true),
            )
            .op(Op::Inject, 0, &inject(2, &[0xff; 30], true))
            .flush()
            .open(0, false)
            .write(0, 0, 10, true)
            .flush()
            .read(1)
            .flush()
            .0,
        // 10: three streams at once, more than the connection allows
        // before the reader moves.
        Script::new(0)
            .flush()
            .open(0, false)
            .open(0, false)
            .open(0, false)
            .write(0, 0, 4096, false)
            .write(0, 1, 4096, false)
            .write(0, 2, 4096, false)
            .flush()
            .read(1)
            .write(0, 2, 4096, true)
            .flush()
            .read(1)
            .flush()
            .0,
        // 11: a datagram of an unknown version, too small to start a
        // connection.
        Script::new(0)
            .op(Op::Inject, 0, &inject(1, &unknown_version[..15], false))
            .flush()
            .0,
        // 12: the version of the server's first datagram is corrupted on
        // its way to the client.
        Script::new(0)
            .op(Op::ClientSend, 0, &[])
            .op(Op::ToServer, 0, &[0, 0])
            .op(Op::Corrupt, 1, &[0, 0, 0x10, 0, 2])
            .flush()
            .0,
        // 13: the same, of 600 bytes.
        Script::new(0)
            .op(Op::Inject, 0, &inject(1, &unknown_version[..600], false))
            .flush()
            .0,
        // 14: a Version Negotiation packet of 1200 bytes, sent to the
        // server.
        Script::new(0)
            .op(Op::Inject, 0, &inject(1, &version_negotiation, true))
            .flush()
            .0,
        // 15: a finished stream whose first datagram is lost, read before
        // it is sent again.
        Script::new(0)
            .flush()
            .open(0, false)
            .write(0, 0, 3000, true)
            .op(Op::ClientSend, 0, &[])
            .op(Op::Drop, 0, &[0, 0, 1])
            .op(Op::ToServer, 0, &[0, 0])
            .op(Op::ToServer, 0, &[0, 0])
            .op(Op::ToServer, 0, &[0, 0])
            .read(1)
            .flush()
            .read(1)
            .flush()
            .0,
        // 16: the client's first datagram arrives only from another
        // address, and the server's timers fire: it may send there only
        // three times what it took.
        Script::new(0)
            .op(Op::ClientSend, 0, &[])
            .op(Op::ToServerFrom, 0, &[0, 0, 0, 1])
            .op(Op::NextTimer, 0, &[])
            .op(Op::NextTimer, 0, &[])
            .op(Op::NextTimer, 0, &[])
            .op(Op::NextTimer, 0, &[])
            .op(Op::NextTimer, 0, &[])
            .0,
        // 17: after the handshake a client datagram arrives from a new
        // address, and the server moves its path there; the server has
        // data to send, and a copy of the same datagram arrives from a
        // third address.
        Script::new(0)
            .flush()
            .open(0, false)
            .write(0, 0, 10, false)
            .op(Op::ClientSend, 0, &[])
            .op(Op::Duplicate, 0, &[0, 0, 1])
            .op(Op::ToServerFrom, 0, &[0, 0, 0, 2])
            .write(1, 0, 20_000, false)
            .op(Op::ToServerFrom, 0, &[0, 0, 0, 1])
            .0,
    ]
}
