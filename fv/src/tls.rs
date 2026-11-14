//! TLS 1.3 (RFC 8446) as the vendored rustls speaks it: a real client and
//! a real server, joined by a channel the input controls.
//!
//! The input chooses every step: which side's output goes on the wire and
//! when, and what happens to it there. A chunk in flight may be delivered,
//! in part or out of order, dropped, delivered twice, corrupted, or have
//! bytes added to its first record, and the input may put records of its
//! own on the wire. Each side may write application data, update its keys
//! or close at any point.
//!
//! The specification is stated three ways, each independent of the code
//! under test:
//!
//! * Every traffic key either side makes passes through an AEAD written
//!   here around rustls's, which keeps the key and a fork of the encrypter
//!   or decrypter rustls makes under it. Every record either side puts on
//!   the wire is opened here with *ring* under the side's key in use at
//!   the next sequence number this harness counts for it (RFC 8446
//!   section 5.3), or under a newer key from 0, and every (key, nonce)
//!   pair used is kept. Every protected record either side takes is opened
//!   the same way, with *ring* and with the fork of rustls's decrypter, so
//!   an authentic record rustls refuses, or plaintext from one that does
//!   not authenticate, is caught.
//! * The plaintext each side's application reads is compared with what the
//!   other side's application wrote.
//! * The bytes on the wire are parsed here as RFC 8446 section 5.1
//!   records, for the rules about the messages in the clear: ClientHello,
//!   ServerHello, HelloRetryRequest and change_cipher_spec.
//!
//! The properties are those of `verification/tls-rfc` (`Record.tla`,
//! `Handshake.tla`, `ServerHs.tla`) and of `verification/tls`
//! (`Layer.tla`: ordered plaintext, a sticky failure), stated over the
//! real handshake: plaintext only after the peer's Finished, and on the
//! client only from a server whose certificate is valid for the name and
//! whose CertificateVerify signature verifies, and a client that takes one
//! that does not ends with a fatal alert; plaintext is a prefix of what the peer wrote; no (key, nonce) pair
//! twice; sequence numbers start at 0 for each key and go up by one; the
//! key update order; nothing sent after close_notify or a fatal error;
//! at most one HelloRetryRequest; change_cipher_spec only during the
//! handshake; hellos end their records; each key share follows the
//! stream its connection is handed, and the client and the server,
//! drawing in turn from one stream, send different ones.
//!
//! The run is deterministic. rustls draws its random numbers from the
//! SDK's `fictionet::Stream`, seeded by the input and handed to rustls as
//! the SDK's provider hands it, the key exchanges draw their private keys
//! from it too, the server signs with Ed25519 (deterministic), and the
//! clock is fixed.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Arc, OnceLock};

use fictionet_buf::Fork;
use ring::aead;
use rustls::budget::crypto::{CryptoBox, CryptoRoom, InvalidCryptoBudget};
use rustls::client::ClientConnection;
use rustls::crypto::cipher::{
    AeadKey, InboundOpaqueMessage, Iv, MessageDecrypter, MessageEncrypter, OutboundChunks,
    OutboundPlainMessage, RecordDecrypter, RecordEncrypter, Tls13AeadAlgorithm,
    UnsupportedOperationError,
};
use rustls::crypto::{
    CipherSuiteCommon, CryptoProvider, GetRandomFailed, SecureRandom, SupportedKxGroup,
};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime};
use rustls::server::ServerConnection;
use rustls::{
    ClientConfig, ConnectionTrafficSecrets, ContentType, ProtocolVersion, RootCertStore, RunState,
    ServerConfig, SupportedCipherSuite, Tls13CipherSuite,
};

use crate::input::Input;

// ---------------------------------------------------------------------
// Fixed identities, randomness and time.

/// An Ed25519 CA, "Fictionet FV CA", valid from 2026 to 2100.
pub const CA_DER: &[u8] = &[
    0x30, 0x82, 0x01, 0x26, 0x30, 0x81, 0xd9, 0xa0, 0x03, 0x02, 0x01, 0x02, 0x02, 0x01, 0x01, 0x30,
    0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x30, 0x1a, 0x31, 0x18, 0x30, 0x16, 0x06, 0x03, 0x55, 0x04,
    0x03, 0x0c, 0x0f, 0x46, 0x69, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x65, 0x74, 0x20, 0x46, 0x56, 0x20,
    0x43, 0x41, 0x30, 0x20, 0x17, 0x0d, 0x32, 0x36, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30, 0x30,
    0x30, 0x30, 0x5a, 0x18, 0x0f, 0x32, 0x31, 0x30, 0x30, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30,
    0x30, 0x30, 0x30, 0x5a, 0x30, 0x1a, 0x31, 0x18, 0x30, 0x16, 0x06, 0x03, 0x55, 0x04, 0x03, 0x0c,
    0x0f, 0x46, 0x69, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x65, 0x74, 0x20, 0x46, 0x56, 0x20, 0x43, 0x41,
    0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00, 0x4c, 0xb9, 0x6c, 0x75,
    0x68, 0x4c, 0x6a, 0x7e, 0x19, 0x0a, 0x96, 0xb2, 0xad, 0x92, 0x09, 0x2a, 0xd0, 0xe3, 0xa8, 0xe7,
    0x7e, 0x02, 0xe6, 0x3e, 0x7f, 0x5d, 0xe2, 0x8f, 0x6d, 0x5a, 0x23, 0x41, 0xa3, 0x42, 0x30, 0x40,
    0x30, 0x0f, 0x06, 0x03, 0x55, 0x1d, 0x13, 0x01, 0x01, 0xff, 0x04, 0x05, 0x30, 0x03, 0x01, 0x01,
    0xff, 0x30, 0x0e, 0x06, 0x03, 0x55, 0x1d, 0x0f, 0x01, 0x01, 0xff, 0x04, 0x04, 0x03, 0x02, 0x02,
    0x04, 0x30, 0x1d, 0x06, 0x03, 0x55, 0x1d, 0x0e, 0x04, 0x16, 0x04, 0x14, 0x1d, 0xea, 0x2a, 0xa6,
    0x19, 0xc9, 0xa4, 0x58, 0xea, 0xbc, 0x39, 0x26, 0x23, 0x59, 0x37, 0xb0, 0xd2, 0xcf, 0x2d, 0xca,
    0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x41, 0x00, 0x0e, 0x67, 0x6f, 0xa5, 0x9b, 0xcf,
    0x2b, 0x08, 0xfb, 0xf4, 0xa2, 0xc8, 0xfd, 0x21, 0x59, 0x10, 0xda, 0x33, 0xa8, 0x3a, 0x26, 0xd9,
    0xa4, 0xe1, 0x15, 0xe8, 0x0f, 0x07, 0x6f, 0xcf, 0xa2, 0xa8, 0x4e, 0xa5, 0x36, 0xc7, 0x51, 0x41,
    0xba, 0xff, 0x0c, 0xbb, 0xf6, 0xc7, 0xeb, 0x87, 0x4b, 0xd5, 0xf1, 0xd4, 0x16, 0x42, 0x8f, 0x32,
    0x51, 0xf8, 0x19, 0x1c, 0x80, 0x40, 0xcc, 0xb5, 0xc7, 0x07,
];

/// The server's certificate for `testserver.com`, issued by [`CA_DER`].
pub const END_DER: &[u8] = &[
    0x30, 0x82, 0x01, 0x76, 0x30, 0x82, 0x01, 0x28, 0xa0, 0x03, 0x02, 0x01, 0x02, 0x02, 0x01, 0x02,
    0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x30, 0x1a, 0x31, 0x18, 0x30, 0x16, 0x06, 0x03, 0x55,
    0x04, 0x03, 0x0c, 0x0f, 0x46, 0x69, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x65, 0x74, 0x20, 0x46, 0x56,
    0x20, 0x43, 0x41, 0x30, 0x20, 0x17, 0x0d, 0x32, 0x36, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30, 0x30,
    0x30, 0x30, 0x30, 0x5a, 0x18, 0x0f, 0x32, 0x31, 0x30, 0x30, 0x30, 0x31, 0x30, 0x31, 0x30, 0x30,
    0x30, 0x30, 0x30, 0x30, 0x5a, 0x30, 0x19, 0x31, 0x17, 0x30, 0x15, 0x06, 0x03, 0x55, 0x04, 0x03,
    0x0c, 0x0e, 0x74, 0x65, 0x73, 0x74, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0x2e, 0x63, 0x6f, 0x6d,
    0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00, 0x98, 0x9f, 0xa9, 0xef,
    0x59, 0xea, 0x16, 0xd2, 0x83, 0xa6, 0x7d, 0xce, 0x98, 0x29, 0x16, 0x50, 0xa3, 0x6d, 0x48, 0x55,
    0x23, 0x4c, 0xd1, 0x60, 0x6c, 0x60, 0xc5, 0x63, 0x9e, 0x83, 0x86, 0xf0, 0xa3, 0x81, 0x91, 0x30,
    0x81, 0x8e, 0x30, 0x0c, 0x06, 0x03, 0x55, 0x1d, 0x13, 0x01, 0x01, 0xff, 0x04, 0x02, 0x30, 0x00,
    0x30, 0x0e, 0x06, 0x03, 0x55, 0x1d, 0x0f, 0x01, 0x01, 0xff, 0x04, 0x04, 0x03, 0x02, 0x07, 0x80,
    0x30, 0x13, 0x06, 0x03, 0x55, 0x1d, 0x25, 0x04, 0x0c, 0x30, 0x0a, 0x06, 0x08, 0x2b, 0x06, 0x01,
    0x05, 0x05, 0x07, 0x03, 0x01, 0x30, 0x19, 0x06, 0x03, 0x55, 0x1d, 0x11, 0x04, 0x12, 0x30, 0x10,
    0x82, 0x0e, 0x74, 0x65, 0x73, 0x74, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0x2e, 0x63, 0x6f, 0x6d,
    0x30, 0x1d, 0x06, 0x03, 0x55, 0x1d, 0x0e, 0x04, 0x16, 0x04, 0x14, 0x37, 0x5d, 0xa6, 0x10, 0x80,
    0x79, 0x87, 0x9d, 0xd3, 0x15, 0x7d, 0x9b, 0x63, 0x11, 0x79, 0x09, 0x3e, 0x3a, 0xcc, 0x63, 0x30,
    0x1f, 0x06, 0x03, 0x55, 0x1d, 0x23, 0x04, 0x18, 0x30, 0x16, 0x80, 0x14, 0x1d, 0xea, 0x2a, 0xa6,
    0x19, 0xc9, 0xa4, 0x58, 0xea, 0xbc, 0x39, 0x26, 0x23, 0x59, 0x37, 0xb0, 0xd2, 0xcf, 0x2d, 0xca,
    0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x41, 0x00, 0x21, 0x7f, 0xac, 0xbd, 0xeb, 0x5f,
    0x19, 0x51, 0xc7, 0x29, 0x6c, 0xe2, 0x2e, 0x2c, 0x9d, 0x87, 0x42, 0x3e, 0x12, 0x66, 0x41, 0xbb,
    0x3f, 0x71, 0x0d, 0xf4, 0x6d, 0x61, 0xc6, 0x7b, 0x09, 0x91, 0xbb, 0x1d, 0x12, 0x59, 0x23, 0xe1,
    0xc2, 0xc1, 0xf0, 0xc3, 0xcf, 0x03, 0xf4, 0x4b, 0x8f, 0xbd, 0x3b, 0x9f, 0x0d, 0xe9, 0x44, 0x0a,
    0x62, 0x6a, 0x44, 0x21, 0x15, 0xb4, 0x30, 0x29, 0x62, 0x0f,
];

/// The server's Ed25519 private key, PKCS#8.
pub const END_KEY: &[u8] = &[
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
    0xfb, 0x01, 0xfa, 0x6e, 0x2c, 0xdd, 0x30, 0xf1, 0x46, 0x16, 0x37, 0x26, 0xf3, 0xf0, 0x71, 0x2d,
    0xfa, 0x6b, 0xe9, 0x41, 0xa3, 0x78, 0x63, 0xb4, 0x3d, 0xe1, 0x42, 0x64, 0x02, 0x4e, 0xe2, 0x6c,
];

/// The name the server's certificate is for.
pub const NAME: &str = "testserver.com";

/// A time inside the certificates' validity: 2030-03-17.
pub const NOW: u64 = 1_900_000_000;

/// The random numbers of one run: SplitMix64 from a seed. Not secure;
/// what matters here is that it repeats.
#[derive(Debug, Clone)]
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed)
    }

    pub fn bytes(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^= z >> 31;
            chunk.copy_from_slice(&z.to_le_bytes()[..chunk.len()]);
        }
    }
}

impl SecureRandom for Random {
    fn fill(&mut self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        self.bytes(buf);
        Ok(())
    }

    fn fork(&self) -> Box<dyn SecureRandom> {
        Box::new(self.clone())
    }
}

/// The run state of one run: its random numbers are `random`'s, and the
/// time is always [`NOW`].
pub fn run_state(random: Random) -> RunState {
    RunState::new(
        Box::new(random),
        UnixTime::since_unix_epoch(std::time::Duration::from_secs(NOW)),
    )
}

/// A key exchange group. *ring*'s groups draw their private keys from the
/// run state's random numbers, here [`Random`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Group {
    X25519,
    P256,
}

impl Group {
    fn kx(self) -> Arc<dyn SupportedKxGroup> {
        match self {
            Group::X25519 => Arc::new(*rustls::crypto::ring::kx_group::X25519),
            Group::P256 => Arc::new(*rustls::crypto::ring::kx_group::SECP256R1),
        }
    }
}

/// A *ring* provider whose suites are `suites` and whose groups are
/// `groups`, in that order of preference.
pub fn provider(suites: Vec<SupportedCipherSuite>, groups: &[Group]) -> CryptoProvider {
    let ring = rustls::crypto::ring::default_provider();
    CryptoProvider {
        cipher_suites: suites,
        kx_groups: groups.iter().map(|&group| group.kx()).collect(),
        signature_verification_algorithms: ring.signature_verification_algorithms,
        key_provider: ring.key_provider,
    }
}

pub fn roots() -> RootCertStore {
    let mut roots = RootCertStore::empty();
    roots
        .add(CertificateDer::from(CA_DER))
        .expect("the CA parses");
    roots
}

pub fn server_chain() -> (Vec<CertificateDer<'static>>, PrivateKeyDer<'static>) {
    (
        vec![CertificateDer::from(END_DER)],
        PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(END_KEY)),
    )
}

// ---------------------------------------------------------------------
// The record layer, watched.

#[derive(Debug, Clone, Copy, PartialEq)]
enum Side {
    Client = 0,
    Server = 1,
}

/// What rustls made under a key: a fork of its encrypter or decrypter,
/// which seals or opens as rustls's does.
enum Cipher {
    Seal(RecordEncrypter),
    Open(RecordDecrypter),
}

/// One traffic key, one way, as RFC 8446 section 5.3 uses it.
struct Epoch {
    key: Vec<u8>,
    iv: [u8; 12],
    alg: &'static aead::Algorithm,
    rustls: Cipher,
    /// The sequence number of the next record under this key.
    next: u64,
    /// A KeyUpdate went under this key: nothing more may.
    retired: bool,
    /// Handshake bytes under this key not yet a whole message.
    handshake: Vec<u8>,
}

#[derive(Default)]
struct SideLog {
    send: Vec<Epoch>,
    recv: Vec<Epoch>,
    /// The keys in use: indices in `send` and `recv`.
    send_at: Option<usize>,
    recv_at: Option<usize>,
    /// process_new_packets has returned an error.
    failed: bool,
    sent_close: bool,
    sent_finished: bool,
    /// Sent a fatal alert.
    sent_fatal: bool,
    /// Opened a CertificateVerify whose signature the harness corrupted.
    bad_verify_taken: bool,
    /// The peer's Finished, opened.
    peer_finished: bool,
    /// Opened a KeyUpdate with update_requested and has not answered it.
    reply_owed: bool,
    /// Protected records taken, and the one that held the peer's Finished.
    opened: usize,
    finished_at: Option<usize>,
}

#[derive(Default)]
struct Log {
    sides: [SideLog; 2],
    /// Every (key, nonce) pair used to protect a record.
    nonces: BTreeSet<(Vec<u8>, [u8; 12])>,
    /// Every record either side protected, by its bytes on the wire: the
    /// side and its key (an index in `send`).
    sealed: BTreeMap<Vec<u8>, (Side, usize)>,
    /// The input asks for the signature in the server's CertificateVerify
    /// to be corrupted on its way to the client.
    tamper: bool,
    /// The record that carries it, as the server sealed it and as it goes
    /// on the wire instead: the same key and sequence number, so it
    /// authenticates.
    tampered: Option<(Vec<u8>, Vec<u8>)>,
}

thread_local! {
    static LOG: RefCell<Log> = RefCell::new(Log::default());
}

const HANDSHAKE: u8 = 22;
const ALERT: u8 = 21;
const CCS: u8 = 20;
const APPDATA: u8 = 23;

const SERVER_HELLO: u8 = 2;
const CLIENT_HELLO: u8 = 1;
const CERTIFICATE_VERIFY: u8 = 15;
const FINISHED: u8 = 20;
const KEY_UPDATE: u8 = 24;

/// RFC 8446 section 4.2.8: the key_share extension.
const KEY_SHARE: u16 = 51;

/// RFC 8446 section 4.1.3: the random of a HelloRetryRequest.
const HRR_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

/// RFC 8446 section 5.3: the IV XORed with the 64-bit sequence number,
/// left-padded with zeros.
pub(crate) fn nonce(iv: &[u8; 12], seq: u64) -> [u8; 12] {
    let mut nonce = *iv;
    for (n, s) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
        *n ^= s;
    }
    nonce
}

/// RFC 8446 section 5.2: opens a whole protected record (header and
/// payload) with *ring* and splits TLSInnerPlaintext into its type and
/// content. `None` if it does not authenticate or has no non-zero type
/// byte. The additional data is the section's: opaque_type
/// application_data, legacy_record_version 0x0303 and the length,
/// whatever the header on the wire says.
fn open(epoch: &Epoch, seq: u64, record: &[u8]) -> Option<(u8, Vec<u8>)> {
    let (header, payload) = record.split_at_checked(5)?;
    let additional = [APPDATA, 3, 3, header[3], header[4]];
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(epoch.alg, &epoch.key).ok()?);
    let mut payload = payload.to_vec();
    let plain = key
        .open_in_place(
            aead::Nonce::assume_unique_for_key(nonce(&epoch.iv, seq)),
            aead::Aad::from(additional),
            &mut payload,
        )
        .ok()?;
    let at = plain.iter().rposition(|&b| b != 0)?;
    Some((plain[at], plain[..at].to_vec()))
}

/// What rustls's decrypter for `epoch` opens a whole record to.
fn rustls_open(epoch: &mut Epoch, seq: u64, record: &[u8]) -> Option<(u8, Vec<u8>)> {
    let Cipher::Open(decrypter) = &mut epoch.rustls else {
        return None;
    };
    let (header, payload) = record.split_at_checked(5)?;
    let mut payload = payload.to_vec();
    let msg = InboundOpaqueMessage::new(
        ContentType::from(header[0]),
        ProtocolVersion::from(u16::from_be_bytes([header[1], header[2]])),
        &mut payload,
    );
    let plain = decrypter.decrypt(msg, seq).ok()?;
    Some((u8::from(plain.typ), plain.payload.to_vec()))
}

/// The record rustls's encrypter for `epoch` makes of `content` at `seq`.
fn rustls_seal(epoch: &mut Epoch, seq: u64, typ: u8, content: &[u8]) -> Option<Vec<u8>> {
    let Cipher::Seal(encrypter) = &mut epoch.rustls else {
        return None;
    };
    let msg = OutboundPlainMessage {
        typ: ContentType::from(typ),
        version: ProtocolVersion::TLSv1_2,
        payload: OutboundChunks::Single(content),
    };
    Some(encrypter.encrypt(msg, seq).ok()?.encode())
}

/// Whole handshake messages (type, body) taken from the front of `buf`.
fn messages(buf: &mut Vec<u8>) -> Vec<(u8, Vec<u8>)> {
    let mut out = Vec::new();
    while buf.len() >= 4 {
        let len = usize::from(buf[1]) << 16 | usize::from(buf[2]) << 8 | usize::from(buf[3]);
        if buf.len() < 4 + len {
            break;
        }
        out.push((buf[0], buf[4..4 + len].to_vec()));
        buf.drain(..4 + len);
    }
    out
}

fn with_log<R>(f: impl FnOnce(&mut Log) -> R) -> R {
    LOG.with(|log| f(&mut log.borrow_mut()))
}

/// The side's log and its peer's.
fn pair(sides: &mut [SideLog; 2], side: Side) -> (&mut SideLog, &mut SideLog) {
    let [client, server] = sides;
    match side {
        Side::Client => (client, server),
        Side::Server => (server, client),
    }
}

/// A record `side` put on the wire. It is opened with *ring* under the
/// side's key in use at that key's next sequence number, or under a newer
/// key from 0; failing that, under any of its keys at any sequence number
/// up to `ROUNDS` past the key's next.
fn sent(side: Side, record: &[u8]) {
    with_log(|log| {
        let Log {
            sides,
            nonces,
            sealed,
            tamper,
            tampered,
        } = log;
        let s = &mut sides[side as usize];
        let expected = |s: &SideLog, i: usize| {
            if Some(i) == s.send_at {
                s.send[i].next
            } else {
                0
            }
        };
        let newer = s.send_at.map_or(0, |a| a + 1)..s.send.len();
        let mut found = s.send_at.into_iter().chain(newer).find_map(|i| {
            let n = expected(s, i);
            open(&s.send[i], n, record).map(|o| (i, n, o))
        });
        let protected = record.first() == Some(&APPDATA);
        if found.is_none() && protected {
            found = (0..s.send.len()).find_map(|i| {
                (0..=s.send[i].next + ROUNDS as u64)
                    .find_map(|n| open(&s.send[i], n, record).map(|o| (i, n, o)))
            });
        }
        if found.is_none() && !protected {
            // A record in the clear.
            return;
        }
        // RFC 8446 section 6.2, Record.tla FatalEnds: after a fatal error
        // the connection is closed and nothing more is protected.
        // mutant: rustls/src/common_state.rs:process_alert `self.sending_closed = true;` -> `let _ = ();`
        // input: seed-21
        assert!(!s.failed, "a record is protected after a fatal error");
        // RFC 8446 section 6.1, Record.tla NoSendAfterClose: close_notify
        // says the sender will send no more messages.
        // A write after close_notify passes three refusals: the writer's,
        // the encrypter's, and the send queue's after the final alert.
        // mutant: rustls/src/conn.rs:check_writable `match self.core.common_state.sending_closed() {` -> `match self.core.common_state.sending_closed() && !self.core.common_state.has_sent_close_notify {`
        // and: rustls/src/common_state.rs:CommonState::send_appdata_encrypt `if self.sending_closed {` -> `if self.sending_closed && !self.has_sent_close_notify {`
        // and: rustls/src/vecbuf.rs:push_paid `if self.ended {` -> `if false {`
        // input: seed-14
        assert!(!s.sent_close, "a record is protected after close_notify");
        // RFC 8446 section 5.2: a protected record opens under one of the
        // side's keys at the nonce of section 5.3 for its sequence number.
        // mutant: rustls/src/crypto/ring/tls13.rs:encrypt `Nonce::new(&self.iv, seq)` -> `Nonce::new(&self.iv, seq + 1)`
        // input: seed-0
        let Some((i, at, (typ, content))) = found else {
            panic!("a protected record opens under the RFC's nonce to what was sent");
        };
        // RFC 8446 section 4.6.3, Record.tla KUOrder: every record after a
        // KeyUpdate is protected under the new key.
        // mutant: rustls/src/tls13/key_schedule.rs:request_key_update_and_update_encrypter `.set_message_encrypter(encrypter, self.ks.suite.common.confidentiality_limit);` -> `.encrypted_len(0); drop(encrypter);`
        // input: seed-0
        assert!(
            !s.send[i].retired,
            "a record is protected under a key after its KeyUpdate"
        );
        let n = expected(s, i);
        if at != n {
            // The record opens at another sequence number than the key's
            // next: either rustls's encrypter, given `n`, seals under the
            // nonce of `at`, or rustls gave it `at`.
            let resealed = rustls_seal(&mut s.send[i], n, typ, &content);
            assert!(
                resealed.as_deref() != Some(record),
                "a protected record opens under the RFC's nonce to what was sent"
            );
        }
        // RFC 8446 section 5.3, Record.tla NoGap: the sequence number is 0
        // for the first record under a key and goes up by one per record.
        // mutant: rustls/src/record_layer.rs:encrypt_outgoing `self.write_seq += 1;` -> `self.write_seq += 2;`
        // input: seed-0
        assert_eq!(at, n, "the sequence number of a record sent");
        s.send_at = Some(i);
        // The server's CertificateVerify, with its signature corrupted,
        // sealed again under the same key and sequence number.
        if *tamper
            && side == Side::Server
            && typ == HANDSHAKE
            && tampered.is_none()
            && let Some(bad) = corrupt_verify(&content)
            && let Some(wire) = rustls_seal(&mut s.send[i], n, typ, &bad)
        {
            *tampered = Some((record.to_vec(), wire));
        }
        let e = &mut s.send[i];
        e.next = n + 1;
        // RFC 8446 section 5.3, Record.tla NonceUnique: no (key, nonce)
        // pair protects two records.
        // mutant: rustls/src/tls13/key_schedule.rs:request_key_update_and_update_encrypter `derive_encrypter(&secret,` -> `derive_encrypter(self.current_secret(common.side),`
        // input: seed-0
        assert!(
            nonces.insert((e.key.clone(), nonce(&e.iv, n))),
            "a (key, nonce) pair is used twice"
        );
        // RFC 8446 section 5.2: the record is TLSCiphertext, of type
        // application_data and version 0x0303.
        // mutant: rustls/src/crypto/ring/tls13.rs:encrypt `ContentType::ApplicationData,` -> `ContentType::Handshake,`
        // input: seed-0
        assert_eq!(
            record.get(..3),
            Some(&[APPDATA, 3, 3][..]),
            "the outer header"
        );
        // mutant: rustls/src/msgs/fragmenter.rs:4 `16384` -> `17000`
        // input: seed-0
        assert!(record.len() - 5 <= (1 << 14) + 256, "a record's length");
        sealed.insert(record.to_vec(), (side, i));
        match typ {
            HANDSHAKE => {
                e.handshake.extend_from_slice(&content);
                for (msg, body) in messages(&mut e.handshake) {
                    match msg {
                        KEY_UPDATE => {
                            e.retired = true;
                            if body == [0] {
                                s.reply_owed = false;
                            }
                        }
                        FINISHED => s.sent_finished = true,
                        _ => {}
                    }
                }
            }
            APPDATA => {
                // RFC 8446 section 4.6.3, Record.tla KUReplyFirst: the
                // answer to update_requested goes before the next
                // application data record.
                // mutant: rustls/src/server/tls13.rs:handle_key_update `if common.should_update_key(key_update_request)? {` -> `if common.should_update_key(key_update_request)? && false {`
                // input: seed-0
                assert!(
                    !s.reply_owed,
                    "application data before the reply to update_requested"
                );
            }
            ALERT if content == [1, 0] => s.sent_close = true,
            ALERT if content.first() == Some(&2) => s.sent_fatal = true,
            _ => {}
        }
    })
}

/// `content`, whole handshake messages, with the last byte of its
/// CertificateVerify's signature flipped; `None` if it holds none.
fn corrupt_verify(content: &[u8]) -> Option<Vec<u8>> {
    let mut at = 0;
    while at + 4 <= content.len() {
        let len = usize::from(content[at + 1]) << 16
            | usize::from(content[at + 2]) << 8
            | usize::from(content[at + 3]);
        let end = at + 4 + len;
        if end > content.len() {
            return None;
        }
        if content[at] == CERTIFICATE_VERIFY && len > 0 {
            let mut bad = content.to_vec();
            bad[end - 1] ^= 1;
            return Some(bad);
        }
        at = end;
    }
    None
}

/// A record `side` took from the wire. A protected one is opened under the
/// side's key in use at that key's next sequence number, and under each
/// newer key from 0, with *ring* and with rustls's decrypter. Returns
/// whether rustls goes on to the records after it: it stops at a record it
/// cannot open, and at a record in the clear once it has keys, other than
/// a change_cipher_spec during the handshake.
fn received(side: Side, record: &[u8]) -> bool {
    with_log(|log| {
        let Log {
            sides,
            sealed,
            tampered,
            ..
        } = log;
        let bad = tampered.as_ref().is_some_and(|(_, wire)| wire == record);
        let (s, peer) = pair(sides, side);
        if s.recv.is_empty() {
            return true;
        }
        if record.first() != Some(&APPDATA) {
            return s.recv_at.is_none() || record.first() == Some(&CCS) && !s.peer_finished;
        }
        let ordinal = s.opened;
        s.opened += 1;
        // A key in use after its KeyUpdate is not tried.
        let current = s
            .recv_at
            .filter(|&a| !s.recv[a].retired)
            .map(|a| (a, s.recv[a].next));
        let newer = (s.recv_at.map_or(0, |a| a + 1)..s.recv.len()).map(|i| (i, 0));
        let tries: Vec<(usize, u64)> = current.into_iter().chain(newer).collect();
        let mut found = None;
        for (i, n) in tries {
            let reference = open(&s.recv[i], n, record);
            let rustls = rustls_open(&mut s.recv[i], n, record);
            if let (Some((_, c)), None) = (&reference, &rustls) {
                // Record.tla NoFalseReject: a record that authenticates
                // under the current key at the next sequence number, and
                // is within the limits of section 5.2, is not refused.
                // mutant: rustls/src/crypto/ring/tls13.rs:decrypt `Nonce::new(&self.iv, seq)` -> `Nonce::new(&self.iv, seq + 1)`
                // input: seed-0
                assert!(
                    c.len() > 1 << 14 || record.len() - 5 > (1 << 14) + 256,
                    "an authentic record is refused"
                );
            }
            if rustls.is_some() {
                // RFC 8446 sections 5.2 and 5.3, Record.tla
                // AuthBeforeDeliver: a record yields plaintext only if it
                // authenticates under the read key at the sequence number.
                // mutant: rustls/src/crypto/ring/tls13.rs:decrypt `Nonce::new(&self.iv, seq).0` -> `Nonce::new(&self.iv, if self.dec_key.open_in_place(aead::Nonce::assume_unique_for_key(Nonce::new(&self.iv, seq).0), aead::Aad::from(make_tls13_aad(payload.len())), &mut payload.to_vec()).is_ok() { seq } else { seq.saturating_sub(1) }).0`
                // input: seed-6
                assert_eq!(
                    reference, rustls,
                    "plaintext from a record that does not authenticate"
                );
            }
            if found.is_none()
                && let Some(plain) = rustls
            {
                found = Some((i, n, plain));
            }
        }
        let Some((i, n, (typ, content))) = found else {
            // RFC 8446 section 4.6.3: the receiver of a KeyUpdate reads
            // every later record under the new key. A record the peer
            // protected under the key after the one the receiver's KeyUpdate
            // retired opens under a newer key of the receiver's.
            if let Some(a) = s.recv_at.filter(|&a| s.recv[a].retired)
                && let Some(&(by, j)) = sealed.get(record)
                && by != side
            {
                let old = &s.recv[a];
                let updated = peer
                    .send
                    .iter()
                    .position(|e| e.key == old.key && e.iv == old.iv)
                    .is_some_and(|k| j == k + 1);
                if updated {
                    let new = &peer.send[j];
                    // mutant: rustls/src/server/tls13.rs:handle_key_update `self.key_schedule.update_decrypter(common)?;` -> `let _ = &mut self.key_schedule;`
                    // input: seed-0
                    assert!(
                        s.recv[a + 1..]
                            .iter()
                            .any(|e| e.key == new.key && e.iv == new.iv),
                        "a record is opened under a key after its KeyUpdate"
                    );
                }
            }
            return false;
        };
        s.recv_at = Some(i);
        let e = &mut s.recv[i];
        e.next = n + 1;
        if typ == HANDSHAKE {
            e.handshake.extend_from_slice(&content);
            for (msg, body) in messages(&mut e.handshake) {
                match msg {
                    CERTIFICATE_VERIFY if bad => s.bad_verify_taken = true,
                    FINISHED => {
                        s.peer_finished = true;
                        s.finished_at.get_or_insert(ordinal);
                    }
                    KEY_UPDATE => {
                        e.retired = true;
                        if body == [1] {
                            s.reply_owed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        true
    })
}

/// *ring*'s TLS 1.3 AEAD, with every key it makes kept, and a fork of the
/// encrypter or decrypter rustls makes under it.
struct Watched {
    side: Side,
    inner: &'static dyn Tls13AeadAlgorithm,
    alg: &'static aead::Algorithm,
}

impl Watched {
    fn epoch(&self, key: Vec<u8>, iv: [u8; 12], rustls: Cipher) {
        let send = matches!(rustls, Cipher::Seal(_));
        let epoch = Epoch {
            key,
            iv,
            alg: self.alg,
            rustls,
            next: 0,
            retired: false,
            handshake: Vec::new(),
        };
        with_log(|log| {
            let s = &mut log.sides[self.side as usize];
            let list = if send { &mut s.send } else { &mut s.recv };
            list.push(epoch);
        })
    }
}

impl Tls13AeadAlgorithm for Watched {
    fn encrypter_size(&self) -> usize {
        self.inner.encrypter_size()
    }

    fn decrypter_size(&self) -> usize {
        self.inner.decrypter_size()
    }

    fn encrypter(
        &self,
        key: AeadKey,
        iv: Iv,
        room: &mut CryptoRoom,
    ) -> Result<CryptoBox<RecordEncrypter>, InvalidCryptoBudget> {
        let k = key.as_ref().to_vec();
        let v: [u8; 12] = iv.as_ref().try_into().expect("a 12-byte IV");
        let made = self.inner.encrypter(key, iv, room)?;
        self.epoch(k, v, Cipher::Seal((*made).fork()));
        Ok(made)
    }

    fn decrypter(
        &self,
        key: AeadKey,
        iv: Iv,
        room: &mut CryptoRoom,
    ) -> Result<CryptoBox<RecordDecrypter>, InvalidCryptoBudget> {
        let k = key.as_ref().to_vec();
        let v: [u8; 12] = iv.as_ref().try_into().expect("a 12-byte IV");
        let made = self.inner.decrypter(key, iv, room)?;
        self.epoch(k, v, Cipher::Open((*made).fork()));
        Ok(made)
    }

    fn key_len(&self) -> usize {
        self.inner.key_len()
    }

    fn extract_keys(
        &self,
        key: AeadKey,
        iv: Iv,
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        self.inner.extract_keys(key, iv)
    }
}

/// The three TLS 1.3 suites of *ring*, watched, for one side.
fn watched_suites(side: Side) -> &'static [SupportedCipherSuite] {
    static SUITES: [OnceLock<Vec<SupportedCipherSuite>>; 2] = [OnceLock::new(), OnceLock::new()];
    SUITES[side as usize].get_or_init(|| {
        use rustls::crypto::ring::cipher_suite as ring;
        [
            (ring::TLS13_AES_128_GCM_SHA256, &aead::AES_128_GCM),
            (ring::TLS13_AES_256_GCM_SHA384, &aead::AES_256_GCM),
            (
                ring::TLS13_CHACHA20_POLY1305_SHA256,
                &aead::CHACHA20_POLY1305,
            ),
        ]
        .into_iter()
        .map(|(suite, alg)| {
            let inner = suite.tls13().expect("a TLS 1.3 suite");
            let aead_alg: &'static Watched = Box::leak(Box::new(Watched {
                side,
                inner: inner.aead_alg,
                alg,
            }));
            SupportedCipherSuite::Tls13(Box::leak(Box::new(Tls13CipherSuite {
                common: CipherSuiteCommon {
                    suite: inner.common.suite,
                    hash_provider: inner.common.hash_provider,
                    confidentiality_limit: inner.common.confidentiality_limit,
                },
                hkdf_provider: inner.hkdf_provider,
                aead_alg,
                quic: None,
            })))
        })
        .collect()
    })
}

// ---------------------------------------------------------------------
// The wire, parsed as RFC 8446 section 5.1 records.

/// The whole records at the front of `stream`: (type, payload).
fn records(stream: &[u8]) -> Vec<(u8, &[u8])> {
    let mut out = Vec::new();
    let mut rest = stream;
    while rest.len() >= 5 {
        let len = usize::from(u16::from_be_bytes([rest[3], rest[4]]));
        if rest.len() < 5 + len {
            break;
        }
        out.push((rest[0], &rest[5..5 + len]));
        rest = &rest[5 + len..];
    }
    out
}

/// A handshake message sent in the clear, before the first protected
/// record: its type, body, and whether it ended its record.
struct Clear {
    typ: u8,
    body: Vec<u8>,
    aligned: bool,
}

fn clear_messages(stream: &[u8]) -> Vec<Clear> {
    let mut out = Vec::new();
    let mut buf = Vec::new();
    for (typ, payload) in records(stream) {
        match typ {
            APPDATA => break,
            HANDSHAKE => {
                buf.extend_from_slice(payload);
                let before = out.len();
                for (typ, body) in messages(&mut buf) {
                    out.push(Clear {
                        typ,
                        body,
                        aligned: false,
                    });
                }
                // Only a message this record completes can end with it.
                if out.len() > before
                    && let Some(last) = out.last_mut()
                {
                    last.aligned = buf.is_empty();
                }
            }
            _ => {}
        }
    }
    out
}

fn is_hrr(m: &Clear) -> bool {
    m.typ == SERVER_HELLO && m.body.get(2..34) == Some(&HRR_RANDOM[..])
}

fn u16_at(bytes: &[u8], at: usize) -> Option<usize> {
    Some(usize::from(u16::from_be_bytes([
        *bytes.get(at)?,
        *bytes.get(at + 1)?,
    ])))
}

/// The key_share extension of a ClientHello or ServerHello (RFC 8446
/// section 4.1.2 and 4.1.3), if it has one.
fn key_share_extension(m: &Clear) -> Option<&[u8]> {
    let body = &m.body[..];
    // legacy_version, random, legacy_session_id.
    let mut at = 34 + 1 + usize::from(*body.get(34)?);
    if m.typ == CLIENT_HELLO {
        // cipher_suites, legacy_compression_methods.
        at += 2 + u16_at(body, at)?;
        at += 1 + usize::from(*body.get(at)?);
    } else {
        // cipher_suite, legacy_compression_method.
        at += 3;
    }
    let len = u16_at(body, at)?;
    let mut extensions = body.get(at + 2..at + 2 + len)?;
    while extensions.len() >= 4 {
        let typ = u16_at(extensions, 0)?;
        let len = u16_at(extensions, 2)?;
        let data = extensions.get(4..4 + len)?;
        if typ == KEY_SHARE as usize {
            return Some(data);
        }
        extensions = &extensions[4 + len..];
    }
    None
}

/// The key_exchange of each KeyShareEntry in `entries`, in order.
fn share_keys(mut entries: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some(len) = u16_at(entries, 2)
        && let Some(key) = entries.get(4..4 + len)
    {
        out.push(key.to_vec());
        entries = &entries[4 + len..];
    }
    out
}

/// Every key share a side sent in the clear: those of its ClientHellos'
/// client_shares, or of its ServerHellos' server_share. A
/// HelloRetryRequest names a group and carries no share.
fn key_shares(stream: &[u8]) -> Vec<Vec<u8>> {
    clear_messages(stream)
        .iter()
        .filter(|m| m.typ == CLIENT_HELLO || m.typ == SERVER_HELLO && !is_hrr(m))
        .filter_map(|m| {
            let data = key_share_extension(m)?;
            Some(match m.typ {
                CLIENT_HELLO => share_keys(data.get(2..2 + u16_at(data, 0)?)?),
                _ => share_keys(data),
            })
        })
        .flatten()
        .collect()
}

// ---------------------------------------------------------------------
// The two parties and the channel.

struct Party {
    side: Side,
    conn: rustls::Connection,
    /// Application bytes the side's writer took, and its reader gave.
    written: Vec<u8>,
    read: Vec<u8>,
    /// Every byte rustls took from the wire, and every byte it produced.
    inbound: Vec<u8>,
    outbound: Vec<u8>,
    /// How much of `inbound` and `outbound` has been read as records.
    inbound_read: usize,
    outbound_read: usize,
    /// rustls stopped at a record it took: the records after it are not
    /// read.
    stopped: bool,
    /// Produced and not yet on the wire.
    pending: Vec<u8>,
    /// process_new_packets has returned an error, and the output it
    /// queued has been taken.
    failed: bool,
    silent: bool,
}

/// Bytes in flight one way, in chunks as the sender produced them.
#[derive(Default)]
struct Channel {
    chunks: VecDeque<Vec<u8>>,
}

const MAX_CHUNKS: usize = 64;
const MAX_STEPS: usize = 256;
const MAX_WRITE: usize = 20_000;
const MAX_INJECT: usize = 300;
const ROUNDS: usize = 64;

/// The bytes a side writes: a function of the position, so a byte out of
/// place shows.
fn pattern(side: Side, at: usize) -> u8 {
    let x = (at as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (side as u64) << 7;
    (x >> 53) as u8
}

/// The length of the whole record at the front of `stream`, if it is all
/// there.
fn whole_record(stream: &[u8]) -> Option<usize> {
    let len = 5 + usize::from(u16::from_be_bytes([*stream.get(3)?, *stream.get(4)?]));
    (stream.len() >= len).then_some(len)
}

impl Party {
    fn new(side: Side, conn: rustls::Connection) -> Party {
        Party {
            side,
            conn,
            written: Vec::new(),
            read: Vec::new(),
            inbound: Vec::new(),
            outbound: Vec::new(),
            inbound_read: 0,
            outbound_read: 0,
            stopped: false,
            pending: Vec::new(),
            failed: false,
            silent: false,
        }
    }

    /// Takes what rustls has to send, and reads each whole record of it.
    fn drain(&mut self) {
        let mut out = Vec::new();
        for _ in 0..ROUNDS {
            match self.conn.write_tls(&mut out) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
        }
        self.outbound.extend_from_slice(&out);
        self.pending.extend_from_slice(&out);
        while let Some(len) = whole_record(&self.outbound[self.outbound_read..]) {
            let at = self.outbound_read;
            sent(self.side, &self.outbound[at..at + len]);
            self.outbound_read += len;
        }
        // The corrupted CertificateVerify goes on the wire in place of the
        // one the server sealed.
        if let Some((sealed, wire)) = with_log(|log| log.tampered.clone())
            && let Some(at) = self
                .pending
                .windows(sealed.len())
                .position(|w| w == &sealed[..])
        {
            self.pending.splice(at..at + sealed.len(), wire);
        }
        // rustls drops what it protects after its final alert, so a record
        // protected after close_notify may never reach the wire. rustls's
        // own sending key and count of records under it say what it
        // protected: all of it went out, under the key in use on the wire.
        if with_log(|log| log.sides[self.side as usize].sent_close)
            && let Some((key, iv, count)) = self.sending()
        {
            with_log(|log| {
                let s = &log.sides[self.side as usize];
                let on_wire = s
                    .send_at
                    .map(|a| &s.send[a])
                    .filter(|e| e.key == key && e.iv == iv)
                    .map(|e| e.next);
                // RFC 8446 section 6.1, Record.tla NoSendAfterClose:
                // close_notify says the sender will send no more messages.
                // Data written after close_notify: rustls refuses it twice
                // over, in the writer and where it seals, so the mutant
                // takes two lines:
                // mutant: rustls/src/conn.rs:check_writable `match self.core.common_state.sending_closed() {` -> `match false {`
                // and: rustls/src/common_state.rs:send_appdata_encrypt `if self.sending_closed {` -> `if false {`
                // input: seed-14
                // The reply to a KeyUpdate request after close_notify:
                // mutant: rustls/src/common_state.rs:should_update_key `Ok(!self.sending_closed && self.queued_key_update_message.is_none())` -> `Ok(self.queued_key_update_message.is_none())`
                // input: seed-20
                assert_eq!(
                    on_wire,
                    Some(count),
                    "a record is protected after close_notify"
                );
            });
        }
        // RFC 8446 section 6.2, Layer.tla: after a fatal error nothing more
        // goes out, whatever the application asks for.
        // mutant: rustls/src/common_state.rs:process_alert `self.sending_closed = true;` -> `let _ = ();`
        // input: seed-22
        assert!(
            !(self.silent && !out.is_empty()),
            "bytes are sent after a fatal error"
        );
        if self.failed {
            self.silent = true;
        }
    }

    /// rustls's sending key and IV, and the number of records it protected
    /// under them, read from a fork of the connection. `None` before the
    /// handshake completes and after a failure.
    fn sending(&self) -> Option<(Vec<u8>, [u8; 12], u64)> {
        let fork = match &self.conn {
            rustls::Connection::Client(c) => rustls::Connection::Client(c.fork()),
            rustls::Connection::Server(s) => rustls::Connection::Server(s.fork()),
        };
        let (count, secrets) = fork.dangerous_extract_secrets().ok()?.tx;
        let (ConnectionTrafficSecrets::Aes128Gcm { key, iv }
        | ConnectionTrafficSecrets::Aes256Gcm { key, iv }
        | ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv }) = secrets
        else {
            unreachable!("the suites are *ring*'s three TLS 1.3 suites");
        };
        Some((key.as_ref().to_vec(), iv.as_ref().try_into().ok()?, count))
    }

    fn process(&mut self, shared: &mut RunState) {
        let result = self.conn.process_new_packets(shared);
        // RFC 8446 section 6.2, Layer.tla: a failure is sticky. Every call
        // after the first error fails too.
        // mutant: rustls/src/conn.rs:ConnectionCore::process_new_packets `Ok(state) => state,` -> `Ok(state) => state, Err(_) => return Ok(self.common_state.current_io_state()),`
        // input: seed-6
        assert!(
            !(self.failed && result.is_ok()),
            "processing succeeds after a fatal error"
        );
        // The records rustls took, up to the one it stopped at.
        while !self.stopped
            && let Some(len) = whole_record(&self.inbound[self.inbound_read..])
        {
            let at = self.inbound_read;
            self.stopped = !received(self.side, &self.inbound[at..at + len]);
            self.inbound_read += len;
        }
        let mut buf = vec![0u8; 1 << 14];
        for _ in 0..ROUNDS {
            match std::io::Read::read(&mut self.conn.reader(), &mut buf) {
                Ok(0) | Err(_) => break,
                Ok(n) => self.read.extend_from_slice(&buf[..n]),
            }
        }
        // What rustls queued while it processed, the alert of an error
        // included, went out before the error.
        self.drain();
        if result.is_err() && !self.failed {
            self.failed = true;
            self.stopped = true;
            self.silent = true;
            with_log(|log| log.sides[self.side as usize].failed = true);
        }
    }

    fn deliver(&mut self, bytes: &[u8], shared: &mut RunState) {
        let mut rest = bytes;
        for _ in 0..ROUNDS {
            if rest.is_empty() {
                break;
            }
            let before = rest.len();
            let _ = self.conn.read_tls(&mut rest);
            let taken = before - rest.len();
            self.inbound
                .extend_from_slice(&bytes[bytes.len() - before..][..taken]);
            self.process(shared);
            if taken == 0 {
                break;
            }
        }
    }

    fn write(&mut self, len: usize) {
        let at = self.written.len();
        let data: Vec<u8> = (at..at + len).map(|i| pattern(self.side, i)).collect();
        if let Ok(n) = std::io::Write::write(&mut self.conn.writer(), &data) {
            self.written.extend_from_slice(&data[..n]);
        }
        self.drain();
    }
}

/// The checks on what a side's application read, and on the clear parts
/// of the wire, after the side took bytes.
fn check(me: &Party, peer: &Party, name_ok: bool) {
    // Record.tla AuthBeforeDeliver, Layer.tla ordered plaintext: every
    // byte the application reads is the peer's, in the order written,
    // once.
    // mutant: rustls/src/vecbuf.rs:read `self.consume(used);` -> `self.consume(used.saturating_sub(1));`
    // input: seed-0
    assert!(
        peer.written.starts_with(&me.read),
        "plaintext read is not a prefix of what the peer wrote"
    );
    let me_log = |f: &dyn Fn(&SideLog) -> bool| with_log(|log| f(&log.sides[me.side as usize]));
    if !me.read.is_empty() {
        // Handshake.tla NoDataBeforeFinished: no application data reaches
        // the application before the peer's Finished. This check has no
        // breakage record: no line-level change to rustls reaches it. A
        // side enters its traffic state only on the peer's Finished, and
        // every state before it refuses application data; rustls's state
        // types hold that.
        assert!(
            me_log(&|s| s.peer_finished),
            "plaintext read before the peer's Finished"
        );
        if me.side == Side::Client {
            // RFC 8446 section 4.4.3: the client verifies the signature in
            // the server's CertificateVerify, and reads nothing from a
            // server whose signature does not verify.
            // mutant: rustls/src/webpki/server_verifier.rs:WebPkiServerVerifier::verify_tls13_signature `verify_tls13_signature(message, cert, dss, &self.supported)` -> `Ok(HandshakeSignatureValid::assertion())`
            // input: seed-23
            assert!(
                !me_log(&|s| s.bad_verify_taken),
                "the client reads from a server whose CertificateVerify signature does not verify"
            );
            // mutant: rustls/src/client/tls13.rs:ExpectCertificateVerify::handle `cx.common.peer_certificates = Some(self.server_cert.cert_chain);` -> `cx.common.peer_certificates = None;`
            // input: seed-0
            assert_eq!(
                me.conn.peer_certificates(),
                Some(&[CertificateDer::from(END_DER)][..]),
                "the client reads from a server with another certificate"
            );
        }
    }
    if me.side == Side::Client && !name_ok {
        // RFC 8446 section 4.4.2.2: a certificate that is not for the
        // name fails the handshake: the client never sends its Finished.
        // mutant: rustls/src/webpki/server_verifier.rs:verify_server_cert `verify_server_name(&cert, server_name)?;` -> `let _ = (&cert, server_name);`
        // input: seed-4
        assert!(
            !me_log(&|s| s.sent_finished),
            "the client finishes with a server for another name"
        );
    }

    let inbound = clear_messages(&me.inbound);
    let outbound = clear_messages(&me.outbound);
    match me.side {
        Side::Server => {
            // RFC 8446 section 4.1.4, ServerHs.tla OneHrr: at most one
            // HelloRetryRequest.
            let answers: Vec<&Clear> = outbound.iter().filter(|m| m.typ == SERVER_HELLO).collect();
            // mutant: rustls/src/server/tls13.rs:handle_client_hello `if self.previous_hello.is_some() {` -> `if false {`
            // input: seed-13
            assert!(
                answers.iter().filter(|m| is_hrr(m)).count() <= 1,
                "two HelloRetryRequests"
            );
            // RFC 8446 section 5.1, ServerHs.tla KeyChangeAligned: the
            // ClientHello a ServerHello answers ended its record. The
            // server answers each ClientHello in turn, so the n-th answer
            // is to the n-th ClientHello.
            let hellos: Vec<&Clear> = inbound.iter().filter(|m| m.typ == CLIENT_HELLO).collect();
            if let Some(n) = answers.iter().position(|m| !is_hrr(m)) {
                // mutant: rustls/src/common_state.rs:check_aligned_handshake `if !self.aligned_handshake {` -> `if false {`
                // input: seed-10
                assert!(
                    hellos.get(n).is_some_and(|m| m.aligned),
                    "a ServerHello answers a ClientHello that does not end its record"
                );
            }
            // RFC 8446 section 4.2.8: each side's share is its own
            // ephemeral key. The client and the server draw in turn from
            // one stream, so their key shares differ.
            // mutant: rustls/src/crypto/ring/kx.rs:KxGroup::start `Secret::X25519(x25519_dalek::StaticSecret::from(*bytes))` -> `Secret::X25519(x25519_dalek::StaticSecret::from([7; 32]))`
            // input: seed-0
            let client_shares = key_shares(&peer.outbound);
            assert!(
                key_shares(&me.outbound)
                    .iter()
                    .all(|share| !client_shares.contains(share)),
                "the server sends the key share the client sent"
            );
        }
        Side::Client => {
            // RFC 8446 section 4.1.4: a client that receives a second
            // HelloRetryRequest aborts.
            let server_hellos: Vec<&Clear> =
                inbound.iter().filter(|m| m.typ == SERVER_HELLO).collect();
            if server_hellos.len() >= 2 && is_hrr(server_hellos[0]) && is_hrr(server_hellos[1]) {
                // rustls refuses a repeated HelloRetryRequest twice over, by its state and by the
                // offered-group rule, so the mutant takes two lines:
                // mutant: rustls/src/client/hs.rs:emit_client_hello_for_retry `Ok(if supported_versions.tls13 && retryreq.is_none() {` -> `Ok(if supported_versions.tls13 {`
                // and: rustls/src/client/hs.rs:handle_hello_retry_request `if req_group == offered_key_share.group() || Some(req_group) == offered_hybrid {` -> `if false {`
                // input: seed-12
                assert!(
                    me.failed,
                    "the client goes on after a second HelloRetryRequest"
                );
            }
            // RFC 8446 section 5.1: a ServerHello precedes a key change, so
            // it ends its record, or the client takes no keys from it.
            if server_hellos.iter().any(|m| !is_hrr(m) && !m.aligned) {
                // mutant: rustls/src/client/tls13.rs:handle_server_hello `cx.common.check_aligned_handshake()?;` -> `let _ = &cx;`
                // input: seed-11
                assert!(
                    with_log(|log| log.sides[0].send.is_empty() && log.sides[0].recv.is_empty()),
                    "the client takes keys from a ServerHello that does not end its record"
                );
            }
        }
    }

    // RFC 8446 section 5, ServerHs.tla CcsOnlyInHandshake: a
    // change_cipher_spec record after the peer's Finished is an unexpected
    // record, and one before the first ClientHello too.
    let finished_at = with_log(|log| log.sides[me.side as usize].finished_at);
    let mut protected_before = 0;
    let mut handshake_before = false;
    for (typ, _) in records(&me.inbound) {
        match typ {
            CCS => {
                let late = finished_at.is_some_and(|f| f < protected_before);
                let early = me.side == Side::Server && !handshake_before;
                if late || early {
                    // mutant: rustls/src/conn.rs:process_msg `&& !self.common_state.may_receive_application_data` -> `&& true`
                    // input: seed-8
                    // mutant: rustls/src/conn.rs:process_msg `&& !self.common_state.may_receive_application_data` -> `&& true`
                    // input: seed-19
                    // mutant: rustls/src/conn.rs:process_msg `&& self.common_state.is_tls13()` -> `&& true`
                    // input: seed-9
                    assert!(
                        me.failed,
                        "a change_cipher_spec outside the handshake is taken"
                    );
                }
            }
            APPDATA => protected_before += 1,
            HANDSHAKE => handshake_before = true,
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------
// The program.

/// One step of the input.
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Op {
    /// The side's output goes on the wire as one chunk.
    Pump,
    /// A chunk, chosen by index, is delivered.
    Deliver,
    /// A prefix of the first chunk is delivered; the rest stays.
    DeliverPart,
    Drop,
    Duplicate,
    /// One byte of a chunk is XORed with a non-zero byte.
    Corrupt,
    /// Bytes from the input go on the wire.
    Inject,
    /// A record of the input's type and content goes on the wire.
    InjectRecord,
    /// Bytes from the input are added to the payload of a chunk's first
    /// record, and its length grows to match.
    Stretch,
    Write,
    KeyUpdate,
    Close,
    /// Everything in flight both ways is delivered, in order, until
    /// nothing is left.
    Flush,
}

const OPS: u8 = Op::Flush as u8 + 1;

/// Input layout: an 8-byte seed for the random numbers, a config byte
/// (bit 0: the client offers a P-256 share first, so the server, which
/// takes only X25519, asks again; bit 1: the client asks for another
/// name; bits 2 and 3: the server's first suite; bit 4: the signature in
/// the server's CertificateVerify is corrupted on its way to the client),
/// then steps. A step is an op byte, a side byte (bit 0: the client's side,
/// or the way towards the server), and its arguments.
pub fn run(data: &[u8]) {
    with_log(|log| *log = Log::default());
    let mut input = Input::new(data);
    // The SDK's stream, which rustls draws through the provider's
    // SecureRandom for it.
    let mut shared = RunState::new(
        Box::new(fictionet::Stream::new(fictionet::Seed::from_u64(
            input.u64(),
        ))),
        UnixTime::since_unix_epoch(std::time::Duration::from_secs(NOW)),
    );
    let config = input.u8();
    let retry = config & 1 == 1;
    let name_ok = config & 2 == 0;
    let first = usize::from(config >> 2 & 3) % 3;
    with_log(|log| log.tamper = config & 16 != 0);

    let mut server_suites = watched_suites(Side::Server).to_vec();
    server_suites.rotate_left(first);
    let server =
        ServerConfig::builder_with_provider(Arc::new(provider(server_suites, &[Group::X25519])))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .expect("TLS 1.3")
            .with_no_client_auth();
    let (chain, key) = server_chain();
    let mut server = server.with_single_cert(chain, key).expect("the key fits");
    // Secret extraction lets the harness read rustls's sending key and
    // its count of records under it, from a fork of the connection.
    server.enable_secret_extraction = true;
    let groups: &[Group] = if retry {
        &[Group::P256, Group::X25519]
    } else {
        &[Group::X25519, Group::P256]
    };
    let mut client = ClientConfig::builder_with_provider(Arc::new(provider(
        watched_suites(Side::Client).to_vec(),
        groups,
    )))
    .with_protocol_versions(&[&rustls::version::TLS13])
    .expect("TLS 1.3")
    .with_root_certificates(roots())
    .with_no_client_auth();
    client.enable_secret_extraction = true;
    let client = Arc::new(client);
    let name = ServerName::try_from(if name_ok { NAME } else { "other.test" }).expect("a name");
    // The stream as the client is handed it.
    let handed = shared.random.fork();
    let conn = ClientConnection::new(client.clone(), name.clone(), &mut shared).expect("a client");
    let server = ServerConnection::new(Arc::new(server), &mut shared).expect("a server");

    let mut parties = [
        Party::new(Side::Client, conn.into()),
        Party::new(Side::Server, server.into()),
    ];
    // channels[i] carries bytes towards parties[i].
    let mut channels = [Channel::default(), Channel::default()];
    parties[0].drain();

    // A second client, handed the stream as the first was, never on the
    // wire: its ClientHello carries the first one's key shares.
    let mut twin_state = RunState::new(handed, shared.now);
    let mut twin = ClientConnection::new(client, name, &mut twin_state).expect("a client");
    let mut twin_hello = Vec::new();
    for _ in 0..ROUNDS {
        match twin.write_tls(&mut twin_hello) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
    }
    // A key share is drawn from the stream its connection is handed, and
    // from nothing else.
    // mutant: src/stdlib/services/tls/provider.rs:Stream::fill `Stream::fill(self, buf);` -> `{ static SHARED: std::sync::Mutex<Option<Stream>> = std::sync::Mutex::new(None); SHARED.lock().unwrap().get_or_insert_with(|| Stream::new(Seed::from_u64(0))).fill(buf); }`
    // input: seed-0
    assert_eq!(
        key_shares(&twin_hello),
        key_shares(&parties[0].outbound),
        "a client handed the same stream sends another key share"
    );

    for _ in 0..MAX_STEPS {
        if input.is_empty() {
            break;
        }
        let op = input.u8() % OPS;
        let side = usize::from(input.u8() & 1);
        // The way towards parties[to], from parties[1 - to].
        let to = side;
        match op {
            o if o == Op::Pump as u8 => pump(&mut parties, &mut channels, side),
            o if o == Op::Deliver as u8 => {
                let n = channels[to].chunks.len();
                if n > 0 {
                    let i = input.below(n);
                    let chunk = channels[to].chunks.remove(i).expect("in range");
                    deliver(&mut parties, to, &chunk, name_ok, &mut shared);
                }
            }
            o if o == Op::DeliverPart as u8 => {
                if let Some(chunk) = channels[to].chunks.pop_front() {
                    let at = input.below(chunk.len().max(1));
                    let (now, later) = chunk.split_at(at);
                    if !later.is_empty() {
                        channels[to].chunks.push_front(later.to_vec());
                    }
                    deliver(&mut parties, to, now, name_ok, &mut shared);
                }
            }
            o if o == Op::Drop as u8 => {
                let n = channels[to].chunks.len();
                if n > 0 {
                    let i = input.below(n);
                    channels[to].chunks.remove(i);
                }
            }
            o if o == Op::Duplicate as u8 => {
                let n = channels[to].chunks.len();
                if n > 0 && n < MAX_CHUNKS {
                    let i = input.below(n);
                    let copy = channels[to].chunks[i].clone();
                    channels[to].chunks.push_back(copy);
                }
            }
            o if o == Op::Corrupt as u8 => {
                let n = channels[to].chunks.len();
                let i = if n > 0 { input.below(n) } else { 0 };
                let at = usize::from(input.u16());
                let xor = input.u8().max(1);
                if let Some(chunk) = channels[to].chunks.get_mut(i)
                    && !chunk.is_empty()
                {
                    let at = at % chunk.len();
                    chunk[at] ^= xor;
                }
            }
            o if o == Op::Inject as u8 => {
                let bytes = input.bytes(MAX_INJECT).to_vec();
                if channels[to].chunks.len() < MAX_CHUNKS {
                    channels[to].chunks.push_back(bytes);
                }
            }
            o if o == Op::InjectRecord as u8 => {
                let typ = input.u8();
                let payload = input.bytes(MAX_INJECT);
                let mut record = vec![typ, 3, 3];
                record.extend_from_slice(&(payload.len() as u16).to_be_bytes());
                record.extend_from_slice(payload);
                if channels[to].chunks.len() < MAX_CHUNKS {
                    channels[to].chunks.push_back(record);
                }
            }
            o if o == Op::Stretch as u8 => {
                let n = channels[to].chunks.len();
                let i = if n > 0 { input.below(n) } else { 0 };
                let extra = input.bytes(MAX_INJECT);
                if let Some(chunk) = channels[to].chunks.get_mut(i)
                    && chunk.len() >= 5
                {
                    let len = usize::from(u16::from_be_bytes([chunk[3], chunk[4]]));
                    let end = (5 + len).min(chunk.len());
                    let grown = (end - 5 + extra.len()) as u16;
                    chunk.splice(end..end, extra.iter().copied());
                    chunk[3..5].copy_from_slice(&grown.to_be_bytes());
                }
            }
            o if o == Op::Write as u8 => {
                let len = usize::from(input.u16()) % (MAX_WRITE + 1);
                parties[side].write(len);
            }
            o if o == Op::KeyUpdate as u8 => {
                let _ = parties[side].conn.refresh_traffic_keys();
                parties[side].drain();
            }
            o if o == Op::Close as u8 => {
                let _ = parties[side].conn.send_close_notify();
                parties[side].drain();
            }
            _ => flush(&mut parties, &mut channels, name_ok, &mut shared),
        }
    }
    flush(&mut parties, &mut channels, name_ok, &mut shared);
    // RFC 8446 sections 4.4.3 and 6.2: a client whose server's
    // CertificateVerify signature does not verify ends the connection
    // with a fatal alert.
    // mutant: rustls/src/webpki/server_verifier.rs:WebPkiServerVerifier::verify_tls13_signature `verify_tls13_signature(message, cert, dss, &self.supported)` -> `Ok(HandshakeSignatureValid::assertion())`
    // input: seed-24
    assert!(
        with_log(|log| {
            let c = &log.sides[Side::Client as usize];
            !c.bad_verify_taken || (c.failed && c.sent_fatal)
        }),
        "a client goes on after a CertificateVerify signature that does not verify"
    );
}

fn pump(parties: &mut [Party; 2], channels: &mut [Channel; 2], side: usize) {
    let bytes = std::mem::take(&mut parties[side].pending);
    if !bytes.is_empty() && channels[1 - side].chunks.len() < MAX_CHUNKS {
        channels[1 - side].chunks.push_back(bytes);
    }
}

fn deliver(
    parties: &mut [Party; 2],
    to: usize,
    bytes: &[u8],
    name_ok: bool,
    shared: &mut RunState,
) {
    parties[to].deliver(bytes, shared);
    let [client, server] = parties;
    let (me, peer) = if to == 0 {
        (&*client, &*server)
    } else {
        (&*server, &*client)
    };
    check(me, peer, name_ok);
}

fn flush(
    parties: &mut [Party; 2],
    channels: &mut [Channel; 2],
    name_ok: bool,
    shared: &mut RunState,
) {
    for _ in 0..ROUNDS {
        pump(parties, channels, 0);
        pump(parties, channels, 1);
        if channels.iter().all(|c| c.chunks.is_empty()) {
            break;
        }
        for to in [0, 1] {
            while let Some(chunk) = channels[to].chunks.pop_front() {
                deliver(parties, to, &chunk, name_ok, shared);
            }
        }
    }
}

// ---------------------------------------------------------------------
// Seeds.

/// Builds an input: the header, then steps.
struct Script(Vec<u8>);

impl Script {
    fn new(config: u8) -> Script {
        let mut s = Script(7u64.to_be_bytes().to_vec());
        s.0.push(config);
        s
    }

    fn op(mut self, op: Op, side: Side, args: &[u8]) -> Script {
        self.0.push(op as u8);
        self.0.push(side as u8);
        self.0.extend_from_slice(args);
        self
    }

    fn flush(self) -> Script {
        self.op(Op::Flush, Side::Client, &[])
    }

    fn write(self, side: Side, len: u16) -> Script {
        self.op(Op::Write, side, &len.to_be_bytes())
    }

    /// Delivers the chunk at `index` towards `to`.
    fn deliver(self, to: Side, index: u16) -> Script {
        self.op(Op::Deliver, to, &index.to_be_bytes())
    }

    fn record(self, to: Side, typ: u8, payload: &[u8]) -> Script {
        let mut args = vec![typ];
        args.extend_from_slice(&(payload.len() as u16).to_be_bytes());
        args.extend_from_slice(payload);
        self.op(Op::InjectRecord, to, &args)
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    use Side::{Client as C, Server as S};
    vec![
        // 0: a full handshake, data both ways, a key update each way with
        // data after it, and a close each way.
        Script::new(0)
            .flush()
            .write(C, 100)
            .write(S, 20_000)
            .flush()
            .op(Op::KeyUpdate, C, &[])
            .write(C, 10)
            .flush()
            .op(Op::KeyUpdate, S, &[])
            .write(S, 1)
            .write(C, 2)
            .flush()
            .op(Op::Close, C, &[])
            .op(Op::Close, S, &[])
            .flush()
            .0,
        // 1: HelloRetryRequest, with each suite first in turn.
        Script::new(1).flush().write(C, 5).write(S, 5).flush().0,
        Script::new(1 | 4).flush().write(S, 300).flush().0,
        Script::new(8).flush().write(C, 300).flush().0,
        // 4: the client asks for another name.
        Script::new(2).flush().write(S, 10).flush().0,
        // 5: a byte of the server's first flight is corrupted.
        Script::new(0)
            .op(Op::Pump, C, &[])
            .deliver(S, 0)
            .op(Op::Pump, S, &[])
            .op(Op::Corrupt, C, &[0, 0, 0, 200, 0x40])
            .flush()
            .write(C, 10)
            .flush()
            .0,
        // 6: an application data record is delivered twice, then more
        // data, then data the other way.
        Script::new(0)
            .flush()
            .write(C, 50)
            .op(Op::Pump, C, &[])
            .op(Op::Duplicate, S, &[0, 0])
            .deliver(S, 0)
            .deliver(S, 0)
            .write(C, 7)
            .write(S, 7)
            .flush()
            .0,
        // 7: two records swapped.
        Script::new(0)
            .flush()
            .write(C, 50)
            .op(Op::Pump, C, &[])
            .write(C, 60)
            .op(Op::Pump, C, &[])
            .deliver(S, 1)
            .deliver(S, 0)
            .flush()
            .0,
        // 8: a change_cipher_spec after the handshake, to the server.
        Script::new(0).flush().record(S, CCS, &[1]).flush().0,
        // 9: a change_cipher_spec before the ClientHello.
        Script::new(0).record(S, CCS, &[1]).flush().0,
        // 10: the ClientHello's record carries the start of another
        // message.
        Script::new(0)
            .op(Op::Pump, C, &[])
            .op(Op::Stretch, S, &[0, 0, 0, 4, 20, 0, 0, 32])
            .flush()
            .op(Op::Close, S, &[])
            .flush()
            .0,
        // 11: the ServerHello's record carries the start of another
        // message.
        Script::new(0)
            .op(Op::Pump, C, &[])
            .deliver(S, 0)
            .op(Op::Pump, S, &[])
            .op(Op::Stretch, C, &[0, 0, 0, 4, 8, 0, 0, 2])
            .flush()
            .0,
        // 12: the HelloRetryRequest is delivered twice.
        Script::new(1)
            .op(Op::Pump, C, &[])
            .deliver(S, 0)
            .op(Op::Pump, S, &[])
            .op(Op::Duplicate, C, &[0, 0])
            .deliver(C, 0)
            .deliver(C, 0)
            .flush()
            .0,
        // 13: the first ClientHello is delivered again after the
        // HelloRetryRequest.
        Script::new(1)
            .op(Op::Pump, C, &[])
            .op(Op::Duplicate, S, &[0, 0])
            .deliver(S, 0)
            .op(Op::Pump, S, &[])
            .deliver(C, 0)
            .deliver(S, 0)
            .flush()
            .0,
        // 14: data written after close_notify.
        Script::new(0)
            .flush()
            .op(Op::Close, C, &[])
            .write(C, 10)
            .flush()
            .0,
        // 15: a key update that is lost, then data under the new key.
        Script::new(0)
            .flush()
            .op(Op::KeyUpdate, S, &[])
            .op(Op::Pump, S, &[])
            .op(Op::Drop, C, &[0, 0])
            .write(S, 9)
            .flush()
            .write(C, 9)
            .flush()
            .0,
        // 16: a corrupted application data record, then writes from the
        // side that failed.
        Script::new(0)
            .flush()
            .write(C, 40)
            .op(Op::Pump, C, &[])
            .op(Op::Corrupt, S, &[0, 0, 0, 20, 1])
            .flush()
            .write(S, 40)
            .op(Op::KeyUpdate, S, &[])
            .op(Op::Close, S, &[])
            .flush()
            .0,
        // 17: data delivered in two parts, and an injected record.
        Script::new(0)
            .flush()
            .write(S, 3000)
            .op(Op::Pump, S, &[])
            .op(Op::DeliverPart, C, &[0, 100])
            .record(
                C,
                APPDATA,
                &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
            )
            .op(Op::Inject, C, &[0, 3, 23, 3, 3])
            .flush()
            .0,
        // 18: data written before the handshake, and key updates both ways
        // at once.
        Script::new(0)
            .write(C, 70)
            .flush()
            .op(Op::KeyUpdate, C, &[])
            .op(Op::KeyUpdate, S, &[])
            .write(C, 5)
            .write(S, 5)
            .flush()
            .0,
        // 19: a change_cipher_spec after the handshake, to the client.
        Script::new(0)
            .flush()
            .record(C, CCS, &[1])
            .write(S, 4)
            .flush()
            .0,
        // 20: the server closes, then the client asks it to update its
        // keys.
        Script::new(0)
            .flush()
            .op(Op::Close, S, &[])
            .op(Op::KeyUpdate, C, &[])
            .flush()
            .0,
        // 21: an application data record to the client is corrupted, so the
        // client sends a fatal alert; the server, which received it, then
        // closes.
        Script::new(0)
            .flush()
            .write(S, 40)
            .op(Op::Pump, S, &[])
            .op(Op::Corrupt, C, &[0, 0, 0, 20, 1])
            .flush()
            .op(Op::Close, S, &[])
            .flush()
            .0,
        // 22: the ClientHello's message type is corrupted, so the server
        // sends a fatal alert in the clear; the client, which received
        // it, then closes.
        Script::new(0)
            .op(Op::Pump, C, &[])
            .op(Op::Corrupt, S, &[0, 0, 0, 5, 7])
            .flush()
            .op(Op::Close, C, &[])
            .flush()
            .0,
        // 23: the signature in the server's CertificateVerify is corrupted
        // on its way, then the server writes.
        Script::new(16).flush().write(S, 40).flush().0,
        // 24: the signature in the server's CertificateVerify is corrupted
        // on its way, and nothing more.
        Script::new(16).flush().0,
    ]
}
