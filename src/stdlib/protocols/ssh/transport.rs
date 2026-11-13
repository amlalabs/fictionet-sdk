//! A server-side SSH transport with no I/O and caller-seeded randomness.
//!
//! Call [`Transport::seed`] before [`Transport::start`] or
//! [`Transport::start_identification`]. Feed bytes through
//! [`Decode`] and immediately pass each event to [`Transport::handle`] before
//! decoding the next packet, so NEWKEYS takes effect at its packet boundary.
//! Application messages use [`Transport::write_packet`].
//!
//! It runs every algorithm in [`Kex`], [`HostAlgorithm`], [`Cipher`],
//! [`Mac`] and [`Compression`]: hybrid Streamlined NTRU Prime with X25519,
//! X25519, ECDH on the three NIST curves, Diffie-Hellman over RFC 3526's
//! groups and over a group the client asks for (RFC 4419), with Ed25519,
//! RSA and ECDSA host keys ([`HostKeys`]); ChaCha20-Poly1305, AES-GCM, and
//! AES-CTR with HMAC or UMAC, over the plaintext or the ciphertext; and
//! zlib once authentication succeeds. A world chooses which of these it
//! offers, and in what order, with [`Transport::set_proposal`].
//!
//! A transport error is fatal. The caller must close the connection. Each key
//! is limited to one GiB or one billion packets; call [`Transport::rekey`]
//! before reaching that limit. A new exchange preserves the first session ID.

use std::sync::Arc;

use p256::elliptic_curve::{sec1::ToSec1Point, zeroize::Zeroizing};
use rand_chacha::{
    ChaCha20Rng,
    rand_core::{Rng, SeedableRng},
};
use ring::digest;

use super::{
    Error, Identification, KexInit, Line, Lines, MAX_PACKET, MAX_PAYLOAD, Message, Reader, Reading,
    Refusal, Rfc4253, Strings, VersionRules, put_string,
};
use fictionet::stdlib::codec::{Decode, Heap, HeapBound, Step, Wire};

mod algorithms;
mod dh;
mod host;
mod mac;
mod packet;
mod umac;
mod zlib;

pub use algorithms::{Cipher, Compression, HostAlgorithm, Kex, Mac};
pub use dh::{DhGroup, GroupRequest, Groups, MAX_GROUP_BITS, MIN_GROUP_BITS, Moduli};
use host::Signature;
pub use host::{Curve, HostKey, HostKeys, KeyBlobs, PublicKey, Rfc4253Keys, UserSignature};
use packet::{Direction, KEY_BYTES, KEY_PACKETS};

const STRICT_CLIENT: &str = "kex-strict-c-v00@openssh.com";
const STRICT_SERVER: &str = "kex-strict-s-v00@openssh.com";
/// A client that takes EXT_INFO names this in its key exchange list
/// (RFC 8308 section 2.1).
const EXT_INFO_CLIENT: &str = "ext-info-c";
/// A server that takes the client's EXT_INFO names this.
const EXT_INFO_SERVER: &str = "ext-info-s";
/// The extension a client names in its EXT_INFO to ask for the server's
/// signature algorithms again once authentication starts (OpenSSH's
/// PROTOCOL section 1.9).
const EXT_INFO_IN_AUTH: &[u8] = b"ext-info-in-auth@openssh.com";
/// The most extensions an EXT_INFO may name (OpenSSH's
/// `kex_input_ext_info`).
const MAX_EXTENSIONS: u32 = 1024;
/// SSH_MSG_EXT_INFO (RFC 8308 section 2.3).
const EXT_INFO: u8 = 7;
/// OpenSSH's SSH2_MSG_PING and SSH2_MSG_PONG (PROTOCOL section 1.9).
const PING: u8 = 192;
const PONG: u8 = 193;
/// SSH_MSG_USERAUTH_REQUEST and SSH_MSG_USERAUTH_SUCCESS.
const USERAUTH_REQUEST: u8 = 50;
const USERAUTH_SUCCESS: u8 = 52;
/// SSH_MSG_REQUEST_SUCCESS (RFC 4254 section 4).
const REQUEST_SUCCESS: u8 = 81;
/// What an OpenSSH certificate's algorithm name adds to its key's
/// (PROTOCOL.certkeys).
const CERTIFICATE_SUFFIX: &str = "-cert-v01@openssh.com";
/// Key exchange messages (RFC 4253 section 8, RFC 4419 section 5, RFC
/// 5656 section 7.1): a client's share, or a group exchange's request
/// and value, and the server's replies.
const KEX_INIT: u8 = 30;
const KEX_REPLY: u8 = 31;
const GEX_GROUP: u8 = 31;
const GEX_INIT: u8 = 32;
const GEX_REPLY: u8 = 33;
const GEX_REQUEST: u8 = 34;

/// A failure is a cause, never bytes of a budget.
impl fictionet_buf::Audit for TransportError {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

/// A fatal framing, cryptographic, negotiation or state failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransportError {
    /// Invalid SSH framing or payload.
    Codec(Error),
    /// The peer sent a message outside the current exchange state.
    State,
    /// No supported algorithm was common to both peers.
    Algorithm,
    /// Invalid host key, peer key share, signature or authentication tag.
    Crypto,
    /// The caller has not provided a fresh connection seed.
    Unseeded,
    /// A key's byte, packet or nonce limit was reached.
    KeyExhausted,
    /// The peer's version line was turned away: it had no parts, or the
    /// [`VersionRules`] refused it.
    Version(Refusal),
    /// The peer broke strict key exchange during the first exchange.
    StrictKex(StrictKex),
    /// The peer sent message number 0, which no SSH message has (RFC
    /// 4250 section 4.1).
    MessageZero,
}

/// How a peer broke strict key exchange (OpenSSH's PROTOCOL, section
/// 1.10), which allows only the exchange's own messages, in order, until
/// the first NEWKEYS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StrictKex {
    /// Its KEXINIT was not the first packet it sent.
    NotFirst,
    /// It sent a message the exchange did not expect then.
    Unexpected {
        /// The message number.
        message: u8,
        /// The packet's sequence number.
        sequence: u32,
    },
}

fictionet::error_display!(TransportError, f, {
    TransportError::Codec(e) => std::fmt::Display::fmt(e, f),
    TransportError::State => f.write_str("unexpected SSH transport message"),
    TransportError::Algorithm => f.write_str("unsupported SSH algorithm negotiation"),
    TransportError::Crypto => f.write_str("SSH cryptographic verification failed"),
    TransportError::Unseeded => f.write_str("SSH transport requires a connection seed"),
    TransportError::KeyExhausted => f.write_str("SSH transport key limit reached"),
    TransportError::Version(Refusal::Malformed) => f.write_str("malformed SSH version line"),
    TransportError::Version(Refusal::Unsupported) => {
        f.write_str("unsupported SSH protocol version")
    }
    TransportError::Version(Refusal::TurnedAway) => f.write_str("SSH client software turned away"),
    TransportError::StrictKex(StrictKex::NotFirst) => {
        f.write_str("strict SSH key exchange: KEXINIT was not the first packet")
    }
    TransportError::StrictKex(StrictKex::Unexpected { message, sequence }) => write!(
        f,
        "strict SSH key exchange: unexpected message {message} in packet {sequence}"
    ),
    TransportError::MessageZero => f.write_str("SSH message number 0"),
});

impl From<Error> for TransportError {
    fn from(e: Error) -> Self {
        Self::Codec(e)
    }
}

/// One complete identification or authenticated packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransportEvent {
    /// The client identification, without its line ending.
    Version(Identification),
    /// A packet whose padding and authentication have been checked.
    Packet {
        /// Sequence number before any strict NEWKEYS reset.
        sequence: u32,
        /// The message number and its fields.
        payload: Vec<u8>,
    },
}

/// Algorithms selected by the latest completed key exchange.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Negotiated {
    /// Key exchange algorithm.
    pub kex: Kex,
    /// Host signature algorithm.
    pub host: HostAlgorithm,
    /// Client to server cipher.
    pub incoming: Cipher,
    /// Server to client cipher.
    pub outgoing: Cipher,
    /// Client to server MAC; none for a cipher that authenticates itself.
    pub incoming_mac: Option<Mac>,
    /// Server to client MAC; none for a cipher that authenticates itself.
    pub outgoing_mac: Option<Mac>,
    /// Client to server compression.
    pub incoming_compression: Compression,
    /// Server to client compression.
    pub outgoing_compression: Compression,
}

impl Negotiated {
    /// The bytes of key material the ciphers and MACs need at most: the
    /// longest key, block, initial vector or MAC key of either direction
    /// (OpenSSH's `we_need`). A Diffie-Hellman exponent is sized by it.
    fn need(&self) -> usize {
        let direction = |cipher: Cipher, mac: Option<Mac>| {
            cipher
                .key_len()
                .max(cipher.block_size())
                .max(cipher.iv_len())
                .max(mac.map_or(0, Mac::key_len))
        };
        direction(self.incoming, self.incoming_mac).max(direction(self.outgoing, self.outgoing_mac))
    }
}

/// The extensions the server's EXT_INFO names (RFC 8308 section 3), sent
/// after the first NEWKEYS to a client that asked with `ext-info-c`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extensions {
    /// `server-sig-algs`: the signature algorithms user authentication
    /// takes, in order (RFC 8308 section 3.1).
    pub server_sig_algs: Vec<String>,
    /// `publickey-hostbound@openssh.com`, version 0: user authentication
    /// takes signatures bound to the host key (OpenSSH's PROTOCOL
    /// section 2.5).
    pub publickey_hostbound: bool,
    /// `ping@openssh.com`, version 0: PING is answered with PONG
    /// (OpenSSH's PROTOCOL section 1.9), when [`Pong`] says. Without it,
    /// PING and PONG are messages the transport does not know.
    pub ping: Option<Pong>,
}

/// When a server that names `ping@openssh.com` answers PING with PONG.
/// It never answers while a key exchange is under way. It reads every
/// PING and PONG either way, at any time but during a strict first
/// exchange, which takes only its own messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pong {
    /// Once the first key exchange is done.
    Always,
    /// Only once user authentication has succeeded, as OpenSSH answers it
    /// since the fix for CVE-2025-26466 (9.9p2).
    AfterAuthentication,
}

/// What the transport does with the messages whose handling RFC 4253
/// leaves to the server ([`Transport::set_dispatch`]). The default is
/// RFC 4253's: the client may start a new exchange at any time, and a
/// message out of place ends the connection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Dispatch {
    /// When a client's KEXINIT starts a new key exchange.
    pub rekeying: Rekeying,
    /// What becomes of a message out of place.
    pub misplaced: Misplaced,
}

/// When a client's KEXINIT starts a new key exchange once the first one
/// is done.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Rekeying {
    /// At any time (RFC 4253 section 9).
    #[default]
    Always,
    /// Only once user authentication has succeeded. Before then the
    /// KEXINIT is a message out of place ([`Misplaced`]), as OpenSSH's
    /// server takes it: `do_authentication2` in auth2.c hands every
    /// message but the ones authentication runs on to
    /// `dispatch_protocol_error`, and only the server loop's table takes
    /// KEXINIT again.
    AfterAuthentication,
}

/// What becomes of a message out of place: a transport message (5 to
/// 49) during a key exchange that is not the one the exchange expects
/// next, or a key exchange message (KEXINIT, NEWKEYS, or a method's)
/// that no exchange expects. Neither applies during a strict first
/// exchange, which ends the connection for any message it does not
/// expect ([`StrictKex`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Misplaced {
    /// The connection ends. An exchange under way takes only its own
    /// messages and the generic ones (RFC 4253 section 7.1), and the
    /// steps of an exchange come in their order. So does a message for
    /// the layers above that comes during an exchange.
    #[default]
    Close,
    /// It is answered with UNIMPLEMENTED and the connection goes on, as
    /// OpenSSH answers it (`kex_protocol_error` in kex.c and
    /// `dispatch_protocol_error` in dispatch.c). A message for the layers
    /// above that comes during a later exchange goes up as at any other
    /// time, as OpenSSH's packet layer hands every message to its
    /// dispatch table; one during the first exchange, which no table
    /// takes then, ends the connection. Under strict KEX a NEWKEYS out of
    /// place still sets the incoming sequence number back to zero, as
    /// every NEWKEYS does there.
    Unimplemented,
}

/// The most the transport reads in one packet ([`Transport::set_limits`]).
/// RFC 4253 section 6.1 has every implementation read packets of
/// [`MAX_PACKET`] bytes with payloads of [`MAX_PAYLOAD`], and longer ones
/// where they might be needed; these are the default.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The longest packet, counting its length field but not its MAC or
    /// tag. A longer one ends the connection as soon as its length is
    /// read.
    pub packet: usize,
    /// The longest payload, as the packet carries it or, once compression
    /// starts, inflated.
    pub payload: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            packet: MAX_PACKET,
            payload: MAX_PAYLOAD,
        }
    }
}

/// What answering `hostkeys-prove-00@openssh.com` takes
/// ([`Transport::proof_cost`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofCost {
    /// What proving allocates at most, all freed before it returns: the
    /// reply, its copy for compression, and for one key at a time what is
    /// signed, the raw signature, its blob and the signer's work.
    pub scratch: usize,
    /// The most room the reply's packet takes in the output. It may pass
    /// [`MAX_PACKET`], as the client chose how many keys to name.
    pub packet: usize,
}

impl Default for Extensions {
    /// The signature algorithms [`super::auth`] verifies, host-bound
    /// signatures and PING, answered once the first exchange is done.
    fn default() -> Self {
        Self {
            server_sig_algs: super::auth::SIGNATURE_ALGORITHMS
                .iter()
                .map(|name| (*name).to_owned())
                .collect(),
            publickey_hostbound: true,
            ping: Some(Pong::Always),
        }
    }
}

impl Extensions {
    /// The extensions as name and value pairs, in the order EXT_INFO
    /// carries them.
    fn pairs(&self) -> impl Iterator<Item = (&'static [u8], ExtensionValue<'_>)> {
        [
            Some((
                &b"server-sig-algs"[..],
                ExtensionValue::Names(&self.server_sig_algs),
            )),
            self.publickey_hostbound.then_some((
                &b"publickey-hostbound@openssh.com"[..],
                ExtensionValue::Version,
            )),
            self.ping
                .is_some()
                .then_some((&b"ping@openssh.com"[..], ExtensionValue::Version)),
        ]
        .into_iter()
        .flatten()
    }

    /// The pairs EXT_INFO carries: all of them, or for the shorter one
    /// sent again once authentication starts, only `server-sig-algs`.
    fn sent(&self, all: bool) -> impl Iterator<Item = (&'static [u8], ExtensionValue<'_>)> {
        self.pairs().take(if all { 3 } else { 1 })
    }

    /// The length of EXT_INFO's payload: its number, the count, and each
    /// name and value as a string.
    fn payload_len(&self, all: bool) -> usize {
        self.sent(all)
            .map(|(name, value)| 8 + name.len() + value.len())
            .sum::<usize>()
            + 5
    }

    /// Appends EXT_INFO's payload, all of it or the shorter one, in
    /// place: nothing else is allocated.
    fn write_payload(&self, all: bool, out: &mut Vec<u8>) {
        out.push(EXT_INFO);
        out.extend_from_slice(&(self.sent(all).count() as u32).to_be_bytes());
        for (name, value) in self.sent(all) {
            put_string(out, name);
            match value {
                ExtensionValue::Names(names) => {
                    out.extend_from_slice(&(value.len() as u32).to_be_bytes());
                    for (i, name) in names.iter().enumerate() {
                        if i != 0 {
                            out.push(b',');
                        }
                        out.extend_from_slice(name.as_bytes());
                    }
                }
                ExtensionValue::Version => put_string(out, b"0"),
            }
        }
    }

    fn heap(&self) -> usize {
        self.server_sig_algs.heap()
    }
}

#[derive(Clone, Copy)]
enum ExtensionValue<'a> {
    Names(&'a [String]),
    Version,
}

impl ExtensionValue<'_> {
    fn len(self) -> usize {
        match self {
            ExtensionValue::Names(names) => {
                names.iter().map(String::len).sum::<usize>() + names.len().saturating_sub(1)
            }
            ExtensionValue::Version => 1,
        }
    }
}

enum Exchange {
    Idle,
    Proposal(Vec<u8>),
    /// Both proposals are in; the client's first exchange message is due.
    Share {
        server: Vec<u8>,
        client: Vec<u8>,
        algorithms: Negotiated,
        skip_guess: bool,
    },
    /// A group exchange: the group is sent, the client's value is due.
    Group {
        server: Vec<u8>,
        client: Vec<u8>,
        algorithms: Negotiated,
        request: GroupRequest,
        group: DhGroup,
        exponent: dh::Exponent,
    },
    NewKeys(Box<Direction>),
}

/// Where the second EXT_INFO, sent once authentication starts, stands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AuthExtInfo {
    /// The client did not ask for it.
    Unasked,
    /// The client asked; it goes after the first request's banner.
    Owed,
    /// It went, or the moment for it passed.
    Done,
}

/// A bounded SSH server transport. It performs no host I/O or clock reads.
pub struct Transport {
    host_keys: Arc<HostKeys>,
    /// The groups a group exchange picks from; RFC 3526's without these.
    moduli: Option<Arc<dyn Moduli>>,
    /// Which client version lines are taken, and how long one may be;
    /// RFC 4253's without these.
    version_rules: Option<Arc<dyn VersionRules>>,
    extensions: Extensions,
    dispatch: Dispatch,
    limits: Limits,
    strings: Strings,
    identification: Identification,
    peer: Option<Identification>,
    lines: Lines,
    rng: Option<ChaCha20Rng>,
    proposal: KexInit,
    /// Whether the client's first proposal asked for EXT_INFO.
    ext_info: bool,
    /// Whether the moment for the client's own EXT_INFO has passed: it
    /// came (a server takes one), or the client asked for a service.
    client_ext_info_closed: bool,
    auth_ext_info: AuthExtInfo,
    /// Whether the first user authentication request has been handed up.
    auth_requested: bool,
    /// Whether user authentication has succeeded, which starts delayed
    /// compression and lets [`Pong::AfterAuthentication`] answer PING.
    authenticated: bool,
    exchange: Exchange,
    negotiated: Option<Negotiated>,
    /// The host key algorithm of the first exchange, whose key a
    /// host-bound signature names.
    initial_host: Option<HostAlgorithm>,
    /// The RSA signature the client's first proposal names among its host
    /// key algorithms, SHA-512 before SHA-256, for proving an RSA key.
    client_rsa: Option<HostAlgorithm>,
    incoming: Direction,
    outgoing: Direction,
    session_id: Vec<u8>,
    strict: bool,
    started: bool,
    established: bool,
}

impl Transport {
    /// A server offering every algorithm it runs, its host keys' in their
    /// order, the group exchange over RFC 3526's groups, strict KEX, and
    /// the client's EXT_INFO.
    pub fn new(host_keys: Arc<HostKeys>, identification: Identification) -> Self {
        let names = |names: &mut dyn Iterator<Item = &'static str>| {
            names.map(str::to_owned).collect::<Vec<_>>()
        };
        let mut kex_algorithms = names(&mut Kex::ALL.iter().map(|k| k.name()));
        kex_algorithms.push(EXT_INFO_SERVER.to_owned());
        kex_algorithms.push(STRICT_SERVER.to_owned());
        let ciphers = names(&mut Cipher::ALL.iter().map(|c| c.name()));
        let macs = names(&mut Mac::ALL.iter().map(|m| m.name()));
        let compression = names(&mut Compression::ALL.iter().map(|c| c.name()));
        let proposal = KexInit {
            kex_algorithms,
            server_host_key_algorithms: names(&mut host_keys.algorithms().map(|a| a.name())),
            encryption_client_to_server: ciphers.clone(),
            encryption_server_to_client: ciphers,
            mac_client_to_server: macs.clone(),
            mac_server_to_client: macs,
            compression_client_to_server: compression.clone(),
            compression_server_to_client: compression,
            ..KexInit::default()
        };
        Self {
            host_keys,
            moduli: None,
            version_rules: None,
            extensions: Extensions::default(),
            dispatch: Dispatch::default(),
            limits: Limits::default(),
            strings: Strings::Rfc4251,
            identification,
            peer: None,
            lines: Lines::reading(Reading::client(&Rfc4253)),
            rng: None,
            proposal,
            ext_info: false,
            client_ext_info_closed: false,
            auth_ext_info: AuthExtInfo::Unasked,
            auth_requested: false,
            authenticated: false,
            exchange: Exchange::Idle,
            negotiated: None,
            initial_host: None,
            client_rsa: None,
            incoming: Direction::plain(),
            outgoing: Direction::plain(),
            session_id: Vec::new(),
            strict: false,
            started: false,
            established: false,
        }
    }

    /// Seeds this connection once, before it starts. Use a fresh unpredictable
    /// seed per real connection, or the world's entropy stream for a simulation.
    pub fn seed(&mut self, seed: [u8; 32]) -> Result<(), TransportError> {
        let seed = Zeroizing::new(seed);
        if self.started || self.rng.is_some() {
            return Err(TransportError::State);
        }
        self.rng = Some(ChaCha20Rng::from_seed(*seed));
        Ok(())
    }

    /// The configured proposal. Its cookie is replaced for every exchange.
    pub fn proposal(&self) -> &KexInit {
        &self.proposal
    }

    /// Reorders or filters the algorithms offered before the transport
    /// starts. Every name must be one this transport runs (host key
    /// algorithms, one its keys sign with), or one of the markers
    /// `ext-info-s` and `kex-strict-s-v00@openssh.com` among the key
    /// exchange methods; each list must name at least one algorithm, and
    /// a guessed first exchange packet is refused.
    pub fn set_proposal(&mut self, proposal: KexInit) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        fn known(names: &[String], ok: impl Fn(&str) -> bool) -> bool {
            !names.is_empty() && names.iter().all(|name| ok(name))
        }
        let kex_ok = known(&proposal.kex_algorithms, |name| {
            Kex::from_name(name).is_some() || name == EXT_INFO_SERVER || name == STRICT_SERVER
        }) && proposal
            .kex_algorithms
            .iter()
            .any(|name| Kex::from_name(name).is_some());
        let host_ok = known(&proposal.server_host_key_algorithms, |name| {
            HostAlgorithm::from_name(name).is_some_and(|a| self.host_keys.get(a).is_some())
        });
        let cipher = |name: &str| Cipher::from_name(name).is_some();
        let mac = |name: &str| Mac::from_name(name).is_some();
        let compression = |name: &str| Compression::from_name(name).is_some();
        if proposal.first_kex_packet_follows
            || proposal.reserved != 0
            || !kex_ok
            || !host_ok
            || !known(&proposal.encryption_client_to_server, cipher)
            || !known(&proposal.encryption_server_to_client, cipher)
            || !known(&proposal.mac_client_to_server, mac)
            || !known(&proposal.mac_server_to_client, mac)
            || !known(&proposal.compression_client_to_server, compression)
            || !known(&proposal.compression_server_to_client, compression)
        {
            return Err(TransportError::Algorithm);
        }
        Message::KexInit(proposal.clone()).to_bytes()?;
        self.proposal = proposal;
        Ok(())
    }

    /// The groups a group exchange picks from, before the transport
    /// starts. Without this, RFC 3526's groups 14, 16 and 18.
    pub fn set_moduli(&mut self, moduli: Arc<dyn Moduli>) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        self.moduli = Some(moduli);
        Ok(())
    }

    /// Which client version lines are taken, and how long one may be,
    /// before the transport starts. Without this, RFC 4253's
    /// ([`Rfc4253`]). Refuses rules whose longest line, with CR LF, would
    /// not fit in the room a packet has ([`Error::LineTooLong`]).
    pub fn set_version_rules(
        &mut self,
        rules: Arc<dyn VersionRules>,
    ) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        if rules.longest().saturating_add(2) > self.capacity() {
            return Err(Error::LineTooLong.into());
        }
        self.lines = Lines::reading(Reading::client(&*rules));
        self.version_rules = Some(rules);
        Ok(())
    }

    /// The version rules in force.
    fn version_rules(&self) -> &dyn VersionRules {
        self.version_rules.as_deref().unwrap_or(&Rfc4253)
    }

    /// The extensions EXT_INFO names, before the transport starts.
    pub fn set_extensions(&mut self, extensions: Extensions) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        if extensions
            .server_sig_algs
            .iter()
            .any(|name| !super::is_name(name.as_bytes()))
            || extensions.payload_len(true) > MAX_PAYLOAD
        {
            return Err(Error::Unwritable.into());
        }
        self.extensions = extensions;
        Ok(())
    }

    /// What the transport does with the messages RFC 4253 leaves to it,
    /// before the transport starts. Without this, RFC 4253's.
    pub fn set_dispatch(&mut self, dispatch: Dispatch) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        self.dispatch = dispatch;
        Ok(())
    }

    /// The most the transport reads in one packet, before the transport
    /// starts. Without this, RFC 4253's. Refuses less than RFC 4253 has
    /// every implementation read, and a packet longer than its length
    /// field can say ([`Error::PacketLength`]).
    pub fn set_limits(&mut self, limits: Limits) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        let length = limits.packet.saturating_sub(4);
        if limits.packet < MAX_PACKET
            || limits.payload < MAX_PAYLOAD
            || u32::try_from(length).is_err()
        {
            return Err(Error::PacketLength(length.min(u32::MAX as usize) as u32).into());
        }
        self.limits = limits;
        Ok(())
    }

    /// How the client's KEXINIT name-lists are read, before the transport
    /// starts. Without this, as RFC 4251 has them.
    pub fn set_strings(&mut self, strings: Strings) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        self.strings = strings;
        Ok(())
    }

    /// Algorithms installed by the latest exchange. Available once the server
    /// has sent NEWKEYS; use `is_established` and `is_rekeying` to check completion.
    pub fn negotiated(&self) -> Option<&Negotiated> {
        self.negotiated.as_ref()
    }
    /// The first exchange hash, retained across rekeys for user authentication.
    pub fn session_id(&self) -> Option<&[u8]> {
        (!self.session_id.is_empty()).then_some(&self.session_id)
    }
    /// The public key blob the first exchange was signed with, which a
    /// host-bound user authentication signature must name.
    pub fn initial_host_key(&self) -> Option<&[u8]> {
        self.initial_host
            .and_then(|algorithm| self.host_keys.get(algorithm))
            .map(HostKey::public_key)
    }
    /// Whether both directions have completed the initial NEWKEYS exchange.
    pub fn is_established(&self) -> bool {
        self.established
    }
    /// Whether an exchange currently prevents sending application messages.
    pub fn is_rekeying(&self) -> bool {
        !matches!(self.exchange, Exchange::Idle)
    }
    /// The most [`held`](Decode::held) can reach from now on: what does not
    /// change once started (the identification, proposal and extensions
    /// of ours), and the most the peer can make the transport hold: its
    /// identification, the session identifier, the keys of both
    /// directions, and the largest exchange state, both proposals with
    /// a group exchange's exponent. A caller charges this once, after
    /// starting.
    pub fn most_held(&self) -> usize {
        let ours = self.proposal.encoded_len().unwrap_or(MAX_PAYLOAD);
        let direction = Direction::most_held();
        let compression = if self.compression_negotiated() {
            zlib::Zlib::most_held()
        } else {
            0
        };
        compression
            + self.identification.heap()
            + self.version_rules().longest()
            + self.proposal.heap()
            + self.extensions.heap()
            + digest::MAX_OUTPUT_LEN
            + 2 * direction
            + (ours
                + self.limits.payload
                + 2 * (dh::MAX_GROUP_BYTES + 1)
                + dh::Exponent::most_held(MAX_GROUP_BITS))
            .max(std::mem::size_of::<Direction>() + direction)
    }

    /// Whether an exchange done or under way chose compression in either
    /// direction, whose streams [`most_held`](Self::most_held) then
    /// counts. A caller charges `most_held` again after each packet, so
    /// the streams are paid for before user authentication starts them.
    fn compression_negotiated(&self) -> bool {
        let zlib = |algorithms: &Negotiated| {
            algorithms.incoming_compression != Compression::None
                || algorithms.outgoing_compression != Compression::None
        };
        self.negotiated.as_ref().is_some_and(zlib)
            || match &self.exchange {
                Exchange::Share { algorithms, .. } | Exchange::Group { algorithms, .. } => {
                    zlib(algorithms)
                }
                _ => false,
            }
            || self.incoming.compresses()
            || self.outgoing.compresses()
    }

    /// What decoding the next packet allocates, at most, with `buffered`
    /// bytes in: a copy of the packet, and, once incoming payloads are
    /// compressed, the payload inflated, in a vector that doubles as it
    /// grows.
    pub fn decode_scratch(&self, buffered: usize) -> usize {
        let copy = buffered.min(self.capacity());
        if self.incoming.compresses() {
            copy + 2 * self.limits.payload
        } else {
            copy
        }
    }

    /// The most [`handle`](Self::handle) allocates for `payload` and frees
    /// before it returns, beyond the payload itself and what
    /// [`most_held`](Self::most_held) bounds: a KEXINIT's parsed lists,
    /// boxed for an observer or not ([`KexInit`]'s [`HeapBound`]), a key
    /// exchange message's work (the method's, then finishing the
    /// exchange: version texts, signature, keys and EXT_INFO), or the
    /// strings of a transport message ([`Message`]'s bound). Other
    /// packets are handed up whole, allocating nothing. Charge it before
    /// handling.
    pub fn scratch(&self, payload: &[u8]) -> usize {
        match payload.first() {
            Some(&super::msg::KEXINIT) => Box::<KexInit>::most_heap(payload.len()),
            Some(&(KEX_INIT | GEX_INIT | GEX_REQUEST)) => self.exchange_scratch(payload),
            Some(1..=4) => Message::most_heap_of(payload),
            _ => 0,
        }
    }

    /// What answering a key exchange message allocates, all of it at once
    /// at most, from the sizes the exchange works with. Outside the state
    /// that takes it, the payload is refused before anything is
    /// allocated. Each allocation is made for exactly its size, except
    /// the big integers of Diffie-Hellman and of an RSA signature, bounded
    /// by the group's exponentiation and the host key's signer.
    fn exchange_scratch(&self, payload: &[u8]) -> usize {
        let number = payload.first().copied();
        match &self.exchange {
            Exchange::Share { algorithms, .. }
                if algorithms.kex.is_group_exchange() && number == Some(GEX_REQUEST) =>
            {
                // One exponentiation in the largest group the moduli
                // may choose for the request; the group and the exponent
                // are kept, and the reply is written in place.
                let bits = group_request(payload)
                    .ok()
                    .and_then(GroupRequest::clamped)
                    .map_or(0, |request| self.most_group_bits(request));
                dh::exponentiation_scratch(bits)
            }
            Exchange::Share { algorithms, .. }
                if !algorithms.kex.is_group_exchange() && number == Some(KEX_INIT) =>
            {
                // The server's value and the encoded secret, kept to the
                // end, and what making them takes besides.
                let (value, secret, work) = match algorithms.kex {
                    Kex::Curve25519 | Kex::Curve25519Libssh => (32, 4 + 33, 0),
                    Kex::EcdhP256 => (65, 4 + 33, 0),
                    Kex::EcdhP384 => (97, 4 + 49, 0),
                    Kex::EcdhP521 => (133, 4 + 67, 0),
                    Kex::Sntrup761X25519 => (sntrup761::CIPHERTEXT_SIZE + 32, 4 + 64, 0),
                    Kex::Group14Sha256 | Kex::Group16Sha512 | Kex::Group18Sha512 => {
                        let bytes = fixed_group_bytes(algorithms.kex);
                        // The exponent, the raw secret and one
                        // exponentiation at a time.
                        let work = bytes + bytes + dh::exponentiation_scratch(8 * bytes as u32);
                        (bytes, 4 + bytes + 1, work)
                    }
                    Kex::GroupExchangeSha256 => return 0,
                };
                // The method's work is done before the exchange is
                // finished; the value and the secret last through both.
                value + secret + work.max(self.finish_scratch(algorithms))
            }
            Exchange::Group {
                algorithms, group, ..
            } if number == Some(GEX_INIT) => {
                let bytes = group.prime().len();
                // The encoded secret lasts to the end; the raw one and the
                // exponentiation are gone before the exchange is finished.
                (4 + bytes + 1)
                    + (bytes + group.exponentiation_scratch()).max(self.finish_scratch(algorithms))
            }
            _ => 0,
        }
    }

    /// What finishing an exchange allocates at once, at most, besides the
    /// method's own: the signature raw and as a blob with what signing
    /// takes; then the blob
    /// with the keys of one direction (three at once). The reply and
    /// EXT_INFO are written in place. What it keeps is made before the
    /// exchange state it replaces is freed, so it is counted too: the
    /// session identifier, the next keys of both directions and the box
    /// that holds the incoming ones until NEWKEYS.
    fn finish_scratch(&self, algorithms: &Negotiated) -> usize {
        if self.peer.is_none() {
            return 0;
        }
        let Some(key) = self.host_keys.get(algorithms.host) else {
            return 0;
        };
        let hash = algorithms::kex_hash(algorithms.kex);
        let keys = [algorithms.incoming, algorithms.outgoing]
            .into_iter()
            .zip([algorithms.incoming_mac, algorithms.outgoing_mac])
            .map(|(cipher, mac)| {
                derived_len(hash, cipher.key_len())
                    + derived_len(hash, cipher.iv_len())
                    + derived_len(hash, mac.map_or(0, Mac::key_len))
            })
            .max()
            .unwrap_or(0);
        let blob = key.signature_len(algorithms.host);
        let signing = key.raw_signature_len() + blob + key.signer_scratch();
        let session_id = if self.session_id.is_empty() {
            digest::MAX_OUTPUT_LEN
        } else {
            0
        };
        let kept = session_id
            + std::mem::size_of::<Direction>()
            + Direction::keyed_heap(algorithms.incoming, algorithms.incoming_mac)
            + Direction::keyed_heap(algorithms.outgoing, algorithms.outgoing_mac);
        kept + signing.max(blob + keys)
    }

    /// Whether a direction is close enough to its key limit to initiate rekey.
    pub fn needs_rekey(&self) -> bool {
        [&self.incoming, &self.outgoing]
            .iter()
            .any(|d| d.bytes >= KEY_BYTES / 2 || d.packets >= KEY_PACKETS / 2)
    }

    /// Appends the server identification and first KEXINIT.
    pub fn start(&mut self, out: &mut Vec<u8>) -> Result<(), TransportError> {
        self.start_identification(out)?;
        self.send_proposal(out)
    }

    /// Appends only the server identification. The first KEXINIT follows the
    /// peer's identification in [`Self::handle`], matching OpenSSH's ordering.
    pub fn start_identification(&mut self, out: &mut Vec<u8>) -> Result<(), TransportError> {
        if self.started {
            return Err(TransportError::State);
        }
        if self.rng.is_none() {
            return Err(TransportError::Unseeded);
        }
        if self.identification.proto() != b"2.0" {
            return Err(Error::BadVersion.into());
        }
        self.identification.write(out)?;
        self.started = true;
        Ok(())
    }

    fn send_proposal(&mut self, out: &mut Vec<u8>) -> Result<(), TransportError> {
        self.rng
            .as_mut()
            .ok_or(TransportError::Unseeded)?
            .fill_bytes(&mut self.proposal.cookie);
        // The proposal is lent to the message, not copied: the encoded
        // payload is all this allocates.
        let message = Message::KexInit(std::mem::take(&mut self.proposal));
        let payload = message.to_bytes();
        let Message::KexInit(proposal) = message else {
            unreachable!("the message was built as a KEXINIT")
        };
        self.proposal = proposal;
        let payload = payload?;
        self.send(&payload, out)?;
        self.exchange = Exchange::Proposal(payload);
        Ok(())
    }

    /// Starts a server-initiated rekey. Simultaneous peer rekeys are supported.
    pub fn rekey(&mut self, out: &mut Vec<u8>) -> Result<(), TransportError> {
        if !self.established || self.is_rekeying() {
            return Err(TransportError::State);
        }
        self.send_proposal(out)
    }

    /// Handles an event immediately after decoding. Handshake messages append
    /// replies and return `None`; application messages return their payload.
    pub fn handle(
        &mut self,
        event: TransportEvent,
        out: &mut Vec<u8>,
    ) -> Result<Option<Vec<u8>>, TransportError> {
        if !self.started {
            return Err(TransportError::State);
        }
        let TransportEvent::Packet { sequence, payload } = event else {
            if let TransportEvent::Version(id) = event {
                if self.peer.is_some() {
                    return Err(TransportError::State);
                }
                self.version_rules()
                    .check(&id)
                    .map_err(TransportError::Version)?;
                self.peer = Some(id);
                if matches!(self.exchange, Exchange::Idle) {
                    self.send_proposal(out)?;
                }
            }
            return Ok(None);
        };
        if self.peer.is_none() {
            return Err(TransportError::State);
        }
        let number = *payload.first().ok_or(Error::Empty)?;
        if number == 0 {
            return Err(TransportError::MessageZero);
        }
        if let Exchange::Share { skip_guess, .. } = &mut self.exchange
            && *skip_guess
        {
            *skip_guess = false;
            return Ok(None);
        }
        if self.strict && !self.established && !self.expects(number) {
            return Err(TransportError::StrictKex(StrictKex::Unexpected {
                message: number,
                sequence,
            }));
        }
        match number {
            super::msg::DISCONNECT => {
                Message::parse(&payload)?;
                return Ok(Some(payload));
            }
            2..=4 => {
                read_ignored(&payload)?;
                return Ok(None);
            }
            PING if self.extensions.ping.is_some() => {
                self.ping(&payload, out)?;
                return Ok(None);
            }
            // Its data is read, and what follows it is not looked at.
            PONG if self.extensions.ping.is_some() => {
                Reader::new(&payload[1..]).string()?;
                return Ok(None);
            }
            _ => {}
        }
        if self.takes(number) {
            match number {
                super::msg::KEXINIT => self.negotiate(sequence, &payload, out)?,
                KEX_INIT => self.exchange_share(&payload, out)?,
                GEX_REQUEST => self.group_request(&payload, out)?,
                GEX_INIT => self.group_init(&payload, out)?,
                super::msg::NEWKEYS => self.new_keys(&payload)?,
                _ => return Err(TransportError::State),
            }
            return Ok(None);
        }
        // During the first exchange, or a later one from the client's
        // KEXINIT on.
        let exchanging = !self.established
            || matches!(
                self.exchange,
                Exchange::Share { .. } | Exchange::Group { .. } | Exchange::NewKeys(_)
            );
        let key_exchange = matches!(
            number,
            super::msg::KEXINIT | super::msg::NEWKEYS | KEX_INIT | GEX_INIT | GEX_REQUEST
        );
        // Under strict KEX every NEWKEYS read sets the incoming sequence
        // number back to zero (OpenSSH's PROTOCOL, section 1.10), one that
        // comes out of place too, as `ssh_packet_read_poll2` in OpenSSH's
        // packet.c resets it before the message is dispatched. Keys stay
        // as they were, so a client that goes on counting fails the MAC of
        // its next packet.
        if number == super::msg::NEWKEYS && self.strict {
            self.incoming.sequence = 0;
        }
        if key_exchange || (exchanging && number < USERAUTH_REQUEST) {
            return match self.dispatch.misplaced {
                Misplaced::Close => Err(TransportError::State),
                Misplaced::Unimplemented => {
                    self.send_with(5, out, |out| {
                        out.push(super::msg::UNIMPLEMENTED);
                        out.extend_from_slice(&sequence.to_be_bytes());
                    })?;
                    Ok(None)
                }
            };
        }
        if exchanging && (!self.established || self.dispatch.misplaced == Misplaced::Close) {
            return Err(TransportError::State);
        }
        match number {
            EXT_INFO if self.ext_info_allowed() => {
                self.client_ext_info(&payload)?;
                Ok(None)
            }
            super::msg::SERVICE_REQUEST => {
                self.client_ext_info_closed = true;
                Ok(Some(payload))
            }
            USERAUTH_REQUEST => {
                self.auth_requested = true;
                Ok(Some(payload))
            }
            _ => Ok(Some(payload)),
        }
    }

    /// A client's KEXINIT payload, read within the transport's
    /// [`Limits`], its names as its [`Strings`] read them.
    pub fn read_proposal(&self, payload: &[u8]) -> Result<KexInit, Error> {
        KexInit::parse_within(payload, self.limits.payload, self.strings)
    }

    /// Whether the transport takes key exchange message `number` now: the
    /// one the exchange under way expects next, or, with none under way, a
    /// client's KEXINIT that starts one when [`Rekeying`] allows it.
    fn takes(&self, number: u8) -> bool {
        match self.exchange {
            Exchange::Idle => {
                number == super::msg::KEXINIT
                    && self.established
                    && match self.dispatch.rekeying {
                        Rekeying::Always => true,
                        Rekeying::AfterAuthentication => self.authenticated,
                    }
            }
            _ => self.expects(number),
        }
    }

    /// The client's NEWKEYS: its keys take effect with its next packet.
    fn new_keys(&mut self, payload: &[u8]) -> Result<(), TransportError> {
        if payload.len() != 1 {
            return Err(Error::Trailing.into());
        }
        let Exchange::NewKeys(mut incoming) = std::mem::replace(&mut self.exchange, Exchange::Idle)
        else {
            return Err(TransportError::State);
        };
        incoming.sequence = if self.strict {
            0
        } else {
            self.incoming.sequence
        };
        self.incoming = *incoming;
        self.established = true;
        Ok(())
    }

    /// Whether the exchange under way expects message `number` next: the
    /// client's KEXINIT, then its share or group request, its group
    /// value, and NEWKEYS. A DISCONNECT may come at any time.
    fn expects(&self, number: u8) -> bool {
        number == super::msg::DISCONNECT
            || number
                == match &self.exchange {
                    Exchange::Idle | Exchange::Proposal(_) => super::msg::KEXINIT,
                    Exchange::Share { algorithms, .. } if algorithms.kex.is_group_exchange() => {
                        GEX_REQUEST
                    }
                    Exchange::Share { .. } => KEX_INIT,
                    Exchange::Group { .. } => GEX_INIT,
                    Exchange::NewKeys(_) => super::msg::NEWKEYS,
                }
    }

    /// Whether a client EXT_INFO is taken now: once, after the first
    /// NEWKEYS and before the client's first SERVICE_REQUEST (RFC 8308
    /// section 2.3 puts it first after NEWKEYS), from a client this server
    /// told with `ext-info-s` that it takes one. Another, or one sent
    /// after a SERVICE_REQUEST, goes up to be answered UNIMPLEMENTED, as
    /// OpenSSH's dispatch table answers it once `input_service_request`
    /// has run.
    fn ext_info_allowed(&self) -> bool {
        !self.client_ext_info_closed
            && self
                .proposal
                .kex_algorithms
                .iter()
                .any(|name| name == EXT_INFO_SERVER)
    }

    /// The client's EXT_INFO (RFC 8308 section 2.3). Of what it names, a
    /// server acts on `ext-info-in-auth@openssh.com` version 0.
    fn client_ext_info(&mut self, payload: &[u8]) -> Result<(), TransportError> {
        let mut reader = Reader::new(&payload[1..]);
        let count = reader.uint32()?;
        if count >= MAX_EXTENSIONS {
            return Err(TransportError::State);
        }
        let mut in_auth = false;
        for _ in 0..count {
            let name = reader.string()?;
            let value = reader.string()?;
            if name.contains(&0) || value.contains(&0) {
                return Err(Error::Name.into());
            }
            in_auth |= name == EXT_INFO_IN_AUTH && value == b"0";
        }
        reader.finish()?;
        self.client_ext_info_closed = true;
        if in_auth && !self.auth_requested && self.auth_ext_info == AuthExtInfo::Unasked {
            self.auth_ext_info = AuthExtInfo::Owed;
        }
        Ok(())
    }

    /// PING: PONG with the same data, unless an exchange is under way or
    /// the server's [`Pong`] says not yet. The data is read, and what
    /// follows it is not looked at.
    fn ping(&mut self, payload: &[u8], out: &mut Vec<u8>) -> Result<(), TransportError> {
        let data = Reader::new(&payload[1..]).string()?;
        let answered = match self.extensions.ping {
            Some(Pong::Always) => true,
            Some(Pong::AfterAuthentication) => self.authenticated,
            None => false,
        };
        if !answered || self.is_rekeying() {
            return Ok(());
        }
        // Written straight into the packet: nothing else is allocated.
        let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
        self.outgoing.write_with(5 + data.len(), rng, out, |out| {
            out.push(PONG);
            put_string(out, data);
        })
    }

    /// The first user authentication request has been taken and its
    /// banner, if any, sent. A client that asked with
    /// `ext-info-in-auth@openssh.com` is sent `server-sig-algs` again now,
    /// as OpenSSH's `input_userauth_request` sends it.
    pub fn authentication_requested(&mut self, out: &mut Vec<u8>) -> Result<(), TransportError> {
        if self.auth_ext_info == AuthExtInfo::Owed {
            self.auth_ext_info = AuthExtInfo::Done;
            if !self.is_rekeying() {
                let extensions = &self.extensions;
                let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
                self.outgoing
                    .write_with(extensions.payload_len(false), rng, out, |out| {
                        extensions.write_payload(false, out)
                    })?;
            }
        }
        Ok(())
    }

    fn negotiate(
        &mut self,
        sequence: u32,
        payload: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        let client = self.read_proposal(payload)?;
        if matches!(self.exchange, Exchange::Idle) {
            if !self.established {
                return Err(TransportError::State);
            }
            self.send_proposal(out)?;
        }
        let Exchange::Proposal(server) = std::mem::replace(&mut self.exchange, Exchange::Idle)
        else {
            return Err(TransportError::State);
        };
        fn choose<'a>(c: &'a [String], s: &[String]) -> Result<&'a str, TransportError> {
            KexInit::choose(c, s).ok_or(TransportError::Algorithm)
        }
        let kex = Kex::from_name(choose(
            &client.kex_algorithms,
            &self.proposal.kex_algorithms,
        )?)
        .ok_or(TransportError::Algorithm)?;
        let host = HostAlgorithm::from_name(choose(
            &client.server_host_key_algorithms,
            &self.proposal.server_host_key_algorithms,
        )?)
        .ok_or(TransportError::Algorithm)?;
        let cipher = |c: &[String], s: &[String]| {
            Cipher::from_name(choose(c, s)?).ok_or(TransportError::Algorithm)
        };
        let incoming = cipher(
            &client.encryption_client_to_server,
            &self.proposal.encryption_client_to_server,
        )?;
        let outgoing = cipher(
            &client.encryption_server_to_client,
            &self.proposal.encryption_server_to_client,
        )?;
        // A cipher that authenticates itself takes no MAC (OpenSSH's
        // PROTOCOL section 1.6), whatever the lists say.
        let mac = |cipher: Cipher, c: &[String], s: &[String]| {
            if cipher.is_aead() {
                return Ok(None);
            }
            Mac::from_name(choose(c, s)?)
                .map(Some)
                .ok_or(TransportError::Algorithm)
        };
        let incoming_mac = mac(
            incoming,
            &client.mac_client_to_server,
            &self.proposal.mac_client_to_server,
        )?;
        let outgoing_mac = mac(
            outgoing,
            &client.mac_server_to_client,
            &self.proposal.mac_server_to_client,
        )?;
        let compression = |c: &[String], s: &[String]| {
            Compression::from_name(choose(c, s)?).ok_or(TransportError::Algorithm)
        };
        let incoming_compression = compression(
            &client.compression_client_to_server,
            &self.proposal.compression_client_to_server,
        )?;
        let outgoing_compression = compression(
            &client.compression_server_to_client,
            &self.proposal.compression_server_to_client,
        )?;
        if !self.established {
            self.strict = client.kex_algorithms.iter().any(|s| s == STRICT_CLIENT)
                && self
                    .proposal
                    .kex_algorithms
                    .iter()
                    .any(|s| s == STRICT_SERVER);
            if self.strict && sequence != 0 {
                return Err(TransportError::StrictKex(StrictKex::NotFirst));
            }
            self.ext_info = client.kex_algorithms.iter().any(|s| s == EXT_INFO_CLIENT);
            self.client_rsa = [HostAlgorithm::RsaSha512, HostAlgorithm::RsaSha256]
                .into_iter()
                .find(|rsa| {
                    client.server_host_key_algorithms.iter().any(|name| {
                        name.strip_prefix(rsa.name())
                            .is_some_and(|rest| rest.is_empty() || rest == CERTIFICATE_SUFFIX)
                    })
                });
        }
        let skip_guess = client.first_kex_packet_follows
            && (client.kex_algorithms.first().map(String::as_str) != Some(kex.name())
                || client
                    .server_host_key_algorithms
                    .first()
                    .map(String::as_str)
                    != Some(host.name()));
        self.exchange = Exchange::Share {
            server,
            client: payload.to_vec(),
            algorithms: Negotiated {
                kex,
                host,
                incoming,
                outgoing,
                incoming_mac,
                outgoing_mac,
                incoming_compression,
                outgoing_compression,
            },
            skip_guess,
        };
        Ok(())
    }

    /// The client's share (KEX_ECDH_INIT, KEXDH_INIT or KEX_HYBRID_INIT),
    /// answered with the server's share, the host key and the signature.
    fn exchange_share(&mut self, payload: &[u8], out: &mut Vec<u8>) -> Result<(), TransportError> {
        let Exchange::Share {
            server,
            client,
            algorithms,
            ..
        } = std::mem::replace(&mut self.exchange, Exchange::Idle)
        else {
            return Err(TransportError::State);
        };
        if algorithms.kex.is_group_exchange() {
            return Err(TransportError::State);
        }
        let mut reader = Reader::new(&payload[1..]);
        let client_value = reader.string()?;
        reader.finish()?;
        let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
        let agreement = agree(algorithms.kex, client_value, algorithms.need(), rng)?;
        self.finish(
            &server,
            &client,
            algorithms,
            KEX_REPLY,
            &MethodPart::Share {
                client: client_value,
                server: &agreement.value,
                kind: agreement.kind,
            },
            &agreement.secret,
            out,
        )
    }

    /// KEX_DH_GEX_REQUEST: the group the client asks for, sent with
    /// KEX_DH_GEX_GROUP, and the server's exponent for it.
    fn group_request(&mut self, payload: &[u8], out: &mut Vec<u8>) -> Result<(), TransportError> {
        let Exchange::Share {
            server,
            client,
            algorithms,
            ..
        } = std::mem::replace(&mut self.exchange, Exchange::Idle)
        else {
            return Err(TransportError::State);
        };
        if !algorithms.kex.is_group_exchange() {
            return Err(TransportError::State);
        }
        let request = group_request(payload)?;
        let clamped = request.clamped().ok_or(TransportError::Algorithm)?;
        let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
        let mut draw = |count| uniform_below(rng, count);
        let group = match &self.moduli {
            Some(moduli) => moduli.choose(clamped, &mut draw),
            None => Groups::choose_among(&Groups::RFC3526, clamped, &mut draw).cloned(),
        }
        .ok_or(TransportError::Algorithm)?;
        // A group larger than the moduli said it might choose was not
        // paid for.
        if group.bits() > self.most_group_bits(clamped) {
            return Err(TransportError::State);
        }
        let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
        let exponent = dh::generate(&group, algorithms.need(), rng)?;
        let prime = mpint_len(group.prime());
        let generator = mpint_len(group.generator());
        self.send_with(1 + 4 + prime + 4 + generator, out, |out| {
            out.push(GEX_GROUP);
            put_mpint(out, group.prime());
            put_mpint(out, group.generator());
        })?;
        self.exchange = Exchange::Group {
            server,
            client,
            algorithms,
            request,
            group,
            exponent,
        };
        Ok(())
    }

    /// The most bits a group chosen for a clamped request may have:
    /// what the moduli say, or for RFC 3526's groups, the request's
    /// largest.
    fn most_group_bits(&self, request: GroupRequest) -> u32 {
        match &self.moduli {
            Some(moduli) => moduli.most_bits(request).min(MAX_GROUP_BITS),
            None => request.max,
        }
    }

    /// KEX_DH_GEX_INIT: the client's value, answered with KEX_DH_GEX_REPLY.
    fn group_init(&mut self, payload: &[u8], out: &mut Vec<u8>) -> Result<(), TransportError> {
        let Exchange::Group {
            server,
            client,
            algorithms,
            request,
            group,
            exponent,
        } = std::mem::replace(&mut self.exchange, Exchange::Idle)
        else {
            return Err(TransportError::State);
        };
        let mut reader = Reader::new(&payload[1..]);
        let e = positive_mpint(reader.string()?)?;
        reader.finish()?;
        // A value longer than the prime is refused before any work.
        if e.len() > group.prime().len() {
            return Err(TransportError::Crypto);
        }
        let shared = dh::agree(&group, &exponent, e)?;
        let secret = encode_mpint_secret(&shared);
        drop(shared);
        self.finish(
            &server,
            &client,
            algorithms,
            GEX_REPLY,
            &MethodPart::Group {
                request,
                group: &group,
                client: e,
                server: &exponent.public,
            },
            &secret,
            out,
        )
    }

    /// Hashes the exchange, signs it, sends the reply and NEWKEYS (and
    /// EXT_INFO after the first), and readies the next keys.
    #[allow(clippy::too_many_arguments)]
    fn finish(
        &mut self,
        server: &[u8],
        client: &[u8],
        algorithms: Negotiated,
        reply_number: u8,
        method: &MethodPart<'_>,
        secret: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        let host_keys = self.host_keys.clone();
        let key = host_keys
            .get(algorithms.host)
            .ok_or(TransportError::Algorithm)?;
        let hash = algorithms::kex_hash(algorithms.kex);
        let peer = self.peer.as_ref().ok_or(TransportError::State)?.text();
        let ours = self.identification.text();
        let mut transcript = digest::Context::new(hash);
        for part in [peer, ours, client, server, key.public_key()] {
            hash_string(&mut transcript, part);
        }
        method.hash(&mut transcript);
        transcript.update(secret);
        let exchange_hash = transcript.finish();
        if self.session_id.is_empty() {
            self.session_id = exchange_hash.as_ref().to_vec();
            self.initial_host = Some(algorithms.host);
        }
        let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
        let signature = key.sign(algorithms.host, exchange_hash.as_ref(), rng)?;
        let derive = |letter, length| {
            derive_key(
                hash,
                secret,
                exchange_hash.as_ref(),
                &self.session_id,
                letter,
                length,
            )
        };
        let authenticated = self.authenticated;
        let keys = |cipher: Cipher,
                    mac: Option<Mac>,
                    compression: Compression,
                    [iv, key, mac_key]: [u8; 3]| {
            Direction::keyed(
                cipher,
                mac,
                compression,
                authenticated,
                &derive(key, cipher.key_len()),
                &derive(iv, cipher.iv_len()),
                &derive(mac_key, mac.map_or(0, Mac::key_len)),
            )
        };
        let incoming = keys(
            algorithms.incoming,
            algorithms.incoming_mac,
            algorithms.incoming_compression,
            *b"ACE",
        )?;
        let outgoing = keys(
            algorithms.outgoing,
            algorithms.outgoing_mac,
            algorithms.outgoing_compression,
            *b"BDF",
        )?;
        let public = key.public_key();
        let value = method.server_value_len();
        self.send_with(
            1 + 4 + public.len() + value + 4 + signature.len(),
            out,
            |out| {
                out.push(reply_number);
                put_string(out, public);
                method.put_server_value(out);
                put_string(out, &signature);
            },
        )?;
        drop(signature);
        self.send(&[super::msg::NEWKEYS], out)?;
        let sequence = if self.strict {
            0
        } else {
            self.outgoing.sequence
        };
        self.outgoing = outgoing;
        self.outgoing.sequence = sequence;
        if !self.established && self.ext_info {
            let extensions = &self.extensions;
            let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
            self.outgoing
                .write_with(extensions.payload_len(true), rng, out, |out| {
                    extensions.write_payload(true, out)
                })?;
        }
        self.negotiated = Some(algorithms);
        self.exchange = Exchange::NewKeys(Box::new(incoming));
        Ok(())
    }

    /// Encrypts an application payload. Refuses application output during
    /// KEX. A USERAUTH_SUCCESS starts delayed compression after it.
    pub fn write_packet(
        &mut self,
        payload: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        if !self.established || self.is_rekeying() {
            return Err(TransportError::State);
        }
        self.send(payload, out)?;
        if payload.first() == Some(&USERAUTH_SUCCESS) {
            self.authenticated = true;
            self.incoming.authenticated();
            self.outgoing.authenticated();
            // The moment for the second EXT_INFO has passed.
            self.auth_ext_info = AuthExtInfo::Done;
        }
        Ok(())
    }

    /// What [`prove_host_keys`](Self::prove_host_keys) takes for `keys`,
    /// read with `read`, at most: nothing for a proof it refuses.
    pub fn proof_cost(
        &self,
        keys: &[u8],
        read: &dyn Fn(&[u8]) -> Option<PublicKey<'_>>,
    ) -> ProofCost {
        let Some(reply) = self.proof_len(keys, read) else {
            return ProofCost {
                scratch: 0,
                packet: 0,
            };
        };
        let mut one = 0usize;
        let mut reader = Reader::new(keys);
        while let Ok(blob) = reader.string() {
            let Some(key) = read(blob).and_then(|named| self.host_keys.find(named)) else {
                break;
            };
            let signature = self.proof_signature(key);
            let signed = 4
                + super::connection::HOSTKEYS_PROVE.len()
                + 4
                + self.session_id.len()
                + 4
                + key.public_key().len();
            one = one.max(
                signed
                    + key.raw_signature_len()
                    + key.signature_len(signature)
                    + key.signer_scratch(),
            );
        }
        // A compressed reply is copied into the stream's buffer first.
        let copy = if self.outgoing.compresses() { reply } else { 0 };
        ProofCost {
            scratch: reply + one + copy,
            packet: self.outgoing.packet_room(reply),
        }
    }

    /// The signature `key` proves itself with, as OpenSSH's
    /// `server_input_hostkeys_prove` chooses it: an RSA key signs with the
    /// exchange's algorithm when that was RSA, else with the strongest
    /// SHA-2 RSA signature the client's first proposal names, else with
    /// SHA-1; any other key with its one algorithm.
    fn proof_signature(&self, key: &HostKey) -> Signature {
        let exchanged = self.negotiated.as_ref().map(|algorithms| algorithms.host);
        match key.algorithms() {
            rsa @ [HostAlgorithm::RsaSha512, ..] => {
                match exchanged
                    .filter(|host| rsa.contains(host))
                    .or(self.client_rsa)
                {
                    Some(algorithm) => Signature::Host(algorithm),
                    None => Signature::RsaSha1,
                }
            }
            algorithms => Signature::Host(algorithms[0]),
        }
    }

    /// Answers OpenSSH's `hostkeys-prove-00@openssh.com` global request
    /// (its PROTOCOL file, section 2.5), whose data `keys` is host key
    /// blobs, each a string, read with `read` and matched with the
    /// server's keys by value. Appends a REQUEST_SUCCESS carrying, for
    /// each, a signature over the request's name, the session identifier
    /// and the server's own blob for the key, all as strings, made as
    /// [`proof_signature`](Self::proof_signature) chooses, in one packet
    /// however long: the client chose how many keys to name. Gives
    /// `false`, appending nothing and signing nothing, when `read` refuses
    /// a blob, a blob names none of the server's host keys, or `keys` is
    /// not strings.
    pub fn prove_host_keys(
        &mut self,
        keys: &[u8],
        read: &dyn Fn(&[u8]) -> Option<PublicKey<'_>>,
        out: &mut Vec<u8>,
    ) -> Result<bool, TransportError> {
        if !self.established || self.is_rekeying() {
            return Err(TransportError::State);
        }
        let Some(len) = self.proof_len(keys, read) else {
            return Ok(false);
        };
        let mut reply = Vec::with_capacity(len);
        reply.push(REQUEST_SUCCESS);
        let mut reader = Reader::new(keys);
        while let Ok(blob) = reader.string() {
            let key = read(blob)
                .and_then(|named| self.host_keys.find(named))
                .ok_or(TransportError::State)?;
            let mut signed = Vec::new();
            put_string(&mut signed, super::connection::HOSTKEYS_PROVE.as_bytes());
            put_string(&mut signed, &self.session_id);
            put_string(&mut signed, key.public_key());
            let kind = self.proof_signature(key);
            let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
            let signature = key.sign(kind, &signed, rng)?;
            put_string(&mut reply, &signature);
        }
        let rng = self.rng.as_mut().ok_or(TransportError::Unseeded)?;
        self.outgoing.write_long(&reply, rng, out)?;
        Ok(true)
    }

    /// The length of the REQUEST_SUCCESS that proves the host keys `keys`
    /// names, each blob a string read with `read` and matched with the
    /// server's keys by value, or `None` when it cannot be made: `keys` is
    /// not strings, `read` refuses a blob, or a blob names none of the
    /// server's host keys.
    fn proof_len(
        &self,
        keys: &[u8],
        read: &dyn Fn(&[u8]) -> Option<PublicKey<'_>>,
    ) -> Option<usize> {
        let mut len = 1usize;
        let mut reader = Reader::new(keys);
        while !reader.remaining().is_empty() {
            let blob = reader.string().ok()?;
            let key = read(blob).and_then(|named| self.host_keys.find(named))?;
            len = len.checked_add(4 + key.signature_len(self.proof_signature(key)))?;
        }
        Some(len)
    }

    /// Sends a final disconnect with the current outgoing keys, including
    /// during key exchange. The caller closes the connection after flushing
    /// it. The text goes as the bytes given; RFC 4253 asks for UTF-8.
    pub fn disconnect(
        &mut self,
        reason: super::DisconnectReason,
        description: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        if !self.started {
            return Err(TransportError::State);
        }
        // Written as `Message::Disconnect` writes it, straight into the
        // packet: no message and no payload are made for it.
        let len = super::disconnect_len(reason, description, b"")?;
        self.send_with(len, out, |out| {
            super::put_disconnect(out, reason, description, b"");
        })
    }

    fn send(&mut self, payload: &[u8], out: &mut Vec<u8>) -> Result<(), TransportError> {
        self.outgoing.write(
            payload,
            self.rng.as_mut().ok_or(TransportError::Unseeded)?,
            out,
        )
    }

    fn send_with(
        &mut self,
        len: usize,
        out: &mut Vec<u8>,
        fill: impl FnOnce(&mut Vec<u8>),
    ) -> Result<(), TransportError> {
        self.outgoing.write_with(
            len,
            self.rng.as_mut().ok_or(TransportError::Unseeded)?,
            out,
            fill,
        )
    }
}

/// Reads IGNORE, UNIMPLEMENTED or DEBUG (RFC 4253 sections 11.2 to
/// 11.4), which the transport takes at any time and acts on in no way.
/// IGNORE is ignored whole, as section 11.2 asks. UNIMPLEMENTED must
/// carry its sequence number, and DEBUG its flag, text and language tag;
/// what follows them is not looked at, since nothing reads it.
fn read_ignored(payload: &[u8]) -> Result<(), Error> {
    let mut fields = Reader::new(&payload[1..]);
    match payload[0] {
        super::msg::UNIMPLEMENTED => {
            fields.uint32()?;
        }
        super::msg::DEBUG => {
            fields.byte()?;
            fields.string()?;
            fields.string()?;
        }
        _ => {}
    }
    Ok(())
}

impl Decode for Transport {
    type Item = TransportEvent;
    type Error = TransportError;
    const NAME: &'static str = "SSH transport";
    /// The longest packet the limits allow, with the longest MAC.
    fn capacity(&self) -> usize {
        self.limits.packet + mac::MAX_TAG
    }
    fn held(&self) -> usize {
        self.identification.heap()
            + self.peer.heap()
            + self.lines.held()
            + self.proposal.heap()
            + self.extensions.heap()
            + self.session_id.capacity()
            + self.incoming.held()
            + self.outgoing.held()
            + match &self.exchange {
                Exchange::Idle => 0,
                Exchange::Proposal(bytes) => bytes.capacity(),
                Exchange::Share { server, client, .. } => server.capacity() + client.capacity(),
                Exchange::Group {
                    server,
                    client,
                    group,
                    exponent,
                    ..
                } => server.capacity() + client.capacity() + group.heap() + exponent.held(),
                Exchange::NewKeys(incoming) => std::mem::size_of::<Direction>() + incoming.held(),
            }
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error> {
        if self.peer.is_none() {
            // A client sends no lines before its version line, and a line
            // with no parts is no version line.
            let malformed = TransportError::Version(Refusal::Malformed);
            return match self.lines.decode(input, eof).map_err(|_| malformed)? {
                Step::Item(Line::Version(id), used) => {
                    Ok(Step::Item(TransportEvent::Version(id), used))
                }
                Step::Item(Line::Banner(_), _) => Err(malformed),
                Step::Skip(used) => Ok(Step::Skip(used)),
                Step::Need | Step::End => Ok(Step::Need),
            };
        }
        self.incoming.read(input, &self.limits)
    }
}

/// The part of the exchange hash that differs by method (RFC 4253
/// section 8, RFC 4419 section 3, RFC 5656 section 4, RFC 8731 section
/// 3.1, draft-josefsson-ntruprime-ssh section 3).
enum MethodPart<'a> {
    /// Two shares, as strings, or as mpints for fixed-group
    /// Diffie-Hellman.
    Share {
        client: &'a [u8],
        server: &'a [u8],
        kind: ValueKind,
    },
    /// A group exchange: the request, the group, and the two values.
    Group {
        request: GroupRequest,
        group: &'a DhGroup,
        client: &'a [u8],
        server: &'a [u8],
    },
}

/// How a method carries its values.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ValueKind {
    String,
    Mpint,
}

impl MethodPart<'_> {
    fn hash(&self, transcript: &mut digest::Context) {
        match self {
            MethodPart::Share {
                client,
                server,
                kind: ValueKind::String,
            } => {
                hash_string(transcript, client);
                hash_string(transcript, server);
            }
            MethodPart::Share {
                client,
                server,
                kind: ValueKind::Mpint,
            } => {
                hash_mpint(transcript, client);
                hash_mpint(transcript, server);
            }
            MethodPart::Group {
                request,
                group,
                client,
                server,
            } => {
                for bound in [request.min, request.preferred, request.max] {
                    transcript.update(&bound.to_be_bytes());
                }
                hash_mpint(transcript, group.prime());
                hash_mpint(transcript, group.generator());
                hash_mpint(transcript, client);
                hash_mpint(transcript, server);
            }
        }
    }

    /// The server's value in the reply, with its length.
    fn server_value_len(&self) -> usize {
        match self {
            MethodPart::Share {
                server,
                kind: ValueKind::String,
                ..
            } => 4 + server.len(),
            MethodPart::Share { server, .. } | MethodPart::Group { server, .. } => {
                4 + mpint_len(server)
            }
        }
    }

    fn put_server_value(&self, out: &mut Vec<u8>) {
        match self {
            MethodPart::Share {
                server,
                kind: ValueKind::String,
                ..
            } => put_string(out, server),
            MethodPart::Share { server, .. } | MethodPart::Group { server, .. } => {
                put_mpint(out, server);
            }
        }
    }
}

/// What a method agreed: the server's value, how it is carried, and the
/// shared secret encoded as it is hashed.
struct Agreement {
    value: Vec<u8>,
    kind: ValueKind,
    secret: Zeroizing<Vec<u8>>,
}

/// The server's side of a method whose client sends one share.
fn agree(
    kex: Kex,
    client: &[u8],
    need: usize,
    rng: &mut ChaCha20Rng,
) -> Result<Agreement, TransportError> {
    let shared = |value: Vec<u8>, raw: &[u8]| Agreement {
        value,
        kind: ValueKind::String,
        secret: encode_mpint_secret(raw),
    };
    Ok(match kex {
        Kex::Curve25519 | Kex::Curve25519Libssh => {
            let (public, raw) = x25519(client, rng)?;
            shared(public.to_vec(), raw.as_ref())
        }
        Kex::EcdhP256 => {
            if client.len() != host::Curve::P256.point_len() || client[0] != 4 {
                return Err(TransportError::Crypto);
            }
            let peer =
                p256::PublicKey::from_sec1_bytes(client).map_err(|_| TransportError::Crypto)?;
            let secret = loop {
                let mut bytes = Zeroizing::new([0; 32]);
                rng.fill_bytes(bytes.as_mut());
                if let Ok(secret) = p256::SecretKey::from_slice(bytes.as_ref()) {
                    break secret;
                }
            };
            let public = secret.public_key().to_sec1_point(false).as_bytes().to_vec();
            let raw = p256::ecdh::diffie_hellman(secret.to_nonzero_scalar(), peer.as_affine());
            shared(public, raw.raw_secret_bytes())
        }
        Kex::EcdhP384 => {
            if client.len() != host::Curve::P384.point_len() || client[0] != 4 {
                return Err(TransportError::Crypto);
            }
            let peer =
                p384::PublicKey::from_sec1_bytes(client).map_err(|_| TransportError::Crypto)?;
            let secret = loop {
                let mut bytes = Zeroizing::new([0; 48]);
                rng.fill_bytes(bytes.as_mut());
                if let Ok(secret) = p384::SecretKey::from_slice(bytes.as_ref()) {
                    break secret;
                }
            };
            let public = secret.public_key().to_sec1_point(false).as_bytes().to_vec();
            let raw = p384::ecdh::diffie_hellman(secret.to_nonzero_scalar(), peer.as_affine());
            shared(public, raw.raw_secret_bytes())
        }
        Kex::EcdhP521 => {
            if client.len() != host::Curve::P521.point_len() || client[0] != 4 {
                return Err(TransportError::Crypto);
            }
            let peer =
                p521::PublicKey::from_sec1_bytes(client).map_err(|_| TransportError::Crypto)?;
            let secret = loop {
                let mut bytes = Zeroizing::new([0; 66]);
                rng.fill_bytes(bytes.as_mut());
                // 521 bits in 66 bytes: the top byte holds one bit.
                bytes[0] &= 1;
                if let Ok(secret) = p521::SecretKey::from_slice(bytes.as_ref()) {
                    break secret;
                }
            };
            let public = secret.public_key().to_sec1_point(false).as_bytes().to_vec();
            let raw = p521::ecdh::diffie_hellman(secret.to_nonzero_scalar(), peer.as_affine());
            shared(public, raw.raw_secret_bytes())
        }
        Kex::Sntrup761X25519 => {
            // The client sends its NTRU Prime public key and its X25519
            // share; the server encapsulates to the one and answers the
            // other. The secret is the hash of the two shared keys, as a
            // string (draft-josefsson-ntruprime-ssh section 2).
            const PUBLIC: usize = sntrup761::PUBLIC_KEY_SIZE;
            if client.len() != PUBLIC + 32 {
                return Err(TransportError::Crypto);
            }
            let key = sntrup761::EncapsulationKey::try_from(&client[..PUBLIC])
                .map_err(|_| TransportError::Crypto)?;
            let mut seed = Zeroizing::new([0; 32]);
            rng.fill_bytes(seed.as_mut());
            let (ciphertext, kem) = key.encapsulate_deterministic(*seed);
            let (public, raw) = x25519(&client[PUBLIC..], rng)?;
            let mut hasher = digest::Context::new(&digest::SHA512);
            hasher.update(kem.as_ref());
            hasher.update(raw.as_ref());
            let hash = hasher.finish();
            let mut secret = Zeroizing::new(Vec::with_capacity(4 + hash.as_ref().len()));
            put_string(&mut secret, hash.as_ref());
            let mut value = Vec::with_capacity(sntrup761::CIPHERTEXT_SIZE + 32);
            value.extend_from_slice(ciphertext.as_ref());
            value.extend_from_slice(&public);
            Agreement {
                value,
                kind: ValueKind::String,
                secret,
            }
        }
        Kex::Group14Sha256 | Kex::Group16Sha512 | Kex::Group18Sha512 => {
            let group = match kex {
                Kex::Group14Sha256 => DhGroup::modp_2048(),
                Kex::Group16Sha512 => DhGroup::modp_4096(),
                _ => DhGroup::modp_8192(),
            };
            let e = positive_mpint(client)?;
            if e.len() > group.prime().len() {
                return Err(TransportError::Crypto);
            }
            let exponent = dh::generate(&group, need, rng)?;
            let raw = dh::agree(&group, &exponent, e)?;
            let secret = encode_mpint_secret(&raw);
            drop(raw);
            let dh::Exponent { public, .. } = exponent;
            Agreement {
                value: public,
                kind: ValueKind::Mpint,
                secret,
            }
        }
        Kex::GroupExchangeSha256 => return Err(TransportError::State),
    })
}

/// The server's X25519 share and the shared key for the client's share,
/// refusing a share that gives an all-zero key (RFC 8731 section 3).
fn x25519(
    client: &[u8],
    rng: &mut ChaCha20Rng,
) -> Result<([u8; 32], Zeroizing<[u8; 32]>), TransportError> {
    let peer: [u8; 32] = client.try_into().map_err(|_| TransportError::Crypto)?;
    let mut bytes = Zeroizing::new([0; 32]);
    rng.fill_bytes(bytes.as_mut());
    let secret = x25519_dalek::StaticSecret::from(*bytes);
    let public = x25519_dalek::PublicKey::from(&secret);
    let shared = secret.diffie_hellman(&x25519_dalek::PublicKey::from(peer));
    if !shared.was_contributory() {
        return Err(TransportError::Crypto);
    }
    Ok((*public.as_bytes(), Zeroizing::new(*shared.as_bytes())))
}

/// The bytes of a fixed group's prime.
fn fixed_group_bytes(kex: Kex) -> usize {
    match kex {
        Kex::Group14Sha256 => 256,
        Kex::Group16Sha512 => 512,
        _ => 1024,
    }
}

/// The three bounds of a KEX_DH_GEX_REQUEST.
fn group_request(payload: &[u8]) -> Result<GroupRequest, TransportError> {
    let mut reader = Reader::new(payload.get(1..).ok_or(Error::Empty)?);
    let request = GroupRequest {
        min: reader.uint32()?,
        preferred: reader.uint32()?,
        max: reader.uint32()?,
    };
    reader.finish()?;
    Ok(request)
}

/// A draw uniform below `count`, by rejection.
fn uniform_below(rng: &mut ChaCha20Rng, count: usize) -> usize {
    let count = count.max(1) as u64;
    let zone = u64::MAX - (u64::MAX % count);
    loop {
        let draw = rng.next_u64();
        if draw < zone {
            return (draw % count) as usize;
        }
    }
}

/// The magnitude of a non-negative mpint as the wire carries it, in its
/// shortest form (RFC 4251 section 5), without its sign byte.
fn positive_mpint(bytes: &[u8]) -> Result<&[u8], TransportError> {
    match bytes {
        [] => Ok(bytes),
        [top, ..] if *top >= 0x80 => Err(TransportError::Crypto),
        [0, rest @ ..] if rest.first().is_none_or(|&b| b < 0x80) => Err(Error::Mpint.into()),
        [0, rest @ ..] => Ok(rest),
        _ => Ok(bytes),
    }
}

/// The length of an unsigned magnitude's mpint body: the bytes, and a
/// sign byte when the top bit is set.
fn mpint_len(magnitude: &[u8]) -> usize {
    let start = magnitude
        .iter()
        .position(|&b| b != 0)
        .unwrap_or(magnitude.len());
    let magnitude = &magnitude[start..];
    magnitude.len() + usize::from(magnitude.first().is_some_and(|&b| b >= 0x80))
}

/// Appends an unsigned magnitude as an mpint.
fn put_mpint(out: &mut Vec<u8>, magnitude: &[u8]) {
    let start = magnitude
        .iter()
        .position(|&b| b != 0)
        .unwrap_or(magnitude.len());
    let magnitude = &magnitude[start..];
    out.extend_from_slice(&(mpint_len(magnitude) as u32).to_be_bytes());
    if magnitude.first().is_some_and(|&b| b >= 0x80) {
        out.push(0);
    }
    out.extend_from_slice(magnitude);
}

fn hash_string(transcript: &mut digest::Context, bytes: &[u8]) {
    transcript.update(&(bytes.len() as u32).to_be_bytes());
    transcript.update(bytes);
}

/// Hashes an unsigned magnitude as an mpint, without making one.
fn hash_mpint(transcript: &mut digest::Context, magnitude: &[u8]) {
    let start = magnitude
        .iter()
        .position(|&b| b != 0)
        .unwrap_or(magnitude.len());
    let magnitude = &magnitude[start..];
    transcript.update(&(mpint_len(magnitude) as u32).to_be_bytes());
    if magnitude.first().is_some_and(|&b| b >= 0x80) {
        transcript.update(&[0]);
    }
    transcript.update(magnitude);
}

/// A shared secret as an mpint with its length, as the exchange hash and
/// the keys take it. SSH reads an X25519 or ECDH result as a
/// network-order unsigned integer too.
fn encode_mpint_secret(raw: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut encoded = Zeroizing::new(Vec::with_capacity(4 + mpint_len(raw)));
    put_mpint(&mut encoded, raw);
    encoded
}

/// The allocation a key of `length` bytes derived with `hash` takes: the
/// whole hash outputs that reach `length`, at least one.
fn derived_len(hash: &'static digest::Algorithm, length: usize) -> usize {
    length.div_ceil(hash.output_len()).max(1) * hash.output_len()
}

/// A key of `length` bytes (RFC 4253 section 7.2), in an allocation of
/// [`derived_len`] bytes.
fn derive_key(
    hash: &'static digest::Algorithm,
    secret: &[u8],
    exchange_hash: &[u8],
    session_id: &[u8],
    letter: u8,
    length: usize,
) -> Zeroizing<Vec<u8>> {
    let mut base = digest::Context::new(hash);
    base.update(secret);
    base.update(exchange_hash);
    let mut first = base.clone();
    first.update(&[letter]);
    first.update(session_id);
    let mut key = Zeroizing::new(Vec::with_capacity(derived_len(hash, length)));
    key.extend_from_slice(first.finish().as_ref());
    while key.len() < length {
        let mut next = base.clone();
        next.update(&key);
        key.extend_from_slice(next.finish().as_ref());
    }
    key.truncate(length);
    key
}

#[cfg(test)]
mod replay;

#[cfg(kani)]
#[path = "../../../../verification/ssh-layer/kani/resources.rs"]
mod resource_proofs;

#[cfg(kani)]
#[path = "../../../../verification/ssh-layer/kani/transport.rs"]
mod transport_proofs;

#[cfg(test)]
mod tests {
    use super::*;

    fn host() -> Arc<HostKeys> {
        Arc::new(HostKeys::from(HostKey::ed25519_from_seed([7; 32]).unwrap()))
    }

    #[test]
    fn identification_start_waits_for_complete_peer_identification() {
        let identification = Identification::new("2.0", "server", None).unwrap();
        let mut transport = Transport::new(host(), identification.clone());
        transport.seed([19; 32]).unwrap();
        let mut output = Vec::new();
        transport.start_identification(&mut output).unwrap();
        assert_eq!(output, identification.to_bytes().unwrap());
        assert!(!transport.is_rekeying());
        output.clear();

        let peer = Identification::new("2.0", "client", None).unwrap();
        let bytes = peer.to_bytes().unwrap();
        // Byte by byte, as a stream hands them over: what the transport
        // takes before the line ends is gone from what it is given next.
        let mut unread = Vec::new();
        for &byte in &bytes[..bytes.len() - 1] {
            unread.push(byte);
            match transport.decode(&unread, false).unwrap() {
                Step::Need => {}
                Step::Skip(taken) => drop(unread.drain(..taken)),
                _ => panic!("an unended identification decoded"),
            }
            assert!(output.is_empty());
        }
        unread.push(bytes[bytes.len() - 1]);
        let Step::Item(event, used) = transport.decode(&unread, false).unwrap() else {
            panic!("complete identification did not decode");
        };
        assert_eq!(used, unread.len());
        assert!(matches!(&event, TransportEvent::Version(id) if id == &peer));
        assert!(transport.handle(event, &mut output).unwrap().is_none());
        let packet = super::super::Packet::parse(&output).unwrap();
        assert_eq!(
            Message::parse(&packet.payload).unwrap(),
            Message::KexInit(transport.proposal().clone())
        );
        assert!(transport.is_rekeying());
    }

    /// A disconnect written straight into the packet carries the payload
    /// the DISCONNECT message itself encodes to, for any reason and any
    /// text up to the limit; past it, nothing is written.
    #[test]
    fn a_disconnect_carries_the_payload_of_its_message() {
        use super::super::{DisconnectReason, MAX_TEXT, Packet};
        let mut rng = ChaCha20Rng::from_seed([23; 32]);
        let identification = Identification::new("2.0", "server", None).unwrap();
        let key = host();
        for _ in 0..64 {
            let mut transport = Transport::new(key.clone(), identification.clone());
            transport.seed([19; 32]).unwrap();
            let mut out = Vec::new();
            transport.start_identification(&mut out).unwrap();
            out.clear();
            let reason = DisconnectReason::from_code(rng.next_u32() % 20);
            let len = match rng.next_u32() % 4 {
                0 => 0,
                1 => MAX_TEXT,
                2 => MAX_TEXT + 1,
                _ => rng.next_u32() as usize % 256,
            };
            let description: String = (0..len)
                .map(|_| char::from(b'a' + (rng.next_u32() % 26) as u8))
                .collect();
            let message = Message::Disconnect {
                reason,
                description: description.clone(),
                language: String::new(),
            };
            let written = transport.disconnect(reason, description.as_bytes(), &mut out);
            match message.to_bytes() {
                Ok(payload) => {
                    written.unwrap();
                    assert_eq!(Packet::parse(&out).unwrap().payload, payload);
                }
                Err(_) => {
                    assert!(written.is_err(), "{len} bytes of text");
                    assert!(out.is_empty(), "a refused disconnect writes nothing");
                }
            }
        }
    }

    /// A transport with both proposals in, the client's naming only
    /// `kex`, and what it has written so far discarded.
    fn negotiated(kex: Kex) -> Transport {
        let mut transport =
            Transport::new(host(), Identification::new("2.0", "server", None).unwrap());
        transport.seed([19; 32]).unwrap();
        let mut out = Vec::new();
        transport.start(&mut out).unwrap();
        let peer = Identification::new("2.0", "client", None).unwrap();
        transport
            .handle(TransportEvent::Version(peer), &mut out)
            .unwrap();
        let mut proposal = transport.proposal().clone();
        proposal.kex_algorithms = vec![kex.name().to_owned()];
        let payload = Message::KexInit(proposal).to_bytes().unwrap();
        transport
            .handle(
                TransportEvent::Packet {
                    sequence: 0,
                    payload,
                },
                &mut out,
            )
            .unwrap();
        transport
    }

    fn gex_request(min: u32, preferred: u32, max: u32) -> Vec<u8> {
        let mut payload = vec![GEX_REQUEST];
        for bound in [min, preferred, max] {
            payload.extend_from_slice(&bound.to_be_bytes());
        }
        payload
    }

    /// A group exchange request no group can meet is refused before
    /// anything is written, as the Noble server closes the connection on
    /// it; a value outside the group then chosen is refused; a share for
    /// another method is refused in a group exchange.
    #[test]
    fn group_exchanges_outside_their_bounds_are_refused() {
        let mut out = Vec::new();
        for (min, preferred, max) in [
            (1024, 1024, 1024),
            (4096, 2048, 8192),
            (9000, 9000, 9000),
            (1024, 1536, 2047),
        ] {
            let mut transport = negotiated(Kex::GroupExchangeSha256);
            let event = TransportEvent::Packet {
                sequence: 1,
                payload: gex_request(min, preferred, max),
            };
            assert_eq!(
                transport.handle(event, &mut out),
                Err(TransportError::Algorithm),
                "{min} {preferred} {max}"
            );
            assert!(out.is_empty());
        }
        for value in [&[1][..], &[0x0f]] {
            let mut transport = negotiated(Kex::GroupExchangeSha256);
            let event = TransportEvent::Packet {
                sequence: 1,
                payload: gex_request(2048, 2048, 2048),
            };
            transport.handle(event, &mut out).unwrap();
            let group = super::super::Packet::parse(&out).unwrap().payload;
            out.clear();
            assert_eq!(group[0], GEX_GROUP);
            let mut payload = vec![GEX_INIT];
            put_string(&mut payload, value);
            let event = TransportEvent::Packet {
                sequence: 2,
                payload,
            };
            let refused = transport.handle(event, &mut out);
            if value == [1] {
                assert_eq!(refused, Err(TransportError::Crypto));
            } else {
                // Four bits set and below the prime: taken.
                assert!(refused.is_ok());
            }
        }
        let mut transport = negotiated(Kex::GroupExchangeSha256);
        let mut payload = vec![KEX_INIT];
        put_string(&mut payload, &[9; 32]);
        let event = TransportEvent::Packet {
            sequence: 1,
            payload,
        };
        assert_eq!(
            transport.handle(event, &mut out),
            Err(TransportError::State)
        );
    }

    /// The mpint helpers agree with the codec's own mpint for any
    /// magnitude, leading zeros and a set top bit included; a negative or
    /// overlong mpint from the wire is refused.
    #[test]
    fn mpints_written_in_place_match_the_codec() {
        use super::super::Mpint;
        let mut rng = ChaCha20Rng::from_seed([29; 32]);
        for _ in 0..256 {
            let len = rng.next_u32() as usize % 40;
            let mut magnitude = vec![0; len];
            rng.fill_bytes(&mut magnitude);
            if len > 2 && rng.next_u32() % 3 == 0 {
                magnitude[0] = 0;
            }
            let mut ours = Vec::new();
            put_mpint(&mut ours, &magnitude);
            let theirs = Mpint::from_unsigned_bytes(&magnitude)
                .unwrap()
                .to_bytes()
                .unwrap();
            assert_eq!(ours, theirs);
            let mut reader = Reader::new(&ours);
            let body = reader.string().unwrap();
            let start = magnitude.iter().position(|&b| b != 0).unwrap_or(len);
            assert_eq!(positive_mpint(body).unwrap(), &magnitude[start..]);
        }
        assert!(positive_mpint(&[0x80]).is_err());
        assert!(positive_mpint(&[0, 0x01]).is_err());
        assert!(positive_mpint(&[0]).is_err());
    }
}
