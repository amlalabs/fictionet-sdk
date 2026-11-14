//! OpenVPN: reading and writing packets, over UDP and TCP, with no I/O.
//!
//! A real client can exchange unwrapped control packets with world code, but
//! cannot establish a VPN because this module provides neither the TLS
//! control session nor packet authentication and encryption.
//!
//! Packet readers and writers handle control and data envelopes, and
//! `codec::Frames<Frame>` decodes TCP framing. There is no cryptography, TLS
//! session, reliable control-channel state machine, VPN server layer, or live
//! tunnel transport.
//!
//! OpenVPN builds a VPN tunnel from two channels. The control channel
//! carries a TLS session in small, numbered, acknowledged packets, and
//! sets up the keys. The data channel carries the tunnel's IP packets,
//! encrypted with those keys. Both travel over UDP or TCP, usually on port
//! 1194. Over TCP each packet has a 2-byte length in front of it. This
//! module follows the packet layout in `doc/protocol` and `ssl_pkt.h` of
//! the OpenVPN source, and the tls-crypt notes in `doc/tls-crypt-v2.txt`.
//!
//! Every packet starts with one byte: the opcode in its top 5 bits and the
//! key ID in its low 3. A control packet then has the sender's session ID,
//! an array of packet IDs it acknowledges (with the peer's session ID if
//! the array is not empty), its own message packet ID, and a piece of the
//! TLS stream. A data packet has a peer ID (in version 2 only) and then its
//! payload, which this module keeps as bytes.
//!
//! There is no cryptography here. A server set up with tls-auth puts an
//! HMAC, a packet ID and a time after the session ID; one set up with
//! tls-crypt puts a packet ID, a time and a tag there, and encrypts the
//! rest. Nothing in the bytes says which is in use, so the caller says
//! with a [`Wrapping`] for [`Packet::parse_with`] and [`Packet::write_with`].
//! The [`Wire`] writers use [`Packet`] for plain control, [`Authenticated`]
//! for tls-auth, and [`Encrypted`] for tls-crypt. The module reads the
//! wrapping's fields as they are. It neither checks the HMAC nor decrypts.
//!
//! Nothing here reads a socket. A world that plays an OpenVPN server pushes
//! TCP bytes through [`Stream<codec::Frames<Frame>>`](fictionet::stdlib::codec::Stream), or takes each
//! UDP datagram whole, reads it with [`Packet::parse_with`], and writes
//! the reply's bytes back. What the TLS session says, and what the tunnel
//! carries, is up to world code.
//!
//! A tls-crypt packet must have room in its ciphertext for the
//! fields encrypted there, and a tls-crypt-v2 packet must end with a
//! wrapped client key whose length field fits. The readers check layout
//! only. OpenVPN also drops a packet whose session ID is all zeros, and a
//! hard reset from a new client whose key ID is not 0. Those depend on the
//! session, so they are left to world code.
//!
//! A writer returns an [`Error`] for a value its reader would not
//! give back as it is: a key ID or peer ID too large for its bits, too
//! many acknowledgements, a packet over [`MAX_PACKET`], and so on. What a
//! writer writes, the reader reads back as the same value.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::protocols::openvpn::{Ack, Control, ControlBody, ControlKind, Frame, Packet, Wrapping};
//!
//! use fictionet::stdlib::codec::{Stream, Wire};
//! let mut stream = Stream::new(Frames::<Frame>::new());
//! // A client's P_CONTROL_HARD_RESET_CLIENT_V2 over TCP: length 14,
//! // opcode 7 and key 0, session ID 1..8, no acks, message packet ID 0.
//! assert_eq!(stream.push(&[0, 14, 0x38, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0]), 16);
//! let bytes = stream.next().unwrap().unwrap().0;
//! let packet = Packet::parse_with(&bytes, Wrapping::None).unwrap();
//! let Packet::Control { kind: ControlKind::HardResetClientV2, key_id: 0, body: ControlBody::Plain(hello) } = packet
//! else {
//!     panic!("not a client hard reset");
//! };
//! assert_eq!(hello.session_id, [1, 2, 3, 4, 5, 6, 7, 8]);
//!
//! // The server answers with its own session ID and acknowledges message 0.
//! let reply = Packet::Control {
//!     kind: ControlKind::HardResetServerV2,
//!     key_id: 0,
//!     body: ControlBody::Plain(Control {
//!         session_id: [9; 8],
//!         tls_auth: None,
//!         ack: Some(Ack { ids: vec![hello.message_id], remote_session_id: hello.session_id }),
//!         message_id: 0,
//!         payload: Vec::new(),
//!     }),
//! };
//! // Use the connection's runtime wrapping for both reading and writing.
//! let wrapping = Wrapping::None;
//! let mut payload = Vec::new();
//! reply.write_with(wrapping, &mut payload).unwrap();
//! let wire = Frame(payload).to_bytes().unwrap();
//! assert_eq!(wire[..3], [0, 26, 0x40]);
//! assert_eq!(Packet::parse_with(&wire[2..], wrapping), Ok(reply));
//! ```

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::codec::{Decode, Reader, Step, Truncated, Wire};

/// The port OpenVPN servers listen on, over UDP and over TCP.
pub const PORT: u16 = 1194;
/// The longest packet, without the TCP length prefix. It is the most the
/// 2-byte prefix can say.
pub const MAX_PACKET: usize = 65535;
/// The length of the TCP length prefix.
pub const LENGTH_PREFIX_LEN: usize = 2;
/// The longest packet with its TCP length prefix.
pub const MAX_TCP_FRAME: usize = LENGTH_PREFIX_LEN + MAX_PACKET;
/// The length of a session ID.
pub const SESSION_ID_LEN: usize = 8;
/// The most packet IDs one control packet may acknowledge
/// (`RELIABLE_ACK_SIZE` in the OpenVPN source).
pub const MAX_ACKS: usize = 8;
/// The longest tls-auth HMAC a [`Wrapping`] may name: an HMAC-SHA512.
pub const MAX_HMAC_LEN: usize = 64;
/// The length of the tls-crypt tag, an HMAC-SHA256.
pub const TLS_CRYPT_TAG_LEN: usize = 32;
/// The shortest tls-crypt-v2 wrapped client key: its 32-byte tag, the
/// 256-byte client key and its 2-byte length (`tls_crypt.h`).
pub const MIN_WRAPPED_KEY_LEN: usize = TLS_CRYPT_TAG_LEN + 256 + 2;
/// The longest tls-crypt-v2 wrapped client key
/// (`TLS_CRYPT_V2_MAX_WKC_LEN` in the OpenVPN source).
pub const MAX_WRAPPED_KEY_LEN: usize = 1024;
/// The highest key ID: it has 3 bits.
pub const MAX_KEY_ID: u8 = 7;
/// The highest peer ID: it has 24 bits.
pub const MAX_PEER_ID: u32 = 0x00ff_ffff;
/// The peer ID a client sends before the server has given it one.
pub const NO_PEER_ID: u32 = MAX_PEER_ID;

/// Opcodes, the top 5 bits of a packet's first byte.
pub mod opcode {
    /// Client hard reset using key method 1.
    pub const P_CONTROL_HARD_RESET_CLIENT_V1: u8 = 1;
    /// Server hard reset using key method 1.
    pub const P_CONTROL_HARD_RESET_SERVER_V1: u8 = 2;
    /// Renegotiate keys within a session.
    pub const P_CONTROL_SOFT_RESET_V1: u8 = 3;
    /// A numbered control-channel payload.
    pub const P_CONTROL_V1: u8 = 4;
    /// Acknowledgements without a message ID.
    pub const P_ACK_V1: u8 = 5;
    /// Encrypted data without a peer ID.
    pub const P_DATA_V1: u8 = 6;
    /// Client hard reset using key method 2.
    pub const P_CONTROL_HARD_RESET_CLIENT_V2: u8 = 7;
    /// Server hard reset using key method 2.
    pub const P_CONTROL_HARD_RESET_SERVER_V2: u8 = 8;
    /// Encrypted data with a 24-bit peer ID.
    pub const P_DATA_V2: u8 = 9;
    /// Client hard reset with a tls-crypt-v2 wrapped key.
    pub const P_CONTROL_HARD_RESET_CLIENT_V3: u8 = 10;
    /// Control payload carrying a tls-crypt-v2 wrapped key.
    pub const P_CONTROL_WKC_V1: u8 = 11;
}

/// A session ID: 8 bytes each side picks at random when a session starts.
pub type SessionId = [u8; SESSION_ID_LEN];

/// The kinds of control channel packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ControlKind {
    /// A client starts a session with key method 1. OpenVPN 2.5 and later
    /// no longer support key method 1 and drop this opcode.
    HardResetClientV1,
    /// A server answers a version 1 hard reset. OpenVPN 2.5 and later drop
    /// this opcode too.
    HardResetServerV1,
    /// Either side starts a new key, keeping the session.
    SoftResetV1,
    /// A piece of the TLS stream.
    ControlV1,
    /// Only acknowledgements: no message packet ID. OpenVPN ignores any
    /// bytes after the acknowledgements.
    AckV1,
    /// A client starts a session.
    HardResetClientV2,
    /// A server answers a version 2 hard reset.
    HardResetServerV2,
    /// A client starts a session with tls-crypt-v2. Its wrapped client key
    /// follows the tls-crypt ciphertext.
    HardResetClientV3,
    /// A control packet that also carries the tls-crypt-v2 wrapped client
    /// key.
    ControlWkcV1,
}

impl ControlKind {
    /// Every kind, in opcode order.
    pub const ALL: [ControlKind; 9] = [
        ControlKind::HardResetClientV1,
        ControlKind::HardResetServerV1,
        ControlKind::SoftResetV1,
        ControlKind::ControlV1,
        ControlKind::AckV1,
        ControlKind::HardResetClientV2,
        ControlKind::HardResetServerV2,
        ControlKind::HardResetClientV3,
        ControlKind::ControlWkcV1,
    ];

    /// The kind's opcode.
    pub fn opcode(self) -> u8 {
        match self {
            ControlKind::HardResetClientV1 => opcode::P_CONTROL_HARD_RESET_CLIENT_V1,
            ControlKind::HardResetServerV1 => opcode::P_CONTROL_HARD_RESET_SERVER_V1,
            ControlKind::SoftResetV1 => opcode::P_CONTROL_SOFT_RESET_V1,
            ControlKind::ControlV1 => opcode::P_CONTROL_V1,
            ControlKind::AckV1 => opcode::P_ACK_V1,
            ControlKind::HardResetClientV2 => opcode::P_CONTROL_HARD_RESET_CLIENT_V2,
            ControlKind::HardResetServerV2 => opcode::P_CONTROL_HARD_RESET_SERVER_V2,
            ControlKind::HardResetClientV3 => opcode::P_CONTROL_HARD_RESET_CLIENT_V3,
            ControlKind::ControlWkcV1 => opcode::P_CONTROL_WKC_V1,
        }
    }

    /// The kind an opcode names, or `None` if it names a data packet or
    /// none at all.
    pub fn from_opcode(op: u8) -> Option<ControlKind> {
        ControlKind::ALL.into_iter().find(|k| k.opcode() == op)
    }

    /// Whether packets of this kind end with a tls-crypt-v2 wrapped client
    /// key: [`ControlKind::HardResetClientV3`] and
    /// [`ControlKind::ControlWkcV1`]. They are only sent with tls-crypt-v2,
    /// so they are read only with [`Wrapping::TlsCrypt`].
    pub fn carries_wrapped_key(self) -> bool {
        matches!(
            self,
            ControlKind::HardResetClientV3 | ControlKind::ControlWkcV1
        )
    }

    /// The fewest bytes the encrypted part of a tls-crypt packet of this
    /// kind can have. Encryption keeps the length, and the plaintext holds
    /// at least the acknowledgement count, plus the message packet ID for
    /// every kind but [`ControlKind::AckV1`].
    pub fn min_tls_crypt_body(self) -> usize {
        if self == ControlKind::AckV1 { 1 } else { 5 }
    }
}

/// How control packets are wrapped. Nothing in a packet says, so the
/// caller passes what the server is set up with. Data packets ignore it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Wrapping {
    /// No wrapping: the reliability fields follow the session ID.
    None,
    /// tls-auth: an HMAC of `hmac_len` bytes, a packet ID and a time
    /// follow the session ID. `hmac_len` is 20 for SHA1, the default.
    TlsAuth {
        /// The HMAC's length in bytes, at most [`MAX_HMAC_LEN`].
        hmac_len: usize,
    },
    /// tls-crypt or tls-crypt-v2: a packet ID, a time and a 32-byte tag
    /// follow the session ID, and the rest is encrypted.
    TlsCrypt,
}

/// The tls-auth fields of a control packet, as read. The HMAC is not
/// checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsAuth {
    /// The HMAC over the rest of the packet, at most [`MAX_HMAC_LEN`]
    /// bytes.
    pub hmac: Vec<u8>,
    /// The replay protection packet ID.
    pub packet_id: u32,
    /// The replay protection time, in seconds since 1970.
    pub net_time: u32,
}

/// The acknowledgements in a control packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ack {
    /// The message packet IDs acknowledged: 1 to [`MAX_ACKS`] of them. A
    /// packet with no acknowledgements has no `Ack`.
    pub ids: Vec<u32>,
    /// The session ID of the peer whose packets are acknowledged.
    pub remote_session_id: SessionId,
}

/// A control packet without tls-crypt: its fields can all be read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Control {
    /// The sender's session ID.
    pub session_id: SessionId,
    /// The tls-auth fields, read when the [`Wrapping`] was
    /// [`Wrapping::TlsAuth`]. A writer writes them when they are here.
    pub tls_auth: Option<TlsAuth>,
    /// The acknowledgements, if any.
    pub ack: Option<Ack>,
    /// The packet's own message packet ID. A [`ControlKind::AckV1`]
    /// packet has none: a reader returns 0, and a writer refuses any
    /// other value.
    pub message_id: u32,
    /// A piece of the TLS stream. In a [`ControlKind::AckV1`] packet it is
    /// whatever bytes follow the acknowledgements, which OpenVPN sends
    /// none of and ignores. They are kept so the packet writes back the
    /// same.
    pub payload: Vec<u8>,
}

/// A control packet wrapped with tls-crypt. Only the header can be read.
/// The acknowledgements, message packet ID and payload are in the
/// ciphertext, which is not decrypted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsCrypt {
    /// The sender's session ID.
    pub session_id: SessionId,
    /// The replay protection packet ID.
    pub packet_id: u32,
    /// The replay protection time, in seconds since 1970.
    pub net_time: u32,
    /// The authentication tag over the header and the plaintext.
    pub tag: [u8; TLS_CRYPT_TAG_LEN],
    /// Everything after the tag. For [`ControlKind::HardResetClientV3`]
    /// and [`ControlKind::ControlWkcV1`] it ends with the wrapped client
    /// key, which [`TlsCrypt::split_wrapped_key`] finds. The encrypted part
    /// has at least [`ControlKind::min_tls_crypt_body`] bytes.
    pub ciphertext: Vec<u8>,
}

impl TlsCrypt {
    /// For a [`ControlKind::HardResetClientV3`] or
    /// [`ControlKind::ControlWkcV1`] packet, splits the ciphertext into
    /// the encrypted control packet and the wrapped client key. The key
    /// ends with its own length in 2 bytes, which counts the whole key,
    /// [`MIN_WRAPPED_KEY_LEN`] to [`MAX_WRAPPED_KEY_LEN`]. It returns
    /// `None` if the ciphertext does not end with such a key.
    pub fn split_wrapped_key(&self) -> Option<(&[u8], &[u8])> {
        let len = wrapped_key_len(&self.ciphertext).ok()?;
        Some(self.ciphertext.split_at(self.ciphertext.len() - len))
    }
}

/// The length the last 2 bytes of `ct` give its wrapped client key, if it
/// is in range and fits in `ct`.
fn wrapped_key_len(ct: &[u8]) -> Result<usize, Error> {
    let [.., hi, lo] = *ct else {
        return Err(Error::Truncated);
    };
    let field = u16::from_be_bytes([hi, lo]);
    let len = usize::from(field);
    if !(MIN_WRAPPED_KEY_LEN..=MAX_WRAPPED_KEY_LEN).contains(&len) {
        return Err(Error::WrappedKeyLen(field));
    }
    if len > ct.len() {
        return Err(Error::Truncated);
    }
    Ok(len)
}

/// Checks that a tls-crypt ciphertext has room for what a packet of
/// `kind` encrypts, and the wrapped client key if the kind has one.
fn check_tls_crypt(kind: ControlKind, ct: &[u8]) -> Result<(), Error> {
    let body = if kind.carries_wrapped_key() {
        ct.len() - wrapped_key_len(ct)?
    } else {
        ct.len()
    };
    if body < kind.min_tls_crypt_body() {
        return Err(Error::Truncated);
    }
    Ok(())
}

/// The body of a control packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ControlBody {
    /// Read with [`Wrapping::None`] or [`Wrapping::TlsAuth`].
    Plain(Control),
    /// Read with [`Wrapping::TlsCrypt`].
    TlsCrypt(TlsCrypt),
}

impl ControlBody {
    /// The sender's session ID.
    pub fn session_id(&self) -> SessionId {
        match self {
            ControlBody::Plain(c) => c.session_id,
            ControlBody::TlsCrypt(c) => c.session_id,
        }
    }
}

/// One OpenVPN packet. The wire implementation uses unwrapped control fields.
/// Use [`Authenticated`] or [`Encrypted`] for protected control packets,
/// or [`Packet::parse_with`] and [`Packet::write_with`] for runtime wrapping.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Packet {
    /// A control channel packet.
    Control {
        /// Which control packet it is.
        kind: ControlKind,
        /// The key ID, 0 to [`MAX_KEY_ID`]. A writer refuses a larger value.
        key_id: u8,
        /// The packet's fields.
        body: ControlBody,
    },
    /// A P_DATA_V1 packet.
    DataV1 {
        /// The key ID, 0 to [`MAX_KEY_ID`]. A writer refuses a larger value.
        key_id: u8,
        /// The encrypted tunnel packet, as bytes.
        payload: Vec<u8>,
    },
    /// A P_DATA_V2 packet.
    DataV2 {
        /// The key ID, 0 to [`MAX_KEY_ID`]. A writer refuses a larger value.
        key_id: u8,
        /// The peer ID the server gave this client, 0 to [`MAX_PEER_ID`],
        /// or [`NO_PEER_ID`]. A writer refuses a larger value.
        peer_id: u32,
        /// The encrypted tunnel packet, as bytes.
        payload: Vec<u8>,
    },
}

/// Why bytes are not an OpenVPN packet or TCP envelope, or why a value
/// cannot be written as it stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// There were no bytes.
    Empty,
    /// The packet was longer than [`MAX_PACKET`].
    TooLong(usize),
    /// The opcode is not one OpenVPN defines.
    Opcode(u8),
    /// The packet ended before a field it must have, or the input ended
    /// before a complete TCP envelope.
    Truncated,
    /// The acknowledgement count was above [`MAX_ACKS`].
    TooManyAcks(u8),
    /// The [`Wrapping`] named an HMAC longer than [`MAX_HMAC_LEN`].
    HmacLen(usize),
    /// A tls-crypt-v2 packet was read with a [`Wrapping`] other than
    /// [`Wrapping::TlsCrypt`].
    NeedsTlsCrypt(ControlKind),
    /// A tls-crypt-v2 wrapped client key gave a length outside
    /// [`MIN_WRAPPED_KEY_LEN`] to [`MAX_WRAPPED_KEY_LEN`].
    WrappedKeyLen(u16),
    /// A TCP envelope's length prefix was zero.
    ZeroLength,
    /// A TCP envelope declared a packet over the framer's payload limit.
    OverLimit {
        /// The declared payload length.
        length: usize,
        /// The maximum accepted payload length.
        limit: usize,
    },
    /// Bytes follow the first TCP envelope.
    Trailing,
    /// A field, wrapping, or packet length cannot be represented without change.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Empty => write!(f, "empty packet"),
    Error::TooLong(n) => write!(f, "packet of {n} bytes, over {MAX_PACKET}"),
    Error::Opcode(op) => write!(f, "unknown opcode {op}"),
    Error::Truncated => write!(f, "packet ends inside a field"),
    Error::TooManyAcks(n) => write!(f, "{n} acknowledgements, over {MAX_ACKS}"),
    Error::HmacLen(n) => write!(f, "tls-auth HMAC of {n} bytes, over {MAX_HMAC_LEN}"),
    Error::NeedsTlsCrypt(kind) => write!(f, "{kind:?} needs tls-crypt-v2"),
    Error::WrappedKeyLen(n) => {
        write!(
            f,
            "wrapped client key of {n} bytes, outside {MIN_WRAPPED_KEY_LEN} to {MAX_WRAPPED_KEY_LEN}"
        )
    }
    Error::ZeroLength => f.write_str("OpenVPN TCP frame has zero length"),
    Error::OverLimit { length, limit } => {
        write!(f, "OpenVPN packet of {length} bytes, over {limit}")
    }
    Error::Trailing => f.write_str("bytes follow the OpenVPN TCP envelope"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

/// The opcode and key ID packed in a packet's first byte.
pub fn split_first_byte(b: u8) -> (u8, u8) {
    (b >> 3, b & MAX_KEY_ID)
}

/// Packs a checked opcode and key ID.
fn first_byte(opcode: u8, key_id: u8) -> u8 {
    opcode << 3 | key_id
}

impl Packet {
    /// Reads one whole datagram or frame payload with explicit control wrapping.
    /// Refuses invalid fields, short input, and packets over [`MAX_PACKET`].
    pub fn parse_with(b: &[u8], wrapping: Wrapping) -> Result<Packet, Error> {
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong(b.len()));
        }
        let mut r = Reader::new(b);
        let (op, key_id) = split_first_byte(r.u8().map_err(|_| Error::Empty)?);
        match op {
            opcode::P_DATA_V1 => {
                return Ok(Packet::DataV1 {
                    key_id,
                    payload: r.rest().to_vec(),
                });
            }
            opcode::P_DATA_V2 => {
                let p = r.take(3)?;
                let peer_id = u32::from_be_bytes([0, p[0], p[1], p[2]]);
                return Ok(Packet::DataV2 {
                    key_id,
                    peer_id,
                    payload: r.rest().to_vec(),
                });
            }
            _ => {}
        }
        let kind = ControlKind::from_opcode(op).ok_or(Error::Opcode(op))?;
        // A wrapping no packet can have is the caller's mistake, whatever
        // the bytes hold.
        if let Wrapping::TlsAuth { hmac_len } = wrapping
            && hmac_len > MAX_HMAC_LEN
        {
            return Err(Error::HmacLen(hmac_len));
        }
        if kind.carries_wrapped_key() && wrapping != Wrapping::TlsCrypt {
            return Err(Error::NeedsTlsCrypt(kind));
        }
        let session_id = r.array::<SESSION_ID_LEN>()?;
        let tls_auth = match wrapping {
            Wrapping::None => None,
            Wrapping::TlsAuth { hmac_len } => {
                let hmac = r.take(hmac_len)?.to_vec();
                Some(TlsAuth {
                    hmac,
                    packet_id: r.u32_be()?,
                    net_time: r.u32_be()?,
                })
            }
            Wrapping::TlsCrypt => {
                let packet_id = r.u32_be()?;
                let net_time = r.u32_be()?;
                let mut tag = [0; TLS_CRYPT_TAG_LEN];
                tag.copy_from_slice(r.take(TLS_CRYPT_TAG_LEN)?);
                let ciphertext = r.rest();
                check_tls_crypt(kind, ciphertext)?;
                let body = TlsCrypt {
                    session_id,
                    packet_id,
                    net_time,
                    tag,
                    ciphertext: ciphertext.to_vec(),
                };
                return Ok(Packet::Control {
                    kind,
                    key_id,
                    body: ControlBody::TlsCrypt(body),
                });
            }
        };
        let count = r.u8()?;
        if usize::from(count) > MAX_ACKS {
            return Err(Error::TooManyAcks(count));
        }
        let ack = if count == 0 {
            None
        } else {
            let mut ids = Vec::with_capacity(usize::from(count));
            for _ in 0..count {
                ids.push(r.u32_be()?);
            }
            Some(Ack {
                ids,
                remote_session_id: r.array::<SESSION_ID_LEN>()?,
            })
        };
        // OpenVPN reads no message ID from P_ACK_V1 and ignores the rest.
        let message_id = if kind == ControlKind::AckV1 {
            0
        } else {
            r.u32_be()?
        };
        let payload = r.rest().to_vec();
        let body = Control {
            session_id,
            tls_auth,
            ack,
            message_id,
            payload,
        };
        Ok(Packet::Control {
            kind,
            key_id,
            body: ControlBody::Plain(body),
        })
    }

    /// Appends one datagram or frame payload with explicit control wrapping.
    /// Control packets must match `wrapping`, including the HMAC length.
    /// Data packets ignore it, even if its HMAC length is out of range.
    /// Returns [`Error::Unwritable`] for incompatible wrapping, invalid fields,
    /// or a packet over [`MAX_PACKET`]. On error, `out` is unchanged.
    /// For TCP, place the written bytes in a [`Frame`] to add the length prefix.
    pub fn write_with(&self, wrapping: Wrapping, out: &mut Vec<u8>) -> Result<(), Error> {
        if matches!(self, Packet::Control { .. }) && self.wrapping() != wrapping {
            return Err(Error::Unwritable);
        }
        let bytes = self.encode()?;
        out.try_reserve_exact(bytes.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&bytes);
        Ok(())
    }

    /// The packet's opcode.
    pub fn opcode(&self) -> u8 {
        match self {
            Packet::Control { kind, .. } => kind.opcode(),
            Packet::DataV1 { .. } => opcode::P_DATA_V1,
            Packet::DataV2 { .. } => opcode::P_DATA_V2,
        }
    }

    /// The sender's session ID, for a control packet. Data packets carry
    /// none.
    pub fn session_id(&self) -> Option<SessionId> {
        match self {
            Packet::Control { body, .. } => Some(body.session_id()),
            Packet::DataV1 { .. } | Packet::DataV2 { .. } => None,
        }
    }

    /// The packet's key ID.
    pub fn key_id(&self) -> u8 {
        match self {
            Packet::Control { key_id, .. }
            | Packet::DataV1 { key_id, .. }
            | Packet::DataV2 { key_id, .. } => *key_id,
        }
    }

    /// The [`Wrapping`] that reads this packet's bytes back. Data packets
    /// give [`Wrapping::None`], since they ignore it.
    pub fn wrapping(&self) -> Wrapping {
        match self {
            Packet::Control {
                body: ControlBody::TlsCrypt(_),
                ..
            } => Wrapping::TlsCrypt,
            Packet::Control {
                body:
                    ControlBody::Plain(Control {
                        tls_auth: Some(a), ..
                    }),
                ..
            } => Wrapping::TlsAuth {
                hmac_len: a.hmac.len(),
            },
            _ => Wrapping::None,
        }
    }

    /// The packet's bytes, without a TCP length prefix. It returns an
    /// [`Error`] for a packet [`Packet::parse_with`] would not read back
    /// as the same value.
    fn encode(&self) -> Result<Vec<u8>, Error> {
        let key_id = self.key_id();
        if key_id > MAX_KEY_ID {
            return Err(Error::Unwritable);
        }
        let mut out = vec![first_byte(self.opcode(), key_id)];
        let payload: &[u8] = match self {
            Packet::DataV1 { payload, .. } => payload,
            Packet::DataV2 {
                peer_id, payload, ..
            } => {
                if *peer_id > MAX_PEER_ID {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(&peer_id.to_be_bytes()[1..]);
                payload
            }
            Packet::Control {
                kind,
                body: ControlBody::TlsCrypt(c),
                ..
            } => {
                check_tls_crypt(*kind, &c.ciphertext).map_err(|_| Error::Unwritable)?;
                out.extend_from_slice(&c.session_id);
                out.extend_from_slice(&c.packet_id.to_be_bytes());
                out.extend_from_slice(&c.net_time.to_be_bytes());
                out.extend_from_slice(&c.tag);
                &c.ciphertext
            }
            Packet::Control {
                kind,
                body: ControlBody::Plain(c),
                ..
            } => {
                if kind.carries_wrapped_key() {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(&c.session_id);
                if let Some(a) = &c.tls_auth {
                    if a.hmac.len() > MAX_HMAC_LEN {
                        return Err(Error::Unwritable);
                    }
                    out.extend_from_slice(&a.hmac);
                    out.extend_from_slice(&a.packet_id.to_be_bytes());
                    out.extend_from_slice(&a.net_time.to_be_bytes());
                }
                match &c.ack {
                    Some(a) => {
                        if a.ids.is_empty() {
                            return Err(Error::Unwritable);
                        }
                        let Ok(count) = u8::try_from(a.ids.len()) else {
                            return Err(Error::Unwritable);
                        };
                        if usize::from(count) > MAX_ACKS {
                            return Err(Error::Unwritable);
                        }
                        out.push(count);
                        for id in &a.ids {
                            out.extend_from_slice(&id.to_be_bytes());
                        }
                        out.extend_from_slice(&a.remote_session_id);
                    }
                    None => out.push(0),
                }
                if *kind == ControlKind::AckV1 {
                    if c.message_id != 0 {
                        return Err(Error::Unwritable);
                    }
                } else {
                    out.extend_from_slice(&c.message_id.to_be_bytes());
                }
                &c.payload
            }
        };
        let len = out.len().saturating_add(payload.len());
        if len > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(payload);
        Ok(out)
    }
}

/// Finds the packet at the start of a TCP stream `b`. It returns
/// `Ok(None)` if `b` holds only part of one, and otherwise the packet's
/// bytes, without the prefix, and how many bytes of `b` it took.
fn split_tcp(b: &[u8]) -> Result<Option<(&[u8], usize)>, Error> {
    if b.len() < LENGTH_PREFIX_LEN {
        return Ok(None);
    }
    let len = usize::from(u16::from_be_bytes([b[0], b[1]]));
    if len == 0 {
        return Err(Error::ZeroLength);
    }
    let end = LENGTH_PREFIX_LEN + len;
    match b.get(LENGTH_PREFIX_LEN..end) {
        Some(packet) => Ok(Some((packet, end))),
        None => Ok(None),
    }
}

/// A TCP envelope containing one OpenVPN packet, without its length prefix.
///
/// [`Wire`] reads and writes the two-byte prefix and 1 to [`MAX_PACKET`]
/// payload bytes. The payload is opaque. Parse it with [`Packet::parse_with`]
/// and an explicit [`Wrapping`]; that context cannot be inferred from bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(
    /// The packet bytes, excluding the TCP length prefix.
    pub Vec<u8>,
);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one envelope. Refuses zero length, truncation, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Frames::<Frame>::new().decode(bytes, true)? {
            Step::Item(frame, used) if used == bytes.len() => Ok(frame),
            Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Truncated),
        }
    }

    /// Appends one envelope. Refuses empty payloads and lengths over [`MAX_PACKET`].
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let length = u16::try_from(self.0.len()).map_err(|_| Error::Unwritable)?;
        if length == 0 {
            return Err(Error::Unwritable);
        }
        out.try_reserve_exact(2 + self.0.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&length.to_be_bytes());
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

/// A packet using tls-auth with a fixed HMAC length.
/// The HMAC is carried as bytes and is not verified.
/// Control packets require a matching HMAC length from 0 through [`MAX_HMAC_LEN`].
/// Select the wire type for the connection's configured length.
/// For a runtime length, use [`Packet::write_with`] and [`Packet::parse_with`]
/// with [`Wrapping::TlsAuth`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Authenticated<const HMAC_LEN: usize>(
    /// The packet whose control fields use this HMAC length.
    pub Packet,
);

/// A packet using tls-crypt. The ciphertext and tag are not verified.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Encrypted(
    /// The packet whose control fields use tls-crypt.
    pub Packet,
);

macro_rules! packet_wire {
    ($ty:ty, $wrapping:expr, $wrap:expr, |$packet:ident| $get:expr $(, $n:ident)?) => {
        impl $(<const $n: usize>)? Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            /// Reads one datagram with this type's wrapping. Refuses short input,
            /// invalid fields, and packets over [`MAX_PACKET`].
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                Packet::parse_with(bytes, $wrapping).map($wrap)
            }

            /// Appends one datagram. Refuses incompatible wrapping, invalid IDs,
            /// acknowledgements, ciphertext layout, or a length over [`MAX_PACKET`].
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let $packet = self;
                ($get).write_with($wrapping, out)
            }
        }
    };
}
packet_wire!(Packet, Wrapping::None, |p| p, |p| p);
packet_wire!(
    Authenticated<N>,
    Wrapping::TlsAuth { hmac_len: N },
    Self,
    |p| &p.0,
    N
);
packet_wire!(Encrypted, Wrapping::TlsCrypt, Self, |p| &p.0);

impl Frame {
    /// Places a packet in a TCP envelope. Refuses any value its writer refuses.
    pub fn from_packet<P: Wire<WriteError = Error>>(packet: &P) -> Result<Self, Error> {
        let bytes = packet.to_bytes()?;
        if bytes.is_empty() || bytes.len() > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        Ok(Self(bytes))
    }
}

fictionet::prefixed! {
    /// Reads OpenVPN TCP envelopes without retaining input.
    ///
    /// Capacity is the payload limit plus [`LENGTH_PREFIX_LEN`]. An oversized
    /// packet is refused from its prefix. Partial envelopes return [`Step::Need`],
    /// including at EOF, so [`fictionet::stdlib::codec::Stream`] reports truncation.
    /// Map each frame through [`Packet::parse_with`] with the connection's wrapping
    /// to receive packet errors as items while framing continues.
    Frame => (Frame, Error, usize);
    name = "OpenVPN/TCP";
    default { MAX_PACKET }
    normalize(limit) { limit.min(MAX_PACKET) }
    capacity(limit) { let limit = *limit;
        LENGTH_PREFIX_LEN.saturating_add(limit) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        if let Some(&[hi, lo]) = input.get(..LENGTH_PREFIX_LEN) {
            let length = usize::from(u16::from_be_bytes([hi, lo]));
            if length > limit {
                return Err(Error::OverLimit { length, limit });
            }
        }
        Ok(split_tcp(input)?.map(|(packet, used)| (Frame(packet.to_vec()), used)))
    }
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

