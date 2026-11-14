//! DTLS: reading and writing Datagram TLS records and handshake messages,
//! with no I/O and no cryptography.
//!
//! A real client can exchange a plaintext ClientHello and DTLS 1.2 cookies
//! with world code, but this module cannot complete key exchange or protect
//! later records.
//!
//! DTLS is TLS for datagrams. It secures CoAP on UDP port 5684, WebRTC
//! data channels, and VPNs that run over UDP port 443. Each UDP datagram
//! holds one or more records. This module follows RFC 6347 (DTLS 1.2) and
//! RFC 9147 (DTLS 1.3), and reads the connection ID record of RFC 9146.
//!
//! Records come with one of two headers. The 13-byte header of DTLS 1.0
//! and 1.2 ([`PlainRecord`]) carries a content type, a version, a 16-bit
//! epoch and a 48-bit sequence number. DTLS 1.3 also uses it for records
//! that are not protected, such as the first ClientHello. DTLS 1.3
//! protects every other record behind the unified header
//! ([`UnifiedRecord`]): one byte of flags, then an optional connection ID,
//! an 8-bit or 16-bit sequence number and an optional length. The first
//! byte tells the two apart.
//!
//! Handshake messages travel in records of type handshake, each behind a
//! 12-byte header that adds a message sequence number and a fragment
//! offset and length to the TLS header. A message bigger than a datagram is
//! split into [`Fragment`]s, which can arrive out of order, twice, or
//! overlapping. A [`Reassembler`] puts them back together into whole
//! [`Handshake`] messages and gives them out in order. [`Body`] reads the
//! messages that start a connection: [`ClientHello`], [`ServerHello`] and
//! the DTLS 1.2 cookie exchange's [`HelloVerifyRequest`]. Extensions stay
//! as numbered bytes ([`Extension`]).
//!
//! Nothing here reads a socket or decrypts anything. A world that plays a
//! DTLS server takes each datagram it receives, reads it with
//! [`Datagram::read`] and its negotiated CID length, passes handshake
//! fragments to a [`Reassembler`] and
//! decides what to answer. Protected records keep their bytes as they
//! came; keys and ciphers are up to world code.
//!
//! Every reader checks lengths and ranges, because the agent can send any
//! bytes it likes. Writers refuse values that would change. The bytes they write
//! always read back.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::dtls::{
//!     Body, ClientHello, ContentType, Fragment, Handshake, HelloVerifyRequest, PlainRecord, Reassembler, Record,
//!     handshake_type, Datagram, Fragments, version,
//! };
//!
//! // A client's first ClientHello, with no cookie yet.
//! let hello = ClientHello {
//!     version: version::DTLS_1_2,
//!     random: [1; 32],
//!     session_id: vec![],
//!     cookie: vec![],
//!     cipher_suites: vec![0xc02b],
//!     compression_methods: vec![0],
//!     extensions: None,
//! };
//! let message = Handshake { msg_type: handshake_type::CLIENT_HELLO, message_seq: 0, body: hello.to_bytes().unwrap() };
//! let record = PlainRecord {
//!     content_type: ContentType::HANDSHAKE,
//!     version: version::DTLS_1_0,
//!     epoch: 0,
//!     sequence: 0,
//!     connection_id: vec![],
//!     fragment: message.to_bytes().unwrap(),
//! };
//! let datagram = Record::Plain(record).datagram(0).unwrap().to_bytes().unwrap();
//! // A 13-byte record header, a 12-byte handshake header, a 42-byte body.
//! assert_eq!(datagram.len(), 13 + 12 + 42);
//!
//! // The server reads the datagram and puts the message back together.
//! let records = Datagram::read(&datagram, 0).unwrap();
//! let Record::Plain(record) = &records[0] else { panic!("a plain record") };
//! assert_eq!(record.content_type, ContentType::HANDSHAKE);
//! let mut reassembler = Reassembler::new();
//! for fragment in Fragments::parse(&record.fragment).unwrap().0 {
//!     reassembler.add(&fragment).unwrap();
//! }
//! let got = reassembler.next_message().unwrap();
//! let Ok(Body::ClientHello(read)) = got.parse_body() else { panic!("a ClientHello") };
//! assert_eq!(read, hello);
//!
//! // It has no cookie, so the server asks for one.
//! let ask = HelloVerifyRequest { version: version::DTLS_1_0, cookie: vec![0xaa; 16] };
//! let reply = Handshake { msg_type: handshake_type::HELLO_VERIFY_REQUEST, message_seq: 0, body: ask.to_bytes().unwrap() };
//! let Ok(Body::HelloVerifyRequest(back)) = reply.parse_body() else { panic!("a HelloVerifyRequest") };
//! assert_eq!(back.cookie, [0xaa; 16]);
//! ```

use fictionet::stdlib::codec::{Reader, Truncated};

use fictionet::stdlib::codec::Wire;

/// The UDP port CoAP over DTLS listens on.
pub const COAPS_PORT: u16 = 5684;
/// The UDP port VPNs that run over DTLS often listen on, shared with HTTPS.
pub const VPN_PORT: u16 = 443;

/// The length of the DTLS 1.0 and 1.2 record header, without a connection
/// ID.
pub const RECORD_HEADER_LEN: usize = 13;
/// The length of a handshake message's header.
pub const HANDSHAKE_HEADER_LEN: usize = 12;
/// The most bytes a record with the 13-byte header may carry past epoch 0:
/// 2^14 plus 2048, the DTLS 1.2 limit for protected records.
pub const MAX_PLAIN_FRAGMENT: usize = 16384 + 2048;
/// The most bytes a record in epoch 0, which is not protected, may carry:
/// 2^14 (RFC 6347, section 4.1).
pub const MAX_PLAINTEXT: usize = 16384;
/// The most bytes a record with the unified header may carry: 2^14 plus
/// 256, the DTLS 1.3 limit.
pub const MAX_UNIFIED_PAYLOAD: usize = 16384 + 256;
/// The longest connection ID.
pub const MAX_CID_LEN: usize = 255;
/// The largest 48-bit sequence number a 13-byte header can carry.
pub const MAX_SEQUENCE: u64 = (1 << 48) - 1;
/// The most records [`Datagram::read`] reads from one datagram.
pub const MAX_RECORDS_PER_DATAGRAM: usize = 256;
/// The largest encoded datagram under the record count and size limits.
/// A world must also enforce the size of its UDP transport.
pub const MAX_DATAGRAM_LEN: usize =
    MAX_RECORDS_PER_DATAGRAM * (RECORD_HEADER_LEN + MAX_CID_LEN + MAX_PLAIN_FRAGMENT);
/// The most handshake fragments [`Fragments::parse`] reads from one
/// record.
pub const MAX_FRAGMENTS_PER_RECORD: usize = 2048;
/// The longest handshake message this module reads or writes. The header
/// allows up to 2^24 - 1 bytes, but a hello is far smaller, and this bounds
/// what a [`Reassembler`] holds.
pub const MAX_MESSAGE_LEN: usize = 1 << 18;
/// How far past the next expected message sequence number a
/// [`Reassembler`] keeps fragments.
pub const MAX_PENDING_MESSAGES: u16 = 8;
/// The most separate byte ranges a [`Reassembler`] holds for one message
/// before it is whole.
pub const MAX_FRAGMENT_RANGES: usize = 64;
/// The most bytes a [`Reassembler`] holds across all messages not yet given
/// out.
pub const MAX_REASSEMBLY_BYTES: usize = 1 << 20;
/// The length of a hello's random value.
pub const RANDOM_LEN: usize = 32;
/// The longest session ID.
pub const MAX_SESSION_ID: usize = 32;
/// The longest cookie.
pub const MAX_COOKIE: usize = 255;
/// The most cipher suites a ClientHello can list.
pub const MAX_CIPHER_SUITES: usize = 32767;
/// The most compression methods a ClientHello can list.
pub const MAX_COMPRESSION_METHODS: usize = 255;
/// The most bytes a hello's extension block may hold.
pub const MAX_EXTENSIONS_LEN: usize = 65535;

/// The random value of a DTLS 1.3 ServerHello that is a HelloRetryRequest:
/// the SHA-256 hash of "HelloRetryRequest" (RFC 8446, section 4.1.3).
pub const HELLO_RETRY_REQUEST_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

/// Protocol versions as they appear on the wire. DTLS counts down from
/// 0xfeff.
pub mod version {
    /// DTLS 1.0, also used in the record header of a first ClientHello.
    pub const DTLS_1_0: u16 = 0xfeff;
    /// DTLS 1.2, also the record version of every DTLS 1.3 record.
    pub const DTLS_1_2: u16 = 0xfefd;
    /// DTLS 1.3, found only in the supported_versions extension.
    pub const DTLS_1_3: u16 = 0xfefc;
}

/// Handshake message types.
pub mod handshake_type {
    /// Asks a DTLS 1.2 client to start a new handshake.
    pub const HELLO_REQUEST: u8 = 0;
    /// The client's first message, and its answer to a cookie request.
    pub const CLIENT_HELLO: u8 = 1;
    /// The server's answer to a ClientHello, or a DTLS 1.3 HelloRetryRequest.
    pub const SERVER_HELLO: u8 = 2;
    /// A DTLS 1.2 server's request for a cookie.
    pub const HELLO_VERIFY_REQUEST: u8 = 3;
    /// A ticket the client can use to resume the session.
    pub const NEW_SESSION_TICKET: u8 = 4;
    /// Ends a TLS 1.3 client's early data. DTLS 1.3 does not use it.
    pub const END_OF_EARLY_DATA: u8 = 5;
    /// The DTLS 1.3 server's protected extensions.
    pub const ENCRYPTED_EXTENSIONS: u8 = 8;
    /// Asks the peer for more connection IDs (DTLS 1.3).
    pub const REQUEST_CONNECTION_ID: u8 = 9;
    /// Gives the peer more connection IDs (DTLS 1.3).
    pub const NEW_CONNECTION_ID: u8 = 10;
    /// A certificate chain.
    pub const CERTIFICATE: u8 = 11;
    /// The DTLS 1.2 server's key exchange values.
    pub const SERVER_KEY_EXCHANGE: u8 = 12;
    /// Asks the client for a certificate.
    pub const CERTIFICATE_REQUEST: u8 = 13;
    /// Ends the DTLS 1.2 server's first flight.
    pub const SERVER_HELLO_DONE: u8 = 14;
    /// A signature over the handshake so far.
    pub const CERTIFICATE_VERIFY: u8 = 15;
    /// The DTLS 1.2 client's key exchange values.
    pub const CLIENT_KEY_EXCHANGE: u8 = 16;
    /// A MAC over the handshake, which ends it.
    pub const FINISHED: u8 = 20;
    /// Says the sender changed its keys (DTLS 1.3).
    pub const KEY_UPDATE: u8 = 24;
    /// Stands for a hashed ClientHello in the DTLS 1.3 transcript.
    pub const MESSAGE_HASH: u8 = 254;
}

/// Extension type numbers seen in DTLS hellos.
pub mod extension_type {
    /// The host name the client wants (server_name).
    pub const SERVER_NAME: u16 = 0;
    /// The key exchange groups the client supports.
    pub const SUPPORTED_GROUPS: u16 = 10;
    /// The elliptic curve point formats the client supports.
    pub const EC_POINT_FORMATS: u16 = 11;
    /// The signature algorithms the sender accepts.
    pub const SIGNATURE_ALGORITHMS: u16 = 13;
    /// SRTP keying for media, as WebRTC uses (RFC 5764).
    pub const USE_SRTP: u16 = 14;
    /// The application protocols offered or chosen (ALPN).
    pub const APPLICATION_LAYER_PROTOCOL_NEGOTIATION: u16 = 16;
    /// Asks for encrypt-then-MAC in DTLS 1.2 (RFC 7366).
    pub const ENCRYPT_THEN_MAC: u16 = 22;
    /// Asks for the extended master secret (RFC 7627).
    pub const EXTENDED_MASTER_SECRET: u16 = 23;
    /// A DTLS 1.2 session ticket (RFC 5077).
    pub const SESSION_TICKET: u16 = 35;
    /// The pre-shared keys offered or chosen.
    pub const PRE_SHARED_KEY: u16 = 41;
    /// Says early data is sent or allowed.
    pub const EARLY_DATA: u16 = 42;
    /// The versions offered, or the one chosen.
    pub const SUPPORTED_VERSIONS: u16 = 43;
    /// A DTLS 1.3 HelloRetryRequest's cookie, echoed by the client.
    pub const COOKIE: u16 = 44;
    /// The ways the client can use a pre-shared key.
    pub const PSK_KEY_EXCHANGE_MODES: u16 = 45;
    /// Key exchange values for DTLS 1.3.
    pub const KEY_SHARE: u16 = 51;
    /// The connection ID the sender wants to receive (RFC 9146).
    pub const CONNECTION_ID: u16 = 54;
    /// Binds a DTLS 1.2 renegotiation to the connection (RFC 5746).
    pub const RENEGOTIATION_INFO: u16 = 0xff01;
}

/// The bits of a unified header's first byte (RFC 9147, section 4).
pub mod unified_bits {
    /// The three top bits, which hold [`FIXED`] in every unified header.
    pub const FIXED_MASK: u8 = 0xe0;
    /// The value of the three top bits: 001.
    pub const FIXED: u8 = 0x20;
    /// Set when a connection ID follows the first byte.
    pub const CID: u8 = 0x10;
    /// Set when the sequence number is 16 bits, clear when it is 8.
    pub const SEQ16: u8 = 0x08;
    /// Set when a 16-bit length follows the sequence number.
    pub const LENGTH: u8 = 0x04;
    /// The low two bits of the epoch.
    pub const EPOCH_MASK: u8 = 0x03;
}

/// The content type of a record with the 13-byte header. It always lies in
/// 20 to 31, so every value can be written and read back. RFC 7983 gives
/// DTLS the first bytes 20 to 63, and RFC 9147 reserves 32 to 63 for the
/// unified header, which leaves 20 to 31 for content types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ContentType(u8);

impl ContentType {
    /// The lowest content type a 13-byte header may carry.
    pub const MIN: u8 = 20;
    /// The highest content type a 13-byte header may carry. Bytes from 32
    /// to 63 start a unified header instead.
    pub const MAX: u8 = 31;
    /// Says the next records use the keys just agreed (DTLS 1.2).
    pub const CHANGE_CIPHER_SPEC: ContentType = ContentType(20);
    /// An alert: a warning or a fatal error.
    pub const ALERT: ContentType = ContentType(21);
    /// Handshake fragments.
    pub const HANDSHAKE: ContentType = ContentType(22);
    /// Application data, protected.
    pub const APPLICATION_DATA: ContentType = ContentType(23);
    /// A heartbeat message (RFC 6520).
    pub const HEARTBEAT: ContentType = ContentType(24);
    /// A DTLS 1.2 record with a connection ID (RFC 9146).
    pub const TLS12_CID: ContentType = ContentType(25);
    /// A DTLS 1.3 acknowledgment.
    pub const ACK: ContentType = ContentType(26);

    /// The content type with number `n`, if it lies in 20 to 31.
    pub fn new(n: u8) -> Option<ContentType> {
        if (Self::MIN..=Self::MAX).contains(&n) {
            Some(ContentType(n))
        } else {
            None
        }
    }

    /// The content type's number.
    pub fn get(self) -> u8 {
        self.0
    }
}

/// A record with the 13-byte header of DTLS 1.0 and 1.2, which DTLS 1.3
/// also uses for records that are not protected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlainRecord {
    /// What the record carries.
    pub content_type: ContentType,
    /// The record version, such as [`version::DTLS_1_2`]. Readers do not
    /// check it; that is up to world code.
    pub version: u16,
    /// Counts the times the keys have changed, starting at 0.
    pub epoch: u16,
    /// The record's sequence number within its epoch. Values above 48 bits are refused.
    pub sequence: u64,
    /// The connection ID. Only records of type [`ContentType::TLS12_CID`]
    /// carry one. Other types refuse a nonempty ID. Its length is not on
    /// the wire. The writer refuses a length different from the selected CID length,
    /// whose maximum is [`MAX_CID_LEN`].
    pub connection_id: Vec<u8>,
    /// The record's payload: plaintext in epoch 0, and protected bytes
    /// after that. The writer refuses more than [`MAX_PLAINTEXT`] bytes in
    /// epoch 0, or more than [`MAX_PLAIN_FRAGMENT`] after it.
    pub fragment: Vec<u8>,
}

/// A unified header's sequence number, which is 8 or 16 bits on the wire.
/// Both are the low bits of the full sequence number, which are encrypted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sequence {
    /// The low 8 bits.
    Short(u8),
    /// The low 16 bits.
    Long(u16),
}

impl Sequence {
    /// The bits on the wire, widened to 16 bits.
    pub fn value(self) -> u16 {
        match self {
            Sequence::Short(s) => u16::from(s),
            Sequence::Long(s) => s,
        }
    }
}

/// A DTLS 1.3 record behind the unified header. Its sequence number is
/// encrypted, and so is its payload. Both stay as bytes here. RFC 9147
/// has receivers drop a protected record whose payload is shorter than 16
/// bytes, since the sequence number mask needs 16; readers here take any
/// length, and world code that removes the mask checks it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedRecord {
    /// The low two bits of the epoch. The writer refuses values above 3.
    pub epoch_bits: u8,
    /// The connection ID, if the header carries one. Its length is not on
    /// the wire. Readers use the the selected CID length const parameter. The writer
    /// refuses a length different from the selected CID length or above [`MAX_CID_LEN`].
    pub connection_id: Option<Vec<u8>>,
    /// The sequence number's low bits.
    pub sequence: Sequence,
    /// Whether the header has a length. A record without one runs to the
    /// end of the datagram.
    pub has_length: bool,
    /// The protected payload. The writer refuses more than
    /// [`MAX_UNIFIED_PAYLOAD`] bytes.
    pub payload: Vec<u8>,
}

/// One DTLS record, with either header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Record {
    /// A record with the 13-byte header.
    Plain(PlainRecord),
    /// A DTLS 1.3 record with the unified header.
    Unified(UnifiedRecord),
}

/// Why bytes are not a DTLS record, a handshake fragment or the body of a
/// message, why a writer refused a value, or why a [`Reassembler`] did not
/// take a fragment.
///
/// A receiver drops the rest of a datagram whose records do not read. The
/// reassembly faults, from [`FragmentInvalid`](Error::FragmentInvalid) to
/// [`ReassemblyMemory`](Error::ReassemblyMemory), do not break the
/// [`Reassembler`]. It holds what it held before, and later fragments are
/// taken as usual.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// Bytes follow the complete record.
    RecordTrailing,
    /// There were no bytes.
    Empty,
    /// The first byte starts neither header: it is not a content type from
    /// 20 to 31, and its top three bits are not 001.
    ContentType(u8),
    /// The bytes end inside the record.
    RecordTruncated,
    /// The record's length is more than its header allows: more than
    /// [`MAX_PLAINTEXT`] in epoch 0, [`MAX_PLAIN_FRAGMENT`] in a later
    /// epoch, or [`MAX_UNIFIED_PAYLOAD`] behind the unified header.
    Length(usize),
    /// The datagram holds more than [`MAX_RECORDS_PER_DATAGRAM`] records.
    TooManyRecords,
    /// The bytes end inside a field of a handshake fragment or body.
    FieldTruncated,
    /// The message length is more than [`MAX_MESSAGE_LEN`].
    TooLong(u32),
    /// The fragment's offset plus its length is past the message's end.
    FragmentRange,
    /// A record holds more than [`MAX_FRAGMENTS_PER_RECORD`] fragments.
    TooManyFragments,
    /// Bytes are left over after the last field of a fragment or body.
    BodyTrailing,
    /// The session ID is longer than [`MAX_SESSION_ID`] bytes.
    SessionId(usize),
    /// The cipher suite list is empty or has an odd number of bytes.
    CipherSuites,
    /// The compression method list is empty.
    CompressionMethods,
    /// An extension runs past the end of the extension block.
    Extensions,
    /// Two extensions in one hello have this type.
    DuplicateExtension(u16),
    /// The fragment's own fields disagree: its length is over
    /// [`MAX_MESSAGE_LEN`], or its bytes run past that length.
    FragmentInvalid,
    /// Earlier fragments of the same message gave a different type or
    /// length.
    FragmentConflict,
    /// The message sequence number is [`MAX_PENDING_MESSAGES`] or more past
    /// the next one expected.
    OutsideWindow(u16),
    /// The message would be in more than [`MAX_FRAGMENT_RANGES`] separate
    /// pieces.
    TooManyRanges,
    /// Holding the message would take more than [`MAX_REASSEMBLY_BYTES`].
    /// The next message expected never gets this: messages after it are
    /// dropped to make room, and the peer sends them again when it
    /// retransmits its flight.
    ReassemblyMemory,
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::RecordTrailing => f.write_str("bytes after the record"),
    Error::Empty => write!(f, "no bytes"),
    Error::ContentType(t) => write!(f, "first byte {t} starts no DTLS record"),
    Error::RecordTruncated => write!(f, "the bytes end inside a record"),
    Error::Length(n) => write!(f, "record length {n} is over the limit"),
    Error::TooManyRecords => write!(
        f,
        "more than {MAX_RECORDS_PER_DATAGRAM} records in a datagram"
    ),
    Error::FieldTruncated => write!(f, "the bytes end inside a field"),
    Error::TooLong(n) => write!(f, "message length {n} is over {MAX_MESSAGE_LEN}"),
    Error::FragmentRange => write!(f, "the fragment runs past the end of its message"),
    Error::TooManyFragments => write!(
        f,
        "more than {MAX_FRAGMENTS_PER_RECORD} fragments in a record"
    ),
    Error::BodyTrailing => write!(f, "bytes left after the body"),
    Error::SessionId(n) => write!(f, "session ID of {n} bytes, over {MAX_SESSION_ID}"),
    Error::CipherSuites => write!(f, "cipher suite list empty or of an odd length"),
    Error::CompressionMethods => write!(f, "compression method list empty"),
    Error::Extensions => write!(f, "an extension runs past the extension block"),
    Error::DuplicateExtension(t) => write!(f, "two extensions of type {t}"),
    Error::FragmentInvalid => write!(f, "the fragment's fields disagree"),
    Error::FragmentConflict => {
        write!(f, "the fragment disagrees with earlier ones of its message")
    }
    Error::OutsideWindow(s) => write!(f, "message sequence {s} is too far ahead"),
    Error::TooManyRanges => {
        write!(f, "more than {MAX_FRAGMENT_RANGES} pieces of one message")
    }
    Error::ReassemblyMemory => write!(f, "more than {MAX_REASSEMBLY_BYTES} bytes held"),
});

impl Record {
    /// Reads the record at the start of `b` and says how many bytes it
    /// took. `cid_len` is the length of the connection IDs this end
    /// chose, 0 if it uses none. A unified header without a length takes
    /// every byte left.
    fn parse_prefix(b: &[u8], cid_len: u8) -> Result<(Self, usize), Error> {
        let Some(&first) = b.first() else {
            return Err(Error::Empty);
        };
        let short = |_: Truncated| Error::RecordTruncated;
        let mut r = Reader::new(b);
        if first & unified_bits::FIXED_MASK == unified_bits::FIXED {
            r.u8().map_err(short)?;
            let connection_id = if first & unified_bits::CID != 0 {
                Some(r.take(usize::from(cid_len)).map_err(short)?.to_vec())
            } else {
                None
            };
            let sequence = if first & unified_bits::SEQ16 != 0 {
                Sequence::Long(r.u16_be().map_err(short)?)
            } else {
                Sequence::Short(r.u8().map_err(short)?)
            };
            let has_length = first & unified_bits::LENGTH != 0;
            let payload = if has_length {
                let len = usize::from(r.u16_be().map_err(short)?);
                if len > MAX_UNIFIED_PAYLOAD {
                    return Err(Error::Length(len));
                }
                r.take(len).map_err(short)?
            } else {
                let rest = r.rest();
                if rest.len() > MAX_UNIFIED_PAYLOAD {
                    return Err(Error::Length(rest.len()));
                }
                rest
            };
            let record = UnifiedRecord {
                epoch_bits: first & unified_bits::EPOCH_MASK,
                connection_id,
                sequence,
                has_length,
                payload: payload.to_vec(),
            };
            return Ok((Record::Unified(record), r.position()));
        }
        let Some(content_type) = ContentType::new(first) else {
            return Err(Error::ContentType(first));
        };
        r.u8().map_err(short)?;
        let version = r.u16_be().map_err(short)?;
        let epoch = r.u16_be().map_err(short)?;
        let sequence = r.u48().map_err(short)?;
        let connection_id = if content_type == ContentType::TLS12_CID {
            r.take(usize::from(cid_len)).map_err(short)?.to_vec()
        } else {
            Vec::new()
        };
        let len = usize::from(r.u16_be().map_err(short)?);
        if len > plain_limit(epoch) {
            return Err(Error::Length(len));
        }
        let fragment = r.take(len).map_err(short)?.to_vec();
        let record = PlainRecord {
            content_type,
            version,
            epoch,
            sequence,
            connection_id,
            fragment,
        };
        Ok((Record::Plain(record), r.position()))
    }
}

/// The bytes of one DTLS datagram. Record boundaries need the negotiated
/// connection ID length, which is supplied to [`Datagram::read`].
/// [`Datagram::new`] checks and assembles records using that same length.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Datagram(
    /// Datagram bytes, bounded by [`MAX_DATAGRAM_LEN`].
    pub Vec<u8>,
);

impl Datagram {
    /// Builds a datagram from records with the endpoint's `cid_len`.
    /// Refuses mismatched IDs, oversized fields or counts, and a record
    /// after a unified record without a length. No record is cut or padded.
    pub fn new(records: &[Record], cid_len: u8) -> Result<Self, Error> {
        if records.len() > MAX_RECORDS_PER_DATAGRAM {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        for (i, record) in records.iter().enumerate() {
            if matches!(record, Record::Unified(u) if !u.has_length) && i + 1 != records.len() {
                return Err(Error::Unwritable);
            }
            record.append(&mut out, cid_len)?;
        }
        Ok(Self(out))
    }

    /// Reads all records with the connection ID length chosen by this endpoint.
    /// Refuses malformed records and more than [`MAX_RECORDS_PER_DATAGRAM`]
    /// records. An empty datagram contains no records. A unified record
    /// without a length consumes the rest of the datagram.
    pub fn read(b: &[u8], cid_len: u8) -> Result<Vec<Record>, Error> {
        let mut records = Vec::new();
        let mut at = 0;
        while at < b.len() {
            if records.len() == MAX_RECORDS_PER_DATAGRAM {
                return Err(Error::TooManyRecords);
            }
            let (record, used) = Record::parse_prefix(&b[at..], cid_len)?;
            records.push(record);
            at += used;
        }
        Ok(records)
    }
}

impl Wire for Datagram {
    type ParseError = Error;
    type WriteError = Error;

    /// Keeps datagram bytes without interpreting record boundaries.
    /// Refuses input above [`MAX_DATAGRAM_LEN`]. Use [`Datagram::read`]
    /// to validate records with the negotiated connection ID length.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        if b.len() > MAX_DATAGRAM_LEN {
            return Err(Error::Length(b.len()));
        }
        Ok(Self(b.to_vec()))
    }

    /// Appends the stored bytes unchanged. Refuses values above [`MAX_DATAGRAM_LEN`].
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if self.0.len() > MAX_DATAGRAM_LEN {
            return Err(Error::Unwritable);
        }
        dst.extend_from_slice(&self.0);
        Ok(())
    }
}

/// The most bytes a record with the 13-byte header carries in `epoch`.
fn plain_limit(epoch: u16) -> usize {
    if epoch == 0 {
        MAX_PLAINTEXT
    } else {
        MAX_PLAIN_FRAGMENT
    }
}

/// One fragment of a handshake message: the 12-byte header and the bytes
/// it carries. A message small enough for one record is sent as a single
/// fragment that covers all of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fragment {
    /// The message type, from [`handshake_type`].
    pub msg_type: u8,
    /// The length of the whole message. At most [`MAX_MESSAGE_LEN`] is
    /// written.
    pub length: u32,
    /// The message's place in the handshake, counting from 0 for each side.
    pub message_seq: u16,
    /// Where this fragment's bytes start in the message.
    pub offset: u32,
    /// The bytes. The writer refuses bytes past the declared message end.
    pub body: Vec<u8>,
}

impl Fragment {
    /// Reads the fragment at the start of `b` and says how many bytes it
    /// took.
    fn parse_prefix(b: &[u8]) -> Result<(Fragment, usize), Error> {
        let mut r = Reader::new(b);
        let msg_type = r.u8()?;
        let length = r.u24_be()?;
        let message_seq = r.u16_be()?;
        let offset = r.u24_be()?;
        let fragment_length = r.u24_be()?;
        if length as usize > MAX_MESSAGE_LEN {
            return Err(Error::TooLong(length));
        }
        if u64::from(offset) + u64::from(fragment_length) > u64::from(length) {
            return Err(Error::FragmentRange);
        }
        let body = r.take(fragment_length as usize)?.to_vec();
        Ok((
            Fragment {
                msg_type,
                length,
                message_seq,
                offset,
                body,
            },
            r.position(),
        ))
    }

    /// Whether this fragment covers its whole message.
    pub fn is_whole(&self) -> bool {
        self.offset == 0 && self.body.len() == self.length as usize
    }
}

/// A whole handshake message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Handshake {
    /// The message type, from [`handshake_type`].
    pub msg_type: u8,
    /// The message's place in the handshake.
    pub message_seq: u16,
    /// The message body. The writer refuses more than [`MAX_MESSAGE_LEN`] bytes.
    pub body: Vec<u8>,
}

impl Handshake {
    /// One fragment that covers the whole message.
    pub fn to_fragment(&self) -> Result<Fragment, Error> {
        if self.body.len() > MAX_MESSAGE_LEN {
            return Err(Error::Unwritable);
        }
        let body = &self.body;
        Ok(Fragment {
            msg_type: self.msg_type,
            length: body.len() as u32,
            message_seq: self.message_seq,
            offset: 0,
            body: body.to_vec(),
        })
    }

    /// The message split into fragments of at most `max_body` bytes each, in
    /// order. A `max_body` of 0 counts as 1. An empty message is one empty
    /// fragment.
    pub fn fragments(&self, max_body: usize) -> Result<Vec<Fragment>, Error> {
        if self.body.len() > MAX_MESSAGE_LEN {
            return Err(Error::Unwritable);
        }
        let body = &self.body;
        if body.is_empty() {
            return Ok(vec![self.to_fragment()?]);
        }
        let step = max_body.clamp(1, MAX_MESSAGE_LEN);
        Ok(body
            .chunks(step)
            .enumerate()
            .map(|(i, chunk)| Fragment {
                msg_type: self.msg_type,
                length: body.len() as u32,
                message_seq: self.message_seq,
                offset: (i * step) as u32,
                body: chunk.to_vec(),
            })
            .collect())
    }

    /// Reads the body, for the message types this module knows.
    pub fn parse_body(&self) -> Result<Body, Error> {
        match self.msg_type {
            handshake_type::CLIENT_HELLO => ClientHello::parse(&self.body).map(Body::ClientHello),
            handshake_type::SERVER_HELLO => ServerHello::parse(&self.body).map(Body::ServerHello),
            handshake_type::HELLO_VERIFY_REQUEST => {
                HelloVerifyRequest::parse(&self.body).map(Body::HelloVerifyRequest)
            }
            other => Ok(Body::Other(other)),
        }
    }
}

/// A handshake message's body, read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// A ClientHello.
    ClientHello(ClientHello),
    /// A ServerHello, or a DTLS 1.3 HelloRetryRequest.
    ServerHello(ServerHello),
    /// A DTLS 1.2 HelloVerifyRequest.
    HelloVerifyRequest(HelloVerifyRequest),
    /// A message of this type, which this module does not read. Its body
    /// stays in the [`Handshake`].
    Other(u8),
}

/// One hello extension, kept by its type number with its bytes unread.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extension {
    /// The extension's type, from [`extension_type`].
    pub typ: u16,
    /// The extension's bytes.
    pub data: Vec<u8>,
}

/// A ClientHello body, in the DTLS 1.2 form. DTLS 1.3 keeps the same
/// layout and offers its own version in the supported_versions extension.
///
/// Readers insist on what the format does: at least one cipher suite and
/// one compression method, and no two extensions of one type. What
/// depends on the version the server picks is up to world code: RFC 5246
/// has the compression methods include 0, and a server that picks DTLS
/// 1.3 aborts on a cookie that is not empty (RFC 9147, section 5.3) or
/// compression methods other than exactly 0 (RFC 8446, section 4.1.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientHello {
    /// The highest version the client offers, or [`version::DTLS_1_2`] in
    /// DTLS 1.3.
    pub version: u16,
    /// The client's random value.
    pub random: [u8; RANDOM_LEN],
    /// A session to resume. The writer refuses more than [`MAX_SESSION_ID`] bytes.
    pub session_id: Vec<u8>,
    /// The cookie from a HelloVerifyRequest, or empty. The writer refuses
    /// more than [`MAX_COOKIE`] bytes.
    pub cookie: Vec<u8>,
    /// The cipher suites offered, by number, in order of preference. The
    /// writer refuses an empty list or more than [`MAX_CIPHER_SUITES`].
    pub cipher_suites: Vec<u16>,
    /// The compression methods offered. 0 is none. The writer refuses an
    /// empty list or more than [`MAX_COMPRESSION_METHODS`].
    pub compression_methods: Vec<u8>,
    /// The extensions, or None if their length field is absent.
    /// Writers refuse duplicate types and blocks above [`MAX_EXTENSIONS_LEN`].
    pub extensions: Option<Vec<Extension>>,
}

impl ClientHello {
    /// The bytes of the first extension of type `typ`.
    pub fn extension(&self, typ: u16) -> Option<&[u8]> {
        find_extension(self.extensions.as_deref(), typ)
    }

    /// The versions listed in the supported_versions extension, or `None`
    /// if there is none or it is malformed. RFC 8446 requires one version
    /// at least, so an empty list is malformed.
    pub fn supported_versions(&self) -> Option<Vec<u16>> {
        let data = self.extension(extension_type::SUPPORTED_VERSIONS)?;
        let (&n, list) = data.split_first()?;
        if n < 2 || usize::from(n) != list.len() || !n.is_multiple_of(2) {
            return None;
        }
        Some(
            list.as_chunks::<2>()
                .0
                .iter()
                .map(|c| u16::from_be_bytes([c[0], c[1]]))
                .collect(),
        )
    }
}

/// A ServerHello body. In DTLS 1.3 a ServerHello whose random is
/// [`HELLO_RETRY_REQUEST_RANDOM`] is a HelloRetryRequest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerHello {
    /// The version chosen, or [`version::DTLS_1_2`] in DTLS 1.3.
    pub version: u16,
    /// The server's random value.
    pub random: [u8; RANDOM_LEN],
    /// The session ID. In DTLS 1.3 it is empty: unlike TLS 1.3, a DTLS 1.3
    /// server must not echo the client's (RFC 9147, section 5). The writer
    /// refuses more than [`MAX_SESSION_ID`] bytes.
    pub session_id: Vec<u8>,
    /// The cipher suite chosen.
    pub cipher_suite: u16,
    /// The compression method chosen.
    pub compression_method: u8,
    /// The extensions, or None if their length field is absent.
    /// Writers refuse duplicate types and blocks above [`MAX_EXTENSIONS_LEN`].
    pub extensions: Option<Vec<Extension>>,
}

impl ServerHello {
    /// The bytes of the first extension of type `typ`.
    pub fn extension(&self, typ: u16) -> Option<&[u8]> {
        find_extension(self.extensions.as_deref(), typ)
    }

    /// The version in the supported_versions extension, which a DTLS 1.3
    /// server uses to say it chose DTLS 1.3.
    pub fn selected_version(&self) -> Option<u16> {
        match self.extension(extension_type::SUPPORTED_VERSIONS)? {
            &[a, b] => Some(u16::from_be_bytes([a, b])),
            _ => None,
        }
    }

    /// Whether this is a DTLS 1.3 HelloRetryRequest.
    pub fn is_hello_retry_request(&self) -> bool {
        self.random == HELLO_RETRY_REQUEST_RANDOM
    }
}

/// A DTLS 1.2 HelloVerifyRequest body: the server's answer to a
/// ClientHello without the right cookie. The client sends its ClientHello
/// again with this cookie, which shows it can receive at its address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HelloVerifyRequest {
    /// The server version. RFC 6347 has servers send
    /// [`version::DTLS_1_0`] here.
    pub version: u16,
    /// The cookie. The writer refuses more than [`MAX_COOKIE`] bytes.
    pub cookie: Vec<u8>,
}

/// What a [`Reassembler`] did with a fragment it took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Added {
    /// The fragment brought bytes the reassembler did not hold.
    New,
    /// The reassembler already held all of it, or already gave out its
    /// message. A peer that sends this is retransmitting, which often means
    /// it missed the last flight sent to it.
    Repeat,
}

/// One message being put back together.
#[derive(Clone, Debug)]
struct Partial {
    msg_type: u8,
    message_seq: u16,
    data: Vec<u8>,
    /// The byte ranges held, sorted, not touching each other.
    ranges: Vec<(usize, usize)>,
}

impl Partial {
    fn is_whole(&self) -> bool {
        self.data.is_empty() || self.ranges == [(0, self.data.len())]
    }
}

/// Puts handshake fragments back together into whole messages, and gives
/// them out in message sequence order. Pass every handshake fragment
/// the peer sends, in any order and with repeats. It can be cloned, so world
/// code can try a fragment on a copy.
#[derive(Clone, Debug, Default)]
pub struct Reassembler {
    next_seq: u16,
    pending: Vec<Partial>,
    held: usize,
}

impl Reassembler {
    /// A reassembler that expects message 0 first.
    pub fn new() -> Reassembler {
        Reassembler::default()
    }

    /// A reassembler that expects message `seq` first. A DTLS 1.2 server
    /// that answered with a HelloVerifyRequest expects message 1 next.
    pub fn starting_at(seq: u16) -> Reassembler {
        Reassembler {
            next_seq: seq,
            ..Reassembler::default()
        }
    }

    /// The message sequence number of the next message to be given out.
    pub fn next_seq(&self) -> u16 {
        self.next_seq
    }

    /// How many bytes are held for messages not yet given out.
    pub fn buffered(&self) -> usize {
        self.held
    }

    /// Takes a fragment. Fragments of messages already given out are
    /// [`Added::Repeat`], as are bytes already held and empty fragments of a
    /// message that is not empty. Where a fragment
    /// overlaps bytes already held, the bytes held stay and the fragment's
    /// copy of them is dropped, so a repeat with other bytes changes
    /// nothing. Messages past the next one expected give way to it when
    /// the bytes held would go over [`MAX_REASSEMBLY_BYTES`].
    pub fn add(&mut self, f: &Fragment) -> Result<Added, Error> {
        let length = f.length as usize;
        if length > MAX_MESSAGE_LEN {
            return Err(Error::FragmentInvalid);
        }
        let start = f.offset as usize;
        let end = match start.checked_add(f.body.len()) {
            Some(end) if end <= length => end,
            _ => return Err(Error::FragmentInvalid),
        };
        let ahead = f.message_seq.wrapping_sub(self.next_seq);
        if ahead >= 0x8000 {
            return Ok(Added::Repeat);
        }
        if ahead >= MAX_PENDING_MESSAGES {
            return Err(Error::OutsideWindow(f.message_seq));
        }
        let found = self
            .pending
            .iter()
            .position(|p| p.message_seq == f.message_seq);
        let ranges = match found {
            Some(i) => {
                let p = &self.pending[i];
                if p.msg_type != f.msg_type || p.data.len() != length {
                    return Err(Error::FragmentConflict);
                }
                if start == end || p.ranges.iter().any(|&(a, b)| a <= start && end <= b) {
                    return Ok(Added::Repeat);
                }
                merged(&p.ranges, start, end)
            }
            // An empty piece of a message not yet seen brings nothing to hold.
            None if start == end && length > 0 => return Ok(Added::Repeat),
            None => {
                if self.held.saturating_add(length) > MAX_REASSEMBLY_BYTES {
                    if ahead != 0 {
                        return Err(Error::ReassemblyMemory);
                    }
                    self.make_room(length);
                }
                if start == end {
                    Vec::new()
                } else {
                    vec![(start, end)]
                }
            }
        };
        if ranges.len() > MAX_FRAGMENT_RANGES {
            return Err(Error::TooManyRanges);
        }
        let i = match found {
            Some(i) => i,
            None => {
                self.held += length;
                self.pending.push(Partial {
                    msg_type: f.msg_type,
                    message_seq: f.message_seq,
                    data: vec![0; length],
                    ranges: Vec::new(),
                });
                self.pending.len() - 1
            }
        };
        let p = &mut self.pending[i];
        // Copy only into the gaps, so bytes already held stay as they came.
        // The sentinel range at `end` fills the last gap.
        let mut at = start;
        for &(a, b) in p.ranges.iter().chain(std::iter::once(&(end, end))) {
            if at >= end {
                break;
            }
            if b <= at {
                continue;
            }
            let gap_end = a.min(end);
            if gap_end > at {
                p.data[at..gap_end].copy_from_slice(&f.body[at - start..gap_end - start]);
            }
            at = b;
        }
        p.ranges = ranges;
        Ok(Added::New)
    }

    /// Drops the messages furthest ahead until `length` more bytes fit.
    /// One message always fits once the others are gone, since
    /// [`MAX_MESSAGE_LEN`] is no more than [`MAX_REASSEMBLY_BYTES`].
    fn make_room(&mut self, length: usize) {
        while self.held.saturating_add(length) > MAX_REASSEMBLY_BYTES {
            let next = self.next_seq;
            let Some(i) = (0..self.pending.len())
                .max_by_key(|&i| self.pending[i].message_seq.wrapping_sub(next))
            else {
                return;
            };
            let p = self.pending.swap_remove(i);
            self.held -= p.data.len();
        }
    }

    /// The next message in sequence, if all of it has come.
    pub fn next_message(&mut self) -> Option<Handshake> {
        let i = self
            .pending
            .iter()
            .position(|p| p.message_seq == self.next_seq && p.is_whole())?;
        let p = self.pending.swap_remove(i);
        self.held -= p.data.len();
        self.next_seq = self.next_seq.wrapping_add(1);
        Some(Handshake {
            msg_type: p.msg_type,
            message_seq: p.message_seq,
            body: p.data,
        })
    }
}

/// `ranges` with `start..end` added, merging ranges that overlap or touch.
fn merged(ranges: &[(usize, usize)], start: usize, end: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(ranges.len() + 1);
    let (mut a, mut b) = (start, end);
    let mut placed = false;
    for &(x, y) in ranges {
        if y < a {
            out.push((x, y));
        } else if b < x {
            if !placed {
                out.push((a, b));
                placed = true;
            }
            out.push((x, y));
        } else {
            a = a.min(x);
            b = b.max(y);
        }
    }
    if !placed {
        out.push((a, b));
    }
    out
}

fn random(r: &mut Reader<'_>) -> Result<[u8; RANDOM_LEN], Error> {
    let mut out = [0; RANDOM_LEN];
    out.copy_from_slice(r.take(RANDOM_LEN)?);
    Ok(out)
}

fn session_id(r: &mut Reader<'_>) -> Result<Vec<u8>, Error> {
    let id = r.length_prefixed_u8()?;
    if id.len() > MAX_SESSION_ID {
        return Err(Error::SessionId(id.len()));
    }
    Ok(id.to_vec())
}

/// Reads the optional extension block that ends a hello.
fn extensions(r: &mut Reader<'_>) -> Result<Option<Vec<Extension>>, Error> {
    if r.remaining() == 0 {
        return Ok(None);
    }
    let block = r.length_prefixed_u16_be()?;
    if r.remaining() != 0 {
        return Err(Error::BodyTrailing);
    }
    let mut e = Reader::new(block);
    let mut out = Vec::new();
    let mut seen = TypeSet::new();
    while e.remaining() > 0 {
        let typ = e.u16_be().map_err(|_| Error::Extensions)?;
        let data = e.length_prefixed_u16_be().map_err(|_| Error::Extensions)?;
        if !seen.insert(typ) {
            return Err(Error::DuplicateExtension(typ));
        }
        out.push(Extension {
            typ,
            data: data.to_vec(),
        });
    }
    Ok(Some(out))
}

/// A set of extension types: one bit for each of the 65536.
struct TypeSet(Vec<u64>);

impl TypeSet {
    fn new() -> TypeSet {
        TypeSet(vec![0; 1024])
    }

    /// Adds `typ`, and says whether it was not there before.
    fn insert(&mut self, typ: u16) -> bool {
        let (word, bit) = (usize::from(typ >> 6), 1u64 << (typ & 63));
        let new = self.0[word] & bit == 0;
        self.0[word] |= bit;
        new
    }
}

fn put_extensions(out: &mut Vec<u8>, extensions: Option<&[Extension]>) -> Result<(), Error> {
    let Some(extensions) = extensions else {
        return Ok(());
    };
    let mut block = Vec::new();
    let mut seen = TypeSet::new();
    for e in extensions {
        if e.data.len() > MAX_EXTENSIONS_LEN
            || block.len() + 4 + e.data.len() > MAX_EXTENSIONS_LEN
            || !seen.insert(e.typ)
        {
            return Err(Error::Unwritable);
        }
        block.extend_from_slice(&e.typ.to_be_bytes());
        block.extend_from_slice(&(e.data.len() as u16).to_be_bytes());
        block.extend_from_slice(&e.data);
    }
    out.extend_from_slice(&(block.len() as u16).to_be_bytes());
    out.extend_from_slice(&block);
    Ok(())
}

fn find_extension(extensions: Option<&[Extension]>, typ: u16) -> Option<&[u8]> {
    extensions?
        .iter()
        .find(|e| e.typ == typ)
        .map(|e| e.data.as_slice())
}

/// Writes `b`, at most 255 bytes, behind a one-byte length.
fn put_vec8(out: &mut Vec<u8>, b: &[u8]) -> Result<(), Error> {
    if b.len() > 255 {
        return Err(Error::Unwritable);
    }
    out.push(b.len() as u8);
    out.extend_from_slice(b);
    Ok(())
}

fictionet::codec_from!(Error, Truncated, |_| Error::FieldTruncated);

trait ReadFields {
    fn u48(&mut self) -> Result<u64, Truncated>;
}

impl ReadFields for Reader<'_> {
    fn u48(&mut self) -> Result<u64, Truncated> {
        let s = self.take(6)?;
        Ok(u64::from_be_bytes([
            0, 0, s[0], s[1], s[2], s[3], s[4], s[5],
        ]))
    }
}

impl Record {
    /// Reads one complete record. `cid_len` is the connection ID length
    /// chosen by this endpoint, or zero when it uses no connection IDs.
    /// Refuses unknown content types, short or oversized payloads and trailing bytes.
    /// A unified record without a length consumes the whole input.
    pub fn read(b: &[u8], cid_len: u8) -> Result<Self, Error> {
        let (record, used) = Self::parse_prefix(b, cid_len)?;
        if used != b.len() {
            return Err(Error::RecordTrailing);
        }
        Ok(record)
    }

    /// Wraps this record in a datagram using the endpoint's `cid_len`.
    /// Refuses sequence numbers wider than 48 bits, epoch bits above three,
    /// mismatched connection ID lengths, IDs on non-CID plaintext records,
    /// and payloads above the limits for their header and epoch.
    pub fn datagram(&self, cid_len: u8) -> Result<Datagram, Error> {
        Datagram::new(std::slice::from_ref(self), cid_len)
    }

    /// Appends the record. Refuses sequence numbers wider than 48 bits, epoch bits
    /// above three, wrong connection ID lengths, IDs on non-CID plaintext records,
    /// and oversized payloads. Leaves the destination unchanged on error.
    fn append(&self, dst: &mut Vec<u8>, cid_len: u8) -> Result<(), Error> {
        let mut out = Vec::new();
        match self {
            Record::Plain(p) => {
                if p.sequence > MAX_SEQUENCE
                    || p.fragment.len() > plain_limit(p.epoch)
                    || if p.content_type == ContentType::TLS12_CID {
                        p.connection_id.len() != usize::from(cid_len)
                    } else {
                        !p.connection_id.is_empty()
                    }
                {
                    return Err(Error::Unwritable);
                }
                out.push(p.content_type.get());
                out.extend_from_slice(&p.version.to_be_bytes());
                out.extend_from_slice(&p.epoch.to_be_bytes());
                out.extend_from_slice(&(p.sequence & MAX_SEQUENCE).to_be_bytes()[2..]);
                if p.content_type == ContentType::TLS12_CID {
                    out.extend_from_slice(&p.connection_id);
                }
                let fragment = &p.fragment;
                out.extend_from_slice(&(fragment.len() as u16).to_be_bytes());
                out.extend_from_slice(fragment);
            }
            Record::Unified(u) => {
                if u.epoch_bits > unified_bits::EPOCH_MASK
                    || u.payload.len() > MAX_UNIFIED_PAYLOAD
                    || u.connection_id
                        .as_ref()
                        .is_some_and(|id| id.len() != usize::from(cid_len))
                {
                    return Err(Error::Unwritable);
                }
                let has_length = u.has_length;
                let mut first = unified_bits::FIXED | (u.epoch_bits & unified_bits::EPOCH_MASK);
                if u.connection_id.is_some() {
                    first |= unified_bits::CID;
                }
                if matches!(u.sequence, Sequence::Long(_)) {
                    first |= unified_bits::SEQ16;
                }
                if has_length {
                    first |= unified_bits::LENGTH;
                }
                out.push(first);
                if let Some(cid) = &u.connection_id {
                    out.extend_from_slice(cid);
                }
                match u.sequence {
                    Sequence::Short(s) => out.push(s),
                    Sequence::Long(s) => out.extend_from_slice(&s.to_be_bytes()),
                }
                let payload = &u.payload;
                if has_length {
                    out.extend_from_slice(&(payload.len() as u16).to_be_bytes());
                }
                out.extend_from_slice(payload);
            }
        }
        dst.extend_from_slice(&out);
        Ok(())
    }
}

impl Wire for Fragment {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one fragment. Refuses malformed ranges, oversized messages and trailing bytes.
    fn parse(b: &[u8]) -> Result<Fragment, Error> {
        let (fragment, used) = Self::parse_prefix(b)?;
        if used != b.len() {
            return Err(Error::BodyTrailing);
        }
        Ok(fragment)
    }

    /// Appends the complete fragment. Refuses messages above [`MAX_MESSAGE_LEN`] and
    /// fragment ranges outside their declared message. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if self.length as usize > MAX_MESSAGE_LEN
            || self.offset > self.length
            || self.body.len() > (self.length - self.offset) as usize
        {
            return Err(Error::Unwritable);
        }
        let length = self.length;
        let offset = self.offset;
        let body = &self.body;
        let mut out = Vec::with_capacity(HANDSHAKE_HEADER_LEN + body.len());
        out.push(self.msg_type);
        out.extend_from_slice(&length.to_be_bytes()[1..]);
        out.extend_from_slice(&self.message_seq.to_be_bytes());
        out.extend_from_slice(&offset.to_be_bytes()[1..]);
        out.extend_from_slice(&(body.len() as u32).to_be_bytes()[1..]);
        out.extend_from_slice(body);
        dst.extend_from_slice(&out);
        Ok(())
    }
}

impl Wire for Handshake {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one whole handshake. Refuses partial fragments and trailing bytes.
    fn parse(b: &[u8]) -> Result<Handshake, Error> {
        let fragment = Fragment::parse(b)?;
        if !fragment.is_whole() {
            return Err(Error::FragmentRange);
        }
        Ok(Self {
            msg_type: fragment.msg_type,
            message_seq: fragment.message_seq,
            body: fragment.body,
        })
    }

    /// Appends one whole handshake fragment. Refuses bodies above [`MAX_MESSAGE_LEN`].
    /// Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        self.to_fragment()?.write(dst)
    }
}

impl Wire for ClientHello {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a ClientHello body.
    /// Refuses malformed or trailing input.
    fn parse(b: &[u8]) -> Result<ClientHello, Error> {
        let mut r = Reader::new(b);
        let version = r.u16_be()?;
        let random = random(&mut r)?;
        let session_id = session_id(&mut r)?;
        let cookie = r.length_prefixed_u8()?.to_vec();
        let suites = r.length_prefixed_u16_be()?;
        if suites.is_empty() || !suites.len().is_multiple_of(2) {
            return Err(Error::CipherSuites);
        }
        let cipher_suites = suites
            .as_chunks::<2>()
            .0
            .iter()
            .map(|c| u16::from_be_bytes([c[0], c[1]]))
            .collect();
        let compression_methods = r.length_prefixed_u8()?.to_vec();
        if compression_methods.is_empty() {
            return Err(Error::CompressionMethods);
        }
        let extensions = extensions(&mut r)?;
        Ok(ClientHello {
            version,
            random,
            session_id,
            cookie,
            cipher_suites,
            compression_methods,
            extensions,
        })
    }

    /// Appends the hello body. Refuses oversized session IDs or cookies, empty or oversized
    /// suite and compression lists, duplicate extensions and oversized extension blocks.
    /// Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if self.session_id.len() > MAX_SESSION_ID {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_be_bytes());
        out.extend_from_slice(&self.random);
        put_vec8(&mut out, &self.session_id)?;
        put_vec8(&mut out, &self.cookie)?;
        if self.cipher_suites.is_empty()
            || self.cipher_suites.len() > MAX_CIPHER_SUITES
            || self.compression_methods.is_empty()
            || self.compression_methods.len() > MAX_COMPRESSION_METHODS
        {
            return Err(Error::Unwritable);
        }
        let suites = &self.cipher_suites;
        out.extend_from_slice(&((suites.len() * 2) as u16).to_be_bytes());
        for s in suites {
            out.extend_from_slice(&s.to_be_bytes());
        }
        let methods = &self.compression_methods;
        put_vec8(&mut out, methods)?;
        put_extensions(&mut out, self.extensions.as_deref())?;
        dst.extend_from_slice(&out);
        Ok(())
    }
}

impl Wire for ServerHello {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a ServerHello body.
    /// Refuses malformed or trailing input.
    fn parse(b: &[u8]) -> Result<ServerHello, Error> {
        let mut r = Reader::new(b);
        let version = r.u16_be()?;
        let random = random(&mut r)?;
        let session_id = session_id(&mut r)?;
        let cipher_suite = r.u16_be()?;
        let compression_method = r.u8()?;
        let extensions = extensions(&mut r)?;
        Ok(ServerHello {
            version,
            random,
            session_id,
            cipher_suite,
            compression_method,
            extensions,
        })
    }

    /// Appends the hello body. Refuses oversized session IDs, duplicate extensions and
    /// oversized extension blocks. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if self.session_id.len() > MAX_SESSION_ID {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        out.extend_from_slice(&self.version.to_be_bytes());
        out.extend_from_slice(&self.random);
        put_vec8(&mut out, &self.session_id)?;
        out.extend_from_slice(&self.cipher_suite.to_be_bytes());
        out.push(self.compression_method);
        put_extensions(&mut out, self.extensions.as_deref())?;
        dst.extend_from_slice(&out);
        Ok(())
    }
}

impl Wire for HelloVerifyRequest {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a HelloVerifyRequest body.
    /// Refuses malformed or trailing input.
    fn parse(b: &[u8]) -> Result<HelloVerifyRequest, Error> {
        let mut r = Reader::new(b);
        let version = r.u16_be()?;
        let cookie = r.length_prefixed_u8()?.to_vec();
        if r.remaining() != 0 {
            return Err(Error::BodyTrailing);
        }
        Ok(HelloVerifyRequest { version, cookie })
    }

    /// Appends the version and cookie. Refuses cookies above 255 bytes.
    /// Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = self.version.to_be_bytes().to_vec();
        put_vec8(&mut out, &self.cookie)?;
        dst.extend_from_slice(&out);
        Ok(())
    }
}

/// The complete handshake fragments in one record payload.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fragments(
    /// Fragments in record order.
    pub Vec<Fragment>,
);

impl Wire for Fragments {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads every fragment. Refuses invalid fragments, incomplete input and excess fragment counts.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let mut out = Vec::new();
        let mut at = 0;
        while at < b.len() {
            if out.len() == MAX_FRAGMENTS_PER_RECORD {
                return Err(Error::TooManyFragments);
            }
            let (f, used) = Fragment::parse_prefix(&b[at..])?;
            out.push(f);
            at += used;
        }
        Ok(Self(out))
    }

    /// Appends every fragment. Refuses invalid values and more than [`MAX_FRAGMENTS_PER_RECORD`].
    /// Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if self.0.len() > MAX_FRAGMENTS_PER_RECORD {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        for fragment in &self.0 {
            fragment.write(&mut out)?;
        }
        dst.extend_from_slice(&out);
        Ok(())
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        ClientHello, Datagram, Error, Fragment, Fragments, Handshake, HelloVerifyRequest,
        MAX_MESSAGE_LEN, MAX_REASSEMBLY_BYTES, Reassembler, Record, ServerHello,
    };
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::test_support::assert_write;

    /// Checks the wire contracts for records, fragments, messages and hellos.
    pub fn wire(data: &[u8]) {
        if let Ok(value) = Datagram::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Fragment::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Fragments::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Handshake::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = ClientHello::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = ServerHello::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = HelloVerifyRequest::parse(data) {
            assert_write(&value).unwrap();
        }
    }

    /// Checks records read with a runtime CID length.
    pub fn records(data: &[u8], cid_len: u8) {
        if let Ok(record) = Record::read(data, cid_len) {
            let datagram = record.datagram(cid_len).unwrap();
            let _ = assert_write(&datagram);
            assert_eq!(datagram.to_bytes().unwrap(), data);
        }
        if let Ok(records) = Datagram::read(data, cid_len) {
            let datagram = Datagram::new(&records, cid_len).unwrap();
            let _ = assert_write(&datagram);
            assert_eq!(datagram.to_bytes().unwrap(), data);
        }
    }

    /// Checks records built with a runtime CID length and strict datagrams.
    pub fn record_values(built: &[Record], cid_len: u8) {
        for record in built {
            if let Ok(datagram) = record.datagram(cid_len) {
                let _ = assert_write(&datagram);
                assert_eq!(
                    Record::read(&datagram.to_bytes().unwrap(), cid_len).as_ref(),
                    Ok(record)
                );
            }
        }
        if let Ok(datagram) = Datagram::new(built, cid_len) {
            let _ = assert_write(&datagram);
            assert_eq!(
                Datagram::read(&datagram.to_bytes().unwrap(), cid_len).as_deref(),
                Ok(built)
            );
        }
    }

    /// Checks fragment identity, reassembly limits and next-message progress.
    pub fn fragments(data: &[u8], msg_type: u8) {
        if let Ok(Fragments(fragments)) = Fragments::parse(data) {
            let bytes: Vec<u8> = fragments
                .iter()
                .flat_map(|f| f.to_bytes().unwrap())
                .collect();
            assert_eq!(bytes, data);
            let mut r = Reassembler::new();
            for f in &fragments {
                let _ = r.add(f);
                assert!(r.buffered() <= MAX_REASSEMBLY_BYTES);
                while let Some(m) = r.next_message() {
                    let _ = m.parse_body();
                    let _ = assert_write(&m);
                }
            }
            let next = Handshake {
                msg_type,
                message_seq: r.next_seq(),
                body: data[..data.len().min(MAX_MESSAGE_LEN)].to_vec(),
            };
            match r.add(&next.to_fragment().unwrap()) {
                Ok(_) => assert!(r.next_message().is_some()),
                Err(e) => assert_eq!(e, Error::FragmentConflict),
            }
            assert!(r.buffered() <= MAX_REASSEMBLY_BYTES);
        }
    }

    /// Checks a complete message sent in the supplied fragment order.
    pub fn reassemble(message: &Handshake, fragments: &[Fragment]) {
        let mut r = Reassembler::new();
        for f in fragments {
            let _ = assert_write(f);
            let f = Fragment::parse(&f.to_bytes().unwrap()).unwrap();
            r.add(&f).unwrap();
        }
        assert_eq!(r.next_message().as_ref(), Some(message));
        assert_eq!(r.buffered(), 0);
    }

    /// Checks hello body identity and public accessors.
    pub fn hellos(data: &[u8]) {
        if let Ok(h) = ClientHello::parse(data) {
            assert_eq!(h.to_bytes().unwrap(), data);
            assert!(!h.cipher_suites.is_empty() && !h.compression_methods.is_empty());
            let _ = h.supported_versions();
        }
        if let Ok(h) = ServerHello::parse(data) {
            assert_eq!(h.to_bytes().unwrap(), data);
            let _ = (h.selected_version(), h.is_hello_retry_request());
        }
        if let Ok(h) = HelloVerifyRequest::parse(data) {
            assert_eq!(h.to_bytes().unwrap(), data);
        }
    }
}

