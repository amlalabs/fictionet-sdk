//! MongoDB: reading and writing BSON documents and wire protocol messages,
//! with no I/O.
//!
//! `Document` and `Message` implement `Wire`, and `codec::Frames<Message>`
//! decodes the stream. There is no database session, authentication, query
//! engine, or server layer. OP_COMPRESSED payloads are kept without decompression.
//!
//! A MongoDB client talks to a server over TCP, usually on port 27017. Each
//! message starts with a 16-byte header that gives its length, its request
//! ID, the request it answers, and its op code. Clients send commands as
//! OP_MSG messages, which carry BSON documents: a command such as
//! `{ find: "users", filter: { name: "ada" }, $db: "app" }` goes out, and a
//! document such as `{ cursor: {...}, ok: 1.0 }` comes back. A client may
//! open a connection with the legacy OP_QUERY handshake, which a server
//! answers with an OP_REPLY. This module follows the MongoDB Wire Protocol
//! reference and the BSON 1.1 specification at bsonspec.org.
//!
//! A world that plays a database server passes bytes from a
//! [`tcp`](fictionet::stdlib::network::tcp) connection to
//! [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream), reads each message's command document,
//! and writes the reply's bytes back to the connection. Which databases
//! and collections exist, and what they hold, is up to world code.
//!
//! Every reader checks lengths, nesting and sizes, because the agent can
//! send any bytes it likes. Documents nest at most [`MAX_DEPTH`] deep and
//! hold at most [`MAX_DOCUMENT_SIZE`] bytes ([`MAX_COMMAND_SIZE`] for a
//! command or reply document in a message), and a message holds at most
//! [`MAX_MESSAGE_SIZE`] bytes. The stream holds at most one message's
//! bytes. OP_MSG checksums (CRC-32C) are checked and
//! written. Compressed messages (OP_COMPRESSED) are reported with their
//! compressor and bytes, not decompressed. Every writer checks the same
//! limits, so what it writes always reads back. The faults that end a
//! [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) stream are
//! [`FrameError::Length`] and [`FrameError::SectionKind`]. Other body
//! faults are [`Error`] items and leave the next frame readable.
//! Standalone [`Wire`] operations use [`Error`] for every fault.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::protocols::mongodb::{Body, Bson, Document, Message, Msg, Reply};
//! use fictionet::stdlib::codec::{Stream, Wire};
//!
//! /// Answers the handshake and `ping`, and nothing else.
//! fn answer(request: &Message, next_id: i32) -> Message {
//!     let ok = Document::new().with("ok", Bson::Double(1.0));
//!     let body = match &request.body {
//!         Body::Query(q) if q.collection == "admin.$cmd" => {
//!             let hello = ok.with("isWritablePrimary", Bson::Boolean(true)).with("maxWireVersion", Bson::Int32(21));
//!             Body::Reply(Reply::new(vec![hello]))
//!         }
//!         Body::Msg(m) if m.body.get("ping").is_some() => Body::Msg(Msg::new(ok)),
//!         _ => {
//!             let error = Document::new()
//!                 .with("ok", Bson::Double(0.0))
//!                 .with("errmsg", Bson::String("no such command".into()));
//!             Body::Msg(Msg::new(error))
//!         }
//!     };
//!     request.reply(next_id, body)
//! }
//!
//! // A client's ping, as its bytes come off the connection.
//! let ping = Document::new().with("ping", Bson::Int32(1)).with("$db", Bson::String("admin".into()));
//! let bytes = Message { request_id: 7, response_to: 0, body: Body::Msg(Msg::new(ping)) }.to_bytes().unwrap();
//! // The header, the flag bits, a section kind byte and a 30-byte document.
//! assert_eq!(bytes.len(), 16 + 4 + 1 + 30);
//! assert_eq!(bytes[12..16], [0xdd, 0x07, 0, 0]); // op code 2013, OP_MSG
//!
//! let mut stream = Stream::new(Frames::<Message>::new());
//! for b in &bytes {
//!     assert_eq!(stream.push(std::slice::from_ref(b)), 1);
//! }
//! let request = stream.next().unwrap().unwrap().unwrap();
//! let reply = answer(&request, 1);
//! assert_eq!(reply.response_to, 7);
//!
//! let out = reply.to_bytes().unwrap();
//! let back = Message::parse(&out).unwrap();
//! let Body::Msg(m) = back.body else { panic!("not an OP_MSG") };
//! assert_eq!(m.body.get("ok"), Some(&Bson::Double(1.0)));
//! ```

use fictionet::stdlib::codec::Reader;
use fictionet::stdlib::codec::crc32c::checksum as crc32c;

use fictionet::stdlib::codec::Wire;

/// The TCP port MongoDB servers listen on.
pub const PORT: u16 = 27017;
/// The length of the message header: length, request ID, response-to ID
/// and op code, each a 4-byte little-endian integer.
pub const HEADER_LEN: usize = 16;
/// The longest message, header included. This is the `maxMessageSizeBytes`
/// a server reports in its handshake reply.
pub const MAX_MESSAGE_SIZE: usize = 48_000_000;
/// The largest BSON document. This is the `maxBsonObjectSize` a server
/// reports in its handshake reply. [`Document::parse`] and
/// [`Document::to_bytes`] hold documents to it, and so do messages for each
/// document of an OP_MSG document sequence.
pub const MAX_DOCUMENT_SIZE: usize = 16 * 1024 * 1024;
/// The largest command document: an OP_MSG body, an OP_QUERY's query and
/// fields, and each OP_REPLY document. It is [`MAX_DOCUMENT_SIZE`] plus
/// 16 KiB, as on a MongoDB server, so that a reply can carry a document of
/// the full size inside its cursor and other fields. Documents nested in a
/// command document are held to the same limit.
pub const MAX_COMMAND_SIZE: usize = MAX_DOCUMENT_SIZE + 16 * 1024;
/// How deep documents may nest. A top-level document is depth 1, and each
/// embedded document, array or JavaScript scope adds 1.
pub const MAX_DEPTH: usize = 100;
/// The most elements one document, or all the documents of one message,
/// may hold, nested elements included. It bounds the memory a parse takes.
pub const MAX_ELEMENTS: usize = 1_000_000;
/// The most documents one OP_MSG document sequence, or one OP_REPLY, may
/// carry. This is the `maxWriteBatchSize` a server reports. All the
/// sequences of one OP_MSG together may carry twice as many, room for a
/// `bulkWrite` with a full batch in `ops` and a namespace for each in
/// `nsInfo`.
pub const MAX_DOCUMENTS: usize = 100_000;
/// The most document sequences one OP_MSG may carry. Clients send one or
/// two, such as `ops` and `nsInfo` for a `bulkWrite`.
pub const MAX_SEQUENCES: usize = 64;

/// Op codes, the header's last field, which says what the message is.
pub mod op_code {
    /// A reply to an OP_QUERY. Legacy, kept for the handshake.
    pub const REPLY: i32 = 1;
    /// A legacy update, removed in MongoDB 5.1.
    pub const UPDATE: i32 = 2001;
    /// A legacy insert, removed in MongoDB 5.1.
    pub const INSERT: i32 = 2002;
    /// A query. Legacy, kept for the handshake.
    pub const QUERY: i32 = 2004;
    /// A legacy request for more cursor results, removed in MongoDB 5.1.
    pub const GET_MORE: i32 = 2005;
    /// A legacy delete, removed in MongoDB 5.1.
    pub const DELETE: i32 = 2006;
    /// A legacy request to close cursors, removed in MongoDB 5.1.
    pub const KILL_CURSORS: i32 = 2007;
    /// Another message, compressed.
    pub const COMPRESSED: i32 = 2012;
    /// A command or its reply: the message every current client sends.
    pub const MSG: i32 = 2013;
}

/// OP_MSG flag bits. Bits 0 to 15 are required: a reader must refuse a
/// message with one it does not know. Bits 16 to 31 are optional: a reader
/// ignores the ones it does not know and drops them from [`Msg::flags`],
/// and a writer refuses any bit not in [`KNOWN`](flag::KNOWN), since a sender must set
/// unused bits to 0.
pub mod flag {
    /// The message ends with a CRC-32C checksum.
    pub const CHECKSUM_PRESENT: u32 = 1 << 0;
    /// Another message follows without a request for it.
    pub const MORE_TO_COME: u32 = 1 << 1;
    /// The client can take several replies to one request.
    pub const EXHAUST_ALLOWED: u32 = 1 << 16;
    /// The required bits, 0 to 15.
    pub const REQUIRED: u32 = 0xffff;
    /// Every bit this module knows.
    pub const KNOWN: u32 = CHECKSUM_PRESENT | MORE_TO_COME | EXHAUST_ALLOWED;
}

/// The type bytes of BSON elements.
pub mod element_type {
    /// BSON double type.
    pub const DOUBLE: u8 = 0x01;
    /// BSON string type.
    pub const STRING: u8 = 0x02;
    /// BSON document type.
    pub const DOCUMENT: u8 = 0x03;
    /// BSON array type.
    pub const ARRAY: u8 = 0x04;
    /// BSON binary type.
    pub const BINARY: u8 = 0x05;
    /// BSON undefined type.
    pub const UNDEFINED: u8 = 0x06;
    /// BSON object id type.
    pub const OBJECT_ID: u8 = 0x07;
    /// BSON boolean type.
    pub const BOOLEAN: u8 = 0x08;
    /// BSON date time type.
    pub const DATE_TIME: u8 = 0x09;
    /// BSON null type.
    pub const NULL: u8 = 0x0a;
    /// BSON regex type.
    pub const REGEX: u8 = 0x0b;
    /// BSON db pointer type.
    pub const DB_POINTER: u8 = 0x0c;
    /// BSON javascript type.
    pub const JAVASCRIPT: u8 = 0x0d;
    /// BSON symbol type.
    pub const SYMBOL: u8 = 0x0e;
    /// BSON javascript with scope type.
    pub const JAVASCRIPT_WITH_SCOPE: u8 = 0x0f;
    /// BSON int32 type.
    pub const INT32: u8 = 0x10;
    /// BSON timestamp type.
    pub const TIMESTAMP: u8 = 0x11;
    /// BSON int64 type.
    pub const INT64: u8 = 0x12;
    /// BSON decimal128 type.
    pub const DECIMAL128: u8 = 0x13;
    /// BSON min key type.
    pub const MIN_KEY: u8 = 0xff;
    /// BSON max key type.
    pub const MAX_KEY: u8 = 0x7f;
}

/// Compressor IDs an OP_COMPRESSED message may name.
pub mod compressor {
    /// No compression: the bytes are the message as is.
    pub const NOOP: u8 = 0;
    /// Snappy.
    pub const SNAPPY: u8 = 1;
    /// zlib.
    pub const ZLIB: u8 = 2;
    /// Zstandard.
    pub const ZSTD: u8 = 3;
}

/// One BSON value.
///
/// Values compare exactly: doubles compare by their bits, so a NaN equals
/// the same NaN, and 0.0 and -0.0 differ.
#[derive(Clone, Debug)]
pub enum Bson {
    /// A 64-bit IEEE 754 float.
    Double(f64),
    /// A UTF-8 string. It may hold zero bytes.
    String(String),
    /// An embedded document.
    Document(Document),
    /// An array. On the wire it is a document whose keys are "0", "1" and
    /// so on, in order. A reader refuses any other keys, and a writer
    /// writes them.
    Array(Vec<Bson>),
    /// Binary data and its subtype (0 for generic, 4 for a UUID, and so on).
    /// Under the old subtype 2, the bytes must start with a 4-byte
    /// little-endian length that counts the bytes after it.
    Binary {
        /// The subtype byte.
        subtype: u8,
        /// The bytes.
        bytes: Vec<u8>,
    },
    /// Undefined. A historical BSON wire type.
    Undefined,
    /// A 12-byte ObjectId.
    ObjectId([u8; 12]),
    /// A boolean.
    Boolean(bool),
    /// A UTC time, in milliseconds since the Unix epoch.
    DateTime(i64),
    /// Null.
    Null,
    /// A regular expression. Neither part may hold a zero byte, and the
    /// options must be in alphabetical order, each at most once.
    Regex {
        /// The pattern.
        pattern: String,
        /// The options, such as "i" or "ms".
        options: String,
    },
    /// A reference to a document in another collection. A historical BSON wire type.
    DbPointer {
        /// The collection's namespace.
        namespace: String,
        /// The document's ObjectId.
        id: [u8; 12],
    },
    /// JavaScript code.
    JavaScript(String),
    /// A symbol. A historical BSON wire type.
    Symbol(String),
    /// JavaScript code and the variables in scope for it. A historical BSON wire type.
    JavaScriptWithScope {
        /// The code.
        code: String,
        /// The variables.
        scope: Document,
    },
    /// A 32-bit integer.
    Int32(i32),
    /// A replication timestamp. On the wire it is one 64-bit integer, the
    /// time in its high half.
    Timestamp {
        /// Seconds since the Unix epoch.
        time: u32,
        /// An ordinal among operations in the same second.
        increment: u32,
    },
    /// A 64-bit integer.
    Int64(i64),
    /// A 128-bit IEEE 754 decimal, as its 16 little-endian bytes.
    Decimal128([u8; 16]),
    /// Compares lower than every other value.
    MinKey,
    /// Compares higher than every other value.
    MaxKey,
}

impl PartialEq for Bson {
    fn eq(&self, other: &Bson) -> bool {
        match (self, other) {
            (Bson::Double(a), Bson::Double(b)) => a.to_bits() == b.to_bits(),
            (Bson::String(a), Bson::String(b))
            | (Bson::JavaScript(a), Bson::JavaScript(b))
            | (Bson::Symbol(a), Bson::Symbol(b)) => a == b,
            (Bson::Document(a), Bson::Document(b)) => a == b,
            (Bson::Array(a), Bson::Array(b)) => a == b,
            (
                Bson::Binary {
                    subtype: s,
                    bytes: a,
                },
                Bson::Binary {
                    subtype: t,
                    bytes: b,
                },
            ) => s == t && a == b,
            (Bson::Undefined, Bson::Undefined)
            | (Bson::Null, Bson::Null)
            | (Bson::MinKey, Bson::MinKey)
            | (Bson::MaxKey, Bson::MaxKey) => true,
            (Bson::ObjectId(a), Bson::ObjectId(b)) => a == b,
            (Bson::Boolean(a), Bson::Boolean(b)) => a == b,
            (Bson::DateTime(a), Bson::DateTime(b)) | (Bson::Int64(a), Bson::Int64(b)) => a == b,
            (
                Bson::Regex {
                    pattern: p,
                    options: o,
                },
                Bson::Regex {
                    pattern: q,
                    options: r,
                },
            ) => p == q && o == r,
            (
                Bson::DbPointer {
                    namespace: n,
                    id: a,
                },
                Bson::DbPointer {
                    namespace: m,
                    id: b,
                },
            ) => n == m && a == b,
            (
                Bson::JavaScriptWithScope { code: c, scope: s },
                Bson::JavaScriptWithScope { code: d, scope: t },
            ) => c == d && s == t,
            (Bson::Int32(a), Bson::Int32(b)) => a == b,
            (
                Bson::Timestamp {
                    time: t,
                    increment: i,
                },
                Bson::Timestamp {
                    time: u,
                    increment: j,
                },
            ) => t == u && i == j,
            (Bson::Decimal128(a), Bson::Decimal128(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Bson {}

impl Bson {
    /// The type byte this value is written with.
    pub fn element_type(&self) -> u8 {
        use element_type as t;
        match self {
            Bson::Double(_) => t::DOUBLE,
            Bson::String(_) => t::STRING,
            Bson::Document(_) => t::DOCUMENT,
            Bson::Array(_) => t::ARRAY,
            Bson::Binary { .. } => t::BINARY,
            Bson::Undefined => t::UNDEFINED,
            Bson::ObjectId(_) => t::OBJECT_ID,
            Bson::Boolean(_) => t::BOOLEAN,
            Bson::DateTime(_) => t::DATE_TIME,
            Bson::Null => t::NULL,
            Bson::Regex { .. } => t::REGEX,
            Bson::DbPointer { .. } => t::DB_POINTER,
            Bson::JavaScript(_) => t::JAVASCRIPT,
            Bson::Symbol(_) => t::SYMBOL,
            Bson::JavaScriptWithScope { .. } => t::JAVASCRIPT_WITH_SCOPE,
            Bson::Int32(_) => t::INT32,
            Bson::Timestamp { .. } => t::TIMESTAMP,
            Bson::Int64(_) => t::INT64,
            Bson::Decimal128(_) => t::DECIMAL128,
            Bson::MinKey => t::MIN_KEY,
            Bson::MaxKey => t::MAX_KEY,
        }
    }

    /// The text of a [`Bson::String`], or `None` for any other value.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Bson::String(s) => Some(s),
            _ => None,
        }
    }

    /// The value of a [`Bson::Int32`], or `None` for any other value.
    pub fn as_i32(&self) -> Option<i32> {
        match self {
            Bson::Int32(v) => Some(*v),
            _ => None,
        }
    }

    /// The value of a [`Bson::Int64`], or `None` for any other value.
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Bson::Int64(v) => Some(*v),
            _ => None,
        }
    }

    /// The value of a [`Bson::Double`], or `None` for any other value.
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Bson::Double(v) => Some(*v),
            _ => None,
        }
    }

    /// The value of a [`Bson::Boolean`], or `None` for any other value.
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Bson::Boolean(v) => Some(*v),
            _ => None,
        }
    }

    /// The document of a [`Bson::Document`], or `None` for any other value.
    pub fn as_document(&self) -> Option<&Document> {
        match self {
            Bson::Document(d) => Some(d),
            _ => None,
        }
    }

    /// The values of a [`Bson::Array`], or `None` for any other value.
    pub fn as_array(&self) -> Option<&[Bson]> {
        match self {
            Bson::Array(v) => Some(v),
            _ => None,
        }
    }
}

/// A BSON document: keys and values, in the order they were written. Keys
/// may repeat, as they may on the wire. A key may not hold a zero byte.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Document(
    /// Elements in wire order.
    pub Vec<(String, Bson)>,
);

/// Why bytes are not a BSON document or a message, or why a document or
/// message cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A BSON length or value runs past the bytes there are.
    BsonTruncated,
    /// Bytes remain after a BSON document.
    BsonTrailing,
    /// A BSON length field is out of range: a document under 5 bytes or
    /// over its limit ([`MAX_DOCUMENT_SIZE`], or [`MAX_COMMAND_SIZE`] for a
    /// command document in a message), a string under 1 byte, a negative
    /// binary length, or a JavaScript-with-scope length that does not
    /// match what it holds.
    BsonLength(i32),
    /// A document or string does not end with a zero byte, a key or regex
    /// part has none, or a document's elements end before its length says.
    Terminator,
    /// An element type this module does not know.
    Type(u8),
    /// A string, key or regex part is not UTF-8.
    Utf8,
    /// A boolean byte other than 0 or 1.
    Bool(u8),
    /// Documents nest deeper than [`MAX_DEPTH`].
    Depth,
    /// More elements than [`MAX_ELEMENTS`].
    TooManyElements,
    /// An array's keys are not "0", "1", "2" and so on, in order.
    ArrayKey,
    /// Binary data of the old subtype 2 does not start with a 4-byte
    /// length that counts the bytes after it.
    OldBinary,
    /// Regex options are not in alphabetical order, or one repeats.
    RegexOptions,
    /// The value cannot be written without changing it.
    Unwritable,
    /// The message length field is under [`HEADER_LEN`] or over the
    /// largest message allowed. The stream reports [`FrameError::Length`]
    /// for this fault.
    Length(i32),
    /// A field runs past the end of the message.
    Truncated,
    /// Bytes are left after what the op code holds.
    Trailing,
    /// An OP_MSG sets a required flag bit this module does not know.
    Flags(u32),
    /// An OP_MSG section kind other than 0 or 1. This includes kind 2,
    /// which only servers use among themselves, and kind 3, telemetry a
    /// client sends only to a server that says it takes it. The OP_MSG
    /// specification says the connection must then be closed, so
    /// [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) stops here
    /// with [`FrameError::SectionKind`].
    SectionKind(u8),
    /// An OP_MSG has this many body sections, not exactly one.
    BodyCount(usize),
    /// An OP_MSG document sequence's size is out of range, or does not
    /// match the documents it holds.
    SequenceLength(i32),
    /// An OP_MSG checksum does not match its bytes.
    Checksum {
        /// The checksum of the bytes.
        expected: u32,
        /// The checksum the message carries.
        found: u32,
    },
    /// An OP_REPLY's document count is negative or does not match the
    /// documents it holds.
    NumberReturned(i32),
    /// More documents than [`MAX_DOCUMENTS`].
    TooManyDocuments,
    /// Two OP_MSG document sequences share an identifier.
    DuplicateIdentifier,
    /// An OP_MSG body has two top-level fields with the same name, or a
    /// document sequence's identifier names a field the body also has.
    DuplicateField,
    /// An OP_COMPRESSED message's uncompressed size is negative, larger
    /// than a message's bytes after its header may be, or, with the
    /// [`compressor::NOOP`] compressor, not the length of its bytes.
    UncompressedSize(i32),
    /// More OP_MSG document sequences than [`MAX_SEQUENCES`].
    TooManySequences,
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::BsonTrailing => f.write_str("bytes after BSON document"),
    Error::BsonTruncated => f.write_str("BSON runs past the end of its bytes"),
    Error::BsonLength(n) => write!(f, "BSON length field {n} out of range"),
    Error::Terminator => f.write_str("BSON document, string or name not terminated"),
    Error::Type(t) => write!(f, "unknown BSON element type 0x{t:02x}"),
    Error::Utf8 => f.write_str("BSON string is not UTF-8"),
    Error::Bool(b) => write!(f, "BSON boolean byte {b}, not 0 or 1"),
    Error::Depth => write!(f, "BSON nests deeper than {MAX_DEPTH}"),
    Error::TooManyElements => write!(f, "more than {MAX_ELEMENTS} BSON elements"),
    Error::ArrayKey => f.write_str("BSON array keys are not 0, 1, 2 and so on"),
    Error::OldBinary => {
        f.write_str("BSON binary subtype 2 length does not match its bytes")
    }
    Error::RegexOptions => f.write_str("BSON regex options are not in alphabetical order"),
    Error::Length(n) => write!(f, "message length {n} out of range"),
    Error::Truncated => f.write_str("a field runs past the end of the message"),
    Error::Trailing => f.write_str("bytes left at the end of the message"),
    Error::Flags(b) => write!(f, "unknown required OP_MSG flag bits in 0x{b:08x}"),
    Error::SectionKind(k) => write!(f, "unknown OP_MSG section kind {k}"),
    Error::BodyCount(n) => write!(f, "{n} OP_MSG body sections, not 1"),
    Error::SequenceLength(n) => write!(f, "OP_MSG document sequence size {n} out of range"),
    Error::Checksum { expected, found } => {
        write!(
            f,
            "OP_MSG checksum 0x{found:08x}, expected 0x{expected:08x}"
        )
    }
    Error::NumberReturned(n) => {
        write!(f, "OP_REPLY says {n} documents, which does not match")
    }
    Error::TooManyDocuments => {
        write!(f, "more than {MAX_DOCUMENTS} documents in one message")
    }
    Error::DuplicateIdentifier => {
        f.write_str("two OP_MSG document sequences share an identifier")
    }
    Error::TooManySequences => {
        write!(f, "more than {MAX_SEQUENCES} OP_MSG document sequences")
    }
    Error::DuplicateField => f.write_str("an OP_MSG body field is given twice"),
    Error::UncompressedSize(n) => {
        write!(f, "OP_COMPRESSED uncompressed size {n} out of range")
    }
});

/// A fault that ends a MongoDB message stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// The message length field is under [`HEADER_LEN`] or over the
    /// configured limit.
    Length(i32),
    /// An OP_MSG section kind other than 0 or 1. The specification
    /// requires closing the connection for an unsupported section kind.
    SectionKind(u8),
}
fictionet::error_display!(FrameError, f, {
    FrameError::Length(n) => write!(f, "message length {n} out of range"),
    FrameError::SectionKind(k) => write!(f, "unknown OP_MSG section kind {k}"),
});

impl Document {
    /// An empty document.
    pub fn new() -> Document {
        Document::default()
    }

    /// The document with `key` and `value` added at the end.
    pub fn with(mut self, key: impl Into<String>, value: Bson) -> Document {
        self.0.push((key.into(), value));
        self
    }

    /// Adds `key` and `value` at the end.
    pub fn push(&mut self, key: impl Into<String>, value: Bson) {
        self.0.push((key.into(), value));
    }

    /// The value of the first element named `key`.
    pub fn get(&self, key: &str) -> Option<&Bson> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// The value of the first element named `key`, to change.
    pub fn get_mut(&mut self, key: &str) -> Option<&mut Bson> {
        self.0.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// The keys and values, in order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &Bson)> {
        self.0.iter().map(|(k, v)| (k.as_str(), v))
    }

    /// The first key, which names the command in a command document.
    pub fn command_name(&self) -> Option<&str> {
        self.0.first().map(|(k, _)| k.as_str())
    }

    /// How many elements the document holds, not counting nested ones.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the document holds no elements.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl Wire for Document {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one BSON document. Refuses trailing bytes, invalid elements,
    /// and documents beyond the size, nesting, or element limits.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let mut budget = MAX_ELEMENTS;
        let (doc, used) = parse_document(b, 1, MAX_DOCUMENT_SIZE, &mut budget)?;
        if used != b.len() {
            return Err(Error::BsonTrailing);
        }
        Ok(doc)
    }

    /// Appends a document. Refuses invalid binary lengths, regex options,
    /// zero bytes in names, and values beyond the reader's limits.
    /// Leaves the destination unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let start = out.len();
        let mut budget = MAX_ELEMENTS;
        if write_top(self, MAX_DOCUMENT_SIZE, &mut budget, out).is_err() {
            out.truncate(start);
            return Err(Error::Unwritable);
        }
        Ok(())
    }
}

trait ReadFields<'a> {
    fn cstring(&mut self) -> Result<String, Error>;
    fn string(&mut self) -> Result<String, Error>;
    fn document(&mut self, depth: usize, max: usize, budget: &mut usize)
    -> Result<Document, Error>;
}

impl<'a> ReadFields<'a> for Reader<'a> {
    /// A zero-terminated UTF-8 string.
    fn cstring(&mut self) -> Result<String, Error> {
        let mut probe = self.clone();
        let bytes = probe.nul_bytes().map_err(|_| Error::Terminator)?;
        let s = std::str::from_utf8(bytes).map_err(|_| Error::Utf8)?;
        *self = probe;
        Ok(s.to_owned())
    }

    /// A BSON string: a length that counts the trailing zero, the bytes,
    /// and the zero.
    fn string(&mut self) -> Result<String, Error> {
        let n = self.i32_le().map_err(|_| Error::BsonTruncated)?;
        if n < 1 {
            return Err(Error::BsonLength(n));
        }
        let bytes = self.take(n as usize).map_err(|_| Error::BsonTruncated)?;
        let (&last, text) = bytes.split_last().ok_or(Error::BsonTruncated)?;
        if last != 0 {
            return Err(Error::Terminator);
        }
        std::str::from_utf8(text)
            .map(str::to_owned)
            .map_err(|_| Error::Utf8)
    }

    /// The document at the cursor, one level deeper than `depth`.
    fn document(
        &mut self,
        depth: usize,
        max: usize,
        budget: &mut usize,
    ) -> Result<Document, Error> {
        let next = depth.checked_add(1).ok_or(Error::Depth)?;
        let (doc, used) = parse_document(self.clone().rest(), next, max, budget)?;
        self.skip(used).map_err(|_| Error::BsonTruncated)?;
        Ok(doc)
    }
}

/// Reads a document at `depth` from the start of `b`, at most `max` bytes,
/// taking one element from `budget` for each element it holds.
fn parse_document(
    b: &[u8],
    depth: usize,
    max: usize,
    budget: &mut usize,
) -> Result<(Document, usize), Error> {
    if depth > MAX_DEPTH {
        return Err(Error::Depth);
    }
    let head: [u8; 4] = b
        .get(..4)
        .and_then(|h| h.try_into().ok())
        .ok_or(Error::BsonTruncated)?;
    let len = i32::from_le_bytes(head);
    if len < 5 || len as usize > max {
        return Err(Error::BsonLength(len));
    }
    let len = len as usize;
    let whole = b.get(..len).ok_or(Error::BsonTruncated)?;
    let (&last, inner) = whole.split_last().ok_or(Error::BsonTruncated)?;
    if last != 0 {
        return Err(Error::Terminator);
    }
    let mut r = Reader::new(&inner[4..]);
    let mut elements = Vec::new();
    while !r.is_empty() {
        let ty = r.u8().map_err(|_| Error::BsonTruncated)?;
        if ty == 0 {
            return Err(Error::Terminator);
        }
        *budget = budget.checked_sub(1).ok_or(Error::TooManyElements)?;
        let key = r.cstring()?;
        let value = parse_value(&mut r, ty, depth, max, budget)?;
        elements.push((key, value));
    }
    Ok((Document(elements), len))
}

fn parse_value(
    r: &mut Reader<'_>,
    ty: u8,
    depth: usize,
    max: usize,
    budget: &mut usize,
) -> Result<Bson, Error> {
    use element_type as t;
    const T: Error = Error::BsonTruncated;
    Ok(match ty {
        t::DOUBLE => Bson::Double(f64::from_le_bytes(r.array().map_err(|_| T)?)),
        t::STRING => Bson::String(r.string()?),
        t::DOCUMENT => Bson::Document(r.document(depth, max, budget)?),
        t::ARRAY => {
            let doc = r.document(depth, max, budget)?;
            let mut values = Vec::with_capacity(doc.0.len());
            for (i, (key, value)) in doc.0.into_iter().enumerate() {
                if !is_index(&key, i) {
                    return Err(Error::ArrayKey);
                }
                values.push(value);
            }
            Bson::Array(values)
        }
        t::BINARY => {
            let n = r.i32_le().map_err(|_| T)?;
            if n < 0 {
                return Err(Error::BsonLength(n));
            }
            let subtype = r.u8().map_err(|_| T)?;
            let bytes = r.take(n as usize).map_err(|_| T)?;
            check_binary(subtype, bytes)?;
            Bson::Binary {
                subtype,
                bytes: bytes.to_vec(),
            }
        }
        t::UNDEFINED => Bson::Undefined,
        t::OBJECT_ID => Bson::ObjectId(r.array().map_err(|_| T)?),
        t::BOOLEAN => match r.u8().map_err(|_| T)? {
            0 => Bson::Boolean(false),
            1 => Bson::Boolean(true),
            b => return Err(Error::Bool(b)),
        },
        t::DATE_TIME => Bson::DateTime(r.i64_le().map_err(|_| T)?),
        t::NULL => Bson::Null,
        t::REGEX => {
            let pattern = r.cstring()?;
            let options = r.cstring()?;
            check_regex_options(&options)?;
            Bson::Regex { pattern, options }
        }
        t::DB_POINTER => {
            let namespace = r.string()?;
            Bson::DbPointer {
                namespace,
                id: r.array().map_err(|_| T)?,
            }
        }
        t::JAVASCRIPT => Bson::JavaScript(r.string()?),
        t::SYMBOL => Bson::Symbol(r.string()?),
        t::JAVASCRIPT_WITH_SCOPE => {
            // The total length counts itself, the string and the document.
            let total = r.i32_le().map_err(|_| T)?;
            if total < 14 {
                return Err(Error::BsonLength(total));
            }
            let body = r.take(total as usize - 4).map_err(|_| T)?;
            let mut inner = Reader::new(body);
            let code = inner.string()?;
            let scope = inner.document(depth, max, budget)?;
            if !inner.is_empty() {
                return Err(Error::BsonLength(total));
            }
            Bson::JavaScriptWithScope { code, scope }
        }
        t::INT32 => Bson::Int32(r.i32_le().map_err(|_| T)?),
        t::TIMESTAMP => {
            let v = r.u64_le().map_err(|_| T)?;
            Bson::Timestamp {
                time: (v >> 32) as u32,
                increment: v as u32,
            }
        }
        t::INT64 => Bson::Int64(r.i64_le().map_err(|_| T)?),
        t::DECIMAL128 => Bson::Decimal128(r.array().map_err(|_| T)?),
        t::MIN_KEY => Bson::MinKey,
        t::MAX_KEY => Bson::MaxKey,
        other => return Err(Error::Type(other)),
    })
}

/// Where a writer must stop: the largest document allowed, and the
/// length `out` may not pass, which is that much past the start of the
/// outermost document being written. Every write that can be long checks
/// it first, so a writer gives up before it holds much more than `max`.
#[derive(Clone, Copy)]
struct Limit {
    max: usize,
    end: usize,
}

impl Limit {
    /// Fails if adding `n` bytes to `out` would pass the end.
    fn room(self, out: &[u8], n: usize) -> Result<(), Error> {
        let at = out.len().saturating_add(n);
        if at > self.end {
            Err(Error::Unwritable)
        } else {
            Ok(())
        }
    }
}

/// Writes `doc` as an outermost document of at most `max` bytes.
fn write_top(
    doc: &Document,
    max: usize,
    budget: &mut usize,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let limit = Limit {
        max,
        end: out.len().saturating_add(max),
    };
    write_document(doc, 1, limit, budget, out)
}

fn write_document(
    doc: &Document,
    depth: usize,
    limit: Limit,
    budget: &mut usize,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    write_elements(
        doc.0.iter().map(|(k, v)| (k.as_str(), v)),
        depth,
        limit,
        budget,
        out,
    )
}

/// Writes a document holding `elements`, with the same checks the reader
/// makes: depth, element count and size.
fn write_elements<'a, K: AsRef<str>>(
    elements: impl Iterator<Item = (K, &'a Bson)>,
    depth: usize,
    limit: Limit,
    budget: &mut usize,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    if depth > MAX_DEPTH {
        return Err(Error::Depth);
    }
    let start = out.len();
    limit.room(out, 5)?;
    out.extend_from_slice(&[0; 4]);
    for (key, value) in elements {
        *budget = budget.checked_sub(1).ok_or(Error::TooManyElements)?;
        let key = key.as_ref();
        limit.room(out, key.len().saturating_add(2))?;
        out.push(value.element_type());
        write_cstring(key, out)?;
        write_value(value, depth, limit, budget, out)?;
        // The trailing zero is still to come.
        let len = out.len() - start + 1;
        if len > limit.max {
            return Err(Error::Unwritable);
        }
        limit.room(out, 1)?;
    }
    out.push(0);
    let len = out.len() - start;
    out[start..start + 4].copy_from_slice(&(len as i32).to_le_bytes());
    Ok(())
}

fn write_value(
    value: &Bson,
    depth: usize,
    limit: Limit,
    budget: &mut usize,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let next = depth.checked_add(1).ok_or(Error::Depth)?;
    // Fixed-size values are at most 16 bytes; what follows each element
    // checks the limit again.
    match value {
        Bson::Double(v) => out.extend_from_slice(&v.to_le_bytes()),
        Bson::String(s) | Bson::JavaScript(s) | Bson::Symbol(s) => write_string(s, limit, out)?,
        Bson::Document(d) => write_document(d, next, limit, budget, out)?,
        Bson::Array(values) => write_elements(
            values.iter().enumerate().map(|(i, v)| (i.to_string(), v)),
            next,
            limit,
            budget,
            out,
        )?,
        Bson::Binary { subtype, bytes } => {
            limit.room(out, bytes.len().saturating_add(5))?;
            check_binary(*subtype, bytes)?;
            out.extend_from_slice(&(bytes.len() as i32).to_le_bytes());
            out.push(*subtype);
            out.extend_from_slice(bytes);
        }
        Bson::Undefined | Bson::Null | Bson::MinKey | Bson::MaxKey => {}
        Bson::ObjectId(id) => out.extend_from_slice(id),
        Bson::Boolean(b) => out.push(u8::from(*b)),
        Bson::DateTime(v) | Bson::Int64(v) => out.extend_from_slice(&v.to_le_bytes()),
        Bson::Regex { pattern, options } => {
            check_regex_options(options)?;
            limit.room(
                out,
                pattern
                    .len()
                    .saturating_add(options.len())
                    .saturating_add(2),
            )?;
            write_cstring(pattern, out)?;
            write_cstring(options, out)?;
        }
        Bson::DbPointer { namespace, id } => {
            write_string(namespace, limit, out)?;
            out.extend_from_slice(id);
        }
        Bson::JavaScriptWithScope { code, scope } => {
            let start = out.len();
            limit.room(out, 4)?;
            out.extend_from_slice(&[0; 4]);
            write_string(code, limit, out)?;
            write_document(scope, next, limit, budget, out)?;
            let total = out.len() - start;
            if total > limit.max {
                return Err(Error::Unwritable);
            }
            out[start..start + 4].copy_from_slice(&(total as i32).to_le_bytes());
        }
        Bson::Int32(v) => out.extend_from_slice(&v.to_le_bytes()),
        Bson::Timestamp { time, increment } => {
            let v = (u64::from(*time) << 32) | u64::from(*increment);
            out.extend_from_slice(&v.to_le_bytes());
        }
        Bson::Decimal128(d) => out.extend_from_slice(d),
    }
    Ok(())
}

/// Whether `key` is `i` written in decimal, as array keys are.
fn is_index(key: &str, i: usize) -> bool {
    let mut digits = [0u8; 20];
    let mut n = i;
    let mut at = digits.len();
    loop {
        at -= 1;
        digits[at] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    key.as_bytes() == &digits[at..]
}

/// Binary of the old subtype 2 holds a 4-byte length and that many bytes.
fn check_binary(subtype: u8, bytes: &[u8]) -> Result<(), Error> {
    if subtype != 2 {
        return Ok(());
    }
    let inner = bytes
        .get(..4)
        .map(|h| i32::from_le_bytes([h[0], h[1], h[2], h[3]]));
    match inner {
        Some(n) if usize::try_from(n).is_ok_and(|n| n == bytes.len() - 4) => Ok(()),
        _ => Err(Error::OldBinary),
    }
}

/// Regex options must be stored in alphabetical order. Each one appears
/// at most once.
fn check_regex_options(options: &str) -> Result<(), Error> {
    if options.as_bytes().windows(2).all(|w| w[0] < w[1]) {
        Ok(())
    } else {
        Err(Error::RegexOptions)
    }
}

/// A BSON string. The limit, at most [`MAX_COMMAND_SIZE`] past the
/// document's start, keeps its length within an `i32`.
fn write_string(s: &str, limit: Limit, out: &mut Vec<u8>) -> Result<(), Error> {
    limit.room(out, s.len().saturating_add(5))?;
    out.extend_from_slice(&(s.len() as i32 + 1).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
    out.push(0);
    Ok(())
}

/// A zero-terminated name. Callers check its size against their limit
/// first: a document's, or the message's.
fn write_cstring(s: &str, out: &mut Vec<u8>) -> Result<(), Error> {
    if s.as_bytes().contains(&0) {
        return Err(Error::Unwritable);
    }
    out.extend_from_slice(s.as_bytes());
    out.push(0);
    Ok(())
}

/// A message header's four fields, as they are on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// The whole message's length, header included.
    pub length: i32,
    /// Chosen by the sender to name this message.
    pub request_id: i32,
    /// The request ID this message answers, or 0.
    pub response_to: i32,
    /// What the message is: one of [`op_code`].
    pub op_code: i32,
}

impl Wire for Header {
    type ParseError = Error;
    type WriteError = std::convert::Infallible;

    /// Reads exactly 16 header bytes. Refuses incomplete or trailing bytes.
    /// Field values are left unchecked until the complete message is read.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        if b.len() > HEADER_LEN {
            return Err(Error::Trailing);
        }
        let mut r = Reader::new(b);
        let e = Error::Truncated;
        Ok(Header {
            length: r.i32_le().map_err(|_| e)?,
            request_id: r.i32_le().map_err(|_| e)?,
            response_to: r.i32_le().map_err(|_| e)?,
            op_code: r.i32_le().map_err(|_| e)?,
        })
    }

    /// Appends the four header fields without refusing any field value.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Self::WriteError> {
        for field in [self.length, self.request_id, self.response_to, self.op_code] {
            out.extend_from_slice(&field.to_le_bytes());
        }
        Ok(())
    }
}

/// One wire protocol message: the header's IDs and the body its op code
/// names. The length and op code are worked out from the body, so neither
/// is kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// Chosen by the sender to name this message.
    pub request_id: i32,
    /// The request ID this message answers, or 0 for a request.
    pub response_to: i32,
    /// What the message carries.
    pub body: Body,
}

/// What a message carries, by op code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// OP_MSG: a command or its reply.
    Msg(Msg),
    /// OP_QUERY: a legacy query, sent now only for the handshake.
    Query(Query),
    /// OP_REPLY: the answer to an OP_QUERY.
    Reply(Reply),
    /// OP_COMPRESSED: another message, compressed. It is not decompressed.
    Compressed(Compressed),
    /// Any other op code, with the bytes after the header unread. A writer
    /// refuses the op codes the other variants stand for.
    Other {
        /// The op code.
        op_code: i32,
        /// The bytes after the header.
        data: Vec<u8>,
    },
}

impl Body {
    /// The op code this body is sent with.
    pub fn op_code(&self) -> i32 {
        match self {
            Body::Msg(_) => op_code::MSG,
            Body::Query(_) => op_code::QUERY,
            Body::Reply(_) => op_code::REPLY,
            Body::Compressed(_) => op_code::COMPRESSED,
            Body::Other { op_code, .. } => *op_code,
        }
    }
}

/// An OP_MSG: flag bits, one body document, and any number of document
/// sequences, at most [`MAX_SEQUENCES`], each with its own identifier.
/// The body's top-level field names are all different, and no sequence's
/// identifier names a field the body has. A writer puts the body first. If [`flag::CHECKSUM_PRESENT`]
/// is set, a reader checks the CRC-32C at the end, and a writer adds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Msg {
    /// The flag bits: see [`flag`]. Only bits in [`flag::KNOWN`] are kept
    /// or written.
    pub flags: u32,
    /// The body section (kind 0): the command or reply.
    pub body: Document,
    /// The document sequence sections (kind 1), such as the documents of
    /// an `insert` command.
    pub sequences: Vec<Sequence>,
}

impl Msg {
    /// A message with no flags and no sequences.
    pub fn new(body: Document) -> Msg {
        Msg {
            flags: 0,
            body,
            sequences: Vec::new(),
        }
    }

    /// The document sequence named `identifier`, such as `documents` for
    /// an `insert`.
    pub fn sequence(&self, identifier: &str) -> Option<&Sequence> {
        self.sequences.iter().find(|s| s.identifier == identifier)
    }
}

/// An OP_MSG document sequence: documents that stand for one field of the
/// body, such as `documents` of an `insert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sequence {
    /// The field the documents stand for. It may not hold a zero byte.
    pub identifier: String,
    /// The documents.
    pub documents: Vec<Document>,
}

/// An OP_QUERY. Clients still send `{ isMaster: 1 }` or `{ hello: 1 }` this
/// way to the `admin.$cmd` collection when a connection opens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    /// The flag bits, such as 4 for a query a secondary may answer.
    pub flags: u32,
    /// The full collection name, such as `admin.$cmd`. It may not hold a
    /// zero byte.
    pub collection: String,
    /// How many documents to skip.
    pub number_to_skip: i32,
    /// How many documents to return in the first reply.
    pub number_to_return: i32,
    /// The query, or the command.
    pub query: Document,
    /// Which fields to return, if the query says.
    pub fields: Option<Document>,
}

/// An OP_REPLY. The count of documents on the wire is worked out from
/// `documents`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    /// The flag bits, such as 8 (`AwaitCapable`).
    pub flags: u32,
    /// The cursor to ask for more results with, or 0.
    pub cursor_id: i64,
    /// Where in the cursor this reply starts.
    pub starting_from: i32,
    /// The documents returned.
    pub documents: Vec<Document>,
}

impl Reply {
    /// A reply with no flags and no cursor, holding `documents`.
    pub fn new(documents: Vec<Document>) -> Reply {
        Reply {
            flags: 0,
            cursor_id: 0,
            starting_from: 0,
            documents,
        }
    }
}

/// An OP_COMPRESSED message, reported as it came.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compressed {
    /// The op code of the message inside.
    pub original_op_code: i32,
    /// The length of the message inside once decompressed, header not
    /// included. It is at most [`MAX_MESSAGE_SIZE`] less [`HEADER_LEN`],
    /// and with [`compressor::NOOP`] it is the length of `data`.
    pub uncompressed_size: i32,
    /// Which compressor: see [`compressor`].
    pub compressor: u8,
    /// The compressed bytes.
    pub data: Vec<u8>,
}

/// The length of the message at the start of `b`, once all of it is there.
/// Returns the invalid length field, known from the first four bytes.
fn frame_len(b: &[u8], max: usize) -> Result<Option<usize>, i32> {
    let Some(head) = b.get(..4) else {
        return Ok(None);
    };
    let len = i32::from_le_bytes([head[0], head[1], head[2], head[3]]);
    if len < HEADER_LEN as i32 || len as usize > max {
        return Err(len);
    }
    let len = len as usize;
    Ok(if b.len() < len { None } else { Some(len) })
}

impl Message {
    /// Reads one whole message, whose length field is already checked.
    fn from_frame(frame: &[u8]) -> Result<Message, Error> {
        let header = Header::parse(frame.get(..HEADER_LEN).ok_or(Error::Truncated)?)?;
        let data = &frame[HEADER_LEN..];
        let body = match header.op_code {
            op_code::MSG => Body::Msg(parse_msg(frame, data)?),
            op_code::QUERY => Body::Query(parse_query(data)?),
            op_code::REPLY => Body::Reply(parse_reply(data)?),
            op_code::COMPRESSED => {
                let mut r = Reader::new(data);
                let t = Error::Truncated;
                let original_op_code = r.i32_le().map_err(|_| t)?;
                let uncompressed_size = r.i32_le().map_err(|_| t)?;
                let compressor = r.u8().map_err(|_| t)?;
                let data = r.clone().rest();
                check_uncompressed(uncompressed_size, compressor, data)?;
                Body::Compressed(Compressed {
                    original_op_code,
                    uncompressed_size,
                    compressor,
                    data: data.to_vec(),
                })
            }
            op_code => Body::Other {
                op_code,
                data: data.to_vec(),
            },
        };
        Ok(Message {
            request_id: header.request_id,
            response_to: header.response_to,
            body,
        })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        out.extend_from_slice(&[0; 4]);
        out.extend_from_slice(&self.request_id.to_le_bytes());
        out.extend_from_slice(&self.response_to.to_le_bytes());
        out.extend_from_slice(&self.body.op_code().to_le_bytes());
        let mut budget = MAX_ELEMENTS;
        let checksum = match &self.body {
            Body::Msg(m) => {
                write_msg(m, &mut budget, &mut out)?;
                m.flags & flag::CHECKSUM_PRESENT != 0
            }
            Body::Query(q) => {
                out.extend_from_slice(&q.flags.to_le_bytes());
                check_size(
                    out.len()
                        .saturating_add(q.collection.len())
                        .saturating_add(1),
                )?;
                write_cstring(&q.collection, &mut out)?;
                out.extend_from_slice(&q.number_to_skip.to_le_bytes());
                out.extend_from_slice(&q.number_to_return.to_le_bytes());
                write_top(&q.query, MAX_COMMAND_SIZE, &mut budget, &mut out)?;
                check_size(out.len())?;
                if let Some(fields) = &q.fields {
                    write_top(fields, MAX_COMMAND_SIZE, &mut budget, &mut out)?;
                }
                false
            }
            Body::Reply(r) => {
                if r.documents.len() > MAX_DOCUMENTS {
                    return Err(Error::TooManyDocuments);
                }
                out.extend_from_slice(&r.flags.to_le_bytes());
                out.extend_from_slice(&r.cursor_id.to_le_bytes());
                out.extend_from_slice(&r.starting_from.to_le_bytes());
                out.extend_from_slice(&(r.documents.len() as i32).to_le_bytes());
                for d in &r.documents {
                    write_top(d, MAX_COMMAND_SIZE, &mut budget, &mut out)?;
                    check_size(out.len())?;
                }
                false
            }
            Body::Compressed(c) => {
                check_size(HEADER_LEN + 9 + c.data.len())?;
                check_uncompressed(c.uncompressed_size, c.compressor, &c.data)?;
                out.extend_from_slice(&c.original_op_code.to_le_bytes());
                out.extend_from_slice(&c.uncompressed_size.to_le_bytes());
                out.push(c.compressor);
                out.extend_from_slice(&c.data);
                false
            }
            Body::Other { op_code, data } => {
                if matches!(
                    *op_code,
                    op_code::MSG | op_code::QUERY | op_code::REPLY | op_code::COMPRESSED
                ) {
                    return Err(Error::Unwritable);
                }
                check_size(HEADER_LEN + data.len())?;
                out.extend_from_slice(data);
                false
            }
        };
        let len = out.len() + if checksum { 4 } else { 0 };
        check_size(len)?;
        out[..4].copy_from_slice(&(len as i32).to_le_bytes());
        if checksum {
            let crc = crc32c(&out);
            out.extend_from_slice(&crc.to_le_bytes());
        }
        Ok(out)
    }

    /// A message that answers this one with `body`, with `request_id` as
    /// its own ID.
    pub fn reply(&self, request_id: i32, body: Body) -> Message {
        Message {
            request_id,
            response_to: self.request_id,
            body,
        }
    }
}

// Only complete, bounded messages reach the body parser.
fn parse_message(b: &[u8], limit: usize) -> Result<Option<(Message, usize)>, Error> {
    let Some(len) = frame_len(b, limit).map_err(Error::Length)? else {
        return Ok(None);
    };
    let frame = b.get(..len).ok_or(Error::Truncated)?;
    Ok(Some((Message::from_frame(frame)?, len)))
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one message, bounded by [`MAX_MESSAGE_SIZE`].
    /// Incomplete input and trailing bytes are errors.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match parse_message(b, MAX_MESSAGE_SIZE)? {
            Some((message, used)) if used == b.len() => Ok(message),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends a message. Refuses invalid BSON or names, unknown flags,
    /// conflicting op codes, invalid compressed sizes, duplicate fields,
    /// and values beyond the message limits. Leaves `out` unchanged
    /// on error. Computes OP_MSG checksums from the completed message.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.encode().map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads MongoDB messages without holding input bytes.
    ///
    /// Use with [`codec::Stream`](fictionet::stdlib::codec::Stream) for a buffer bounded
    /// by [`limit`](fictionet::stdlib::codec::Frames::limit), including the header. Oversized messages
    /// are refused from the first four bytes. Partial messages return
    /// [`fictionet::stdlib::codec::Step::Need`], including at EOF, so the stream reports truncation.
    ///
    /// Items are `Result<Message, Error>`. A body error consumes its
    /// frame and is returned as an error item, so the next message can still
    /// be read. Only [`FrameError::Length`] from the length field and
    /// [`FrameError::SectionKind`] end the stream.
    Message => (Result<Message, Error>, FrameError, usize);
    name = "MongoDB";
    default { MAX_MESSAGE_SIZE }
    normalize(limit) { limit.clamp(HEADER_LEN, MAX_MESSAGE_SIZE) }
    capacity(limit) { *limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some(len) = frame_len(input, limit).map_err(FrameError::Length)? else {
            return Ok(None);
        };
        let message = Message::from_frame(&input[..len]);
        if let Err(Error::SectionKind(kind)) = message {
            return Err(FrameError::SectionKind(kind));
        }
        Ok(Some((message, len)))
    }
}

fn check_size(len: usize) -> Result<(), Error> {
    if len > MAX_MESSAGE_SIZE {
        Err(Error::Unwritable)
    } else {
        Ok(())
    }
}

/// An OP_COMPRESSED size names the bytes of a message after its header,
/// and with no compression it is the length of the bytes there are.
fn check_uncompressed(size: i32, compressor: u8, data: &[u8]) -> Result<(), Error> {
    let fits = usize::try_from(size).is_ok_and(|n| n <= MAX_MESSAGE_SIZE - HEADER_LEN);
    if !fits || (compressor == compressor::NOOP && size as usize != data.len()) {
        return Err(Error::UncompressedSize(size));
    }
    Ok(())
}

/// The field a document sequence's identifier names is not in the body,
/// and the body's top-level names are all different. A dotted identifier
/// such as `a.b` names field `b` of the document in field `a`.
fn check_fields(body: &Document, sequences: &[Sequence]) -> Result<(), Error> {
    // Grow as fields are checked, without reserving for an unchecked body.
    let mut names = std::collections::HashSet::with_capacity(body.len().min(1024));
    for (key, _) in body.iter() {
        if !names.insert(key) {
            return Err(Error::DuplicateField);
        }
    }
    for seq in sequences {
        let mut parts = seq.identifier.split('.');
        let first = parts.next().unwrap_or("");
        if !names.contains(first) {
            continue;
        }
        let mut at = body.get(first);
        for part in parts {
            at = match at {
                Some(Bson::Document(d)) => d.get(part),
                _ => None,
            };
        }
        if at.is_some() {
            return Err(Error::DuplicateField);
        }
    }
    Ok(())
}

fn parse_msg(frame: &[u8], data: &[u8]) -> Result<Msg, Error> {
    let t = Error::Truncated;
    let flags = Reader::new(data).u32_le().map_err(|_| t)?;
    if flags & flag::REQUIRED & !flag::KNOWN != 0 {
        return Err(Error::Flags(flags));
    }
    // Unknown optional bits are ignored, and dropped so that a message
    // read and written again does not pass them on.
    let flags = flags & flag::KNOWN;
    let mut end = data.len();
    if flags & flag::CHECKSUM_PRESENT != 0 {
        if end < 8 {
            return Err(t);
        }
        end -= 4;
        let found = u32::from_le_bytes([data[end], data[end + 1], data[end + 2], data[end + 3]]);
        let expected = crc32c(&frame[..frame.len() - 4]);
        if found != expected {
            return Err(Error::Checksum { expected, found });
        }
    }
    let mut r = Reader::new(&data[4..end]);
    let mut budget = MAX_ELEMENTS;
    let mut documents = 0usize;
    let mut bodies = Vec::new();
    let mut sequences = Vec::new();
    while !r.is_empty() {
        match r.u8().map_err(|_| t)? {
            0 => {
                if !bodies.is_empty() {
                    return Err(Error::BodyCount(2));
                }
                let (doc, used) =
                    parse_document(r.clone().rest(), 1, MAX_COMMAND_SIZE, &mut budget)?;
                r.skip(used).map_err(|_| t)?;
                bodies.push(doc);
            }
            1 => {
                let size = r.i32_le().map_err(|_| t)?;
                // The size counts itself and at least the identifier's zero.
                if size < 5 || size as usize - 4 > r.remaining() {
                    return Err(Error::SequenceLength(size));
                }
                let mut s = Reader::new(r.take(size as usize - 4).map_err(|_| t)?);
                let identifier = s.cstring()?;
                if sequences.len() >= MAX_SEQUENCES {
                    return Err(Error::TooManySequences);
                }
                if sequences
                    .iter()
                    .any(|q: &Sequence| q.identifier == identifier)
                {
                    return Err(Error::DuplicateIdentifier);
                }
                let mut docs = Vec::new();
                while !s.is_empty() {
                    documents += 1;
                    if docs.len() >= MAX_DOCUMENTS || documents > 2 * MAX_DOCUMENTS {
                        return Err(Error::TooManyDocuments);
                    }
                    let (doc, used) =
                        parse_document(s.clone().rest(), 1, MAX_DOCUMENT_SIZE, &mut budget)?;
                    s.skip(used).map_err(|_| t)?;
                    docs.push(doc);
                }
                sequences.push(Sequence {
                    identifier,
                    documents: docs,
                });
            }
            kind => return Err(Error::SectionKind(kind)),
        }
    }
    let body = bodies.pop().ok_or(Error::BodyCount(0))?;
    check_fields(&body, &sequences)?;
    Ok(Msg {
        flags,
        body,
        sequences,
    })
}

fn write_msg(m: &Msg, budget: &mut usize, out: &mut Vec<u8>) -> Result<(), Error> {
    if m.flags & !flag::KNOWN != 0 {
        return Err(Error::Flags(m.flags));
    }
    if m.sequences.len() > MAX_SEQUENCES {
        return Err(Error::TooManySequences);
    }
    for (i, seq) in m.sequences.iter().enumerate() {
        if m.sequences[..i]
            .iter()
            .any(|q| q.identifier == seq.identifier)
        {
            return Err(Error::DuplicateIdentifier);
        }
    }
    let mut documents = 0usize;
    for seq in &m.sequences {
        documents = documents.saturating_add(seq.documents.len());
        if seq.documents.len() > MAX_DOCUMENTS || documents > 2 * MAX_DOCUMENTS {
            return Err(Error::TooManyDocuments);
        }
    }
    check_fields(&m.body, &m.sequences)?;
    out.extend_from_slice(&m.flags.to_le_bytes());
    out.push(0);
    write_top(&m.body, MAX_COMMAND_SIZE, budget, out)?;
    check_size(out.len())?;
    for seq in &m.sequences {
        out.push(1);
        let start = out.len();
        out.extend_from_slice(&[0; 4]);
        check_size(
            out.len()
                .saturating_add(seq.identifier.len())
                .saturating_add(1),
        )?;
        write_cstring(&seq.identifier, out)?;
        for d in &seq.documents {
            write_top(d, MAX_DOCUMENT_SIZE, budget, out)?;
            check_size(out.len())?;
        }
        let size = out.len() - start;
        out[start..start + 4].copy_from_slice(&(size as i32).to_le_bytes());
    }
    Ok(())
}

fn parse_query(data: &[u8]) -> Result<Query, Error> {
    let t = Error::Truncated;
    let mut r = Reader::new(data);
    let flags = r.u32_le().map_err(|_| t)?;
    let collection = r.cstring()?;
    let number_to_skip = r.i32_le().map_err(|_| t)?;
    let number_to_return = r.i32_le().map_err(|_| t)?;
    let mut budget = MAX_ELEMENTS;
    let (query, used) = parse_document(r.clone().rest(), 1, MAX_COMMAND_SIZE, &mut budget)?;
    r.skip(used).map_err(|_| t)?;
    let fields = if r.is_empty() {
        None
    } else {
        let (fields, used) = parse_document(r.clone().rest(), 1, MAX_COMMAND_SIZE, &mut budget)?;
        r.skip(used).map_err(|_| t)?;
        Some(fields)
    };
    if !r.is_empty() {
        return Err(Error::Trailing);
    }
    Ok(Query {
        flags,
        collection,
        number_to_skip,
        number_to_return,
        query,
        fields,
    })
}

fn parse_reply(data: &[u8]) -> Result<Reply, Error> {
    let t = Error::Truncated;
    let mut r = Reader::new(data);
    let flags = r.u32_le().map_err(|_| t)?;
    let cursor_id = r.i64_le().map_err(|_| t)?;
    let starting_from = r.i32_le().map_err(|_| t)?;
    let number = r.i32_le().map_err(|_| t)?;
    if number < 0 || number as usize > MAX_DOCUMENTS {
        return Err(Error::NumberReturned(number));
    }
    let mut budget = MAX_ELEMENTS;
    let mut documents = Vec::new();
    while !r.is_empty() {
        if documents.len() == number as usize {
            return Err(Error::NumberReturned(number));
        }
        let (doc, used) = parse_document(r.clone().rest(), 1, MAX_COMMAND_SIZE, &mut budget)?;
        r.skip(used).map_err(|_| t)?;
        documents.push(doc);
    }
    if documents.len() != number as usize {
        return Err(Error::NumberReturned(number));
    }
    Ok(Reply {
        flags,
        cursor_id,
        starting_from,
        documents,
    })
}

