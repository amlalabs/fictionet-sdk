//! TDS (SQL Server): reading and writing packets, logins, SQL batches and
//! response tokens, with no I/O.
//!
//! TEXT, NTEXT, IMAGE and XML column types are unsupported and return
//! `Error::UnsupportedType`.
//!
//! `Packet`, `Message`, and `TokenStream` implement `Wire`. Stream decoders
//! assemble packets, and `TokenReader` retains column metadata. There is no
//! login or query session, database server layer, SQL engine, authentication, or
//! TLS transport.
//!
//! TDS, the Tabular Data Stream, is how clients talk to Microsoft SQL
//! Server, usually over TCP port 1433. Every message travels in packets
//! with an 8-byte header: a type, a status, a length and a few other
//! fields. A message longer than one packet is split over several, and
//! the last one has the end-of-message bit set. The client opens with a
//! PRELOGIN message, logs in with a LOGIN7 message, and then sends
//! requests such as a SQL batch. The server answers each one with a
//! stream of tokens: a login acknowledgement, environment changes,
//! messages, column descriptions, rows and DONE tokens. This module
//! follows the Microsoft [MS-TDS] specification for TDS 7.2 to 7.4.
//!
//! Nothing here reads a socket. A world reads packets with
//! [`Stream<codec::Frames<Packet>>`](fictionet::stdlib::codec::Stream), or uses [`Messages`] in that
//! driver to assemble packets through EOM. It reads message data as
//! [`Prelogin`], [`Login7`], or [`SqlBatch`]. This module does not read
//! RPC requests. Their message data stays as bytes. It answers with [`Prelogin`]
//! or a [`TokenStream`]. World code decides which users, databases, and
//! tables exist and what queries return. A client can use [`TokenReader`]
//! to follow tokens and carry column metadata across responses.
//!
//! Readers check lengths and return [`Error`] for bad
//! input. Buffers have named limits, including [`MAX_MESSAGE`].
//! Token readers and writers also share a limit of 1,048,576 decoded units
//! per reader or written stream: one per token, metadata column, row value
//! or RETURNVALUE value. Null values count too. Columns supplied to
//! [`TokenReader::with_columns`] count once at the start. Charges happen
//! before allocation and are not refunded when metadata changes or a caller
//! drops a token. Exceeding the limit gives [`Error::Limit`] when reading
//! and [`Error::Unwritable`] when writing. This is separate from the
//! wire-byte limit, and it is not a process-memory limit: string and byte
//! payloads, vector spare capacity, allocator overhead, and the reader's
//! copy of the current columns are not decoded units.
//! A decimal or numeric column's maximum length must hold its
//! precision, as [`TypeInfo::max_len`] gives.
//!
//! [MS-TDS]: https://learn.microsoft.com/en-us/openspecs/windows_protocols/ms-tds/
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::tds::{
//!     data_type, done_status, encryption, packet_type, Column, Done, Login7,
//!     Message, Messages, Prelogin, SqlBatch, Token, TokenStream, TypeInfo, Value, Version,
//! };
//!
//! let hello = Prelogin::new(Version { major: 16, build: 1000, ..Version::default() }, encryption::NOT_SUP);
//! let bytes = Message::new(packet_type::PRELOGIN, hello.to_bytes().unwrap()).to_bytes().unwrap();
//! let mut stream = Stream::new(Messages::new());
//! assert_eq!(stream.push(&bytes), bytes.len());
//! let message = stream.next().unwrap().unwrap();
//! assert_eq!(Prelogin::parse(&message.data), Ok(hello));
//!
//! let mut login = fictionet_extras::sql_server::odbc_login();
//! login.user_name = "sa".into();
//! login.password = "hunter2".into();
//! let bytes = Message::new(packet_type::LOGIN7, login.to_bytes().unwrap()).to_bytes().unwrap();
//! assert_eq!(stream.push(&bytes), bytes.len());
//! let message = stream.next().unwrap().unwrap();
//! assert_eq!(Login7::parse(&message.data), Ok(login));
//!
//! let batch = SqlBatch::new("SELECT name FROM users");
//! let bytes = batch.message().unwrap().to_bytes().unwrap();
//! assert_eq!(stream.push(&bytes), bytes.len());
//! let message = stream.next().unwrap().unwrap();
//! assert_eq!(SqlBatch::parse(&message.data, true), Ok(batch));
//!
//! let collation = fictionet_extras::sql_server::LATIN1_GENERAL_CI_AS;
//! let name = Column::new("name", TypeInfo::string(data_type::NVARCHAR, 100, collation));
//! let reply = TokenStream(vec![
//!     Token::ColMetadata(Some(vec![name])),
//!     Token::Row(vec![Value::Text("alice".into())]),
//!     Token::Done(Done::new(done_status::COUNT, 1)),
//! ]);
//! let bytes = Message::new(packet_type::TABULAR_RESULT, reply.to_bytes().unwrap()).to_bytes().unwrap();
//! let message = Message::parse(&bytes).unwrap();
//! assert_eq!(TokenStream::parse(&message.data), Ok(reply));
//! ```

use fictionet::stdlib::codec::{
    Decode, Map, Reader, Step, Trailing, Truncated, Wire, Work, be16, decode_exact, le16, le32,
    le64, reserve_bytes,
};

/// The TCP port SQL Server listens on.
pub const PORT: u16 = 1433;
/// The length of a packet header.
pub const HEADER_LEN: usize = 8;
/// The longest packet the header's 16-bit length can describe.
pub const MAX_PACKET: usize = 65535;
/// The smallest packet size a client and server may agree on.
pub const MIN_PACKET_SIZE: usize = 512;
/// The largest packet size a client and server may agree on.
pub const MAX_PACKET_SIZE: usize = 32767;
/// The longest message a [`Messages`] puts back together, the most data
/// [`Message::packets`] writes, and the most wire bytes a [`TokenStream`]
/// reads or writes. Decoded units have a separate limit; see the module docs.
pub const MAX_MESSAGE: usize = 4 << 20;
/// The most options a PRELOGIN message may carry.
pub const MAX_PRELOGIN_OPTIONS: usize = 32;
/// The length of the fixed part of a LOGIN7 record, before its strings.
pub const LOGIN7_FIXED_LEN: usize = 94;
/// The longest LOGIN7 record the specification allows: 128K - 1 bytes.
pub const MAX_LOGIN7: usize = (128 << 10) - 1;
/// The most bytes the specification allows in a LOGIN7 extension block.
pub const MAX_LOGIN7_EXTENSION: usize = 255;
/// The most UTF-16 code units in the database name of an enhanced
/// routing ENVCHANGE.
pub const MAX_ROUTING_DATABASE: usize = 128;
/// The most UTF-16 code units in a LOGIN7 name, such as the user name or
/// the password.
pub const MAX_LOGIN_NAME: usize = 128;
/// The most UTF-16 code units in a LOGIN7 file name to attach.
pub const MAX_ATTACH_DB_FILE: usize = 260;
/// The most bytes of SSPI data a LOGIN7 record may carry here.
pub const MAX_SSPI: usize = 65534;
/// The most feature options in a LOGIN7 record or a FEATUREEXTACK token.
pub const MAX_FEATURES: usize = 32;
/// The most headers in a SQL batch's ALL_HEADERS block.
pub const MAX_HEADERS: usize = 16;
/// The most columns a COLMETADATA token may describe. SQL Server allows
/// 4096 in a SELECT.
pub const MAX_COLUMNS: usize = 4096;
/// The most decoded units per token reader or written stream; see the module docs.
const MAX_DECODED_UNITS: usize = 1 << 20;
/// The decoded-unit budget's name in [`Error::Limit`].
const DECODED_UNITS: &str = "response decoded units";

/// Packet types: what kind of message a packet belongs to.
pub mod packet_type {
    /// A SQL batch request.
    pub const SQL_BATCH: u8 = 0x01;
    /// A login in the pre-TDS 7 layout.
    pub const PRE_TDS7_LOGIN: u8 = 0x02;
    /// A remote procedure call.
    pub const RPC: u8 = 0x03;
    /// A server response containing tokens.
    pub const TABULAR_RESULT: u8 = 0x04;
    /// A request to cancel the current operation.
    pub const ATTENTION: u8 = 0x06;
    /// Bulk data for an insert.
    pub const BULK_LOAD: u8 = 0x07;
    /// A federated authentication token.
    pub const FEDAUTH_TOKEN: u8 = 0x08;
    /// A transaction manager request.
    pub const TRANSACTION_MANAGER: u8 = 0x0e;
    /// A TDS 7 login record.
    pub const LOGIN7: u8 = 0x10;
    /// An SSPI authentication exchange.
    pub const SSPI: u8 = 0x11;
    /// A prelogin negotiation or TLS handshake packet.
    pub const PRELOGIN: u8 = 0x12;
}

/// Bits of a packet header's status.
pub mod status {
    /// The last packet of a message.
    pub const EOM: u8 = 0x01;
    /// The client gave up on this message; the server drops it.
    pub const IGNORE: u8 = 0x02;
    /// Reset the connection before running this request.
    pub const RESET_CONNECTION: u8 = 0x08;
    /// Reset the connection, keeping the transaction.
    pub const RESET_CONNECTION_SKIP_TRAN: u8 = 0x10;
}

/// PRELOGIN option tokens.
pub mod prelogin_option {
    /// The six-byte client or server version.
    pub const VERSION: u8 = 0x00;
    /// The encryption mode.
    pub const ENCRYPTION: u8 = 0x01;
    /// The server instance name and validation flag.
    pub const INSTOPT: u8 = 0x02;
    /// The client thread identifier.
    pub const THREADID: u8 = 0x03;
    /// Whether multiple active result sets are supported.
    pub const MARS: u8 = 0x04;
    /// The connection and activity trace identifiers.
    pub const TRACEID: u8 = 0x05;
    /// Whether federated authentication is required.
    pub const FEDAUTHREQUIRED: u8 = 0x06;
    /// The 32-byte authentication nonce.
    pub const NONCEOPT: u8 = 0x07;
    /// Ends the option table. It is never an option of its own.
    pub const TERMINATOR: u8 = 0xff;
}

/// Values of the PRELOGIN ENCRYPTION option.
pub mod encryption {
    /// Encryption is available but off.
    pub const OFF: u8 = 0x00;
    /// Encryption is available and on.
    pub const ON: u8 = 0x01;
    /// Encryption is not available.
    pub const NOT_SUP: u8 = 0x02;
    /// Encryption is required.
    pub const REQ: u8 = 0x03;
    /// Added to the others: the client authenticates with a certificate.
    pub const CLIENT_CERT: u8 = 0x80;
}

/// TDS versions as a LOGIN7 record and a LOGINACK token carry them.
pub mod tds_version {
    /// TDS 7.0.
    pub const V7_0: u32 = 0x7000_0000;
    /// TDS 7.1.
    pub const V7_1: u32 = 0x7100_0001;
    /// TDS 7.2.
    pub const V7_2: u32 = 0x7209_0002;
    /// TDS 7.3a.
    pub const V7_3A: u32 = 0x730a_0003;
    /// TDS 7.3b.
    pub const V7_3B: u32 = 0x730b_0003;
    /// TDS 7.4.
    pub const V7_4: u32 = 0x7400_0004;
    /// TDS 8.0.
    pub const V8_0: u32 = 0x0800_0000;
}

/// Bits of a LOGIN7 record's third option byte.
pub mod option_flags3 {
    /// The login also changes the password.
    pub const CHANGE_PASSWORD: u8 = 0x01;
    /// The client reads XML in binary form.
    pub const BINARY_XML: u8 = 0x02;
    /// Start a user instance.
    pub const USER_INSTANCE: u8 = 0x04;
    /// The client copes with collations it does not know.
    pub const UNKNOWN_COLLATION_HANDLING: u8 = 0x08;
    /// The record has a feature extension block.
    pub const EXTENSION: u8 = 0x10;
}

/// Header types in a SQL batch's ALL_HEADERS block.
pub mod header_type {
    /// Query notification subscription strings and timeout.
    pub const QUERY_NOTIFICATIONS: u16 = 0x0001;
    /// The transaction descriptor and outstanding request count.
    pub const TRANSACTION_DESCRIPTOR: u16 = 0x0002;
    /// The activity identifier and sequence number.
    pub const TRACE_ACTIVITY: u16 = 0x0003;
}

/// Token types in a server's response.
pub mod token {
    /// A statement offset.
    pub const OFFSET: u8 = 0x78;
    /// An RPC return status.
    pub const RETURNSTATUS: u8 = 0x79;
    /// Column definitions for following rows.
    pub const COLMETADATA: u8 = 0x81;
    /// Table names associated with result columns.
    pub const TABNAME: u8 = 0xa4;
    /// Additional column information.
    pub const COLINFO: u8 = 0xa5;
    /// Column ordering information.
    pub const ORDER: u8 = 0xa9;
    /// A server error message.
    pub const ERROR: u8 = 0xaa;
    /// A server informational message.
    pub const INFO: u8 = 0xab;
    /// An RPC output parameter.
    pub const RETURNVALUE: u8 = 0xac;
    /// A login acknowledgement.
    pub const LOGINACK: u8 = 0xad;
    /// Acknowledged login features.
    pub const FEATUREEXTACK: u8 = 0xae;
    /// A row using column metadata.
    pub const ROW: u8 = 0xd1;
    /// A row with a NULL bitmap.
    pub const NBCROW: u8 = 0xd2;
    /// Session recovery state.
    pub const SESSIONSTATE: u8 = 0xe4;
    /// An environment change.
    pub const ENVCHANGE: u8 = 0xe3;
    /// SSPI authentication data.
    pub const SSPI: u8 = 0xed;
    /// Federated authentication information.
    pub const FEDAUTHINFO: u8 = 0xee;
    /// Completion of a SQL statement.
    pub const DONE: u8 = 0xfd;
    /// Completion of a stored procedure.
    pub const DONEPROC: u8 = 0xfe;
    /// Completion of a statement inside a stored procedure.
    pub const DONEINPROC: u8 = 0xff;
}

/// ENVCHANGE types.
pub mod env_type {
    /// The database environment change.
    pub const DATABASE: u8 = 1;
    /// The language environment change.
    pub const LANGUAGE: u8 = 2;
    /// The charset environment change.
    pub const CHARSET: u8 = 3;
    /// The packet size environment change.
    pub const PACKET_SIZE: u8 = 4;
    /// The sort locale id environment change.
    pub const SORT_LOCALE_ID: u8 = 5;
    /// The sort flags environment change.
    pub const SORT_FLAGS: u8 = 6;
    /// The collation environment change.
    pub const COLLATION: u8 = 7;
    /// The begin transaction environment change.
    pub const BEGIN_TRANSACTION: u8 = 8;
    /// The commit transaction environment change.
    pub const COMMIT_TRANSACTION: u8 = 9;
    /// The rollback transaction environment change.
    pub const ROLLBACK_TRANSACTION: u8 = 10;
    /// The enlist dtc environment change.
    pub const ENLIST_DTC: u8 = 11;
    /// The defect transaction environment change.
    pub const DEFECT_TRANSACTION: u8 = 12;
    /// The mirror partner environment change.
    pub const MIRROR_PARTNER: u8 = 13;
    /// The promote transaction environment change.
    pub const PROMOTE_TRANSACTION: u8 = 15;
    /// The transaction manager address environment change.
    pub const TRANSACTION_MANAGER_ADDRESS: u8 = 16;
    /// The transaction ended environment change.
    pub const TRANSACTION_ENDED: u8 = 17;
    /// The reset ack environment change.
    pub const RESET_ACK: u8 = 18;
    /// The user instance environment change.
    pub const USER_INSTANCE: u8 = 19;
    /// The routing environment change.
    pub const ROUTING: u8 = 20;
    /// The enhanced routing environment change.
    pub const ENHANCED_ROUTING: u8 = 21;
}

/// Bits of a DONE token's status.
pub mod done_status {
    /// More results follow.
    pub const MORE: u16 = 0x0001;
    /// The statement failed.
    pub const ERROR: u16 = 0x0002;
    /// A transaction is in progress.
    pub const INXACT: u16 = 0x0004;
    /// The row count is valid.
    pub const COUNT: u16 = 0x0010;
    /// The server acknowledges an attention.
    pub const ATTN: u16 = 0x0020;
    /// The server hit an error that ends the request.
    pub const SRVERROR: u16 = 0x0100;
}

/// Data type codes this module reads in COLMETADATA and ROW tokens.
pub mod data_type {
    // Fixed length.
    /// The NULL type. A column of this type is refused: it would take no
    /// bytes in a row.
    pub const NULL: u8 = 0x1f;
    /// A one-byte unsigned integer.
    pub const INT1: u8 = 0x30;
    /// A Boolean bit.
    pub const BIT: u8 = 0x32;
    /// A two-byte signed integer.
    pub const INT2: u8 = 0x34;
    /// A four-byte signed integer.
    pub const INT4: u8 = 0x38;
    /// A four-byte smalldatetime.
    pub const DATETIM4: u8 = 0x3a;
    /// A four-byte floating-point number.
    pub const FLT4: u8 = 0x3b;
    /// An eight-byte money value.
    pub const MONEY: u8 = 0x3c;
    /// An eight-byte datetime.
    pub const DATETIME: u8 = 0x3d;
    /// An eight-byte floating-point number.
    pub const FLT8: u8 = 0x3e;
    /// A four-byte smallmoney value.
    pub const MONEY4: u8 = 0x7a;
    /// An eight-byte signed integer.
    pub const INT8: u8 = 0x7f;
    // A one-byte length.
    /// A nullable 16-byte uniqueidentifier.
    pub const GUID: u8 = 0x24;
    /// A nullable integer with a length prefix.
    pub const INTN: u8 = 0x26;
    /// A nullable Boolean bit.
    pub const BITN: u8 = 0x68;
    /// A nullable decimal with precision and scale.
    pub const DECIMALN: u8 = 0x6a;
    /// A nullable numeric value with precision and scale.
    pub const NUMERICN: u8 = 0x6c;
    /// A nullable floating-point number.
    pub const FLTN: u8 = 0x6d;
    /// A nullable money value.
    pub const MONEYN: u8 = 0x6e;
    /// A nullable datetime value.
    pub const DATETIMN: u8 = 0x6f;
    /// A nullable date.
    pub const DATEN: u8 = 0x28;
    /// A nullable time with a scale.
    pub const TIMEN: u8 = 0x29;
    /// A nullable datetime2 with a scale.
    pub const DATETIME2N: u8 = 0x2a;
    /// A nullable datetimeoffset with a scale.
    pub const DATETIMEOFFSETN: u8 = 0x2b;
    // A two-byte length, or partly length-prefixed when the column's
    // maximum length is 0xFFFF.
    /// Variable-length binary data.
    pub const BIGVARBINARY: u8 = 0xa5;
    /// Variable-length text in the column code page.
    pub const BIGVARCHAR: u8 = 0xa7;
    /// Fixed-length binary data.
    pub const BIGBINARY: u8 = 0xad;
    /// Fixed-length text in the column code page.
    pub const BIGCHAR: u8 = 0xaf;
    /// Variable-length UTF-16 text.
    pub const NVARCHAR: u8 = 0xe7;
    /// Fixed-length UTF-16 text.
    pub const NCHAR: u8 = 0xef;
    // A four-byte length.
    /// A sql_variant value with an embedded base type.
    pub const SSVARIANT: u8 = 0x62;
}

// ---------------------------------------------------------------------
// Packets and messages.
// ---------------------------------------------------------------------

/// One packet: its header's fields and the data it carries. The length is
/// worked out from the data, so it is not kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The kind of message the packet belongs to, from [`packet_type`].
    pub packet_type: u8,
    /// Bits from [`status`].
    pub status: u8,
    /// The server's process ID for the connection. Clients send 0.
    pub spid: u16,
    /// A packet number that counts up by 1 and wraps. Readers ignore it.
    pub id: u8,
    /// Unused; always 0.
    pub window: u8,
    /// The packet's part of the message.
    pub data: Vec<u8>,
}

impl Packet {
    /// Reads the packet at the start of `b`. It returns `Ok(None)` if `b`
    /// holds only part of one, and otherwise the packet and how many bytes
    /// of `b` it took.
    fn parse_prefix(b: &[u8], limit: usize) -> Result<Option<(Packet, usize)>, Error> {
        if b.len() < 4 {
            return Ok(None);
        }
        let length = be16(b, 2).ok_or(Error::Truncated)?;
        if usize::from(length) < HEADER_LEN {
            return Err(Error::Length(length));
        }
        let end = usize::from(length);
        if end > limit.clamp(HEADER_LEN, MAX_PACKET) {
            return Err(Error::TooLong(end));
        }
        if b.len() < end {
            return Ok(None);
        }
        let packet = Packet {
            packet_type: b[0],
            status: b[1],
            spid: be16(b, 4).ok_or(Error::Truncated)?,
            id: b[6],
            window: b[7],
            data: b[HEADER_LEN..end].to_vec(),
        };
        Ok(Some((packet, end)))
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet. Incomplete input and trailing bytes are errors.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match Packet::parse_prefix(b, MAX_PACKET)? {
            Some((packet, used)) if used == b.len() => Ok(packet),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends at most [`MAX_PACKET`] bytes. Refuses oversized data with
    /// [`Error::Unwritable`]. Leaves `out`
    /// unchanged on error. All header fields are preserved.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let length = HEADER_LEN.saturating_add(self.data.len());
        if length > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        let length = u16::try_from(length).map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&[self.packet_type, self.status]);
        out.extend_from_slice(&length.to_be_bytes());
        out.extend_from_slice(&self.spid.to_be_bytes());
        out.extend_from_slice(&[self.id, self.window]);
        out.extend_from_slice(&self.data);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads individual TDS packets without holding input bytes.
    ///
    /// Use with [`codec::Stream`](fictionet::stdlib::codec::Stream) for a buffer bounded
    /// by [`limit`](fictionet::stdlib::codec::Frames::limit), including the header. Oversized packets are
    /// refused from the first four bytes. Partial packets return [`Step::Need`],
    /// including at EOF, so the stream reports truncation. Message assembly
    /// and status handling remain in [`Messages`].
    Packet => (Packet, Error, usize);
    name = "TDS";
    default { MAX_PACKET }
    normalize(limit) { limit.clamp(HEADER_LEN, MAX_PACKET) }
    capacity(limit) { *limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        Packet::parse_prefix(input, limit)
    }
}

/// One whole message: the data of all its packets, joined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// The kind of message, from [`packet_type`].
    pub packet_type: u8,
    /// The message's status bits. A message read by a [`Messages`] always
    /// has [`status::EOM`]. It has [`status::IGNORE`] only when its last
    /// packet has it, and then the client cancelled it and it is to be
    /// dropped. It has [`status::RESET_CONNECTION`] and
    /// [`status::RESET_CONNECTION_SKIP_TRAN`] only as its first packet
    /// has them, since the specification ignores them in later packets.
    /// Any other bits are those of all its packets, or'd together.
    pub status: u8,
    /// The SPID of its first packet.
    pub spid: u16,
    /// The message itself.
    pub data: Vec<u8>,
}

impl Message {
    /// A message of type `packet_type` holding `data`, with SPID 0 and the
    /// end-of-message bit.
    pub fn new(packet_type: u8, data: Vec<u8>) -> Message {
        Message {
            packet_type,
            status: status::EOM,
            spid: 0,
            data,
        }
    }

    /// Builds packets of at most `packet_size` bytes, clamped to
    /// [`MIN_PACKET_SIZE`] through [`MAX_PACKET_SIZE`]. Only the first
    /// carries reset bits. Only the last carries EOM and IGNORE. IDs start
    /// at 1 and wrap. Refuses data above [`MAX_MESSAGE`] or missing EOM.
    pub fn packets(&self, packet_size: usize) -> Result<Vec<Packet>, Error> {
        if self.data.len() > MAX_MESSAGE || self.status & status::EOM == 0 {
            return Err(Error::Unwritable);
        }
        let chunk = packet_size.clamp(MIN_PACKET_SIZE, MAX_PACKET_SIZE) - HEADER_LEN;
        let count = self.data.len().div_ceil(chunk).max(1);
        let last_only = status::EOM | status::IGNORE;
        let first_only = status::RESET_CONNECTION | status::RESET_CONNECTION_SKIP_TRAN;
        let mut out = Vec::with_capacity(count);
        let mut rest = self.data.as_slice();
        let mut id = 1u8;
        for index in 0..count {
            let len = rest.len().min(chunk);
            let mut bits = self.status & !(last_only | first_only);
            if index == 0 {
                bits |= self.status & first_only;
            }
            if index + 1 == count {
                bits |= self.status & last_only;
            }
            out.push(Packet {
                packet_type: self.packet_type,
                status: bits,
                spid: self.spid,
                id,
                window: 0,
                data: rest[..len].to_vec(),
            });
            rest = &rest[len..];
            id = id.wrapping_add(1);
        }
        Ok(out)
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete message. Refuses invalid packet lengths, a type
    /// change, oversized data, missing EOM, incomplete or trailing packets.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        decode_exact(
            Map::new(Messages::new(), Ok::<_, core::convert::Infallible>),
            bytes,
            |e| match e {},
            |e| e,
            Error::Truncated,
            Error::Trailing,
        )
    }

    /// Appends packets of at most 4096 bytes. Refuses data above
    /// [`MAX_MESSAGE`] and missing EOM. Leaves the destination unchanged
    /// on error. Use [`Message::packets`] to select another packet size.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let packets = self.packets(4096)?;
        let start = out.len();
        for packet in packets {
            if let Err(error) = packet.write(out) {
                out.truncate(start);
                return Err(error);
            }
        }
        Ok(())
    }
}

/// Assembles TDS messages from packets. Packet IDs are ignored, as in
/// MS-TDS. Message types must match until EOM. Reset bits come from the
/// first packet; IGNORE comes from the last. Other status bits are joined.
#[derive(Clone, Debug)]
pub struct Messages {
    limit: usize,
    partial: Option<Message>,
}

impl Messages {
    /// Reads messages up to [`MAX_MESSAGE`] data bytes.
    pub fn new() -> Self {
        Self::with_limit(MAX_MESSAGE)
    }

    /// Sets the data limit, clamped to [`MAX_MESSAGE`]. Zero allows empty messages.
    pub fn with_limit(limit: usize) -> Self {
        Self {
            limit: limit.min(MAX_MESSAGE),
            partial: None,
        }
    }

    /// The maximum assembled data length.
    pub fn limit(&self) -> usize {
        self.limit
    }
}

impl Default for Messages {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode for Messages {
    type Item = Message;
    type Error = Error;
    const NAME: &'static str = "TDS messages";

    fn capacity(&self) -> usize {
        (self.limit + HEADER_LEN).min(MAX_PACKET)
    }
    fn held(&self) -> usize {
        self.partial.as_ref().map_or(0, |p| p.data.len())
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Message>, Error> {
        let Some(&[kind, bits, hi, lo]) = input.get(..4) else {
            if eof && input.is_empty() && self.partial.is_some() {
                return Err(Error::Incomplete);
            }
            return Ok(Step::Need);
        };
        let length = u16::from_be_bytes([hi, lo]);
        if usize::from(length) < HEADER_LEN {
            return Err(Error::Length(length));
        }
        if let Some(partial) = &self.partial
            && partial.packet_type != kind
        {
            return Err(Error::TypeChanged {
                expected: partial.packet_type,
                got: kind,
            });
        }
        let used = usize::from(length);
        let total = self
            .held()
            .checked_add(used - HEADER_LEN)
            .ok_or(Error::TooLong(usize::MAX))?;
        if total > self.limit {
            return Err(Error::TooLong(total));
        }
        let Some(packet) = input.get(..used) else {
            return Ok(Step::Need);
        };
        let resets = status::RESET_CONNECTION | status::RESET_CONNECTION_SKIP_TRAN;
        let mut message = match self.partial.take() {
            Some(message) => message,
            None => Message {
                packet_type: kind,
                status: bits & resets,
                spid: be16(packet, 4).ok_or(Error::Truncated)?,
                data: Vec::new(),
            },
        };
        let last = bits & status::EOM != 0;
        message.status |= bits & !(resets | status::IGNORE);
        if last {
            message.status |= bits & status::IGNORE;
        }
        reserve_bytes(&mut message.data, used - HEADER_LEN, self.limit)
            .map_err(|_| Error::TooLong(total))?;
        message.data.extend_from_slice(&packet[HEADER_LEN..]);
        if last {
            Ok(Step::Item(message, used))
        } else {
            self.partial = Some(message);
            Ok(Step::Skip(used))
        }
    }
}

// ---------------------------------------------------------------------
// Errors in message contents.
// ---------------------------------------------------------------------

/// Why bytes are not a TDS packet stream, why a message's data is not
/// what it should be, or why a value cannot be written. After a packet
/// stream fault, the connection holds no more messages a reader can find,
/// and a real server closes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ended before a complete packet or message, including
    /// empty input, or the data ended in the middle of a field.
    Truncated,
    /// Bytes follow the first complete packet or message.
    Trailing,
    /// The packet length field was below the header's 8 bytes.
    Length(u16),
    /// A packet's type differs from the earlier packets of its message.
    TypeChanged {
        /// The type of the message's first packet.
        expected: u8,
        /// The type of this packet.
        got: u8,
    },
    /// A message or packet exceeds its size limit. For [`Messages`],
    /// this is the assembled data length, including the packet that broke
    /// the limit. For [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames), it includes one packet's header.
    TooLong(usize),
    /// The last packet did not carry EOM before EOF.
    Incomplete,
    /// A field breaks the specification. The text says which.
    Invalid(&'static str),
    /// Something is longer or more numerous than this module's limits
    /// allow. The text says what.
    Limit(&'static str),
    /// A response token this module cannot find the end of.
    UnknownToken(u8),
    /// A column of a data type this module does not read.
    UnsupportedType(u8),
    /// A ROW or NBCROW token came before any COLMETADATA token.
    NoColumns,
    /// A writer cannot write the value so that it reads back the same: a
    /// value does not match its column, a string is too long, or a field
    /// breaks a rule the reader checks. Nothing is written.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Truncated => write!(
        f,
        "data ends before a complete packet or in the middle of a field"
    ),
    Error::Trailing => f.write_str("bytes follow the TDS packet"),
    Error::Length(n) => write!(f, "packet length {n}, below the 8-byte header"),
    Error::TypeChanged { expected, got } => {
        write!(
            f,
            "packet type {got:#04x} in the middle of a {expected:#04x} message"
        )
    }
    Error::TooLong(n) => write!(f, "message of {n} bytes, over the limit"),
    Error::Incomplete => f.write_str("message ended without EOM"),
    Error::Invalid(what) => write!(f, "invalid {what}"),
    Error::Limit(what) => write!(f, "too long or too many: {what}"),
    Error::UnknownToken(t) => write!(f, "unknown token {t:#04x}"),
    Error::UnsupportedType(t) => write!(f, "unsupported data type {t:#04x}"),
    Error::NoColumns => write!(f, "row before any column metadata"),
    Error::Unwritable => write!(f, "value cannot be written without changing it"),
});

// ---------------------------------------------------------------------
// PRELOGIN.
// ---------------------------------------------------------------------

/// A version as the PRELOGIN VERSION option carries it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Version {
    /// The major version, such as 16 for SQL Server 2022.
    pub major: u8,
    /// The minor version.
    pub minor: u8,
    /// The build number.
    pub build: u16,
    /// The sub-build number. Clients send 0.
    pub sub_build: u16,
}

impl Wire for Version {
    type ParseError = Error;
    type WriteError = core::convert::Infallible;

    /// Reads six bytes. Refuses short input and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() < 6 {
            return Err(Error::Truncated);
        }
        if bytes.len() > 6 {
            return Err(Error::Invalid("bytes after VERSION"));
        }
        Ok(Self {
            major: bytes[0],
            minor: bytes[1],
            build: be16(bytes, 2).ok_or(Error::Truncated)?,
            sub_build: be16(bytes, 4).ok_or(Error::Truncated)?,
        })
    }

    /// Appends the six version bytes. Every value is representable.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Self::WriteError> {
        out.extend_from_slice(&[self.major, self.minor]);
        out.extend_from_slice(&self.build.to_be_bytes());
        out.extend_from_slice(&self.sub_build.to_be_bytes());
        Ok(())
    }
}

/// One PRELOGIN option: its token and its data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreloginOption {
    /// Which option, from [`prelogin_option`]. Never
    /// [`prelogin_option::TERMINATOR`] in an option read.
    pub token: u8,
    /// The option's data.
    pub data: Vec<u8>,
}

/// A PRELOGIN message: the options a client and server exchange before
/// the login. After an exchange that turns on encryption, PRELOGIN
/// packets carry TLS handshake bytes instead; those are not read here.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Prelogin {
    /// The options, in the order of the option table.
    pub options: Vec<PreloginOption>,
}

impl Prelogin {
    /// A PRELOGIN message with the VERSION and ENCRYPTION options.
    pub fn new(version: Version, encryption: u8) -> Prelogin {
        let mut p = Prelogin::default();
        p.set(
            prelogin_option::VERSION,
            match version.to_bytes() {
                Ok(bytes) => bytes,
                Err(never) => match never {},
            },
        );
        p.set(prelogin_option::ENCRYPTION, vec![encryption]);
        p
    }

    fn read(data: &[u8]) -> Result<Prelogin, Error> {
        let mut options = Vec::new();
        let mut i = 0usize;
        let mut total = 1usize;
        let mut end = 0usize;
        loop {
            let token = *data.get(i).ok_or(Error::Truncated)?;
            if token == prelogin_option::TERMINATOR {
                break;
            }
            if options.len() == MAX_PRELOGIN_OPTIONS {
                return Err(Error::Limit("PRELOGIN options"));
            }
            let entry = data.get(i..i + 5).ok_or(Error::Truncated)?;
            let offset = usize::from(be16(entry, 1).ok_or(Error::Truncated)?);
            let len = usize::from(be16(entry, 3).ok_or(Error::Truncated)?);
            let bytes = data
                .get(offset..offset + len)
                .ok_or(Error::Invalid("PRELOGIN option outside the message"))?;
            end = end.max(offset + len);
            total += 5 + len;
            if total > 0xffff {
                return Err(Error::Limit("PRELOGIN option data"));
            }
            options.push(PreloginOption {
                token,
                data: bytes.to_vec(),
            });
            i += 5;
        }
        match options.first() {
            Some(o) if o.token == prelogin_option::VERSION => {
                if o.data.len() != 6 {
                    return Err(Error::Invalid("PRELOGIN VERSION length"));
                }
            }
            _ => return Err(Error::Invalid("PRELOGIN VERSION not first")),
        }
        if !options.iter().all(Prelogin::option_valid) {
            return Err(Error::Invalid("PRELOGIN option length or value"));
        }
        if end.max(i + 1) != data.len() {
            return Err(Error::Invalid("bytes after PRELOGIN"));
        }
        Ok(Prelogin { options })
    }

    /// Whether an option's data has the length and values MS-TDS 2.2.6.5
    /// gives it: VERSION 6 bytes; ENCRYPTION one byte of 0 to 3, with
    /// the 0x20 and 0x80 bits allowed on top; INSTOPT at least one byte;
    /// THREADID 4 bytes, or none, as a server sends it; MARS and
    /// FEDAUTHREQUIRED one byte of 0 or 1; TRACEID 36 bytes; NONCEOPT 32
    /// bytes. Options the specification does not define may hold anything.
    /// The terminator is never valid as an option.
    pub fn option_valid(o: &PreloginOption) -> bool {
        use prelogin_option::*;
        let d = &o.data[..];
        match o.token {
            VERSION => d.len() == 6,
            ENCRYPTION => {
                matches!(d, [v] if v & !(0x20 | encryption::CLIENT_CERT) <= encryption::REQ)
            }
            INSTOPT => !d.is_empty(),
            THREADID => d.is_empty() || d.len() == 4,
            MARS | FEDAUTHREQUIRED => matches!(d, [0 | 1]),
            TRACEID => d.len() == 36,
            NONCEOPT => d.len() == 32,
            TERMINATOR => false,
            _ => true,
        }
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        if self.options.len() > MAX_PRELOGIN_OPTIONS
            || !matches!(self.options.first(), Some(o) if o.token == prelogin_option::VERSION)
            || !self.options.iter().all(Self::option_valid)
        {
            return Err(Error::Unwritable);
        }
        let mut size = 5 * self.options.len() + 1;
        for option in &self.options {
            size = size
                .checked_add(option.data.len())
                .ok_or(Error::Unwritable)?;
            if size > 0xffff {
                return Err(Error::Unwritable);
            }
        }
        let mut out = Vec::with_capacity(size);
        let mut offset = 5 * self.options.len() + 1;
        for option in &self.options {
            out.push(option.token);
            out.extend_from_slice(&(offset as u16).to_be_bytes());
            out.extend_from_slice(&(option.data.len() as u16).to_be_bytes());
            offset += option.data.len();
        }
        out.push(prelogin_option::TERMINATOR);
        for option in &self.options {
            out.extend_from_slice(&option.data);
        }
        Ok(out)
    }

    /// The data of the first option with `token`.
    pub fn get(&self, token: u8) -> Option<&[u8]> {
        self.options
            .iter()
            .find(|o| o.token == token)
            .map(|o| &o.data[..])
    }

    /// Sets the option with `token` to `data`, adding it at the end if it
    /// is not there.
    pub fn set(&mut self, token: u8, data: Vec<u8>) {
        match self.options.iter_mut().find(|o| o.token == token) {
            Some(o) => o.data = data,
            None => self.options.push(PreloginOption { token, data }),
        }
    }

    /// The VERSION option, if it is there and 6 bytes long.
    pub fn version(&self) -> Option<Version> {
        let b = self.get(prelogin_option::VERSION)?;
        if b.len() != 6 {
            return None;
        }
        Some(Version {
            major: b[0],
            minor: b[1],
            build: be16(b, 2)?,
            sub_build: be16(b, 4)?,
        })
    }

    /// The ENCRYPTION option's value, from [`encryption`].
    pub fn encryption(&self) -> Option<u8> {
        match self.get(prelogin_option::ENCRYPTION)? {
            [v] => Some(*v),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------
// LOGIN7.
// ---------------------------------------------------------------------

/// One feature option: in a LOGIN7 record's feature extension block, or
/// in a FEATUREEXTACK token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Feature {
    /// The feature's ID. Never 0xFF, which ends the list.
    pub id: u8,
    /// The feature's data.
    pub data: Vec<u8>,
}

/// A LOGIN7 record: who the client is and how it logs in. Strings are
/// read as UTF-16; units that are not valid UTF-16 become U+FFFD. The
/// password arrives obfuscated and is kept in plain text here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Login7 {
    /// The highest TDS version the client speaks, from [`tds_version`].
    pub tds_version: u32,
    /// The packet size the client asks for.
    pub packet_size: u32,
    /// The version of the client library.
    pub client_prog_ver: u32,
    /// The client's process ID.
    pub client_pid: u32,
    /// The connection ID, for a client that reconnects. Usually 0.
    pub connection_id: u32,
    /// The first option byte: byte order, character set, and how the
    /// client wants warnings about the database and language.
    pub option_flags1: u8,
    /// The second option byte: the language and ODBC settings, and
    /// whether the login uses integrated security.
    pub option_flags2: u8,
    /// The type byte: the SQL dialect, and whether the session is
    /// read-only.
    pub type_flags: u8,
    /// Bits from [`option_flags3`]. Callers must set
    /// [`option_flags3::EXTENSION`] if and only if [`features`](Self::features)
    /// is `Some`. The writer does not normalize flags. If the flag and
    /// `features` disagree, it returns [`Error::Unwritable`] and leaves the
    /// destination unchanged.
    pub option_flags3: u8,
    /// Minutes from UTC.
    pub client_time_zone: i32,
    /// The client's locale ID, such as 0x0409 for US English.
    pub client_lcid: u32,
    /// The client machine's name.
    pub host_name: String,
    /// The user to log in as. Empty for integrated security.
    pub user_name: String,
    /// The password, in plain text. It is obfuscated on the wire.
    pub password: String,
    /// The client application's name.
    pub app_name: String,
    /// The server name the client connected to.
    pub server_name: String,
    /// The client library's name, such as "ODBC".
    pub client_interface: String,
    /// The language to use. Empty for the server's default.
    pub language: String,
    /// The database to use. Empty for the user's default.
    pub database: String,
    /// Usually the client's MAC address.
    pub client_id: [u8; 6],
    /// Integrated authentication data, such as a Kerberos token.
    pub sspi: Vec<u8>,
    /// A database file to attach as the database, at most
    /// [`MAX_ATTACH_DB_FILE`] UTF-16 units.
    pub attach_db_file: String,
    /// The new password, in plain text, when the login changes it. It is
    /// obfuscated on the wire. It must be empty unless `option_flags3`
    /// has [`option_flags3::CHANGE_PASSWORD`].
    pub change_password: String,
    /// The feature extension block, from TDS 7.4. `Some` of an empty list
    /// is a block pointer of 0.
    pub features: Option<Vec<Feature>>,
}

impl Login7 {
    fn read(data: &[u8]) -> Result<Login7, Error> {
        if data.len() < LOGIN7_FIXED_LEN {
            return Err(Error::Truncated);
        }
        let length = le32(data, 0).ok_or(Error::Truncated)? as usize;
        if !(LOGIN7_FIXED_LEN..=MAX_LOGIN7).contains(&length) {
            return Err(Error::Invalid("LOGIN7 length"));
        }
        let b = data.get(..length).ok_or(Error::Truncated)?;
        if data.len() != length {
            return Err(Error::Invalid("bytes after LOGIN7"));
        }
        // ibHostName marks where the variable part starts, even when the
        // host name is empty.
        let host_at = usize::from(le16(b, 36).ok_or(Error::Truncated)?);
        if host_at < LOGIN7_FIXED_LEN || host_at > length {
            return Err(Error::Invalid("LOGIN7 host name offset"));
        }
        let field = |at: usize| -> Result<_, Error> {
            Ok((
                usize::from(le16(b, at).ok_or(Error::Truncated)?),
                usize::from(le16(b, at + 2).ok_or(Error::Truncated)?),
            ))
        };
        let text = |at: usize, max: usize| -> Result<String, Error> {
            let (ib, cch) = field(at)?;
            Ok(utf16_string(login_bytes(b, ib, cch, max)?))
        };
        let option_flags3 = b[27];
        let password = {
            let (ib, cch) = field(44)?;
            utf16_string(&deobfuscate(login_bytes(b, ib, cch, MAX_LOGIN_NAME)?))
        };
        let change_password = {
            let (ib, cch) = field(86)?;
            // MS-TDS 2.2.6.4: without fChangePassword, ibChangePassword
            // MUST be 0, so there is no new password.
            if cch > 0 && option_flags3 & option_flags3::CHANGE_PASSWORD == 0 {
                return Err(Error::Invalid(
                    "LOGIN7 new password without fChangePassword",
                ));
            }
            utf16_string(&deobfuscate(login_bytes(b, ib, cch, MAX_LOGIN_NAME)?))
        };
        let sspi = {
            let (ib, cb) = field(78)?;
            let mut len = cb;
            if cb == 0xffff {
                let long = le32(b, 90).ok_or(Error::Truncated)? as usize;
                if long > 0 {
                    len = long;
                }
            }
            if len > MAX_SSPI {
                return Err(Error::Limit("LOGIN7 SSPI data"));
            }
            if len == 0 {
                Vec::new()
            } else {
                login_field(b, ib, len)?.to_vec()
            }
        };
        let features = if option_flags3 & option_flags3::EXTENSION != 0 {
            let (ib, cb) = field(56)?;
            if !(4..=MAX_LOGIN7_EXTENSION).contains(&cb) {
                return Err(Error::Invalid("LOGIN7 extension length"));
            }
            let pointer = login_field(b, ib, cb)?;
            let at = le32(pointer, 0).ok_or(Error::Truncated)? as usize;
            if at == 0 {
                Some(Vec::new())
            } else {
                if at < LOGIN7_FIXED_LEN {
                    return Err(Error::Invalid("LOGIN7 feature block outside the record"));
                }
                Some(
                    parse_features(
                        b.get(at..)
                            .ok_or(Error::Invalid("LOGIN7 feature block outside the record"))?,
                    )?
                    .0,
                )
            }
        } else {
            None
        };
        // Fields may share bytes on the wire. A writer lays them out one
        // after the other, so their lengths added up must fit too.
        let strings: usize = [36, 40, 44, 48, 52, 60, 64, 68, 82, 86]
            .iter()
            .map(|&at| field(at).map(|(_, len)| 2 * len))
            .sum::<Result<usize, _>>()?;
        let block = match &features {
            None => 0,
            Some(f) if f.is_empty() => 4,
            Some(f) => 4 + 1 + f.iter().map(|f| 5 + f.data.len()).sum::<usize>(),
        };
        if LOGIN7_FIXED_LEN + strings + sspi.len() + block > MAX_LOGIN7 {
            return Err(Error::Limit("LOGIN7 fields laid end to end"));
        }
        let mut client_id = [0u8; 6];
        client_id.copy_from_slice(&b[72..78]);
        Ok(Login7 {
            tds_version: le32(b, 4).ok_or(Error::Truncated)?,
            packet_size: le32(b, 8).ok_or(Error::Truncated)?,
            client_prog_ver: le32(b, 12).ok_or(Error::Truncated)?,
            client_pid: le32(b, 16).ok_or(Error::Truncated)?,
            connection_id: le32(b, 20).ok_or(Error::Truncated)?,
            option_flags1: b[24],
            option_flags2: b[25],
            type_flags: b[26],
            option_flags3,
            client_time_zone: le32(b, 28).ok_or(Error::Truncated)? as i32,
            client_lcid: le32(b, 32).ok_or(Error::Truncated)?,
            host_name: text(36, MAX_LOGIN_NAME)?,
            user_name: text(40, MAX_LOGIN_NAME)?,
            password,
            app_name: text(48, MAX_LOGIN_NAME)?,
            server_name: text(52, MAX_LOGIN_NAME)?,
            client_interface: text(60, MAX_LOGIN_NAME)?,
            language: text(64, MAX_LOGIN_NAME)?,
            database: text(68, MAX_LOGIN_NAME)?,
            client_id,
            sspi,
            attach_db_file: text(82, MAX_ATTACH_DB_FILE)?,
            change_password,
            features,
        })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        if (self.option_flags3 & option_flags3::EXTENSION != 0) != self.features.is_some() {
            return Err(Error::Unwritable);
        }
        let change = self.option_flags3 & option_flags3::CHANGE_PASSWORD != 0;
        if !change && !self.change_password.is_empty() {
            return Err(Error::Unwritable);
        }
        if self.sspi.len() > MAX_SSPI {
            return Err(Error::Unwritable);
        }
        let mut fixed = vec![0u8; LOGIN7_FIXED_LEN];
        let mut var: Vec<u8> = Vec::new();
        let put =
            |fixed: &mut Vec<u8>, var: &mut Vec<u8>, at: usize, bytes: &[u8], count: usize| {
                let offset = LOGIN7_FIXED_LEN + var.len();
                fixed[at..at + 2].copy_from_slice(&(offset as u16).to_le_bytes());
                fixed[at + 2..at + 4].copy_from_slice(&(count as u16).to_le_bytes());
                var.extend_from_slice(bytes);
            };
        // The strings in the order of the offset table. The extension
        // pointer goes after the server name, as clients lay it out, and is
        // filled in once the feature block's place is known.
        let names: [(usize, &str, usize, bool); 11] = [
            (36, &self.host_name, MAX_LOGIN_NAME, false),
            (40, &self.user_name, MAX_LOGIN_NAME, false),
            (44, &self.password, MAX_LOGIN_NAME, true),
            (48, &self.app_name, MAX_LOGIN_NAME, false),
            (52, &self.server_name, MAX_LOGIN_NAME, false),
            (56, "", 0, false),
            (60, &self.client_interface, MAX_LOGIN_NAME, false),
            (64, &self.language, MAX_LOGIN_NAME, false),
            (68, &self.database, MAX_LOGIN_NAME, false),
            (82, &self.attach_db_file, MAX_ATTACH_DB_FILE, false),
            (86, &self.change_password, MAX_LOGIN_NAME, true),
        ];
        let mut pointer_at = None;
        for (at, s, max, secret) in names {
            if at == 56 {
                if self.features.is_some() {
                    pointer_at = Some(var.len());
                    put(&mut fixed, &mut var, 56, &[0; 4], 4);
                } else {
                    put(&mut fixed, &mut var, 56, &[], 0);
                }
                continue;
            }
            let units: Vec<u16> = s.encode_utf16().take(max + 1).collect();
            if units.len() > max {
                return Err(Error::Unwritable);
            }
            if at == 86 && !change {
                // ibChangePassword and cchChangePassword stay 0.
                continue;
            }
            let mut bytes = units_to_bytes(&units);
            if secret {
                obfuscate(&mut bytes);
            }
            put(&mut fixed, &mut var, at, &bytes, units.len());
        }
        // SSPI data last, so every 16-bit offset stays small.
        put(&mut fixed, &mut var, 78, &self.sspi, self.sspi.len());
        if let (Some(features), Some(p)) = (&self.features, pointer_at) {
            if features.len() > MAX_FEATURES || features.iter().any(|f| f.id == 0xff) {
                return Err(Error::Unwritable);
            }
            // The features and the 0xFF that ends them.
            let block = features
                .iter()
                .try_fold(1usize, |n, f| n.checked_add(5)?.checked_add(f.data.len()))
                .ok_or(Error::Unwritable)?;
            if block > MAX_LOGIN7.saturating_sub(LOGIN7_FIXED_LEN + var.len()) {
                return Err(Error::Unwritable);
            }
            if !features.is_empty() {
                let at = (LOGIN7_FIXED_LEN + var.len()) as u32;
                var[p..p + 4].copy_from_slice(&at.to_le_bytes());
                for f in features {
                    var.push(f.id);
                    var.extend_from_slice(&(f.data.len() as u32).to_le_bytes());
                    var.extend_from_slice(&f.data);
                }
                var.push(0xff);
            }
        }
        let flags3 = self.option_flags3;
        let total = (LOGIN7_FIXED_LEN + var.len()) as u32;
        fixed[0..4].copy_from_slice(&total.to_le_bytes());
        fixed[4..8].copy_from_slice(&self.tds_version.to_le_bytes());
        fixed[8..12].copy_from_slice(&self.packet_size.to_le_bytes());
        fixed[12..16].copy_from_slice(&self.client_prog_ver.to_le_bytes());
        fixed[16..20].copy_from_slice(&self.client_pid.to_le_bytes());
        fixed[20..24].copy_from_slice(&self.connection_id.to_le_bytes());
        fixed[24] = self.option_flags1;
        fixed[25] = self.option_flags2;
        fixed[26] = self.type_flags;
        fixed[27] = flags3;
        fixed[28..32].copy_from_slice(&self.client_time_zone.to_le_bytes());
        fixed[32..36].copy_from_slice(&self.client_lcid.to_le_bytes());
        fixed[72..78].copy_from_slice(&self.client_id);
        // cbSSPILong (bytes 90..94) stays 0: SSPI data here fits cbSSPI.
        fixed.extend_from_slice(&var);
        Ok(fixed)
    }
}

/// A string field of a LOGIN7 record: `cch` UTF-16 units at `ib`.
fn login_bytes(b: &[u8], ib: usize, cch: usize, max: usize) -> Result<&[u8], Error> {
    if cch > max {
        return Err(Error::Limit("LOGIN7 string"));
    }
    if cch == 0 {
        return Ok(&[]);
    }
    login_field(b, ib, 2 * cch)
}

/// `len` bytes at `ib` of a LOGIN7 record, which must lie after the fixed
/// part and within the record.
fn login_field(b: &[u8], ib: usize, len: usize) -> Result<&[u8], Error> {
    if ib < LOGIN7_FIXED_LEN {
        return Err(Error::Invalid("LOGIN7 field outside the record"));
    }
    b.get(ib..ib + len)
        .ok_or(Error::Invalid("LOGIN7 field outside the record"))
}

/// Obfuscates a password as a client sends it: each byte's halves are
/// swapped, then the byte is XORed with 0xA5.
fn obfuscate(bytes: &mut [u8]) {
    for b in bytes {
        *b = b.rotate_left(4) ^ 0xa5;
    }
}

/// Undoes [`obfuscate`]: each byte is XORed with 0xA5, then its halves
/// are swapped.
fn deobfuscate(bytes: &[u8]) -> Vec<u8> {
    bytes.iter().map(|b| (b ^ 0xa5).rotate_left(4)).collect()
}

/// Feature options up to the 0xFF that ends them, and how many bytes they
/// took with it.
fn parse_features(b: &[u8]) -> Result<(Vec<Feature>, usize), Error> {
    let mut c = Reader::new(b);
    let mut features = Vec::new();
    loop {
        let id = c.u8()?;
        if id == 0xff {
            return Ok((features, c.position()));
        }
        if features.len() == MAX_FEATURES {
            return Err(Error::Limit("feature options"));
        }
        let len = c.u32_le()? as usize;
        features.push(Feature {
            id,
            data: c.take(len)?.to_vec(),
        });
    }
}

fn write_features(out: &mut Vec<u8>, features: &[Feature]) -> Result<(), Error> {
    if features.len() > MAX_FEATURES || features.iter().any(|f| f.id == 0xff) {
        return Err(Error::Unwritable);
    }
    for f in features {
        room(out, f.data.len().checked_add(5).ok_or(Error::Unwritable)?)?;
        out.push(f.id);
        out.extend_from_slice(&(f.data.len() as u32).to_le_bytes());
        out.extend_from_slice(&f.data);
    }
    room(out, 1)?;
    out.push(0xff);
    Ok(())
}

// ---------------------------------------------------------------------
// SQL batch.
// ---------------------------------------------------------------------

/// One header of a SQL batch's ALL_HEADERS block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamHeader {
    /// Which header, from [`header_type`].
    pub kind: u16,
    /// The header's data.
    pub data: Vec<u8>,
}

impl StreamHeader {
    /// A transaction descriptor header. Outside a transaction, clients
    /// send descriptor 0 and 1 outstanding request.
    pub fn transaction_descriptor(descriptor: u64, outstanding_requests: u32) -> StreamHeader {
        let mut data = descriptor.to_le_bytes().to_vec();
        data.extend_from_slice(&outstanding_requests.to_le_bytes());
        StreamHeader {
            kind: header_type::TRANSACTION_DESCRIPTOR,
            data,
        }
    }

    /// Whether the header's data has the layout MS-TDS 2.2.5.3 gives its
    /// type: a transaction descriptor is 12 bytes; a trace activity
    /// header is a 16-byte activity ID and a 4-byte sequence number; a
    /// query notifications header is two US_VARCHAR strings and an
    /// optional 4-byte timeout. Other types may hold anything.
    pub fn is_valid(&self) -> bool {
        match self.kind {
            header_type::TRANSACTION_DESCRIPTOR => self.data.len() == 12,
            header_type::TRACE_ACTIVITY => self.data.len() == 20,
            header_type::QUERY_NOTIFICATIONS => {
                let mut c = Reader::new(&self.data);
                let strings = (0..2).all(|_| c.us_varchar().is_ok());
                strings && matches!(self.data.len() - c.position(), 0 | 4)
            }
            _ => true,
        }
    }
}

/// A SQL batch: the text of one or more statements, and, from TDS 7.2,
/// the ALL_HEADERS block before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlBatch {
    /// The ALL_HEADERS block, or `None` for a TDS 7.0 or 7.1 batch.
    pub headers: Option<Vec<StreamHeader>>,
    /// The SQL text, read as UTF-16; units that are not valid UTF-16
    /// become U+FFFD.
    pub text: String,
}

impl SqlBatch {
    /// A batch of `text` outside a transaction, as a TDS 7.2 or later
    /// client sends it.
    pub fn new(text: &str) -> SqlBatch {
        SqlBatch {
            headers: Some(vec![StreamHeader::transaction_descriptor(0, 1)]),
            text: text.to_string(),
        }
    }

    /// The transaction descriptor and the outstanding request count from
    /// the first transaction descriptor header, if there is one with 12
    /// bytes of data.
    pub fn transaction_descriptor(&self) -> Option<(u64, u32)> {
        let h = self
            .headers
            .as_ref()?
            .iter()
            .find(|h| h.kind == header_type::TRANSACTION_DESCRIPTOR)?;
        let d: &[u8; 12] = h.data.as_slice().try_into().ok()?;
        Some((
            u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]]),
            u32::from_le_bytes([d[8], d[9], d[10], d[11]]),
        ))
    }

    /// Reads a SQL batch message's data. `all_headers` says whether it
    /// starts with an ALL_HEADERS block, which it does from TDS 7.2. The
    /// block must hold a transaction descriptor, no header type twice, and
    /// only headers whose data fits their type (see
    /// [`StreamHeader::is_valid`]).
    pub fn parse(data: &[u8], all_headers: bool) -> Result<SqlBatch, Error> {
        if data.len() > MAX_MESSAGE {
            return Err(Error::Limit("SQL batch data"));
        }
        let (headers, rest) = if all_headers {
            let mut c = Reader::new(data);
            let total = c.u32_le()? as usize;
            if total < 4 {
                return Err(Error::Invalid("ALL_HEADERS length"));
            }
            let block = data.get(4..total).ok_or(Error::Truncated)?;
            let mut c = Reader::new(block);
            let mut headers = Vec::new();
            while c.position() < block.len() {
                if headers.len() == MAX_HEADERS {
                    return Err(Error::Limit("ALL_HEADERS headers"));
                }
                let len = c.u32_le()? as usize;
                if len < 6 {
                    return Err(Error::Invalid("header length"));
                }
                let kind = c.u16_le()?;
                if headers.iter().any(|h: &StreamHeader| h.kind == kind) {
                    return Err(Error::Invalid("header type repeated"));
                }
                let data = c.take(len - 6)?.to_vec();
                if kind == header_type::TRANSACTION_DESCRIPTOR && data.len() != 12 {
                    return Err(Error::Invalid("transaction descriptor length"));
                }
                let header = StreamHeader { kind, data };
                if !header.is_valid() {
                    return Err(Error::Invalid("header data"));
                }
                headers.push(header);
            }
            if !headers
                .iter()
                .any(|h| h.kind == header_type::TRANSACTION_DESCRIPTOR)
            {
                return Err(Error::Invalid(
                    "ALL_HEADERS without a transaction descriptor",
                ));
            }
            (Some(headers), &data[total..])
        } else {
            (None, data)
        };
        if rest.len() % 2 != 0 {
            return Err(Error::Invalid("UTF-16 text of odd length"));
        }
        Ok(SqlBatch {
            headers,
            text: utf16_string(rest),
        })
    }

    /// Builds a SQL_BATCH message. Refuses oversized text, duplicate or
    /// invalid headers, too many headers, and ALL_HEADERS without a
    /// transaction descriptor. Preserves the selected TDS layout.
    pub fn message(&self) -> Result<Message, Error> {
        let text_len = self
            .text
            .encode_utf16()
            .take(MAX_MESSAGE / 2 + 1)
            .count()
            .checked_mul(2)
            .ok_or(Error::Unwritable)?;
        let mut size = text_len;
        if let Some(headers) = &self.headers {
            if headers.len() > MAX_HEADERS
                || !headers
                    .iter()
                    .any(|h| h.kind == header_type::TRANSACTION_DESCRIPTOR)
            {
                return Err(Error::Unwritable);
            }
            size = size.checked_add(4).ok_or(Error::Unwritable)?;
            for (index, header) in headers.iter().enumerate() {
                if !header.is_valid() || headers[..index].iter().any(|h| h.kind == header.kind) {
                    return Err(Error::Unwritable);
                }
                size = size
                    .checked_add(6)
                    .and_then(|n| n.checked_add(header.data.len()))
                    .ok_or(Error::Unwritable)?;
            }
        }
        if size > MAX_MESSAGE {
            return Err(Error::Unwritable);
        }
        let mut data = Vec::with_capacity(size);
        if let Some(headers) = &self.headers {
            data.extend_from_slice(&((size - text_len) as u32).to_le_bytes());
            for header in headers {
                data.extend_from_slice(&((6 + header.data.len()) as u32).to_le_bytes());
                data.extend_from_slice(&header.kind.to_le_bytes());
                data.extend_from_slice(&header.data);
            }
        }
        for unit in self.text.encode_utf16() {
            data.extend_from_slice(&unit.to_le_bytes());
        }
        Ok(Message::new(packet_type::SQL_BATCH, data))
    }
}

// ---------------------------------------------------------------------
// Response tokens: types and values.
// ---------------------------------------------------------------------

/// A column's data type and its parameters. Which fields are on the wire
/// depends on the type; the others are 0 or `None` in a type read, and a
/// [`TokenStream`] refuses a column whose other fields are not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeInfo {
    /// The type code, from [`data_type`].
    pub ty: u8,
    /// The most bytes a value may take, for types with a length. 0xFFFF
    /// for a varchar(max), nvarchar(max) or varbinary(max) column.
    /// Decimal and numeric lengths are 5, 9, 13 or 17, including the sign,
    /// and at least 5 for precision 1 to 9, 9 for 10 to 19, 13 for 20 to
    /// 28, and 17 for 29 to 38.
    pub max_len: u32,
    /// For decimal and numeric columns: the number of digits, 1 to 38.
    pub precision: u8,
    /// For decimal and numeric columns, the digits after the point,
    /// at most [`precision`](Self::precision). For
    /// time, datetime2 and datetimeoffset, the digits of a second's
    /// fraction, 0 to 7.
    pub scale: u8,
    /// For character columns, the collation.
    pub collation: Option<[u8; 5]>,
}

impl TypeInfo {
    fn bare(ty: u8) -> TypeInfo {
        TypeInfo {
            ty,
            max_len: 0,
            precision: 0,
            scale: 0,
            collation: None,
        }
    }

    /// A fixed-length type, such as [`data_type::INT4`], or
    /// [`data_type::DATEN`].
    pub fn fixed(ty: u8) -> TypeInfo {
        TypeInfo::bare(ty)
    }

    /// A type with a one-byte length that may be null, such as
    /// [`data_type::INTN`] with `max_len` 4 for an int column.
    pub fn nullable(ty: u8, max_len: u8) -> TypeInfo {
        TypeInfo {
            max_len: u32::from(max_len),
            ..TypeInfo::bare(ty)
        }
    }

    /// A [`data_type::DECIMALN`] column.
    pub fn decimal(precision: u8, scale: u8) -> TypeInfo {
        TypeInfo {
            max_len: u32::from(decimal_len(precision)),
            precision,
            scale,
            ..TypeInfo::bare(data_type::DECIMALN)
        }
    }

    /// A time, datetime2 or datetimeoffset column with `scale` digits of a
    /// second's fraction.
    pub fn scaled(ty: u8, scale: u8) -> TypeInfo {
        TypeInfo {
            scale,
            ..TypeInfo::bare(ty)
        }
    }

    /// A character column, such as [`data_type::NVARCHAR`], of at most
    /// `max_len` bytes, with `collation`: the five bytes of a TDS
    /// collation (MS-TDS 2.2.5.1.2). A `max_len` of 0xFFFF makes it
    /// varchar(max) or nvarchar(max).
    pub fn string(ty: u8, max_len: u16, collation: [u8; 5]) -> TypeInfo {
        TypeInfo {
            max_len: u32::from(max_len),
            collation: Some(collation),
            ..TypeInfo::bare(ty)
        }
    }

    /// A binary column, such as [`data_type::BIGVARBINARY`], of at most
    /// `max_len` bytes. A `max_len` of 0xFFFF makes it varbinary(max).
    pub fn binary(ty: u8, max_len: u16) -> TypeInfo {
        TypeInfo {
            max_len: u32::from(max_len),
            ..TypeInfo::bare(ty)
        }
    }
}

/// One column, as a COLMETADATA token describes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Column {
    /// The user type. 0 for most columns.
    pub user_type: u32,
    /// Flags; 0x0001 means the column may be null.
    pub flags: u16,
    /// The data type.
    pub type_info: TypeInfo,
    /// The column's name.
    pub name: String,
}

impl Column {
    /// A column that may be null, with user type 0.
    pub fn new(name: &str, type_info: TypeInfo) -> Column {
        Column {
            user_type: 0,
            flags: 0x0001,
            type_info,
            name: name.to_string(),
        }
    }
}

/// One value in a row. Floats are kept as their bits, so values compare
/// exactly; `f64::from_bits` gives the number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// SQL NULL.
    Null,
    /// A tinyint: 0 to 255.
    TinyInt(u8),
    /// A smallint.
    SmallInt(i16),
    /// An int.
    Int(i32),
    /// A bigint.
    BigInt(i64),
    /// A bit.
    Bit(bool),
    /// A real, as the bits of an `f32`.
    Real(u32),
    /// A float, as the bits of an `f64`.
    Float(u64),
    /// A smallmoney, in ten-thousandths.
    SmallMoney(i32),
    /// A money, in ten-thousandths.
    Money(i64),
    /// A smalldatetime: days since 1900-01-01, and minutes since midnight.
    SmallDateTime {
        /// Days since 1900-01-01.
        days: u16,
        /// Minutes since midnight.
        minutes: u16,
    },
    /// A datetime: days since 1900-01-01, and three-hundredths of a second
    /// since midnight.
    DateTime {
        /// Days since 1900-01-01.
        days: i32,
        /// Three-hundredths of a second since midnight.
        ticks: u32,
    },
    /// A uniqueidentifier, as its 16 bytes on the wire.
    Guid([u8; 16]),
    /// A decimal or numeric: its digits as an integer, without the point.
    /// The column's scale says where the point goes.
    Decimal {
        /// Whether it is 0 or above.
        positive: bool,
        /// The digits, as an integer.
        value: u128,
    },
    /// A date: days since 0001-01-01.
    Date(u32),
    /// A time: units of 10^-scale seconds since midnight.
    Time(u64),
    /// A datetime2.
    DateTime2 {
        /// Units of 10^-scale seconds since midnight.
        time: u64,
        /// Days since 0001-01-01.
        date: u32,
    },
    /// A datetimeoffset, in UTC.
    DateTimeOffset {
        /// Units of 10^-scale seconds since midnight.
        time: u64,
        /// Days since 0001-01-01.
        date: u32,
        /// Minutes from UTC of the original time zone.
        offset: i16,
    },
    /// Bytes: binary and varbinary values, char and varchar values in the
    /// column's code page, and sql_variant values as they are on the wire:
    /// the base type, the property count, the properties and the value.
    Bytes(Vec<u8>),
    /// An nchar or nvarchar value, read as UTF-16; units that are not
    /// valid UTF-16 become U+FFFD.
    Text(String),
}

/// How a data type's values are laid out.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    /// Always this many bytes.
    Fixed(usize),
    /// A one-byte length, 0 for null.
    ByteLen,
    /// A one-byte length, then a sign and the digits.
    Decimal,
    /// A one-byte length, 0 or 3.
    Date,
    /// A one-byte length fixed by the scale.
    Scaled,
    /// A two-byte length, 0xFFFF for null; or PLP chunks.
    UShort {
        /// Whether the type has a collation.
        chars: bool,
        /// Whether the type may be MAX.
        var: bool,
    },
    /// A four-byte length, 0 for null.
    Variant,
}

fn class(ty: u8) -> Option<Class> {
    use data_type::*;
    Some(match ty {
        NULL => Class::Fixed(0),
        INT1 | BIT => Class::Fixed(1),
        INT2 => Class::Fixed(2),
        INT4 | DATETIM4 | FLT4 | MONEY4 => Class::Fixed(4),
        MONEY | DATETIME | FLT8 | INT8 => Class::Fixed(8),
        GUID | INTN | BITN | FLTN | MONEYN | DATETIMN => Class::ByteLen,
        DECIMALN | NUMERICN => Class::Decimal,
        DATEN => Class::Date,
        TIMEN | DATETIME2N | DATETIMEOFFSETN => Class::Scaled,
        BIGVARBINARY => Class::UShort {
            chars: false,
            var: true,
        },
        BIGBINARY => Class::UShort {
            chars: false,
            var: false,
        },
        BIGVARCHAR | NVARCHAR => Class::UShort {
            chars: true,
            var: true,
        },
        BIGCHAR | NCHAR => Class::UShort {
            chars: true,
            var: false,
        },
        SSVARIANT => Class::Variant,
        _ => return None,
    })
}

/// The widths a value of a fixed or one-byte-length type may have.
fn widths(ty: u8) -> &'static [usize] {
    use data_type::*;
    match ty {
        INT1 | BIT | BITN => &[1],
        INT2 => &[2],
        INT4 | DATETIM4 | FLT4 | MONEY4 => &[4],
        MONEY | DATETIME | FLT8 | INT8 => &[8],
        INTN => &[1, 2, 4, 8],
        FLTN | MONEYN | DATETIMN => &[4, 8],
        GUID => &[16],
        _ => &[],
    }
}

/// A fixed or one-byte-length value of `ty`, from its bytes.
fn decode_number(ty: u8, b: &[u8]) -> Result<Value, Error> {
    use data_type::*;

    Ok(match (ty, b.len()) {
        (BIT | BITN, _) => Value::Bit(b[0] != 0),
        (FLT4 | FLTN, 4) => Value::Real(le32(b, 0).ok_or(Error::Truncated)?),
        (FLT8 | FLTN, 8) => Value::Float(le64(b, 0).ok_or(Error::Truncated)?),
        (MONEY4 | MONEYN, 4) => Value::SmallMoney(le32(b, 0).ok_or(Error::Truncated)? as i32),
        (MONEY | MONEYN, 8) => Value::Money(
            (((u64::from(le32(b, 0).ok_or(Error::Truncated)?)) << 32)
                | u64::from(le32(b, 4).ok_or(Error::Truncated)?)) as i64,
        ),
        (DATETIM4 | DATETIMN, 4) => Value::SmallDateTime {
            days: le16(b, 0).ok_or(Error::Truncated)?,
            minutes: le16(b, 2).ok_or(Error::Truncated)?,
        },
        (DATETIME | DATETIMN, 8) => Value::DateTime {
            days: le32(b, 0).ok_or(Error::Truncated)? as i32,
            ticks: le32(b, 4).ok_or(Error::Truncated)?,
        },
        (GUID, 16) => {
            let mut g = [0u8; 16];
            g.copy_from_slice(b);
            Value::Guid(g)
        }
        (_, 1) => Value::TinyInt(b[0]),
        (_, 2) => Value::SmallInt(le16(b, 0).ok_or(Error::Truncated)? as i16),
        (_, 4) => Value::Int(le32(b, 0).ok_or(Error::Truncated)? as i32),
        (_, 8) => Value::BigInt(le64(b, 0).ok_or(Error::Truncated)? as i64),
        _ => Value::Null,
    })
}

/// The bytes of a fixed or one-byte-length value, if it is one.
fn encode_number(v: &Value) -> Option<Vec<u8>> {
    Some(match v {
        Value::TinyInt(x) => vec![*x],
        Value::SmallInt(x) => x.to_le_bytes().to_vec(),
        Value::Int(x) => x.to_le_bytes().to_vec(),
        Value::BigInt(x) => x.to_le_bytes().to_vec(),
        Value::Bit(x) => vec![u8::from(*x)],
        Value::Real(x) => x.to_le_bytes().to_vec(),
        Value::Float(x) => x.to_le_bytes().to_vec(),
        Value::SmallMoney(x) => x.to_le_bytes().to_vec(),
        Value::Money(x) => {
            let x = *x as u64;
            let mut out = ((x >> 32) as u32).to_le_bytes().to_vec();
            out.extend_from_slice(&(x as u32).to_le_bytes());
            out
        }
        Value::SmallDateTime { days, minutes } => {
            [days.to_le_bytes(), minutes.to_le_bytes()].concat()
        }
        Value::DateTime { days, ticks } => [days.to_le_bytes(), ticks.to_le_bytes()].concat(),
        Value::Guid(g) => g.to_vec(),
        _ => return None,
    })
}

/// The length byte of a decimal of `precision` digits: a sign and 4, 8,
/// 12 or 16 bytes of digits.
fn decimal_len(precision: u8) -> u8 {
    1 + match precision {
        0..=9 => 4,
        10..=19 => 8,
        20..=28 => 12,
        _ => 16,
    }
}

/// Decimal metadata must leave room for the width the writer uses.
fn check_decimal(t: &TypeInfo) -> Result<(), Error> {
    if ![5, 9, 13, 17].contains(&t.max_len)
        || !(1..=38).contains(&t.precision)
        || t.scale > t.precision
    {
        return Err(Error::Invalid("decimal precision or scale"));
    }
    if t.max_len < u32::from(decimal_len(t.precision)) {
        return Err(Error::Invalid("decimal length for precision"));
    }
    Ok(())
}

/// The bytes of a time of `scale`.
fn time_len(scale: u8) -> usize {
    match scale {
        0..=2 => 3,
        3..=4 => 4,
        _ => 5,
    }
}

/// The last date a date, datetime2 or datetimeoffset value may hold,
/// 9999-12-31, in days since 0001-01-01.
const MAX_DATE: u32 = 3_652_058;
/// The furthest a datetimeoffset's time zone may be from UTC, in minutes.
const MAX_OFFSET: i16 = 840;

/// Units of 10^-`scale` seconds in a day.
fn day_units(scale: u8) -> u64 {
    86_400 * 10u64.pow(u32::from(scale.min(7)))
}

/// Whether a decimal's digits fit `precision` digits.
fn decimal_fits(value: u128, precision: u8) -> bool {
    precision <= 38 && value < 10u128.pow(u32::from(precision))
}

/// Checks a non-null sql_variant value's layout, as MS-TDS 2.2.5.5.4
/// gives it: a base type, a property count and properties fixed by the
/// base type, then a value of a length the base type allows.
fn check_variant(b: &[u8]) -> Result<(), Error> {
    use data_type::*;
    let bad = Error::Invalid("sql_variant value");
    let [base, prop, rest @ ..] = b else {
        return Err(bad);
    };
    let props = rest.get(..usize::from(*prop)).ok_or(bad)?;
    let data = &rest[props.len()..];
    let ok = match *base {
        GUID | BIT | INT1 | INT2 | INT4 | INT8 | DATETIME | DATETIM4 | FLT4 | FLT8 | MONEY
        | MONEY4 => *prop == 0 && widths(*base) == [data.len()],
        DATEN => *prop == 0 && data.len() == 3 && le_uint(data) as u32 <= MAX_DATE,
        TIMEN | DATETIME2N | DATETIMEOFFSETN => {
            *prop == 1
                && props[0] <= 7
                && byte_len_value_ok(&TypeInfo::scaled(*base, props[0]), data)
        }
        DECIMALN | NUMERICN => {
            *prop == 2 && {
                let (precision, scale) = (props[0], props[1]);
                (1..=38).contains(&precision)
                    && scale <= precision
                    && byte_len_value_ok(&TypeInfo::decimal(precision, scale), data)
            }
        }
        BIGVARBINARY | BIGBINARY => {
            *prop == 2 && data.len() <= usize::from(le16(props, 0).ok_or(Error::Truncated)?)
        }
        BIGVARCHAR | BIGCHAR | NVARCHAR | NCHAR => {
            let even = !matches!(*base, NVARCHAR | NCHAR) || data.len() % 2 == 0;
            *prop == 7 && even && data.len() <= usize::from(le16(props, 5).ok_or(Error::Truncated)?)
        }
        _ => false,
    };
    if ok { Ok(()) } else { Err(bad) }
}

/// Whether `data`, given a one-byte length in front, reads as one value
/// of `ty` other than null and takes all of it.
fn byte_len_value_ok(ty: &TypeInfo, data: &[u8]) -> bool {
    let Ok(n) = u8::try_from(data.len()) else {
        return false;
    };
    let mut framed = vec![n];
    framed.extend_from_slice(data);
    let mut c = Reader::new(&framed);
    read_value(&mut c, ty).is_ok_and(|v| v != Value::Null) && c.position() == framed.len()
}

/// The partly length-prefixed (PLP) length that means null.
const PLP_NULL: u64 = u64::MAX;
/// The PLP length that means the length is not known in advance.
const PLP_UNKNOWN: u64 = u64::MAX - 1;
/// The most bytes in one PLP chunk a writer writes.
const PLP_CHUNK: usize = 1 << 20;

fn read_type_info(c: &mut Reader) -> Result<TypeInfo, Error> {
    let ty = c.u8()?;
    let mut t = TypeInfo::bare(ty);
    // A NULL-typed column takes no bytes in a row, so one byte of ROW
    // could stand for thousands of values. SQL Server does not describe
    // columns this way.
    if ty == data_type::NULL {
        return Err(Error::UnsupportedType(ty));
    }
    match class(ty).ok_or(Error::UnsupportedType(ty))? {
        Class::Fixed(_) | Class::Date => {}
        Class::ByteLen => {
            t.max_len = u32::from(c.u8()?);
            if !widths(ty).contains(&(t.max_len as usize)) {
                return Err(Error::Invalid("column length"));
            }
        }
        Class::Decimal => {
            t.max_len = u32::from(c.u8()?);
            t.precision = c.u8()?;
            t.scale = c.u8()?;
            check_decimal(&t)?;
        }
        Class::Scaled => {
            t.scale = c.u8()?;
            if t.scale > 7 {
                return Err(Error::Invalid("time scale"));
            }
        }
        Class::UShort { chars, var } => {
            t.max_len = u32::from(c.u16_le()?);
            if t.max_len == 0xffff && !var {
                return Err(Error::Invalid("column length"));
            }
            if chars {
                let mut col = [0u8; 5];
                col.copy_from_slice(c.take(5)?);
                t.collation = Some(col);
            }
        }
        Class::Variant => t.max_len = c.u32_le()?,
    }
    Ok(t)
}

fn write_type_info(out: &mut Vec<u8>, t: &TypeInfo) -> Result<(), Error> {
    match class(t.ty) {
        Some(Class::ByteLen | Class::Decimal) if t.max_len > 255 => return Err(Error::Unwritable),
        Some(Class::Decimal) => check_decimal(t)?,
        Some(Class::UShort { .. }) if t.max_len > 0xffff => return Err(Error::Unwritable),
        None => return Err(Error::Unwritable),
        _ => {}
    }
    out.push(t.ty);
    match class(t.ty) {
        Some(Class::ByteLen) => out.push(t.max_len as u8),
        Some(Class::Decimal) => out.extend_from_slice(&[t.max_len as u8, t.precision, t.scale]),
        Some(Class::Scaled) => out.push(t.scale),
        Some(Class::UShort { .. }) => {
            out.extend_from_slice(&(t.max_len as u16).to_le_bytes());
            if let Some(c) = t.collation {
                out.extend_from_slice(&c);
            }
        }
        Some(Class::Variant) => out.extend_from_slice(&t.max_len.to_le_bytes()),
        _ => {}
    }
    Ok(())
}

/// Reads one value of type `t`. A value must fit its column: no longer
/// than the column's maximum length, a decimal within its precision, and
/// dates, times and time zone offsets within the ranges MS-TDS 2.2.5.5.1
/// gives them.
fn read_value(c: &mut Reader, t: &TypeInfo) -> Result<Value, Error> {
    let chars_text = t.ty == data_type::NVARCHAR || t.ty == data_type::NCHAR;
    match class(t.ty).ok_or(Error::UnsupportedType(t.ty))? {
        Class::Fixed(0) => Ok(Value::Null),
        Class::Fixed(n) => decode_number(t.ty, c.take(n)?),
        Class::ByteLen => {
            let n = usize::from(c.u8()?);
            if n == 0 {
                return Ok(Value::Null);
            }
            if !widths(t.ty).contains(&n) || n > t.max_len as usize {
                return Err(Error::Invalid("value length"));
            }
            decode_number(t.ty, c.take(n)?)
        }
        Class::Decimal => {
            let n = usize::from(c.u8()?);
            if n == 0 {
                return Ok(Value::Null);
            }
            if ![5, 9, 13, 17].contains(&n) || n > t.max_len as usize {
                return Err(Error::Invalid("decimal length"));
            }
            let b = c.take(n)?;
            if b[0] > 1 {
                return Err(Error::Invalid("decimal sign"));
            }
            let mut x = [0u8; 16];
            x[..n - 1].copy_from_slice(&b[1..]);
            let value = u128::from_le_bytes(x);
            if !decimal_fits(value, t.precision) {
                return Err(Error::Invalid("decimal past its precision"));
            }
            Ok(Value::Decimal {
                positive: b[0] == 1,
                value,
            })
        }
        Class::Date => match c.u8()? {
            0 => Ok(Value::Null),
            3 => match le_uint(c.take(3)?) as u32 {
                d if d <= MAX_DATE => Ok(Value::Date(d)),
                _ => Err(Error::Invalid("date past 9999-12-31")),
            },
            _ => Err(Error::Invalid("date length")),
        },
        Class::Scaled => {
            let n = usize::from(c.u8()?);
            if n == 0 {
                return Ok(Value::Null);
            }
            let tl = time_len(t.scale);
            let want = match t.ty {
                data_type::TIMEN => tl,
                data_type::DATETIME2N => tl + 3,
                _ => tl + 5,
            };
            if n != want {
                return Err(Error::Invalid("time length"));
            }
            let b = c.take(n)?;
            let time = le_uint(&b[..tl]);
            if time >= day_units(t.scale) {
                return Err(Error::Invalid("time past the end of the day"));
            }
            if n > tl && le_uint(&b[tl..tl + 3]) as u32 > MAX_DATE {
                return Err(Error::Invalid("date past 9999-12-31"));
            }
            if n == tl + 5
                && !(-MAX_OFFSET..=MAX_OFFSET)
                    .contains(&(le16(b, tl + 3).ok_or(Error::Truncated)? as i16))
            {
                return Err(Error::Invalid("time zone offset"));
            }
            Ok(match t.ty {
                data_type::TIMEN => Value::Time(time),
                data_type::DATETIME2N => Value::DateTime2 {
                    time,
                    date: le_uint(&b[tl..tl + 3]) as u32,
                },
                _ => Value::DateTimeOffset {
                    time,
                    date: le_uint(&b[tl..tl + 3]) as u32,
                    offset: le16(b, tl + 3).ok_or(Error::Truncated)? as i16,
                },
            })
        }
        Class::UShort { .. } if t.max_len == 0xffff => {
            let total = c.u64_le()?;
            if total == PLP_NULL {
                return Ok(Value::Null);
            }
            let mut data = Vec::new();
            loop {
                let n = c.u32_le()? as usize;
                if n == 0 {
                    break;
                }
                data.extend_from_slice(c.take(n)?);
            }
            if total != PLP_UNKNOWN && total != data.len() as u64 {
                return Err(Error::Invalid("PLP length"));
            }
            bytes_value(data, chars_text)
        }
        Class::UShort { .. } => {
            let n = c.u16_le()?;
            if n == 0xffff {
                return Ok(Value::Null);
            }
            if u32::from(n) > t.max_len {
                return Err(Error::Invalid("value longer than its column"));
            }
            bytes_value(c.take(usize::from(n))?.to_vec(), chars_text)
        }
        Class::Variant => {
            let n = c.u32_le()? as usize;
            if n == 0 {
                return Ok(Value::Null);
            }
            if n > t.max_len as usize {
                return Err(Error::Invalid("value longer than its column"));
            }
            let b = c.take(n)?;
            check_variant(b)?;
            Ok(Value::Bytes(b.to_vec()))
        }
    }
}

fn bytes_value(data: Vec<u8>, text: bool) -> Result<Value, Error> {
    if !text {
        return Ok(Value::Bytes(data));
    }
    if !data.len().is_multiple_of(2) {
        return Err(Error::Invalid("UTF-16 text of odd length"));
    }
    Ok(Value::Text(utf16_string(&data)))
}

/// Appends a value with checked lengths. The token writer checks its
/// type and value by reading it back.
fn write_value(out: &mut Vec<u8>, t: &TypeInfo, v: &Value) -> Result<(), Error> {
    let cl = class(t.ty).ok_or(Error::Unwritable)?;
    match (cl, v) {
        (Class::Fixed(_), Value::Null) => {}
        (Class::Fixed(_), v) => out.extend_from_slice(&encode_number(v).ok_or(Error::Unwritable)?),
        (Class::Variant, Value::Null) => out.extend_from_slice(&[0; 4]),
        (Class::Variant, Value::Bytes(b)) => {
            room(out, b.len().checked_add(4).ok_or(Error::Unwritable)?)?;
            out.extend_from_slice(&(b.len() as u32).to_le_bytes());
            out.extend_from_slice(b);
        }
        (Class::UShort { .. }, Value::Null) if t.max_len == 0xffff => {
            out.extend_from_slice(&PLP_NULL.to_le_bytes())
        }
        (Class::UShort { .. }, Value::Null) => out.extend_from_slice(&[0xff, 0xff]),
        (Class::UShort { .. }, Value::Bytes(_) | Value::Text(_)) => {
            let data = match v {
                Value::Text(s) => units_to_bytes(&utf16_units(s, MAX_MESSAGE / 2)?),
                Value::Bytes(b) => {
                    room(out, b.len())?;
                    b.clone()
                }
                _ => Vec::new(),
            };
            let overhead = if t.max_len == 0xffff {
                12 + 4 * data.len().div_ceil(PLP_CHUNK)
            } else {
                2
            };
            room(
                out,
                data.len().checked_add(overhead).ok_or(Error::Unwritable)?,
            )?;
            if t.max_len == 0xffff {
                out.extend_from_slice(&(data.len() as u64).to_le_bytes());
                for chunk in data.chunks(PLP_CHUNK) {
                    out.extend_from_slice(&(chunk.len() as u32).to_le_bytes());
                    out.extend_from_slice(chunk);
                }
                out.extend_from_slice(&[0; 4]);
            } else {
                if data.len() > 0xfffe {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(&(data.len() as u16).to_le_bytes());
                out.extend_from_slice(&data);
            }
        }
        (_, Value::Null) => out.push(0),
        (Class::Decimal, Value::Decimal { positive, value }) => {
            let need = (128 - value.leading_zeros() as usize).div_ceil(8);
            let floor = usize::from(decimal_len(t.precision)) - 1;
            let w = [4, 8, 12, 16]
                .into_iter()
                .find(|&w| w >= need && w >= floor)
                .unwrap_or(16);
            out.push(w as u8 + 1);
            out.push(u8::from(*positive));
            out.extend_from_slice(&value.to_le_bytes()[..w]);
        }
        (Class::Date, Value::Date(d)) => {
            if *d > MAX_DATE {
                return Err(Error::Unwritable);
            }
            out.push(3);
            out.extend_from_slice(&d.to_le_bytes()[..3]);
        }
        (Class::Scaled, v) => {
            let tl = time_len(t.scale);
            let (time, date, offset) = match *v {
                Value::Time(time) => (time, None, None),
                Value::DateTime2 { time, date } => (time, Some(date), None),
                Value::DateTimeOffset { time, date, offset } => (time, Some(date), Some(offset)),
                _ => return Err(Error::Unwritable),
            };
            if time >= day_units(t.scale)
                || date.is_some_and(|d| d > MAX_DATE)
                || offset.is_some_and(|o| !(-MAX_OFFSET..=MAX_OFFSET).contains(&o))
            {
                return Err(Error::Unwritable);
            }
            let n = tl + if date.is_some() { 3 } else { 0 } + if offset.is_some() { 2 } else { 0 };
            out.push(n as u8);
            out.extend_from_slice(&time.to_le_bytes()[..tl]);
            if let Some(d) = date {
                out.extend_from_slice(&d.to_le_bytes()[..3]);
            }
            if let Some(o) = offset {
                out.extend_from_slice(&o.to_le_bytes());
            }
        }
        (Class::ByteLen, v) => {
            if let Some(b) = encode_number(v) {
                out.push(b.len() as u8);
                out.extend_from_slice(&b);
            }
        }
        _ => return Err(Error::Unwritable),
    }
    if out.len() > MAX_MESSAGE {
        return Err(Error::Unwritable);
    }
    Ok(())
}

// ---------------------------------------------------------------------
// Response tokens.
// ---------------------------------------------------------------------

/// A LOGINACK token: the server accepts the login.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoginAck {
    /// The SQL dialect: 1 for T-SQL.
    pub interface: u8,
    /// The TDS version the server will speak, from [`tds_version`].
    pub tds_version: u32,
    /// The server's name, such as "Microsoft SQL Server". At most 255
    /// UTF-16 units.
    pub prog_name: String,
    /// The server's version: major, minor, and the build's high and low
    /// bytes.
    pub prog_version: [u8; 4],
}

/// An ENVCHANGE token: a setting of the session changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EnvChange {
    /// Types 1 to 6, 13 and 19: the database, language, character set,
    /// packet size, sort order and so on, as text of at most 255 UTF-16
    /// units each. As MS-TDS 2.2.7.9 has it, a new packet size is a
    /// number from [`MIN_PACKET_SIZE`] to [`MAX_PACKET_SIZE`], and types
    /// 5, 6, 13 and 19 have an empty old value.
    Text {
        /// The type, from [`env_type`].
        kind: u8,
        /// The new value.
        new: String,
        /// The old value; empty for some types.
        old: String,
    },
    /// Types 7 to 12 and 16 to 18: the collation and transaction changes,
    /// as bytes, at most 255 each. As MS-TDS 2.2.7.9 has it, type 8 has an
    /// 8-byte new value and an empty old one, types 9 and 10 an empty new
    /// value and an 8-byte old one, type 16 an empty old value, and type
    /// 18 both values empty.
    Bytes {
        /// The type, from [`env_type`].
        kind: u8,
        /// The new value.
        new: Vec<u8>,
        /// The old value; empty for some types.
        old: Vec<u8>,
    },
    /// Type 15: a transaction was promoted. The DTC token. On the wire the
    /// token's length is 1, covering only the type, and the DTC token and
    /// an empty old value follow outside it. A reader also takes a length
    /// that covers them.
    PromoteTransaction(Vec<u8>),
    /// Types 20 and 21: the client is to connect to another server.
    Routing {
        /// The protocol. It must be 0, for TCP.
        protocol: u8,
        /// The TCP port. It must not be 0.
        port: u16,
        /// The server to connect to.
        server: String,
        /// For type 21, the database to use there, of at most
        /// [`MAX_ROUTING_DATABASE`] UTF-16 units.
        database: Option<String>,
    },
    /// Any other type, with its data unread.
    Other {
        /// The type.
        kind: u8,
        /// Everything after the type.
        data: Vec<u8>,
    },
}

/// An INFO or ERROR token: a message from the server.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerMessage {
    /// The message number, such as 5701 for "Changed database context".
    pub number: i32,
    /// The error state.
    pub state: u8,
    /// The severity: 10 or below for information, above 10 for errors.
    pub class: u8,
    /// The message.
    pub text: String,
    /// The server's name. At most 255 UTF-16 units.
    pub server: String,
    /// The stored procedure's name, if one was running. At most 255 UTF-16
    /// units.
    pub procedure: String,
    /// The line of the batch or procedure.
    pub line: u32,
}

/// A DONE, DONEPROC or DONEINPROC token: a statement finished.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Done {
    /// Bits from [`done_status`].
    pub status: u16,
    /// The kind of statement, such as 0xC1 for SELECT. Readers rarely
    /// look.
    pub cur_cmd: u16,
    /// The rows affected or returned, when the status has
    /// [`done_status::COUNT`].
    pub row_count: u64,
}

impl Done {
    /// A DONE with `status` and `row_count`, and statement kind 0.
    pub fn new(status: u16, row_count: u64) -> Done {
        Done {
            status,
            cur_cmd: 0,
            row_count,
        }
    }
}

/// Bits of a RETURNVALUE token's status.
pub mod return_status {
    /// The value of an output parameter of a stored procedure.
    pub const OUTPUT: u8 = 0x01;
    /// The return value of a user-defined function.
    pub const UDF: u8 = 0x02;
}

/// The bit of a column's or a RETURNVALUE token's flags that says the
/// value is encrypted, from TDS 7.4. Encrypted values carry metadata
/// this module does not read.
pub const FLAG_ENCRYPTED: u16 = 0x0800;

/// A RETURNVALUE token: an output parameter or a function's return value,
/// after an RPC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnValue {
    /// The parameter's position in the RPC call.
    pub ordinal: u16,
    /// The parameter's name, such as "@total". At most 255 UTF-16 units.
    pub name: String,
    /// [`return_status::OUTPUT`] or [`return_status::UDF`].
    pub status: u8,
    /// The user type. 0 for most values.
    pub user_type: u32,
    /// Flags, as a column's. [`FLAG_ENCRYPTED`] is refused.
    pub flags: u16,
    /// The value's data type.
    pub type_info: TypeInfo,
    /// The value.
    pub value: Value,
}

/// One token of a server's response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Token {
    /// The server accepts the login.
    LoginAck(LoginAck),
    /// A session setting changed.
    EnvChange(EnvChange),
    /// An informational message.
    Info(ServerMessage),
    /// An error message.
    Error(ServerMessage),
    /// A statement in a batch finished.
    Done(Done),
    /// A stored procedure finished.
    DoneProc(Done),
    /// A statement in a stored procedure finished.
    DoneInProc(Done),
    /// The columns of the rows that follow. `None` is the count 0xFFFF,
    /// which says the earlier columns still apply.
    ColMetadata(Option<Vec<Column>>),
    /// A row, one value per column.
    Row(Vec<Value>),
    /// A row with a bitmap of nulls first, one value per column.
    NbcRow(Vec<Value>),
    /// A stored procedure's return value.
    ReturnStatus(i32),
    /// An output parameter or a function's return value.
    ReturnValue(ReturnValue),
    /// The features the server accepts, in answer to a LOGIN7 record's
    /// feature extension block.
    FeatureExtAck(Vec<Feature>),
    /// A token this module does not read further but whose length it
    /// knows: TABNAME, COLINFO, ORDER, SSPI, SESSIONSTATE, FEDAUTHINFO and
    /// OFFSET. `data` is what follows the token type and length.
    Other {
        /// The token type, from [`token`].
        token: u8,
        /// The token's data.
        data: Vec<u8>,
    },
}

/// How the length of a token read as [`Token::Other`] is given.
#[derive(Clone, Copy)]
enum OtherLen {
    U16,
    U32,
    Fixed(usize),
}

fn other_len(t: u8) -> Option<OtherLen> {
    match t {
        token::TABNAME | token::COLINFO | token::ORDER | token::SSPI => Some(OtherLen::U16),
        token::SESSIONSTATE | token::FEDAUTHINFO => Some(OtherLen::U32),
        token::OFFSET => Some(OtherLen::Fixed(4)),
        _ => None,
    }
}

fn charge_decoded(work: &mut Work, units: usize) -> Result<(), Error> {
    work.charge(units).map_err(|_| Error::Limit(DECODED_UNITS))
}

/// Reads one token from the start of `b`, with `columns` the columns of
/// the last COLMETADATA token. It returns the token and how many bytes
/// it took.
fn read_token(
    b: &[u8],
    columns: Option<&[Column]>,
    work: &mut Work,
) -> Result<(Token, usize), Error> {
    let mut c = Reader::new(b);
    let t = c.u8()?;
    charge_decoded(work, 1)?;
    let token = match t {
        token::LOGINACK => {
            let body = c.u16_block()?;
            let mut d = Reader::new(body);
            let interface = d.u8()?;
            let tds_version = u32::from_be_bytes(d.array()?);
            let prog_name = d.b_varchar()?;
            let prog_version = d.array()?;
            d.finish()?;
            Token::LoginAck(LoginAck {
                interface,
                tds_version,
                prog_name,
                prog_version,
            })
        }
        token::ENVCHANGE => {
            let body = c.u16_block()?;
            if body == [env_type::PROMOTE_TRANSACTION] {
                // The token's length covers only the type; the DTC token
                // and the old value follow it.
                let n = c.u32_le()? as usize;
                let dtc = c.take(n)?.to_vec();
                if c.u8()? != 0 {
                    return Err(Error::Invalid("ENVCHANGE old value"));
                }
                Token::EnvChange(EnvChange::PromoteTransaction(dtc))
            } else {
                Token::EnvChange(read_env_change(body)?)
            }
        }
        token::INFO | token::ERROR => {
            let body = c.u16_block()?;
            let mut d = Reader::new(body);
            let m = ServerMessage {
                number: d.u32_le()? as i32,
                state: d.u8()?,
                class: d.u8()?,
                text: d.us_varchar()?,
                server: d.b_varchar()?,
                procedure: d.b_varchar()?,
                line: d.u32_le()?,
            };
            d.finish()?;
            if t == token::INFO {
                Token::Info(m)
            } else {
                Token::Error(m)
            }
        }
        token::DONE | token::DONEPROC | token::DONEINPROC => {
            let d = Done {
                status: c.u16_le()?,
                cur_cmd: c.u16_le()?,
                row_count: c.u64_le()?,
            };
            match t {
                token::DONE => Token::Done(d),
                token::DONEPROC => Token::DoneProc(d),
                _ => Token::DoneInProc(d),
            }
        }
        token::COLMETADATA => {
            let count = c.u16_le()?;
            if count == 0xffff {
                Token::ColMetadata(None)
            } else {
                let count = usize::from(count);
                if count > MAX_COLUMNS {
                    return Err(Error::Limit("columns"));
                }
                charge_decoded(work, count)?;
                let mut cols = Vec::with_capacity(count);
                for _ in 0..count {
                    let user_type = c.u32_le()?;
                    let flags = c.u16_le()?;
                    let type_info = read_type_info(&mut c)?;
                    let name = c.b_varchar()?;
                    cols.push(Column {
                        user_type,
                        flags,
                        type_info,
                        name,
                    });
                }
                Token::ColMetadata(Some(cols))
            }
        }
        token::ROW | token::NBCROW => {
            let cols = columns.ok_or(Error::NoColumns)?;
            charge_decoded(work, cols.len())?;
            let bitmap = if t == token::NBCROW {
                c.take(cols.len().div_ceil(8))?
            } else {
                &[]
            };
            let mut values = Vec::with_capacity(cols.len());
            for (i, col) in cols.iter().enumerate() {
                let null = bitmap
                    .get(i / 8)
                    .is_some_and(|byte| byte & (1 << (i % 8)) != 0);
                values.push(if null {
                    Value::Null
                } else {
                    read_value(&mut c, &col.type_info)?
                });
            }
            if t == token::ROW {
                Token::Row(values)
            } else {
                Token::NbcRow(values)
            }
        }
        token::RETURNSTATUS => Token::ReturnStatus(c.u32_le()? as i32),
        token::RETURNVALUE => {
            charge_decoded(work, 1)?;
            let ordinal = c.u16_le()?;
            let name = c.b_varchar()?;
            let status = c.u8()?;
            if status != return_status::OUTPUT && status != return_status::UDF {
                return Err(Error::Invalid("RETURNVALUE status"));
            }
            let user_type = c.u32_le()?;
            let flags = c.u16_le()?;
            if flags & FLAG_ENCRYPTED != 0 {
                return Err(Error::Limit("encrypted RETURNVALUE"));
            }
            let type_info = read_type_info(&mut c)?;
            let value = read_value(&mut c, &type_info)?;
            Token::ReturnValue(ReturnValue {
                ordinal,
                name,
                status,
                user_type,
                flags,
                type_info,
                value,
            })
        }
        token::FEATUREEXTACK => {
            let (features, used) = parse_features(&b[1..])?;
            c.skip(used)?;
            Token::FeatureExtAck(features)
        }
        _ => {
            let len = match other_len(t).ok_or(Error::UnknownToken(t))? {
                OtherLen::U16 => usize::from(c.u16_le()?),
                OtherLen::U32 => c.u32_le()? as usize,
                OtherLen::Fixed(n) => n,
            };
            Token::Other {
                token: t,
                data: c.take(len)?.to_vec(),
            }
        }
    };
    Ok((token, c.position()))
}

fn read_env_change(body: &[u8]) -> Result<EnvChange, Error> {
    let mut d = Reader::new(body);
    let kind = d.u8()?;
    let env = match kind {
        1..=6 | 13 | 19 => EnvChange::Text {
            kind,
            new: d.b_varchar()?,
            old: d.b_varchar()?,
        },
        7..=12 | 16..=18 => {
            let n = usize::from(d.u8()?);
            let new = d.take(n)?.to_vec();
            let n = usize::from(d.u8()?);
            EnvChange::Bytes {
                kind,
                new,
                old: d.take(n)?.to_vec(),
            }
        }
        15 => {
            let n = d.u32_le()? as usize;
            let token = d.take(n)?.to_vec();
            if d.u8()? != 0 {
                return Err(Error::Invalid("ENVCHANGE old value"));
            }
            EnvChange::PromoteTransaction(token)
        }
        20 | 21 => {
            let n = usize::from(d.u16_le()?);
            let mut r = Reader::new(d.take(n)?);
            let protocol = r.u8()?;
            if protocol != 0 {
                return Err(Error::Invalid("routing protocol"));
            }
            let port = r.u16_le()?;
            if port == 0 {
                return Err(Error::Invalid("routing port"));
            }
            let server = r.us_varchar()?;
            let database = if kind == env_type::ENHANCED_ROUTING {
                let n = usize::from(r.u16_le()?);
                if n > MAX_ROUTING_DATABASE {
                    return Err(Error::Limit("routing database"));
                }
                Some(utf16_string(r.take(2 * n)?))
            } else {
                None
            };
            r.finish()?;
            if d.u16_le()? != 0 {
                return Err(Error::Invalid("ENVCHANGE old value"));
            }
            EnvChange::Routing {
                protocol,
                port,
                server,
                database,
            }
        }
        _ => {
            let data = d.take(body.len() - 1)?.to_vec();
            EnvChange::Other { kind, data }
        }
    };
    d.finish()?;
    check_env_change(&env)?;
    Ok(env)
}

/// Checks the rules MS-TDS 2.2.7.9 gives each ENVCHANGE type's values.
fn check_env_change(env: &EnvChange) -> Result<(), Error> {
    let ok = match env {
        EnvChange::Text { kind, new, old } => match *kind {
            env_type::PACKET_SIZE => {
                !new.is_empty()
                    && new.len() <= 5
                    && new.bytes().all(|b| b.is_ascii_digit())
                    && new
                        .parse::<usize>()
                        .is_ok_and(|n| (MIN_PACKET_SIZE..=MAX_PACKET_SIZE).contains(&n))
            }
            env_type::SORT_LOCALE_ID
            | env_type::SORT_FLAGS
            | env_type::MIRROR_PARTNER
            | env_type::USER_INSTANCE => old.is_empty(),
            _ => true,
        },
        EnvChange::Bytes { kind, new, old } => match *kind {
            env_type::BEGIN_TRANSACTION => new.len() == 8 && old.is_empty(),
            env_type::COMMIT_TRANSACTION | env_type::ROLLBACK_TRANSACTION => {
                new.is_empty() && old.len() == 8
            }
            env_type::TRANSACTION_MANAGER_ADDRESS => old.is_empty(),
            env_type::RESET_ACK => new.is_empty() && old.is_empty(),
            _ => true,
        },
        _ => true,
    };
    if ok {
        Ok(())
    } else {
        Err(Error::Invalid("ENVCHANGE value for its type"))
    }
}

/// Appends a token with checked lengths. The caller reads it back to
/// check type parameters and fields that the layout leaves out.
fn write_token(out: &mut Vec<u8>, tok: &Token, columns: Option<&[Column]>) -> Result<(), Error> {
    match tok {
        Token::LoginAck(a) => {
            let mut body = vec![a.interface];
            body.extend_from_slice(&a.tds_version.to_be_bytes());
            put_b_varchar(&mut body, &a.prog_name)?;
            body.extend_from_slice(&a.prog_version);
            u16_block(out, token::LOGINACK, &body)?;
        }
        Token::EnvChange(e) => {
            let mut body = Vec::new();
            match e {
                EnvChange::Text { kind, new, old } => {
                    body.push(*kind);
                    put_b_varchar(&mut body, new)?;
                    put_b_varchar(&mut body, old)?;
                }
                EnvChange::Bytes { kind, new, old } => {
                    body.push(*kind);
                    for v in [new, old] {
                        if v.len() > 255 {
                            return Err(Error::Unwritable);
                        }
                        body.push(v.len() as u8);
                        body.extend_from_slice(v);
                    }
                }
                EnvChange::PromoteTransaction(t) => {
                    // The length covers only the type, as the
                    // specification has it.
                    let n = u32::try_from(t.len()).map_err(|_| Error::Unwritable)?;
                    out.extend_from_slice(&[token::ENVCHANGE, 1, 0, env_type::PROMOTE_TRANSACTION]);
                    out.extend_from_slice(&n.to_le_bytes());
                    room(out, t.len().checked_add(1).ok_or(Error::Unwritable)?)?;
                    out.extend_from_slice(t);
                    out.push(0);
                    return Ok(());
                }
                EnvChange::Routing {
                    protocol,
                    port,
                    server,
                    database,
                } => {
                    body.push(if database.is_some() {
                        env_type::ENHANCED_ROUTING
                    } else {
                        env_type::ROUTING
                    });
                    let mut r = vec![*protocol];
                    r.extend_from_slice(&port.to_le_bytes());
                    put_us_varchar(&mut r, server)?;
                    if let Some(db) = database {
                        put_us_varchar(&mut r, db)?;
                    }
                    if r.len() > 0xffff {
                        return Err(Error::Unwritable);
                    }
                    body.extend_from_slice(&(r.len() as u16).to_le_bytes());
                    body.extend_from_slice(&r);
                    body.extend_from_slice(&[0, 0]);
                }
                EnvChange::Other { kind, data } => {
                    body.push(*kind);
                    room(&body, data.len())?;
                    body.extend_from_slice(data);
                }
            }
            u16_block(out, token::ENVCHANGE, &body)?;
        }
        Token::Info(m) | Token::Error(m) => {
            let mut body = Vec::new();
            body.extend_from_slice(&m.number.to_le_bytes());
            body.push(m.state);
            body.push(m.class);
            put_us_varchar(&mut body, &m.text)?;
            put_b_varchar(&mut body, &m.server)?;
            put_b_varchar(&mut body, &m.procedure)?;
            body.extend_from_slice(&m.line.to_le_bytes());
            let t = if matches!(tok, Token::Info(_)) {
                token::INFO
            } else {
                token::ERROR
            };
            u16_block(out, t, &body)?;
        }
        Token::Done(d) | Token::DoneProc(d) | Token::DoneInProc(d) => {
            out.push(match tok {
                Token::Done(_) => token::DONE,
                Token::DoneProc(_) => token::DONEPROC,
                _ => token::DONEINPROC,
            });
            out.extend_from_slice(&d.status.to_le_bytes());
            out.extend_from_slice(&d.cur_cmd.to_le_bytes());
            out.extend_from_slice(&d.row_count.to_le_bytes());
        }
        Token::ColMetadata(None) => out.extend_from_slice(&[token::COLMETADATA, 0xff, 0xff]),
        Token::ColMetadata(Some(cols)) => {
            if cols.len() > MAX_COLUMNS {
                return Err(Error::Unwritable);
            }
            out.push(token::COLMETADATA);
            out.extend_from_slice(&(cols.len() as u16).to_le_bytes());
            for col in cols {
                out.extend_from_slice(&col.user_type.to_le_bytes());
                out.extend_from_slice(&col.flags.to_le_bytes());
                write_type_info(out, &col.type_info)?;
                put_b_varchar(out, &col.name)?;
            }
        }
        Token::Row(values) | Token::NbcRow(values) => {
            let cols = columns.ok_or(Error::NoColumns)?;
            if cols.len() != values.len() {
                return Err(Error::Unwritable);
            }
            let nbc = matches!(tok, Token::NbcRow(_));
            out.push(if nbc { token::NBCROW } else { token::ROW });
            if nbc {
                let mut bitmap = vec![0u8; cols.len().div_ceil(8)];
                for (i, v) in values.iter().enumerate() {
                    if *v == Value::Null {
                        bitmap[i / 8] |= 1 << (i % 8);
                    }
                }
                out.extend_from_slice(&bitmap);
            }
            for (col, v) in cols.iter().zip(values) {
                if !(nbc && *v == Value::Null) {
                    write_value(out, &col.type_info, v)?;
                }
            }
        }
        Token::ReturnStatus(s) => {
            out.push(token::RETURNSTATUS);
            out.extend_from_slice(&s.to_le_bytes());
        }
        Token::ReturnValue(r) => {
            out.push(token::RETURNVALUE);
            out.extend_from_slice(&r.ordinal.to_le_bytes());
            put_b_varchar(out, &r.name)?;
            out.push(r.status);
            out.extend_from_slice(&r.user_type.to_le_bytes());
            out.extend_from_slice(&r.flags.to_le_bytes());
            write_type_info(out, &r.type_info)?;
            write_value(out, &r.type_info, &r.value)?;
        }
        Token::FeatureExtAck(features) => {
            out.push(token::FEATUREEXTACK);
            write_features(out, features)?;
        }
        Token::Other { token: t, data } => {
            out.push(*t);
            match other_len(*t).ok_or(Error::Unwritable)? {
                OtherLen::U16 => out.extend_from_slice(
                    &u16::try_from(data.len())
                        .map_err(|_| Error::Unwritable)?
                        .to_le_bytes(),
                ),
                OtherLen::U32 => out.extend_from_slice(
                    &u32::try_from(data.len())
                        .map_err(|_| Error::Unwritable)?
                        .to_le_bytes(),
                ),
                OtherLen::Fixed(_) => {}
            }
            room(out, data.len())?;
            out.extend_from_slice(data);
        }
    }
    if out.len() > MAX_MESSAGE {
        return Err(Error::Unwritable);
    }
    Ok(())
}

/// Checks columns given by world code as a COLMETADATA token's columns
/// are checked: the count, and each type read back from its bytes.
fn check_columns(columns: &[Column]) -> Result<(), Error> {
    if columns.len() > MAX_COLUMNS {
        return Err(Error::Limit("columns"));
    }
    for col in columns {
        let mut b = Vec::new();
        write_type_info(&mut b, &col.type_info)?;
        let mut c = Reader::new(&b);
        if read_type_info(&mut c)? != col.type_info || c.position() != b.len() {
            return Err(Error::Invalid("column type parameters"));
        }
    }
    Ok(())
}

fn u16_block(out: &mut Vec<u8>, t: u8, body: &[u8]) -> Result<(), Error> {
    if body.len() > 0xffff {
        return Err(Error::Unwritable);
    }
    room(out, 3 + body.len())?;
    out.push(t);
    out.extend_from_slice(&(body.len() as u16).to_le_bytes());
    out.extend_from_slice(body);
    Ok(())
}

/// Reads the tokens of a server's response, one at a time. It keeps the
/// columns of the last COLMETADATA token to read the rows after it, and
/// stops after the first error. Each reader has the module's decoded-unit
/// budget, even when its caller discards tokens as it reads them.
#[derive(Debug)]
pub struct TokenReader<'a> {
    data: &'a [u8],
    pos: usize,
    columns: Option<Vec<Column>>,
    work: Work,
    failed: bool,
}

impl<'a> TokenReader<'a> {
    /// A reader of the tokens in `data`, the data of one message.
    /// Data above [`MAX_MESSAGE`] gives one error on the first read.
    pub fn new(data: &'a [u8]) -> TokenReader<'a> {
        Self::with_limit(data, MAX_DECODED_UNITS)
    }

    fn with_limit(data: &'a [u8], limit: usize) -> TokenReader<'a> {
        TokenReader {
            data,
            pos: 0,
            columns: None,
            work: Work::new(DECODED_UNITS, limit),
            failed: false,
        }
    }

    /// A reader that starts with `columns`, as if a COLMETADATA token
    /// with them had come before `data`. For a response split over
    /// several messages. The columns are checked as a COLMETADATA token's
    /// are: at most [`MAX_COLUMNS`], each of a type this module reads with
    /// parameters a COLMETADATA token could carry. Others give
    /// [`Error::Limit`], [`Error::UnsupportedType`] or [`Error::Invalid`].
    /// These columns count against this reader's decoded-unit budget.
    pub fn with_columns(data: &'a [u8], columns: Vec<Column>) -> Result<TokenReader<'a>, Error> {
        Self::with_columns_limit(data, columns, MAX_DECODED_UNITS)
    }

    fn with_columns_limit(
        data: &'a [u8],
        columns: Vec<Column>,
        limit: usize,
    ) -> Result<TokenReader<'a>, Error> {
        check_columns(&columns)?;
        let mut reader = Self::with_limit(data, limit);
        charge_decoded(&mut reader.work, columns.len())?;
        reader.columns = Some(columns);
        Ok(reader)
    }

    /// The columns of the last COLMETADATA token, if one has come.
    pub fn columns(&self) -> Option<&[Column]> {
        self.columns.as_deref()
    }

    /// How many bytes of the data have been read.
    pub fn position(&self) -> usize {
        self.pos
    }
}

impl Iterator for TokenReader<'_> {
    type Item = Result<Token, Error>;

    fn next(&mut self) -> Option<Result<Token, Error>> {
        if self.failed || self.pos >= self.data.len() {
            return None;
        }
        if self.data.len() > MAX_MESSAGE {
            self.failed = true;
            return Some(Err(Error::Limit("response past MAX_MESSAGE")));
        }
        match read_token(
            &self.data[self.pos..],
            self.columns.as_deref(),
            &mut self.work,
        ) {
            Ok((tok, used)) => {
                self.pos += used;
                if let Token::ColMetadata(Some(cols)) = &tok {
                    self.columns = Some(cols.clone());
                }
                Some(Ok(tok))
            }
            Err(e) => {
                self.failed = true;
                Some(Err(e))
            }
        }
    }
}

/// One server response containing tokens and their column context.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TokenStream(
    /// Tokens in wire order. Rows use the preceding column metadata.
    pub Vec<Token>,
);

impl Wire for TokenStream {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads all tokens, tracking column metadata for rows. Refuses unknown
    /// layouts, invalid types or values, rows without columns, partial
    /// tokens, data above [`MAX_MESSAGE`], and responses above the module's
    /// decoded-unit budget.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_MESSAGE {
            return Err(Error::Limit("response past MAX_MESSAGE"));
        }
        TokenReader::new(bytes)
            .collect::<Result<Vec<_>, _>>()
            .map(Self)
    }

    /// Appends the response. Refuses rows without columns, mismatched
    /// values or types, oversized fields, output above [`MAX_MESSAGE`], and
    /// responses above the same decoded-unit budget as the reader.
    /// A token must read back unchanged. Errors leave the destination unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        self.write_with_limit(out, MAX_DECODED_UNITS)
    }
}

impl TokenStream {
    fn write_with_limit(&self, out: &mut Vec<u8>, limit: usize) -> Result<(), Error> {
        let mut bytes = Vec::new();
        let mut columns: Option<&[Column]> = None;
        let mut work = Work::new(DECODED_UNITS, limit);
        for token in &self.0 {
            // Preflight before writing; readback uses the same allowance.
            let mut read_work = work;
            charge_decoded(&mut work, 1).map_err(|_| Error::Unwritable)?;
            let units = match token {
                Token::ColMetadata(Some(cols)) => cols.len(),
                Token::Row(values) | Token::NbcRow(values) => values.len(),
                Token::ReturnValue(_) => 1,
                _ => 0,
            };
            charge_decoded(&mut work, units).map_err(|_| Error::Unwritable)?;
            let start = bytes.len();
            write_token(&mut bytes, token, columns).map_err(|_| Error::Unwritable)?;
            match read_token(&bytes[start..], columns, &mut read_work) {
                Ok((back, used)) if used == bytes.len() - start && back == *token => {}
                _ => return Err(Error::Unwritable),
            }
            if let Token::ColMetadata(Some(cols)) = token {
                columns = Some(cols);
            }
        }
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

macro_rules! payload_wire {
    ($ty:ty, $parse_doc:literal, $write_doc:literal) => {
        impl Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            #[doc = $parse_doc]
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                Self::read(bytes)
            }

            #[doc = $write_doc]
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let bytes = self.encode()?;
                out.extend_from_slice(&bytes);
                Ok(())
            }
        }
    };
}
payload_wire!(
    Prelogin,
    "Reads one PRELOGIN payload. Refuses missing or misplaced VERSION, invalid option lengths or values, more than MAX_PRELOGIN_OPTIONS, offsets outside the payload, combined fields above 65535 bytes, and trailing bytes. VERSION holds six bytes. Option data may overlap.",
    "Appends the option table and each option in order. Refuses missing or misplaced VERSION, invalid option lengths or values, too many options, and offsets above 65535. Leaves the destination unchanged on error."
);
payload_wire!(
    Login7,
    "Reads one LOGIN7 record. Refuses short input, trailing bytes, invalid offsets, strings or SSPI beyond their limits, a new password without its flag, invalid feature blocks, and fields whose combined layout exceeds MAX_LOGIN7. Shared field bytes are allowed. Invalid UTF-16 units become U+FFFD.",
    "Appends a LOGIN7 record with obfuscated passwords. Refuses strings or SSPI beyond their limits, a new password without its flag, an EXTENSION flag that disagrees with features, too many features, feature ID 0xFF, and records above MAX_LOGIN7. Without CHANGE_PASSWORD, the new password offset is zero. Leaves the destination unchanged on error."
);

// ---------------------------------------------------------------------
// Helpers.
// ---------------------------------------------------------------------

trait ReadFields<'a> {
    fn u16_block(&mut self) -> Result<&'a [u8], Error>;
    fn b_varchar(&mut self) -> Result<String, Error>;
    fn us_varchar(&mut self) -> Result<String, Error>;
}

impl<'a> ReadFields<'a> for Reader<'a> {
    /// A two-byte length and that many bytes.
    fn u16_block(&mut self) -> Result<&'a [u8], Error> {
        let n = self.u16_le()?;
        self.take(usize::from(n)).map_err(Error::from)
    }

    /// A one-byte count of UTF-16 units and the units.
    fn b_varchar(&mut self) -> Result<String, Error> {
        let n = usize::from(self.u8()?);
        Ok(utf16_string(self.take(2 * n)?))
    }

    /// A two-byte count of UTF-16 units and the units.
    fn us_varchar(&mut self) -> Result<String, Error> {
        let n = usize::from(self.u16_le()?);
        Ok(utf16_string(self.take(2 * n)?))
    }
}

/// UTF-16LE bytes as a string. A last odd byte is ignored.
fn utf16_string(b: &[u8]) -> String {
    let units = b.as_chunks::<2>().0.iter().map(|c| u16::from_le_bytes(*c));
    char::decode_utf16(units)
        .map(|c| c.unwrap_or(char::REPLACEMENT_CHARACTER))
        .collect()
}

fn utf16_units(s: &str, max: usize) -> Result<Vec<u16>, Error> {
    let units: Vec<_> = s.encode_utf16().take(max + 1).collect();
    if units.len() > max {
        return Err(Error::Unwritable);
    }
    Ok(units)
}

fn units_to_bytes(units: &[u16]) -> Vec<u8> {
    units.iter().flat_map(|u| u.to_le_bytes()).collect()
}

fn room(out: &[u8], additional: usize) -> Result<(), Error> {
    if additional > MAX_MESSAGE.saturating_sub(out.len()) {
        return Err(Error::Unwritable);
    }
    Ok(())
}

fn put_b_varchar(out: &mut Vec<u8>, s: &str) -> Result<(), Error> {
    let units = utf16_units(s, 255)?;
    room(out, 1 + 2 * units.len())?;
    out.push(units.len() as u8);
    out.extend_from_slice(&units_to_bytes(&units));
    Ok(())
}

fn put_us_varchar(out: &mut Vec<u8>, s: &str) -> Result<(), Error> {
    let units = utf16_units(s, 0xffff)?;
    room(out, 2 + 2 * units.len())?;
    out.extend_from_slice(&(units.len() as u16).to_le_bytes());
    out.extend_from_slice(&units_to_bytes(&units));
    Ok(())
}

/// A little-endian unsigned integer of up to 8 bytes.
fn le_uint(b: &[u8]) -> u64 {
    b.iter()
        .rev()
        .take(8)
        .fold(0u64, |acc, &x| (acc << 8) | u64::from(x))
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

fictionet::codec_from!(Error, Trailing, |_| Error::Invalid(
    "bytes after the token's fields"
));

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Login7, Message, Messages, Packet, Prelogin, SqlBatch, TokenReader, TokenStream, Version,
    };
    use fictionet::stdlib::codec::{Decode, Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Checks payload codecs and message assembly under the supplied data limit.
    pub fn check_payload(bytes: &[u8], limit: usize) {
        let alloc = 2 * Messages::with_limit(limit).capacity();
        let decoded = decode_all(|| Messages::with_limit(limit), bytes);
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Messages::with_limit(limit)),
                chunks(bytes, &[1, 7, 64]),
                |s| {
                    assert!(s.held() <= limit);
                    assert!(s.allocated() <= alloc);
                }
            ),
            decoded
        );
        let (messages, _) = decoded;
        for message in messages {
            assert!(
                message.data.len() <= limit,
                "message data exceeds named limit"
            );
            assert!(message.to_bytes().is_ok(), "{message:?}");
            let _ = assert_write(&message);
        }
        if let Ok(value) = Prelogin::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Login7::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Version::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Packet::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Message::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = TokenStream::parse(bytes) {
            assert_write(&value).unwrap();
        }
        for all_headers in [true, false] {
            if let Ok(batch) = SqlBatch::parse(bytes, all_headers) {
                assert_eq!(
                    SqlBatch::parse(&batch.message().unwrap().data, all_headers),
                    Ok(batch)
                );
            }
        }
        let tokens: Vec<_> = TokenReader::new(bytes).map_while(Result::ok).collect();
        let stream = TokenStream(tokens);
        assert!(stream.to_bytes().is_ok(), "{stream:?}");
        let _ = assert_write(&stream);
    }
}

