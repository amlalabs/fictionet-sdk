//! MySQL: reading and writing the client/server protocol's packets, with
//! no I/O.
//!
//! AuthMoreData, prepare-OK responses and binary rows are unsupported.
//!
//! `Packet` and `Message` implement `Wire`. Stream decoders join packets and
//! `ResultReader` tracks result-set parsing. That state is not a login or query
//! session. Authentication, SQL execution, a database server layer, and TLS
//! transport are outside this module.
//!
//! MySQL clients talk to a server over TCP, usually on port 3306. Every
//! message travels in packets with a 4-byte header: a 3-byte length and a
//! 1-byte sequence ID. A packet holds at most 16 MiB less one byte. A
//! message of that length or longer is split over several packets. The
//! server speaks first with a greeting (the initial handshake), the client
//! answers with its user name and capabilities (the handshake response),
//! and from then on the client sends commands,
//! such as a query, and the server answers each one with an OK packet, an
//! ERR packet or a result set. This module follows the client/server
//! protocol chapter of the MySQL source documentation.
//!
//! Nothing here reads a socket. A world that plays a database server sends a
//! [`Handshake`] inside a [`Message`]. A server
//! [layer](fictionet::stdlib::layer) over the byte stream reads it with
//! `codec::Frames<Packet>` for packets or [`Messages`] to join split packets
//! and check their sequence IDs. It reads each payload as a
//! [`HandshakeResponse`] or [`Command`], then builds reply messages from
//! [`OkPacket`], [`ErrPacket`], or [`ResultSet`]. World code decides which
//! users, databases, and tables exist and what queries return. A client uses
//! [`ResultReader`] to follow a result set.
//!
//! Every reader checks lengths. Bad bytes give an [`Error`] or a
//! [`Error`]. Writers refuse fields that cannot be preserved.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::mysql::{
//!     capability, column_type, status, Column, Command, Handshake, Message, Messages,
//!     ResultEvent, ResultReader, ResultSet, Row,
//! };
//!
//! let caps = capability::PROTOCOL_41 | capability::SECURE_CONNECTION
//!     | capability::PLUGIN_AUTH | capability::DEPRECATE_EOF;
//! let greeting = Handshake {
//!     server_version: b"8.0.36".to_vec(), connection_id: 1,
//!     auth_data: b"abcdefghijklmnopqrst\0".to_vec(), capabilities: caps,
//!     charset: 255, status: status::AUTOCOMMIT,
//!     auth_plugin: b"mysql_native_password".to_vec(),
//! };
//! let bytes = Message::from_payload(0, &greeting).unwrap().to_bytes().unwrap();
//! assert_eq!(Handshake::parse(&Message::parse(&bytes).unwrap().payload), Ok(greeting));
//!
//! // Read a query after login.
//! let mut stream = Stream::new(Messages::new());
//! assert_eq!(stream.push(b"\x09\x00\x00\x00\x03SELECT 1"), 13);
//! let query = stream.next().unwrap().unwrap();
//! assert_eq!(Command::parse(&query.payload, caps), Ok(Command::Query(b"SELECT 1".to_vec())));
//!
//! let result = ResultSet {
//!     columns: vec![Column::new(b"1", column_type::LONGLONG)],
//!     rows: vec![Row(vec![Some(b"1".to_vec())])],
//!     status: status::AUTOCOMMIT, warnings: 0,
//! };
//! let messages = result.messages(query.next_seq(), caps).unwrap();
//! let mut reply = Vec::new();
//! for message in &messages { message.write(&mut reply).unwrap(); }
//! assert_eq!(messages.last().unwrap().next_seq(), 5);
//!
//! let mut client = Stream::new(Messages::new());
//! assert_eq!(client.push(&reply), reply.len());
//! let mut reader = ResultReader::new(caps);
//! let mut rows = Vec::new();
//! while let Some(message) = client.next() {
//!     if let ResultEvent::Row(row) = reader.push(&message.unwrap().payload).unwrap() {
//!         rows.push(row);
//!     }
//! }
//! assert_eq!(rows, result.rows);
//! assert!(reader.is_done());
//! ```

use fictionet::stdlib::codec::{
    Decode, Map, Reader, Step, Truncated, Wire, decode_exact, reserve_bytes, write_checked,
};

/// The TCP port MySQL servers listen on.
pub const PORT: u16 = 3306;
/// The length of a packet header: a 3-byte length and a sequence ID.
pub const HEADER_LEN: usize = 4;
/// The most payload one packet carries. A message this long or longer
/// goes on in the next packet, and a message whose length is a multiple
/// of it ends with an empty packet.
pub const MAX_PACKET_PAYLOAD: usize = 0xff_ffff;
/// The longest wire packet, including its four-byte header.
/// This is the default input capacity of [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames).
pub const MAX_FRAME: usize = HEADER_LEN + MAX_PACKET_PAYLOAD;
/// The longest message a [`Messages`] puts together, and the longest
/// [`Message`] writes: 1 GiB, the largest `max_allowed_packet`
/// a MySQL server accepts.
pub const MAX_MESSAGE: usize = 1 << 30;
/// The most columns a result set may have here. A result set that says it
/// has more is refused.
pub const MAX_COLUMNS: usize = 4096;
/// The most connection attributes a handshake response may carry here.
pub const MAX_ATTRIBUTES: usize = 1024;
/// The longest block of connection attributes a handshake response may
/// carry, in bytes. A MySQL server refuses a longer one.
pub const MAX_ATTRIBUTE_BYTES: usize = 0xffff;
/// The zstd compression levels a handshake response may ask for.
pub const ZSTD_LEVELS: std::ops::RangeInclusive<u8> = 1..=22;
/// The protocol version of the initial handshake this module reads.
pub const PROTOCOL_VERSION: u8 = 10;
/// The byte after a result set's column count, with
/// [`capability::OPTIONAL_RESULTSET_METADATA`], that says the column
/// definitions follow. A 0 there says they are left out.
pub const METADATA_FULL: u8 = 1;
/// The length of a payload that asks to switch to TLS (an [`SslRequest`]).
pub const SSL_REQUEST_LEN: usize = 32;

/// Capability flags. Client and server each send theirs in the handshake,
/// and the connection uses the flags both set. Several readers here take
/// those flags, since they change the layout of packets.
pub mod capability {
    /// Uses the newer password authentication scheme.
    pub const LONG_PASSWORD: u32 = 1;
    /// Returns matched rows instead of changed rows.
    pub const FOUND_ROWS: u32 = 1 << 1;
    /// Supports the extended column flags.
    pub const LONG_FLAG: u32 = 1 << 2;
    /// Names the initial database in the handshake response.
    pub const CONNECT_WITH_DB: u32 = 1 << 3;
    /// Disallows database qualifiers in table names.
    pub const NO_SCHEMA: u32 = 1 << 4;
    /// Uses compressed protocol packets.
    pub const COMPRESS: u32 = 1 << 5;
    /// Identifies an ODBC client.
    pub const ODBC: u32 = 1 << 6;
    /// Allows local file requests.
    pub const LOCAL_FILES: u32 = 1 << 7;
    /// Allows spaces after function names.
    pub const IGNORE_SPACE: u32 = 1 << 8;
    /// Uses the protocol 4.1 packet layouts.
    pub const PROTOCOL_41: u32 = 1 << 9;
    /// Uses the interactive connection timeout.
    pub const INTERACTIVE: u32 = 1 << 10;
    /// Requests TLS after the SSL request.
    pub const SSL: u32 = 1 << 11;
    /// Suppresses SIGPIPE in the client library.
    pub const IGNORE_SIGPIPE: u32 = 1 << 12;
    /// Carries transaction status in pre-4.1 OK packets.
    pub const TRANSACTIONS: u32 = 1 << 13;
    /// Reserved capability bit.
    pub const RESERVED: u32 = 1 << 14;
    /// Uses a one-byte authentication response length.
    pub const SECURE_CONNECTION: u32 = 1 << 15;
    /// Allows multiple statements in one query.
    pub const MULTI_STATEMENTS: u32 = 1 << 16;
    /// Allows multiple result sets from a query.
    pub const MULTI_RESULTS: u32 = 1 << 17;
    /// Allows multiple result sets from prepared statements.
    pub const PS_MULTI_RESULTS: u32 = 1 << 18;
    /// Names the authentication plugin.
    pub const PLUGIN_AUTH: u32 = 1 << 19;
    /// Carries connection attribute pairs.
    pub const CONNECT_ATTRS: u32 = 1 << 20;
    /// Uses a length-encoded authentication response.
    pub const PLUGIN_AUTH_LENENC_CLIENT_DATA: u32 = 1 << 21;
    /// Allows login with an expired password.
    pub const CAN_HANDLE_EXPIRED_PASSWORDS: u32 = 1 << 22;
    /// Carries session tracking fields in OK packets.
    pub const SESSION_TRACK: u32 = 1 << 23;
    /// Uses OK packets in place of EOF packets.
    pub const DEPRECATE_EOF: u32 = 1 << 24;
    /// Carries the result-set metadata selection byte.
    pub const OPTIONAL_RESULTSET_METADATA: u32 = 1 << 25;
    /// Negotiates zstd compression and its level.
    pub const ZSTD_COMPRESSION_ALGORITHM: u32 = 1 << 26;
    /// Carries query attributes before SQL text.
    pub const QUERY_ATTRIBUTES: u32 = 1 << 27;
    /// Supports multiple authentication factors.
    pub const MULTI_FACTOR_AUTHENTICATION: u32 = 1 << 28;
    /// Requests verification of the server TLS certificate.
    pub const SSL_VERIFY_SERVER_CERT: u32 = 1 << 30;
    /// Retains client options across reconnects.
    pub const REMEMBER_OPTIONS: u32 = 1 << 31;
}

/// Server status flags, sent in OK and EOF packets.
pub mod status {
    /// A transaction is active.
    pub const IN_TRANS: u16 = 1;
    /// Autocommit is enabled.
    pub const AUTOCOMMIT: u16 = 1 << 1;
    /// Another result set follows this one.
    pub const MORE_RESULTS_EXISTS: u16 = 1 << 3;
    /// The query used no suitable index.
    pub const NO_GOOD_INDEX_USED: u16 = 1 << 4;
    /// The query used no index.
    pub const NO_INDEX_USED: u16 = 1 << 5;
    /// A prepared-statement cursor is open.
    pub const CURSOR_EXISTS: u16 = 1 << 6;
    /// The last cursor row was sent.
    pub const LAST_ROW_SENT: u16 = 1 << 7;
    /// The current database was dropped.
    pub const DB_DROPPED: u16 = 1 << 8;
    /// Backslash escapes are disabled.
    pub const NO_BACKSLASH_ESCAPES: u16 = 1 << 9;
    /// Prepared-statement metadata changed.
    pub const METADATA_CHANGED: u16 = 1 << 10;
    /// The server marked this query as slow.
    pub const QUERY_WAS_SLOW: u16 = 1 << 11;
    /// The result set carries output parameters.
    pub const PS_OUT_PARAMS: u16 = 1 << 12;
    /// The active transaction is read-only.
    pub const IN_TRANS_READONLY: u16 = 1 << 13;
    /// The OK packet carries session state changes.
    pub const SESSION_STATE_CHANGED: u16 = 1 << 14;
}

/// Command bytes: the first byte of every message a client sends after
/// the handshake.
pub mod command {
    /// The `COM_SLEEP` command byte.
    pub const SLEEP: u8 = 0x00;
    /// The `COM_QUIT` command byte.
    pub const QUIT: u8 = 0x01;
    /// The `COM_INIT_DB` command byte.
    pub const INIT_DB: u8 = 0x02;
    /// The `COM_QUERY` command byte.
    pub const QUERY: u8 = 0x03;
    /// The `COM_FIELD_LIST` command byte.
    pub const FIELD_LIST: u8 = 0x04;
    /// The `COM_CREATE_DB` command byte.
    pub const CREATE_DB: u8 = 0x05;
    /// The `COM_DROP_DB` command byte.
    pub const DROP_DB: u8 = 0x06;
    /// The `COM_REFRESH` command byte.
    pub const REFRESH: u8 = 0x07;
    /// The `COM_STATISTICS` command byte.
    pub const STATISTICS: u8 = 0x09;
    /// The `COM_PROCESS_INFO` command byte.
    pub const PROCESS_INFO: u8 = 0x0a;
    /// The `COM_CONNECT` command byte.
    pub const CONNECT: u8 = 0x0b;
    /// The `COM_PROCESS_KILL` command byte.
    pub const PROCESS_KILL: u8 = 0x0c;
    /// The `COM_DEBUG` command byte.
    pub const DEBUG: u8 = 0x0d;
    /// The `COM_PING` command byte.
    pub const PING: u8 = 0x0e;
    /// The `COM_TIME` command byte.
    pub const TIME: u8 = 0x0f;
    /// The `COM_DELAYED_INSERT` command byte.
    pub const DELAYED_INSERT: u8 = 0x10;
    /// The `COM_CHANGE_USER` command byte.
    pub const CHANGE_USER: u8 = 0x11;
    /// The `COM_BINLOG_DUMP` command byte.
    pub const BINLOG_DUMP: u8 = 0x12;
    /// The `COM_TABLE_DUMP` command byte.
    pub const TABLE_DUMP: u8 = 0x13;
    /// The `COM_CONNECT_OUT` command byte.
    pub const CONNECT_OUT: u8 = 0x14;
    /// The `COM_REGISTER_SLAVE` command byte.
    pub const REGISTER_SLAVE: u8 = 0x15;
    /// The `COM_STMT_PREPARE` command byte.
    pub const STMT_PREPARE: u8 = 0x16;
    /// The `COM_STMT_EXECUTE` command byte.
    pub const STMT_EXECUTE: u8 = 0x17;
    /// The `COM_STMT_SEND_LONG_DATA` command byte.
    pub const STMT_SEND_LONG_DATA: u8 = 0x18;
    /// The `COM_STMT_CLOSE` command byte.
    pub const STMT_CLOSE: u8 = 0x19;
    /// The `COM_STMT_RESET` command byte.
    pub const STMT_RESET: u8 = 0x1a;
    /// The `COM_SET_OPTION` command byte.
    pub const SET_OPTION: u8 = 0x1b;
    /// The `COM_STMT_FETCH` command byte.
    pub const STMT_FETCH: u8 = 0x1c;
    /// The `COM_DAEMON` command byte.
    pub const DAEMON: u8 = 0x1d;
    /// The `COM_BINLOG_DUMP_GTID` command byte.
    pub const BINLOG_DUMP_GTID: u8 = 0x1e;
    /// The `COM_RESET_CONNECTION` command byte.
    pub const RESET_CONNECTION: u8 = 0x1f;
    /// The `COM_CLONE` command byte.
    pub const CLONE: u8 = 0x20;
}

/// Column types, as a column definition names them.
pub mod column_type {
    /// The `MYSQL_TYPE_DECIMAL` column code.
    pub const DECIMAL: u8 = 0x00;
    /// The `MYSQL_TYPE_TINY` column code.
    pub const TINY: u8 = 0x01;
    /// The `MYSQL_TYPE_SHORT` column code.
    pub const SHORT: u8 = 0x02;
    /// The `MYSQL_TYPE_LONG` column code.
    pub const LONG: u8 = 0x03;
    /// The `MYSQL_TYPE_FLOAT` column code.
    pub const FLOAT: u8 = 0x04;
    /// The `MYSQL_TYPE_DOUBLE` column code.
    pub const DOUBLE: u8 = 0x05;
    /// The `MYSQL_TYPE_NULL` column code.
    pub const NULL: u8 = 0x06;
    /// The `MYSQL_TYPE_TIMESTAMP` column code.
    pub const TIMESTAMP: u8 = 0x07;
    /// The `MYSQL_TYPE_LONGLONG` column code.
    pub const LONGLONG: u8 = 0x08;
    /// The `MYSQL_TYPE_INT24` column code.
    pub const INT24: u8 = 0x09;
    /// The `MYSQL_TYPE_DATE` column code.
    pub const DATE: u8 = 0x0a;
    /// The `MYSQL_TYPE_TIME` column code.
    pub const TIME: u8 = 0x0b;
    /// The `MYSQL_TYPE_DATETIME` column code.
    pub const DATETIME: u8 = 0x0c;
    /// The `MYSQL_TYPE_YEAR` column code.
    pub const YEAR: u8 = 0x0d;
    /// The `MYSQL_TYPE_NEWDATE` column code.
    pub const NEWDATE: u8 = 0x0e;
    /// The `MYSQL_TYPE_VARCHAR` column code.
    pub const VARCHAR: u8 = 0x0f;
    /// The `MYSQL_TYPE_BIT` column code.
    pub const BIT: u8 = 0x10;
    /// The `MYSQL_TYPE_TIMESTAMP2` column code.
    pub const TIMESTAMP2: u8 = 0x11;
    /// The `MYSQL_TYPE_DATETIME2` column code.
    pub const DATETIME2: u8 = 0x12;
    /// The `MYSQL_TYPE_TIME2` column code.
    pub const TIME2: u8 = 0x13;
    /// The `MYSQL_TYPE_VECTOR` column code.
    pub const VECTOR: u8 = 0xf2;
    /// The `MYSQL_TYPE_JSON` column code.
    pub const JSON: u8 = 0xf5;
    /// The `MYSQL_TYPE_NEWDECIMAL` column code.
    pub const NEWDECIMAL: u8 = 0xf6;
    /// The `MYSQL_TYPE_ENUM` column code.
    pub const ENUM: u8 = 0xf7;
    /// The `MYSQL_TYPE_SET` column code.
    pub const SET: u8 = 0xf8;
    /// The `MYSQL_TYPE_TINY_BLOB` column code.
    pub const TINY_BLOB: u8 = 0xf9;
    /// The `MYSQL_TYPE_MEDIUM_BLOB` column code.
    pub const MEDIUM_BLOB: u8 = 0xfa;
    /// The `MYSQL_TYPE_LONG_BLOB` column code.
    pub const LONG_BLOB: u8 = 0xfb;
    /// The `MYSQL_TYPE_BLOB` column code.
    pub const BLOB: u8 = 0xfc;
    /// The `MYSQL_TYPE_VAR_STRING` column code.
    pub const VAR_STRING: u8 = 0xfd;
    /// The `MYSQL_TYPE_STRING` column code.
    pub const STRING: u8 = 0xfe;
    /// The `MYSQL_TYPE_GEOMETRY` column code.
    pub const GEOMETRY: u8 = 0xff;
}

/// Column definition flags.
pub mod column_flag {
    /// The column cannot hold NULL.
    pub const NOT_NULL: u16 = 1;
    /// The column belongs to a primary key.
    pub const PRI_KEY: u16 = 1 << 1;
    /// The column belongs to a unique key.
    pub const UNIQUE_KEY: u16 = 1 << 2;
    /// The column belongs to a nonunique key.
    pub const MULTIPLE_KEY: u16 = 1 << 3;
    /// The column holds BLOB data.
    pub const BLOB: u16 = 1 << 4;
    /// The numeric value is unsigned.
    pub const UNSIGNED: u16 = 1 << 5;
    /// The displayed number has leading zeros.
    pub const ZEROFILL: u16 = 1 << 6;
    /// The column uses binary comparison.
    pub const BINARY: u16 = 1 << 7;
    /// The column is an ENUM.
    pub const ENUM: u16 = 1 << 8;
    /// The server assigns increasing values.
    pub const AUTO_INCREMENT: u16 = 1 << 9;
    /// The column is a TIMESTAMP.
    pub const TIMESTAMP: u16 = 1 << 10;
    /// The column is a SET.
    pub const SET: u16 = 1 << 11;
    /// The column has no default value.
    pub const NO_DEFAULT_VALUE: u16 = 1 << 12;
    /// Updates assign the current timestamp.
    pub const ON_UPDATE_NOW: u16 = 1 << 13;
    /// The column is numeric.
    pub const NUM: u16 = 1 << 15;
}

/// A few character set and collation numbers, as the handshake and column
/// definitions name them.
pub mod charset {
    /// The `latin1_swedish_ci` collation number.
    pub const LATIN1_SWEDISH_CI: u8 = 8;
    /// The `utf8mb3_general_ci` collation number.
    pub const UTF8MB3_GENERAL_CI: u8 = 33;
    /// The `utf8mb4_general_ci` collation number.
    pub const UTF8MB4_GENERAL_CI: u8 = 45;
    /// The `binary` collation number.
    pub const BINARY: u8 = 63;
    /// The `utf8mb4_0900_ai_ci` collation number.
    pub const UTF8MB4_0900_AI_CI: u8 = 255;
}

/// One wire packet, before split messages are assembled.
///
/// A full [`MAX_PACKET_PAYLOAD`] payload continues in the next packet.
/// An empty packet can terminate such a message. This type preserves both
/// forms and does not check sequence IDs across packets.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Packet {
    /// This packet's sequence ID.
    pub seq: u8,
    /// Payload bytes, without the four-byte header.
    pub payload: Vec<u8>,
}

impl Packet {
    fn parse_prefix(b: &[u8], limit: usize) -> Result<Option<(Self, usize)>, Error> {
        let Some(&[a, b0, c, seq]) = b.get(..HEADER_LEN) else {
            return Ok(None);
        };
        let length = u32::from_le_bytes([a, b0, c, 0]);
        let len = usize::try_from(length).map_err(|_| Error::TooLong(usize::MAX))?;
        if len > limit.min(MAX_PACKET_PAYLOAD) {
            return Err(Error::TooLong(len));
        }
        let end = HEADER_LEN.checked_add(len).ok_or(Error::TooLong(len))?;
        Ok(b.get(HEADER_LEN..end).map(|payload| {
            (
                Self {
                    seq,
                    payload: payload.to_vec(),
                },
                end,
            )
        }))
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet. Incomplete input and trailing bytes are errors.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match Packet::parse_prefix(b, MAX_PACKET_PAYLOAD)? {
            Some((packet, used)) if used == b.len() => Ok(packet),
            Some(_) => Err(Error::Trailing),
            None => Err(Error::Truncated),
        }
    }

    /// Appends one packet. Refuses payloads above [`MAX_PACKET_PAYLOAD`].
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let len = self.payload.len();
        if len > MAX_PACKET_PAYLOAD {
            return Err(Error::Unwritable);
        }
        let [a, b, c, _] = u32::try_from(len)
            .map_err(|_| Error::Unwritable)?
            .to_le_bytes();
        out.extend_from_slice(&[a, b, c, self.seq]);
        out.extend_from_slice(&self.payload);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads individual MySQL packets without holding input bytes.
    ///
    /// Use with [`codec::Stream`](fictionet::stdlib::codec::Stream) for a buffer bounded
    /// by [`HEADER_LEN`] plus [`limit`](fictionet::stdlib::codec::Frames::limit). Oversized payloads are
    /// refused from the header. Partial packets return [`Step::Need`], including
    /// at EOF, so the stream reports truncation. Sequence IDs are preserved;
    /// message assembly and sequence checks remain in [`Messages`].
    Packet => (Packet, Error, usize);
    name = "MySQL";
    default { MAX_PACKET_PAYLOAD }
    normalize(limit) { limit.min(MAX_PACKET_PAYLOAD) }
    capacity(limit) { let limit = *limit;
        HEADER_LEN.saturating_add(limit) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        Packet::parse_prefix(input, limit)
    }
}

/// Why bytes are not the packet or message a reader expected, why a
/// stream of packets cannot be read any further, or why a value cannot be
/// written. A real server closes the connection on a stream fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ended before a complete packet or message, including
    /// empty input, or the payload ended inside a field, or a string had
    /// no closing NUL.
    Truncated,
    /// EOF arrived before the final packet of a split message.
    Incomplete,
    /// A packet that continues a split message had the wrong sequence ID.
    Sequence {
        /// The ID the packet should have had: one more than the last.
        expected: u8,
        /// The ID it had.
        got: u8,
    },
    /// A message or packet payload exceeds its size limit. For
    /// [`Messages`], this is the assembled payload length, including
    /// the packet that broke the limit. For [`codec::Frames<Packet>`](fictionet::stdlib::codec::Frames), it is one
    /// packet's payload length. Both exclude headers.
    TooLong(usize),
    /// The first byte is not the one this kind of packet starts with: a
    /// result set's column count of 0, a local file request on a
    /// connection without [`capability::LOCAL_FILES`], or a
    /// [`Command::Other`] whose byte another variant covers.
    Header(u8),
    /// A length-encoded integer started with 0xFB (NULL) where no NULL is
    /// allowed, or with 0xFF, which starts no integer.
    LengthPrefix(u8),
    /// The initial handshake's protocol version is not 10.
    Version(u8),
    /// A column definition's fixed fields have a length other than 12.
    FixedFields(u64),
    /// More columns or connection attributes than this module reads (see
    /// [`MAX_COLUMNS`] and [`MAX_ATTRIBUTES`]).
    TooMany,
    /// A packet layout this module does not read: a handshake response
    /// or a result set without [`capability::PROTOCOL_41`], query
    /// attributes with parameters, or a result set sent without its
    /// column definitions.
    Unsupported,
    /// Bytes came after the last field where none may, or after one
    /// complete packet or message.
    Trailing,
    /// A [`ResultReader`] got a packet after its last result had ended.
    Finished,
    /// A value is too long or too short for its field or packet: the
    /// length it had. Readers give it for a block of connection
    /// attributes over [`MAX_ATTRIBUTE_BYTES`].
    Length(usize),
    /// A field holds a value the protocol does not allow, such as a zstd
    /// level outside [`ZSTD_LEVELS`] or a COM_QUERY parameter set count
    /// other than 1.
    Value(u64),
    /// The value cannot be written without changing it.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Truncated => {
        f.write_str("input ended before a complete packet, or inside a field")
    }
    Error::Incomplete => f.write_str("incomplete split MySQL message"),
    Error::Sequence { expected, got } => {
        write!(f, "sequence ID {got}, expected {expected}")
    }
    Error::TooLong(n) => write!(f, "message of at least {n} bytes is over the limit"),
    Error::Header(b) => write!(f, "unexpected first byte {b:#04x}"),
    Error::LengthPrefix(b) => write!(f, "{b:#04x} does not start a length here"),
    Error::Version(v) => write!(f, "handshake protocol version {v}, not 10"),
    Error::FixedFields(n) => write!(f, "column fixed fields length {n}, not 12"),
    Error::TooMany => f.write_str("too many columns or attributes"),
    Error::Unsupported => f.write_str("packet layout not supported"),
    Error::Trailing => f.write_str("bytes after the last field or packet"),
    Error::Finished => f.write_str("packet after the last result ended"),
    Error::Length(n) => write!(f, "length {n} does not fit the field"),
    Error::Value(v) => write!(f, "value {v} is not allowed in this field"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

/// One message: the payload of a packet, or of several packets put back
/// together, and the sequence ID of its first packet.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Message {
    /// The sequence ID of the first packet. It starts at 0 with each
    /// command and goes up by one with every packet either side sends.
    pub seq: u8,
    /// The message's bytes, without packet headers.
    pub payload: Vec<u8>,
}

impl Message {
    /// How many packets the message takes on the wire.
    pub fn packets(&self) -> usize {
        packets(self.payload.len())
    }

    /// The sequence ID of the packet that comes after this message.
    pub fn next_seq(&self) -> u8 {
        // The packet count is reduced mod 256 first, so it fits in a u8.
        self.seq.wrapping_add((self.packets() % 256) as u8)
    }

    /// Builds a message around one typed payload. Refuses an unwritable
    /// payload or one beyond [`MAX_MESSAGE`].
    pub fn from_payload(seq: u8, payload: &impl Wire<WriteError = Error>) -> Result<Self, Error> {
        let payload = payload.to_bytes()?;
        if payload.len() > MAX_MESSAGE {
            return Err(Error::Unwritable);
        }
        Ok(Self { seq, payload })
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one assembled message. Refuses sequence gaps, excess
    /// payload, missing final packets, incomplete packets, and trailing bytes.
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

    /// Appends packets with consecutive sequence IDs and the required
    /// short or empty final packet. Refuses payloads above [`MAX_MESSAGE`]
    /// before changing the destination.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.payload.len() > MAX_MESSAGE {
            return Err(Error::Unwritable);
        }
        put_packets(out, self.seq, &self.payload);
        Ok(())
    }
}

fn packets(len: usize) -> usize {
    len / MAX_PACKET_PAYLOAD + 1
}

/// Appends `payload` as packets, the first with ID `seq`, and returns the
/// ID of the packet after them.
fn put_packets(out: &mut Vec<u8>, mut seq: u8, payload: &[u8]) -> u8 {
    let mut rest = payload;
    loop {
        let n = rest.len().min(MAX_PACKET_PAYLOAD);
        out.extend_from_slice(&(n as u32).to_le_bytes()[..3]);
        out.push(seq);
        out.extend_from_slice(&rest[..n]);
        rest = &rest[n..];
        seq = seq.wrapping_add(1);
        if n < MAX_PACKET_PAYLOAD {
            return seq;
        }
    }
}

/// Assembles split MySQL messages without holding unread input.
/// Sequence IDs are checked inside each message. The caller checks the
/// first sequence ID against its conversation state.
#[derive(Clone, Debug)]
pub struct Messages {
    limit: usize,
    partial: Option<(u8, u8, Vec<u8>)>,
}

impl Messages {
    /// Accepts messages up to [`MAX_MESSAGE`] payload bytes.
    pub fn new() -> Self {
        Self::with_limit(MAX_MESSAGE)
    }

    /// Sets the payload limit, clamped to [`MAX_MESSAGE`].
    pub fn with_limit(limit: usize) -> Self {
        Self {
            limit: limit.min(MAX_MESSAGE),
            partial: None,
        }
    }

    /// The maximum assembled payload size.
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
    const NAME: &'static str = "MySQL messages";

    fn capacity(&self) -> usize {
        HEADER_LEN + self.limit.min(MAX_PACKET_PAYLOAD)
    }
    fn held(&self) -> usize {
        self.partial.as_ref().map_or(0, |p| p.2.len())
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Message>, Error> {
        let Some(&[a, b, c, seq]) = input.get(..HEADER_LEN) else {
            if eof && input.is_empty() && self.partial.is_some() {
                return Err(Error::Incomplete);
            }
            return Ok(Step::Need);
        };
        let length = usize::from(a) | usize::from(b) << 8 | usize::from(c) << 16;
        if let Some((_, last, _)) = &self.partial {
            let expected = last.wrapping_add(1);
            if seq != expected {
                return Err(Error::Sequence { expected, got: seq });
            }
        }
        let total = self.held().saturating_add(length);
        if total > self.limit {
            return Err(Error::TooLong(total));
        }
        let used = HEADER_LEN + length;
        let Some(payload) = input.get(HEADER_LEN..used) else {
            return Ok(Step::Need);
        };
        let (first, mut bytes) = match self.partial.take() {
            Some((first, _, bytes)) => (first, bytes),
            None => (seq, Vec::new()),
        };
        reserve_bytes(&mut bytes, payload.len(), self.limit).map_err(|_| Error::TooLong(total))?;
        bytes.extend_from_slice(payload);
        if length < MAX_PACKET_PAYLOAD {
            return Ok(Step::Item(
                Message {
                    seq: first,
                    payload: bytes,
                },
                used,
            ));
        }
        self.partial = Some((first, seq, bytes));
        Ok(Step::Skip(used))
    }
}

/// Appends `v` as a length-encoded integer, in as few bytes as it fits.
fn put_lenenc_int(out: &mut Vec<u8>, v: u64) {
    if v < 0xfb {
        out.push(v as u8);
    } else if v <= 0xffff {
        out.push(0xfc);
        out.extend_from_slice(&(v as u16).to_le_bytes());
    } else if v <= 0xff_ffff {
        out.push(0xfd);
        out.extend_from_slice(&(v as u32).to_le_bytes()[..3]);
    } else {
        out.push(0xfe);
        out.extend_from_slice(&v.to_le_bytes());
    }
}

/// Appends `s` as a length-encoded string.
fn put_lenenc_str(out: &mut Vec<u8>, s: &[u8]) {
    put_lenenc_int(out, s.len() as u64);
    out.extend_from_slice(s);
}

/// The initial handshake, version 10: the greeting a server sends as soon
/// as a client connects.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Handshake {
    /// The server's version, such as `8.0.36`.
    pub server_version: Vec<u8>,
    /// The connection's ID, as `CONNECTION_ID()` returns it.
    pub connection_id: u32,
    /// The random bytes the client's password hash mixes in, both parts
    /// as sent. MySQL sends 20 random bytes and a NUL. The first 8 come
    /// before the capability flags. The rest come later, at least 13 of
    /// them, and more only with [`capability::PLUGIN_AUTH`].
    pub auth_data: Vec<u8>,
    /// The server's capability flags.
    pub capabilities: u32,
    /// The server's default character set and collation.
    pub charset: u8,
    /// The server status flags.
    pub status: u16,
    /// The authentication method the server starts with, such as
    /// `caching_sha2_password`. Sent only with
    /// [`capability::PLUGIN_AUTH`].
    pub auth_plugin: Vec<u8>,
}

impl Handshake {
    fn read(payload: &[u8]) -> Result<Handshake, Error> {
        let mut r = Reader::new(payload);
        let version = r.u8()?;
        if version != PROTOCOL_VERSION {
            return Err(Error::Version(version));
        }
        let server_version = r.nul()?.to_vec();
        let connection_id = r.u32_le()?;
        let mut auth_data = r.take(8)?.to_vec();
        r.u8()?; // filler
        let mut capabilities = u32::from(r.u16_le()?);
        let mut h = Handshake {
            server_version,
            connection_id,
            capabilities,
            ..Handshake::default()
        };
        if r.is_empty() {
            h.auth_data = auth_data;
            return Ok(h);
        }
        h.charset = r.u8()?;
        h.status = r.u16_le()?;
        capabilities |= u32::from(r.u16_le()?) << 16;
        let data_len = usize::from(r.u8()?);
        r.take(10)?; // reserved
        // Part 2 comes whatever the flags; its length byte counts only with
        // PLUGIN_AUTH.
        let n = if capabilities & capability::PLUGIN_AUTH != 0 {
            data_len.saturating_sub(8).max(13)
        } else {
            13
        };
        auth_data.extend_from_slice(r.take(n)?);
        if capabilities & capability::PLUGIN_AUTH != 0 {
            // Some servers leave out the closing NUL.
            h.auth_plugin = r.nul_or_rest().to_vec();
        }
        h.capabilities = capabilities;
        h.auth_data = auth_data;
        if !r.is_empty() {
            return Err(Error::Trailing);
        }
        Ok(h)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let caps = self.capabilities;
        let plugin_auth = caps & capability::PLUGIN_AUTH != 0;
        let short = self.charset == 0
            && self.status == 0
            && caps >> 16 == 0
            && self.auth_data.len() == 8
            && self.auth_plugin.is_empty();
        let n = self.auth_data.len();
        if !short && (n < 8 + 13 || n > if plugin_auth { 255 } else { 8 + 13 }) {
            return Err(Error::Length(n));
        }
        let overhead = if short {
            9
        } else {
            25 + usize::from(plugin_auth)
        };
        payload_size(
            overhead,
            [
                self.server_version.len(),
                self.auth_data.len(),
                if plugin_auth {
                    self.auth_plugin.len()
                } else {
                    0
                },
            ],
        )?;
        let mut out = vec![PROTOCOL_VERSION];
        put_nul(&mut out, &self.server_version)?;
        out.extend_from_slice(&self.connection_id.to_le_bytes());
        out.extend_from_slice(&self.auth_data[..8]);
        out.push(0);
        out.extend_from_slice(&(caps as u16).to_le_bytes());
        if short {
            return Ok(out);
        }
        let part2 = &self.auth_data[8..];
        out.push(self.charset);
        out.extend_from_slice(&self.status.to_le_bytes());
        out.extend_from_slice(&((caps >> 16) as u16).to_le_bytes());
        let data_len = if plugin_auth { n } else { 0 };
        out.push(data_len as u8);
        out.extend_from_slice(&[0; 10]);
        out.extend_from_slice(part2);
        if plugin_auth {
            put_nul(&mut out, &self.auth_plugin)?;
        }
        Ok(out)
    }
}

/// The client's answer to the handshake (HandshakeResponse41): who it
/// is, what it can do, and its answer to the server's challenge.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandshakeResponse {
    /// The client's capability flags. [`capability::PROTOCOL_41`]
    /// must be set.
    pub capabilities: u32,
    /// The longest message the client will send.
    pub max_packet: u32,
    /// The character set and collation the client wants.
    pub charset: u8,
    /// The user name.
    pub username: Vec<u8>,
    /// The client's answer to the challenge in [`Handshake::auth_data`],
    /// as the authentication method computes it.
    pub auth_response: Vec<u8>,
    /// The database to start in, with [`capability::CONNECT_WITH_DB`].
    pub database: Vec<u8>,
    /// The authentication method the client used, with
    /// [`capability::PLUGIN_AUTH`].
    pub auth_plugin: Vec<u8>,
    /// Connection attributes as key and value pairs, such as
    /// `_client_name`, with [`capability::CONNECT_ATTRS`].
    pub attributes: Vec<(Vec<u8>, Vec<u8>)>,
    /// The zstd compression level, with
    /// [`capability::ZSTD_COMPRESSION_ALGORITHM`]: one of [`ZSTD_LEVELS`].
    /// MySQL's default is 3. Without the flag it is not sent and reads
    /// as 0.
    pub zstd_level: u8,
}

impl HandshakeResponse {
    fn read(payload: &[u8]) -> Result<HandshakeResponse, Error> {
        let mut r = Reader::new(payload);
        let capabilities = r.u32_le()?;
        if capabilities & capability::PROTOCOL_41 == 0 {
            return Err(Error::Unsupported);
        }
        let max_packet = r.u32_le()?;
        let charset = r.u8()?;
        r.take(23)?; // filler
        let username = r.nul()?.to_vec();
        let auth_response = if capabilities & capability::PLUGIN_AUTH_LENENC_CLIENT_DATA != 0 {
            r.lenenc_str()?
        } else if capabilities & capability::SECURE_CONNECTION != 0 {
            let n = usize::from(r.u8()?);
            r.take(n)?
        } else {
            r.nul()?
        }
        .to_vec();
        let mut h = HandshakeResponse {
            capabilities,
            max_packet,
            charset,
            username,
            auth_response,
            ..Default::default()
        };
        if capabilities & capability::CONNECT_WITH_DB != 0 {
            h.database = r.nul()?.to_vec();
        }
        if capabilities & capability::PLUGIN_AUTH != 0 && !r.is_empty() {
            h.auth_plugin = r.nul_or_rest().to_vec();
        }
        if capabilities & capability::CONNECT_ATTRS != 0 {
            let len = r.lenenc()?;
            let len = usize::try_from(len).unwrap_or(usize::MAX);
            if len > MAX_ATTRIBUTE_BYTES {
                return Err(Error::Length(len));
            }
            let mut block = Reader::new(r.take(len)?);
            while !block.is_empty() {
                if h.attributes.len() >= MAX_ATTRIBUTES {
                    return Err(Error::TooMany);
                }
                let key = block.lenenc_str()?.to_vec();
                let value = block.lenenc_str()?.to_vec();
                h.attributes.push((key, value));
            }
        }
        if capabilities & capability::ZSTD_COMPRESSION_ALGORITHM != 0 {
            h.zstd_level = r.u8()?;
            if !ZSTD_LEVELS.contains(&h.zstd_level) {
                return Err(Error::Value(u64::from(h.zstd_level)));
            }
        }
        if !r.is_empty() {
            return Err(Error::Trailing);
        }
        Ok(h)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let caps = self.capabilities;
        let attrs = if caps & capability::CONNECT_ATTRS != 0 {
            if self.attributes.len() > MAX_ATTRIBUTES {
                return Err(Error::Unwritable);
            }
            let mut size = 0usize;
            for (key, value) in &self.attributes {
                size = size
                    .checked_add(lenenc_size(key.len() as u64))
                    .and_then(|n| n.checked_add(key.len()))
                    .and_then(|n| n.checked_add(lenenc_size(value.len() as u64)))
                    .and_then(|n| n.checked_add(value.len()))
                    .ok_or(Error::Unwritable)?;
                if size > MAX_ATTRIBUTE_BYTES {
                    return Err(Error::Unwritable);
                }
            }
            size + lenenc_size(size as u64)
        } else {
            0
        };
        let auth_prefix = if caps & capability::PLUGIN_AUTH_LENENC_CLIENT_DATA != 0 {
            lenenc_size(self.auth_response.len() as u64)
        } else {
            1
        };
        payload_size(
            33 + auth_prefix,
            [
                self.username.len(),
                self.auth_response.len(),
                attrs,
                if caps & capability::CONNECT_WITH_DB != 0 {
                    self.database
                        .len()
                        .checked_add(1)
                        .ok_or(Error::Unwritable)?
                } else {
                    0
                },
                if caps & capability::PLUGIN_AUTH != 0 {
                    self.auth_plugin
                        .len()
                        .checked_add(1)
                        .ok_or(Error::Unwritable)?
                } else {
                    0
                },
                usize::from(caps & capability::ZSTD_COMPRESSION_ALGORITHM != 0),
            ],
        )?;
        let mut out = Vec::new();
        out.extend_from_slice(&caps.to_le_bytes());
        out.extend_from_slice(&self.max_packet.to_le_bytes());
        out.push(self.charset);
        out.extend_from_slice(&[0; 23]);
        put_nul(&mut out, &self.username)?;
        if caps & capability::PLUGIN_AUTH_LENENC_CLIENT_DATA != 0 {
            put_lenenc_str(&mut out, &self.auth_response);
        } else if caps & capability::SECURE_CONNECTION != 0 {
            let a = &self.auth_response;
            let n = u8::try_from(a.len()).map_err(|_| Error::Length(a.len()))?;
            out.push(n);
            out.extend_from_slice(a);
        } else {
            put_nul(&mut out, &self.auth_response)?;
        }
        if caps & capability::CONNECT_WITH_DB != 0 {
            put_nul(&mut out, &self.database)?;
        }
        if caps & capability::PLUGIN_AUTH != 0 {
            put_nul(&mut out, &self.auth_plugin)?;
        }
        if caps & capability::CONNECT_ATTRS != 0 {
            if self.attributes.len() > MAX_ATTRIBUTES {
                return Err(Error::TooMany);
            }
            let mut block = Vec::new();
            for (k, v) in &self.attributes {
                // Each pair is checked before it is copied, so the block
                // never grows far past the limit.
                let len = block.len().saturating_add(k.len()).saturating_add(v.len());
                if len > MAX_ATTRIBUTE_BYTES {
                    return Err(Error::Length(len));
                }
                put_lenenc_str(&mut block, k);
                put_lenenc_str(&mut block, v);
            }
            if block.len() > MAX_ATTRIBUTE_BYTES {
                return Err(Error::Length(block.len()));
            }
            put_lenenc_str(&mut out, &block);
        }
        if caps & capability::ZSTD_COMPRESSION_ALGORITHM != 0 {
            if !ZSTD_LEVELS.contains(&self.zstd_level) {
                return Err(Error::Value(u64::from(self.zstd_level)));
            }
            out.push(self.zstd_level);
        }
        Ok(out)
    }
}

/// The short handshake response a client sends to switch the connection
/// to TLS. The full [`HandshakeResponse`] follows inside TLS.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SslRequest {
    /// The client's capability flags. [`capability::SSL`] and
    /// [`capability::PROTOCOL_41`] must both be set.
    pub capabilities: u32,
    /// The longest message the client will send.
    pub max_packet: u32,
    /// The character set and collation the client wants.
    pub charset: u8,
}

impl SslRequest {
    fn read(payload: &[u8]) -> Result<SslRequest, Error> {
        if payload.len() > SSL_REQUEST_LEN {
            return Err(Error::Trailing);
        }
        let mut r = Reader::new(payload);
        let capabilities = r.u32_le()?;
        let max_packet = r.u32_le()?;
        let charset = r.u8()?;
        r.take(23)?;
        let need = capability::SSL | capability::PROTOCOL_41;
        if capabilities & need != need {
            return Err(Error::Unsupported);
        }
        Ok(SslRequest {
            capabilities,
            max_packet,
            charset,
        })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        let caps = self.capabilities;
        let mut out = Vec::with_capacity(SSL_REQUEST_LEN);
        out.extend_from_slice(&caps.to_le_bytes());
        out.extend_from_slice(&self.max_packet.to_le_bytes());
        out.push(self.charset);
        out.extend_from_slice(&[0; 23]);
        Ok(out)
    }
}

/// An OK packet: the server's answer to a command that succeeded with no
/// result set. With [`capability::DEPRECATE_EOF`] it also ends a result
/// set, with 0xFE as its first byte instead of 0x00.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OkPacket {
    /// How many rows the command changed.
    pub affected_rows: u64,
    /// The ID of the last row inserted into an `AUTO_INCREMENT` column.
    pub last_insert_id: u64,
    /// The server status flags.
    pub status: u16,
    /// How many warnings the command raised.
    pub warnings: u16,
    /// A human-readable message, such as `Rows matched: 1  Changed: 1`.
    pub info: Vec<u8>,
    /// Session state changes, unread, with [`capability::SESSION_TRACK`]
    /// and [`status::SESSION_STATE_CHANGED`].
    pub session_state: Vec<u8>,
}

impl OkPacket {
    /// Reads an OK packet, with first byte 0x00 or 0xFE, under the
    /// connection's capability flags. With [`capability::SESSION_TRACK`]
    /// the packet may end after the status and warnings, as libmysql
    /// allows. Once the info text is there, the session state must follow
    /// when [`status::SESSION_STATE_CHANGED`] is set, and nothing may come
    /// after the last field.
    /// Refuses payloads above [`MAX_MESSAGE`].
    pub fn parse(payload: &[u8], capabilities: u32) -> Result<OkPacket, Error> {
        read_size(payload)?;
        let mut r = Reader::new(payload);
        let header = r.u8()?;
        if header != 0x00 && header != 0xfe {
            return Err(Error::Header(header));
        }
        let mut ok = OkPacket {
            affected_rows: r.lenenc()?,
            last_insert_id: r.lenenc()?,
            ..OkPacket::default()
        };
        if capabilities & capability::PROTOCOL_41 != 0 {
            ok.status = r.u16_le()?;
            ok.warnings = r.u16_le()?;
        } else if capabilities & capability::TRANSACTIONS != 0 {
            ok.status = r.u16_le()?;
        }
        if capabilities & capability::SESSION_TRACK != 0 {
            if !r.is_empty() {
                ok.info = r.lenenc_str()?.to_vec();
                if ok.status & status::SESSION_STATE_CHANGED != 0 {
                    ok.session_state = r.lenenc_str()?.to_vec();
                }
                if !r.is_empty() {
                    return Err(Error::Trailing);
                }
            }
        } else {
            ok.info = r.rest().to_vec();
        }
        Ok(ok)
    }

    fn encode(&self, capabilities: u32) -> Result<Vec<u8>, Error> {
        self.encode_header(0x00, capabilities)
    }

    fn encode_end(&self, capabilities: u32) -> Result<Vec<u8>, Error> {
        let out = self.encode_header(0xfe, capabilities)?;
        if out.len() >= MAX_PACKET_PAYLOAD {
            return Err(Error::Length(out.len()));
        }
        Ok(out)
    }

    fn encode_header(&self, header: u8, caps: u32) -> Result<Vec<u8>, Error> {
        let status_len = if caps & capability::PROTOCOL_41 != 0 {
            4
        } else if caps & capability::TRANSACTIONS != 0 {
            2
        } else {
            0
        };
        let tracked = caps & capability::SESSION_TRACK != 0;
        let state = tracked && status_len != 0 && self.status & status::SESSION_STATE_CHANGED != 0;
        let overhead = 1
            + lenenc_size(self.affected_rows)
            + lenenc_size(self.last_insert_id)
            + status_len
            + if tracked {
                lenenc_size(self.info.len() as u64)
            } else {
                0
            }
            + if state {
                lenenc_size(self.session_state.len() as u64)
            } else {
                0
            };
        payload_size(
            overhead,
            [
                self.info.len(),
                if state { self.session_state.len() } else { 0 },
            ],
        )?;
        let mut out = vec![header];
        put_lenenc_int(&mut out, self.affected_rows);
        put_lenenc_int(&mut out, self.last_insert_id);
        if caps & capability::PROTOCOL_41 != 0 {
            out.extend_from_slice(&self.status.to_le_bytes());
            out.extend_from_slice(&self.warnings.to_le_bytes());
        } else if caps & capability::TRANSACTIONS != 0 {
            out.extend_from_slice(&self.status.to_le_bytes());
        }
        let info = &self.info;
        if caps & capability::SESSION_TRACK != 0 {
            let status_written = caps & (capability::PROTOCOL_41 | capability::TRANSACTIONS) != 0;
            put_lenenc_str(&mut out, info);
            if status_written && self.status & status::SESSION_STATE_CHANGED != 0 {
                put_lenenc_str(&mut out, &self.session_state);
            }
        } else {
            out.extend_from_slice(info);
        }
        Ok(out)
    }
}

/// An ERR packet: the server's answer to a command that failed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ErrPacket {
    /// The MySQL error number, such as 1045 for a refused login.
    pub code: u16,
    /// The SQLSTATE, such as `28000`. Sent with
    /// [`capability::PROTOCOL_41`], after a `#`.
    pub sql_state: Option<[u8; 5]>,
    /// A human-readable message.
    pub message: Vec<u8>,
}

impl ErrPacket {
    /// An ERR packet with a SQLSTATE.
    pub fn new(code: u16, sql_state: &[u8; 5], message: &[u8]) -> ErrPacket {
        ErrPacket {
            code,
            sql_state: Some(*sql_state),
            message: message.to_vec(),
        }
    }

    /// Reads an ERR packet, with first byte 0xFF, under the connection's
    /// capability flags. The SQLSTATE is read only when the flags include
    /// [`capability::PROTOCOL_41`] and a `#` marks it, since a server
    /// that refuses a connection before the handshake sends none.
    /// Refuses payloads above [`MAX_MESSAGE`].
    pub fn parse(payload: &[u8], capabilities: u32) -> Result<ErrPacket, Error> {
        read_size(payload)?;
        let mut r = Reader::new(payload);
        let header = r.u8()?;
        if header != 0xff {
            return Err(Error::Header(header));
        }
        let code = r.u16_le()?;
        let mut sql_state = None;
        if capabilities & capability::PROTOCOL_41 != 0
            && r.remaining() >= 6
            && r.clone().rest()[0] == b'#'
        {
            let mut s = [0u8; 5];
            s.copy_from_slice(&r.clone().rest()[1..6]);
            sql_state = Some(s);
            r.skip(6)?;
        }
        Ok(ErrPacket {
            code,
            sql_state,
            message: r.rest().to_vec(),
        })
    }

    fn encode(&self, capabilities: u32) -> Result<Vec<u8>, Error> {
        let protocol_41 = capabilities & capability::PROTOCOL_41 != 0;
        payload_size(
            if protocol_41 && self.sql_state.is_some() {
                9
            } else {
                3
            },
            [self.message.len()],
        )?;
        if protocol_41
            && self.sql_state.is_none()
            && self.message.len() >= 6
            && self.message[0] == b'#'
        {
            return Err(Error::Unwritable);
        }
        let mut out = vec![0xff];
        out.extend_from_slice(&self.code.to_le_bytes());
        if let (Some(s), true) = (self.sql_state, protocol_41) {
            out.push(b'#');
            out.extend_from_slice(&s);
        }
        out.extend_from_slice(&self.message);
        Ok(out)
    }
}

/// An EOF packet: it ends the column definitions and the rows of a result
/// set when the connection does not use [`capability::DEPRECATE_EOF`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Eof {
    /// How many warnings the command raised.
    pub warnings: u16,
    /// The server status flags.
    pub status: u16,
}

impl Eof {
    /// Reads an EOF packet: 0xFE, then the warnings and status with
    /// [`capability::PROTOCOL_41`]; without it the counts are 0. Bytes
    /// after them give [`Error::Trailing`].
    /// Refuses payloads above [`MAX_MESSAGE`].
    pub fn parse(payload: &[u8], capabilities: u32) -> Result<Eof, Error> {
        read_size(payload)?;
        let mut r = Reader::new(payload);
        let header = r.u8()?;
        if header != 0xfe {
            return Err(Error::Header(header));
        }
        let mut eof = Eof::default();
        if capabilities & capability::PROTOCOL_41 != 0 {
            eof = Eof {
                warnings: r.u16_le()?,
                status: r.u16_le()?,
            };
        }
        if !r.is_empty() {
            return Err(Error::Trailing);
        }
        Ok(eof)
    }

    fn encode(&self, capabilities: u32) -> Result<Vec<u8>, Error> {
        let mut out = vec![0xfe];
        if capabilities & capability::PROTOCOL_41 != 0 {
            out.extend_from_slice(&self.warnings.to_le_bytes());
            out.extend_from_slice(&self.status.to_le_bytes());
        }
        Ok(out)
    }
}

/// A command a client sends after the handshake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// COM_QUIT: close the connection.
    Quit,
    /// COM_INIT_DB: change the default database, as `USE` does.
    InitDb(Vec<u8>),
    /// COM_QUERY: run the SQL text.
    Query(Vec<u8>),
    /// COM_FIELD_LIST: list a table's columns. An older MySQL command.
    FieldList {
        /// The table.
        table: Vec<u8>,
        /// A `LIKE` pattern the column names must match.
        wildcard: Vec<u8>,
    },
    /// COM_CREATE_DB: create a database. An older MySQL command.
    CreateDb(Vec<u8>),
    /// COM_DROP_DB: drop a database. An older MySQL command.
    DropDb(Vec<u8>),
    /// COM_REFRESH: flush tables, logs or caches, as the bits say.
    Refresh(u8),
    /// COM_STATISTICS: a line of server statistics.
    Statistics,
    /// COM_PROCESS_INFO: the list of threads. An older MySQL command.
    ProcessInfo,
    /// COM_PROCESS_KILL: end a connection by its ID.
    ProcessKill(u32),
    /// COM_DEBUG: dump debug output to the server log.
    Debug,
    /// COM_PING: check the server is alive.
    Ping,
    /// COM_STMT_PREPARE: prepare a statement from the SQL text.
    StmtPrepare(Vec<u8>),
    /// COM_STMT_CLOSE: free a prepared statement by its ID.
    StmtClose(u32),
    /// COM_STMT_RESET: reset a prepared statement's data.
    StmtReset(u32),
    /// COM_SET_OPTION: turn multi-statements on (0) or off (1).
    SetOption(u16),
    /// COM_RESET_CONNECTION: reset the session without logging in again.
    ResetConnection,
    /// Any other command, such as COM_STMT_EXECUTE or COM_CHANGE_USER,
    /// with its data unread. Its command byte must be one no other
    /// variant covers, or [`Command::message`] gives
    /// [`Error::Unwritable`].
    Other {
        /// The command byte.
        command: u8,
        /// The bytes after it.
        data: Vec<u8>,
    },
}

impl Command {
    /// Reads a command payload under the connection's capability flags.
    /// Bytes after a command's fixed fields are ignored, as MySQL ignores
    /// them. A COM_QUERY with query attributes that has parameters gives
    /// [`Error::Unsupported`], and one whose parameter set count is not 1
    /// gives [`Error::Value`], as MySQL refuses it.
    /// Refuses payloads above [`MAX_MESSAGE`].
    pub fn parse(payload: &[u8], capabilities: u32) -> Result<Command, Error> {
        read_size(payload)?;
        let mut r = Reader::new(payload);
        let code = r.u8()?;
        Ok(match code {
            command::QUIT => Command::Quit,
            command::INIT_DB => Command::InitDb(r.rest().to_vec()),
            command::QUERY => {
                if capabilities & capability::QUERY_ATTRIBUTES != 0 {
                    let parameters = r.lenenc()?;
                    let sets = r.lenenc()?;
                    if sets != 1 {
                        return Err(Error::Value(sets));
                    }
                    if parameters != 0 {
                        return Err(Error::Unsupported);
                    }
                }
                Command::Query(r.rest().to_vec())
            }
            command::FIELD_LIST => {
                let table = r.nul()?.to_vec();
                Command::FieldList {
                    table,
                    wildcard: r.rest().to_vec(),
                }
            }
            command::CREATE_DB => Command::CreateDb(r.rest().to_vec()),
            command::DROP_DB => Command::DropDb(r.rest().to_vec()),
            command::REFRESH => Command::Refresh(r.u8()?),
            command::STATISTICS => Command::Statistics,
            command::PROCESS_INFO => Command::ProcessInfo,
            command::PROCESS_KILL => Command::ProcessKill(r.u32_le()?),
            command::DEBUG => Command::Debug,
            command::PING => Command::Ping,
            command::STMT_PREPARE => Command::StmtPrepare(r.rest().to_vec()),
            command::STMT_CLOSE => Command::StmtClose(r.u32_le()?),
            command::STMT_RESET => Command::StmtReset(r.u32_le()?),
            command::SET_OPTION => Command::SetOption(r.u16_le()?),
            command::RESET_CONNECTION => Command::ResetConnection,
            _ => Command::Other {
                command: code,
                data: r.rest().to_vec(),
            },
        })
    }

    /// The command's byte.
    pub fn code(&self) -> u8 {
        match self {
            Command::Quit => command::QUIT,
            Command::InitDb(_) => command::INIT_DB,
            Command::Query(_) => command::QUERY,
            Command::FieldList { .. } => command::FIELD_LIST,
            Command::CreateDb(_) => command::CREATE_DB,
            Command::DropDb(_) => command::DROP_DB,
            Command::Refresh(_) => command::REFRESH,
            Command::Statistics => command::STATISTICS,
            Command::ProcessInfo => command::PROCESS_INFO,
            Command::ProcessKill(_) => command::PROCESS_KILL,
            Command::Debug => command::DEBUG,
            Command::Ping => command::PING,
            Command::StmtPrepare(_) => command::STMT_PREPARE,
            Command::StmtClose(_) => command::STMT_CLOSE,
            Command::StmtReset(_) => command::STMT_RESET,
            Command::SetOption(_) => command::SET_OPTION,
            Command::ResetConnection => command::RESET_CONNECTION,
            Command::Other { command, .. } => *command,
        }
    }

    fn encode(&self, capabilities: u32) -> Result<Vec<u8>, Error> {
        let (overhead, length) = match self {
            Self::Query(data) => (
                if capabilities & capability::QUERY_ATTRIBUTES != 0 {
                    3
                } else {
                    1
                },
                data.len(),
            ),
            Self::InitDb(data)
            | Self::CreateDb(data)
            | Self::DropDb(data)
            | Self::StmtPrepare(data)
            | Self::Other { data, .. } => (1, data.len()),
            Self::FieldList { table, wildcard } => (
                2,
                table
                    .len()
                    .checked_add(wildcard.len())
                    .ok_or(Error::Unwritable)?,
            ),
            _ => (1, 4),
        };
        payload_size(overhead, [length])?;
        if let Command::Other { command, .. } = self {
            // A byte a variant covers reads as that variant, or gives an
            // error when it has no fields.
            if !matches!(Command::parse(&[*command], 0), Ok(Command::Other { .. })) {
                return Err(Error::Header(*command));
            }
        }
        let mut out = vec![self.code()];
        match self {
            Command::Quit
            | Command::Statistics
            | Command::ProcessInfo
            | Command::Debug
            | Command::Ping
            | Command::ResetConnection => {}
            Command::Query(sql) => {
                if capabilities & capability::QUERY_ATTRIBUTES != 0 {
                    out.extend_from_slice(&[0, 1]);
                }
                out.extend_from_slice(sql);
            }
            Command::InitDb(s)
            | Command::CreateDb(s)
            | Command::DropDb(s)
            | Command::StmtPrepare(s) => out.extend_from_slice(s),
            Command::FieldList { table, wildcard } => {
                put_nul(&mut out, table)?;
                out.extend_from_slice(wildcard);
            }
            Command::Refresh(b) => out.push(*b),
            Command::ProcessKill(id) | Command::StmtClose(id) | Command::StmtReset(id) => {
                out.extend_from_slice(&id.to_le_bytes())
            }
            Command::SetOption(o) => out.extend_from_slice(&o.to_le_bytes()),
            Command::Other { data, .. } => out.extend_from_slice(data),
        }
        Ok(out)
    }
}

/// A column definition (ColumnDefinition41), sent before the rows of a
/// result set.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Column {
    /// Always `def`.
    pub catalog: Vec<u8>,
    /// The database.
    pub schema: Vec<u8>,
    /// The table's name in the query, which may be an alias.
    pub table: Vec<u8>,
    /// The table's real name.
    pub org_table: Vec<u8>,
    /// The column's name in the query, which may be an alias.
    pub name: Vec<u8>,
    /// The column's real name.
    pub org_name: Vec<u8>,
    /// The character set and collation of the values. 63 is binary.
    pub charset: u16,
    /// The longest a value can be.
    pub length: u32,
    /// The type, one of [`column_type`].
    pub column_type: u8,
    /// Flags from [`column_flag`].
    pub flags: u16,
    /// Digits after the decimal point.
    pub decimals: u8,
}

impl Column {
    /// A computed column named `name` of type `column_type`: catalog
    /// `def`, no table, `utf8mb4` text and room for 255 characters.
    pub fn new(name: &[u8], column_type: u8) -> Column {
        Column {
            catalog: b"def".to_vec(),
            name: name.to_vec(),
            charset: u16::from(charset::UTF8MB4_0900_AI_CI),
            length: 255 * 4,
            column_type,
            ..Column::default()
        }
    }

    fn read(payload: &[u8]) -> Result<Column, Error> {
        let mut r = Reader::new(payload);
        let mut c = Column {
            catalog: r.lenenc_str()?.to_vec(),
            schema: r.lenenc_str()?.to_vec(),
            table: r.lenenc_str()?.to_vec(),
            org_table: r.lenenc_str()?.to_vec(),
            name: r.lenenc_str()?.to_vec(),
            org_name: r.lenenc_str()?.to_vec(),
            ..Column::default()
        };
        let fixed = r.lenenc()?;
        if fixed != 0x0c {
            return Err(Error::FixedFields(fixed));
        }
        c.charset = r.u16_le()?;
        c.length = r.u32_le()?;
        c.column_type = r.u8()?;
        c.flags = r.u16_le()?;
        c.decimals = r.u8()?;
        r.take(2)?; // filler
        if !r.is_empty() {
            return Err(Error::Trailing);
        }
        Ok(c)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        payload_size(
            13,
            [
                &self.catalog,
                &self.schema,
                &self.table,
                &self.org_table,
                &self.name,
                &self.org_name,
            ]
            .into_iter()
            .map(|v| v.len().saturating_add(lenenc_size(v.len() as u64))),
        )?;
        let mut out = Vec::new();
        for s in [
            &self.catalog,
            &self.schema,
            &self.table,
            &self.org_table,
            &self.name,
            &self.org_name,
        ] {
            put_lenenc_str(&mut out, s);
        }
        out.push(0x0c);
        out.extend_from_slice(&self.charset.to_le_bytes());
        out.extend_from_slice(&self.length.to_le_bytes());
        out.push(self.column_type);
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.push(self.decimals);
        out.extend_from_slice(&[0, 0]);
        Ok(out)
    }
}

/// One row of a text result set: each value as text, or `None` for NULL.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Row(
    /// Values in column order.
    pub Vec<Option<Vec<u8>>>,
);

/// Reads a text result set row of `columns` values. Each is a
/// length-encoded string, or 0xFB for NULL. Fewer values give
/// [`Error::Truncated`], and bytes after the last give
/// [`Error::Trailing`]. Refuses payloads above [`MAX_MESSAGE`].
pub fn parse_row(payload: &[u8], columns: usize) -> Result<Row, Error> {
    read_size(payload)?;
    if columns > MAX_COLUMNS {
        return Err(Error::TooMany);
    }
    let mut r = Reader::new(payload);
    let mut row = Vec::new();
    for _ in 0..columns {
        if r.clone().rest().first() == Some(&0xfb) {
            r.skip(1)?;
            row.push(None);
        } else {
            row.push(Some(r.lenenc_str()?.to_vec()));
        }
    }
    if !r.is_empty() {
        return Err(Error::Trailing);
    }
    Ok(Row(row))
}

impl Row {
    fn read(payload: &[u8]) -> Result<Self, Error> {
        let mut reader = Reader::new(payload);
        let mut values = Vec::new();
        while !reader.is_empty() {
            if values.len() == MAX_COLUMNS {
                return Err(Error::TooMany);
            }
            if reader.clone().rest()[0] == 0xfb {
                reader.skip(1)?;
                values.push(None);
            } else {
                values.push(Some(reader.lenenc_str()?.to_vec()));
            }
        }
        Ok(Self(values))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        if self.0.len() > MAX_COLUMNS {
            return Err(Error::Unwritable);
        }
        payload_size(
            0,
            self.0.iter().map(|v| {
                v.as_ref()
                    .map_or(1, |v| v.len().saturating_add(lenenc_size(v.len() as u64)))
            }),
        )?;
        let mut out = Vec::new();
        for value in &self.0 {
            match value {
                Some(value) => put_lenenc_str(&mut out, value),
                None => out.push(0xfb),
            }
        }
        Ok(out)
    }
}

/// A local file request payload, sent only when LOCAL_FILES was negotiated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalInfile(
    /// Requested file name.
    pub Vec<u8>,
);
impl LocalInfile {
    fn read(payload: &[u8]) -> Result<Self, Error> {
        let mut reader = Reader::new(payload);
        let first = reader.u8()?;
        if first != 0xfb {
            return Err(Error::Header(first));
        }
        Ok(Self(reader.rest().to_vec()))
    }
    fn encode(&self) -> Result<Vec<u8>, Error> {
        payload_size(1, [self.0.len()])?;
        let mut out = vec![0xfb];
        out.extend_from_slice(&self.0);
        Ok(out)
    }
}

/// A non-NULL length-encoded integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LenencInt(
    /// Integer value.
    pub u64,
);
impl LenencInt {
    fn read(payload: &[u8]) -> Result<Self, Error> {
        let mut reader = Reader::new(payload);
        let value = reader.lenenc()?;
        if !reader.is_empty() {
            return Err(Error::Trailing);
        }
        Ok(Self(value))
    }
    fn encode(&self) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        put_lenenc_int(&mut out, self.0);
        Ok(out)
    }
}

/// A whole text result set, for a world that plays a server to write as
/// the answer to a query.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResultSet {
    /// The columns.
    pub columns: Vec<Column>,
    /// The rows, each with one value per column.
    pub rows: Vec<Row>,
    /// The server status flags sent at the end.
    pub status: u16,
    /// The warning count sent at the end.
    pub warnings: u16,
}

impl ResultSet {
    /// Builds the column count, definitions, rows, and final status as
    /// messages with consecutive sequence IDs. Refuses mismatched row widths,
    /// unsupported capability layouts, and payloads over their limits.
    pub fn messages(&self, mut seq: u8, capabilities: u32) -> Result<Vec<Message>, Error> {
        let columns = &self.columns;
        if columns.len() > MAX_COLUMNS || self.rows.iter().any(|r| r.0.len() != columns.len()) {
            return Err(Error::Unwritable);
        }
        let end = OkPacket {
            status: self.status,
            warnings: self.warnings,
            ..OkPacket::default()
        };
        if columns.is_empty() {
            if !self.rows.is_empty() {
                return Err(Error::Unwritable);
            }
            return Ok(vec![end.message(seq, capabilities)?]);
        }
        if capabilities & capability::PROTOCOL_41 == 0 {
            return Err(Error::Unwritable);
        }
        let mut count = LenencInt(columns.len() as u64).to_bytes()?;
        if capabilities & capability::OPTIONAL_RESULTSET_METADATA != 0 {
            count.push(METADATA_FULL);
        }
        let first = Message {
            seq,
            payload: count,
        };
        seq = first.next_seq();
        let mut out = vec![first];
        for column in columns {
            let message = Message::from_payload(seq, column)?;
            seq = message.next_seq();
            out.push(message);
        }
        let eof = Eof {
            warnings: self.warnings,
            status: self.status,
        };
        if capabilities & capability::DEPRECATE_EOF == 0 {
            let message = eof.message(seq, capabilities)?;
            seq = message.next_seq();
            out.push(message);
        }
        for row in &self.rows {
            let message = Message::from_payload(seq, row)?;
            seq = message.next_seq();
            out.push(message);
        }
        out.push(if capabilities & capability::DEPRECATE_EOF != 0 {
            end.end_message(seq, capabilities)?
        } else {
            eof.message(seq, capabilities)?
        });
        Ok(out)
    }
}

/// What a [`ResultReader`] made of one payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResultEvent {
    /// The command succeeded with no result set.
    Ok(OkPacket),
    /// The command failed.
    Err(ErrPacket),
    /// The server asks for the named local file, on a connection with
    /// [`capability::LOCAL_FILES`]. The client sends it, and the reader
    /// then takes only the server's OK or ERR packet.
    LocalInfile(Vec<u8>),
    /// A result set starts, with this many columns.
    ColumnCount(usize),
    /// One column definition.
    Column(Column),
    /// The EOF packet after the column definitions.
    ColumnsEnd(Eof),
    /// One row.
    Row(Row),
    /// The rows ended. With [`capability::DEPRECATE_EOF`] this is the OK
    /// packet that ended them, with its info text and session state.
    /// Otherwise it holds the EOF packet's status and warning count, and
    /// the other fields are empty.
    End(OkPacket),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReadState {
    Start,
    /// After a local file request: only an OK or ERR packet may come.
    InfileReply,
    Columns {
        left: usize,
    },
    ColumnsEof,
    Rows,
    Done,
}

/// Follows a server's answer to a COM_QUERY, one payload at a time, for
/// a world that plays a client. It reads an OK packet, an ERR packet, a
/// local file request or a text result set, and goes on to the next
/// result while the status flags include
/// [`status::MORE_RESULTS_EXISTS`].
#[derive(Clone, Debug)]
pub struct ResultReader {
    capabilities: u32,
    state: ReadState,
    columns: usize,
}

impl ResultReader {
    /// A reader for a connection with these capability flags.
    pub fn new(capabilities: u32) -> ResultReader {
        ResultReader {
            capabilities,
            state: ReadState::Start,
            columns: 0,
        }
    }

    /// Whether the last result has ended.
    pub fn is_done(&self) -> bool {
        self.state == ReadState::Done
    }

    /// How many columns the current result set has.
    pub fn columns(&self) -> usize {
        self.columns
    }

    /// Reads the next payload. On an error the reader stays where it was.
    /// Payloads after the last result give [`Error::Finished`]. Result
    /// sets need [`capability::PROTOCOL_41`], and local file requests
    /// [`capability::LOCAL_FILES`]. With
    /// [`capability::OPTIONAL_RESULTSET_METADATA`], a result set the server
    /// sends without its column definitions gives [`Error::Unsupported`].
    pub fn push(&mut self, payload: &[u8]) -> Result<ResultEvent, Error> {
        let caps = self.capabilities;
        let first = *payload.first().ok_or(Error::Truncated)?;
        match self.state {
            ReadState::Done => Err(Error::Finished),
            ReadState::Start => match first {
                0x00 => {
                    let ok = OkPacket::parse(payload, caps)?;
                    self.after(ok.status);
                    Ok(ResultEvent::Ok(ok))
                }
                0xff => {
                    let e = ErrPacket::parse(payload, caps)?;
                    self.state = ReadState::Done;
                    Ok(ResultEvent::Err(e))
                }
                0xfb => {
                    if caps & capability::LOCAL_FILES == 0 {
                        return Err(Error::Header(first));
                    }
                    self.state = ReadState::InfileReply;
                    Ok(ResultEvent::LocalInfile(payload[1..].to_vec()))
                }
                _ => {
                    if caps & capability::PROTOCOL_41 == 0 {
                        return Err(Error::Unsupported);
                    }
                    let mut r = Reader::new(payload);
                    let n = r.lenenc()?;
                    // The flag byte comes after the count, as libmysql reads it.
                    if caps & capability::OPTIONAL_RESULTSET_METADATA != 0
                        && r.u8()? != METADATA_FULL
                    {
                        return Err(Error::Unsupported);
                    }
                    if !r.is_empty() {
                        return Err(Error::Trailing);
                    }
                    if n == 0 {
                        // A count of 0 in a longer encoding than 0x00.
                        return Err(Error::Header(first));
                    }
                    let n = usize::try_from(n)
                        .ok()
                        .filter(|&n| n <= MAX_COLUMNS)
                        .ok_or(Error::TooMany)?;
                    self.columns = n;
                    self.state = ReadState::Columns { left: n };
                    Ok(ResultEvent::ColumnCount(n))
                }
            },
            ReadState::InfileReply => match first {
                0x00 => {
                    let ok = OkPacket::parse(payload, caps)?;
                    self.after(ok.status);
                    Ok(ResultEvent::Ok(ok))
                }
                0xff => {
                    let e = ErrPacket::parse(payload, caps)?;
                    self.state = ReadState::Done;
                    Ok(ResultEvent::Err(e))
                }
                _ => Err(Error::Header(first)),
            },
            ReadState::Columns { left } => {
                let c = Column::parse(payload)?;
                self.state = if left > 1 {
                    ReadState::Columns { left: left - 1 }
                } else if caps & capability::DEPRECATE_EOF != 0 {
                    ReadState::Rows
                } else {
                    ReadState::ColumnsEof
                };
                Ok(ResultEvent::Column(c))
            }
            ReadState::ColumnsEof => {
                let eof = Eof::parse(payload, caps)?;
                self.state = ReadState::Rows;
                Ok(ResultEvent::ColumnsEnd(eof))
            }
            ReadState::Rows => {
                // An EOF packet is under 9 bytes, so a longer payload that
                // starts with 0xFE is a row with an 8-byte length.
                let deprecate_eof = caps & capability::DEPRECATE_EOF != 0;
                let end_len = if deprecate_eof { MAX_PACKET_PAYLOAD } else { 9 };
                if first == 0xfe && payload.len() < end_len {
                    let end = if deprecate_eof {
                        OkPacket::parse(payload, caps)?
                    } else {
                        let eof = Eof::parse(payload, caps)?;
                        OkPacket {
                            status: eof.status,
                            warnings: eof.warnings,
                            ..OkPacket::default()
                        }
                    };
                    self.after(end.status);
                    return Ok(ResultEvent::End(end));
                }
                if first == 0xff {
                    let e = ErrPacket::parse(payload, caps)?;
                    self.state = ReadState::Done;
                    return Ok(ResultEvent::Err(e));
                }
                Ok(ResultEvent::Row(parse_row(payload, self.columns)?))
            }
        }
    }

    fn after(&mut self, status: u16) {
        self.state = if status & status::MORE_RESULTS_EXISTS != 0 {
            ReadState::Start
        } else {
            ReadState::Done
        };
    }
}

/// Appends `s` and a NUL. A NUL inside `s` gives [`Error::Unwritable`].
fn put_nul(out: &mut Vec<u8>, s: &[u8]) -> Result<(), Error> {
    if s.contains(&0) {
        return Err(Error::Unwritable);
    }
    out.extend_from_slice(s);
    out.push(0);
    Ok(())
}

trait ReadFields<'a> {
    fn lenenc(&mut self) -> Result<u64, Error>;
    fn lenenc_str(&mut self) -> Result<&'a [u8], Error>;
    fn nul(&mut self) -> Result<&'a [u8], Error>;
    fn nul_or_rest(&mut self) -> &'a [u8];
}

impl<'a> ReadFields<'a> for Reader<'a> {
    /// A length-encoded integer.
    fn lenenc(&mut self) -> Result<u64, Error> {
        let first = self.peek_u8().ok_or(Error::Truncated)?;
        let n = match first {
            0..=0xfa => {
                self.skip(1)?;
                return Ok(u64::from(first));
            }
            0xfc => 2,
            0xfd => 3,
            0xfe => 8,
            _ => return Err(Error::LengthPrefix(first)),
        };
        if self.remaining() < 1 + n {
            return Err(Error::Truncated);
        }
        self.skip(1)?;
        let mut v = [0u8; 8];
        v[..n].copy_from_slice(self.take(n)?);
        Ok(u64::from_le_bytes(v))
    }

    /// A length-encoded string. Its length is checked against what is
    /// left before anything is taken.
    fn lenenc_str(&mut self) -> Result<&'a [u8], Error> {
        let mut probe = self.clone();
        let n = probe.lenenc()?;
        let n = usize::try_from(n).map_err(|_| Error::Truncated)?;
        let s = probe.take(n)?;
        *self = probe;
        Ok(s)
    }

    /// A NUL-terminated string, without its NUL.
    fn nul(&mut self) -> Result<&'a [u8], Error> {
        self.nul_bytes().map_err(Into::into)
    }

    /// A NUL-terminated string, or the rest of the payload if no NUL
    /// comes.
    fn nul_or_rest(&mut self) -> &'a [u8] {
        match self.nul() {
            Ok(s) => s,
            Err(_) => self.rest(),
        }
    }
}

fn read_size(payload: &[u8]) -> Result<(), Error> {
    if payload.len() > MAX_MESSAGE {
        return Err(Error::Length(payload.len()));
    }
    Ok(())
}

fn lenenc_size(value: u64) -> usize {
    match value {
        0..=250 => 1,
        251..=0xffff => 3,
        0x1_0000..=0xff_ffff => 4,
        _ => 9,
    }
}

fn payload_size(base: usize, lengths: impl IntoIterator<Item = usize>) -> Result<(), Error> {
    let mut size = base;
    for length in lengths {
        size = size.checked_add(length).ok_or(Error::Unwritable)?;
        if size > MAX_MESSAGE {
            return Err(Error::Unwritable);
        }
    }
    Ok(())
}

macro_rules! payload_wire {
    ($ty:ty, $parse_doc:literal, $write_doc:literal) => {
        impl Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            #[doc = $parse_doc]
            /// Refuses incomplete fields, trailing bytes, and payloads above
            /// [`MAX_MESSAGE`].
            fn parse(payload: &[u8]) -> Result<Self, Error> {
                read_size(payload)?;
                Self::read(payload)
            }

            #[doc = $write_doc]
            /// Leaves the destination unchanged on error.
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let bytes = self.encode().map_err(|_| Error::Unwritable)?;
                if bytes.len() > MAX_MESSAGE {
                    return Err(Error::Unwritable);
                }
                write_checked(self, |_| Ok(bytes), Self::parse, Error::Unwritable, out)
            }
        }
    };
}
payload_wire!(
    Handshake,
    "Reads a handshake payload. A server that refuses a client may send\nan ERR packet instead, which gives [`Error::Version`] with 0xFF;\nread it with [`ErrPacket::parse`].\n\nOld servers stop after the lower capability flags. Then the\ncharacter set, status and upper flags are 0 and `auth_data` holds\n8 bytes.",
    "Appends a HandshakeV10 payload. Refuses embedded NULs, omitted plugin names, and auth data lengths the flags cannot carry: 21 bytes normally, 21 to 255 with PLUGIN_AUTH, or 8 in the short form with no character set, status, upper flags, or plugin name."
);
payload_wire!(
    HandshakeResponse,
    "Reads a handshake response payload. A 32-byte payload is an\n[`SslRequest`] instead, and gives [`Error::Truncated`] here.\nWithout [`capability::PROTOCOL_41`] it gives\n[`Error::Unsupported`]. Every field the flags call for must be\nthere, as a MySQL server reads them, except the plugin name: when\nit is left out it reads as empty, and its closing NUL may be left\nout at the very end. A block of connection attributes over\n[`MAX_ATTRIBUTE_BYTES`] gives [`Error::Length`], and a zstd level\noutside [`ZSTD_LEVELS`] gives [`Error::Value`].",
    "Appends a HandshakeResponse41 payload. Refuses missing PROTOCOL_41, fields omitted by the capabilities, embedded NULs in terminated fields, auth data above 255 bytes without length encoding, more than MAX_ATTRIBUTES, an attribute block above MAX_ATTRIBUTE_BYTES, and a zstd level outside ZSTD_LEVELS."
);
payload_wire!(
    SslRequest,
    "Reads an SSL request: exactly [`SSL_REQUEST_LEN`] bytes, with\n[`capability::SSL`] and [`capability::PROTOCOL_41`] set. Other\npayloads give [`Error::Truncated`], [`Error::Trailing`] or\n[`Error::Unsupported`].",
    "Appends the 32-byte TLS request. Refuses missing SSL or PROTOCOL_41 capability flags."
);
payload_wire!(
    Column,
    "Reads one column definition. Refuses a fixed-field length other than 12, incomplete fields, and trailing bytes, including COM_FIELD_LIST defaults.",
    "Appends the six length-encoded names and 12 fixed-field bytes. Refuses a payload above MAX_MESSAGE."
);
payload_wire!(
    Row,
    "Reads length-encoded values and NULL markers until the payload ends. Refuses invalid prefixes, truncated values, and more than MAX_COLUMNS.",
    "Appends each value with its length, or 0xFB for NULL. Refuses more than MAX_COLUMNS or a payload above MAX_MESSAGE."
);
payload_wire!(
    LocalInfile,
    "Reads 0xFB followed by a file name. Refuses an empty payload or another first byte. Negotiated LOCAL_FILES is checked by ResultReader.",
    "Appends 0xFB and the full file name. Refuses a payload above MAX_MESSAGE."
);
payload_wire!(
    LenencInt,
    "Reads exactly one non-NULL length-encoded integer. Values below 251 use one byte. Prefixes 0xFC, 0xFD, and 0xFE introduce 2, 3, and 8 bytes. Refuses 0xFB (NULL), 0xFF, incomplete input, and trailing bytes.",
    "Appends a non-NULL integer in its shortest length-encoded form. Every integer value is representable."
);
macro_rules! contextual_message {
    ($($ty:ty),+ $(,)?) => {$ (
        impl $ty {
            /// Builds a message under the negotiated capabilities. Refuses
            /// oversized or invalid fields and fields the flags would omit.
            pub fn message(&self, seq: u8, capabilities: u32) -> Result<Message, Error> {
                let payload = self.encode(capabilities).map_err(|_| Error::Unwritable)?;
                if payload.len() > MAX_MESSAGE || Self::parse(&payload, capabilities).as_ref() != Ok(self) {
                    return Err(Error::Unwritable);
                }
                Ok(Message { seq, payload })
            }
        }
    )+};
}
contextual_message!(OkPacket, ErrPacket, Eof, Command);

impl OkPacket {
    /// Builds the OK message that ends a result set. Refuses fields omitted
    /// by the flags and a payload at least [`MAX_PACKET_PAYLOAD`] bytes.
    /// Uses header 0xFE under [`capability::DEPRECATE_EOF`].
    pub fn end_message(&self, seq: u8, capabilities: u32) -> Result<Message, Error> {
        let payload = self
            .encode_end(capabilities)
            .map_err(|_| Error::Unwritable)?;
        if Self::parse(&payload, capabilities).as_ref() != Ok(self) {
            return Err(Error::Unwritable);
        }
        Ok(Message { seq, payload })
    }
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Column, Command, Eof, ErrPacket, Handshake, HandshakeResponse, LenencInt, LocalInfile,
        OkPacket, ResultReader, Row, SslRequest, parse_row,
    };

    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::test_support::assert_write;

    /// Checks payload codecs under the supplied capability sets.
    pub fn check_payload(bytes: &[u8], capabilities: &[u32]) {
        if let Ok(value) = Handshake::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = HandshakeResponse::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = SslRequest::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Column::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Row::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = LenencInt::parse(bytes) {
            assert_write(&value).unwrap();
        }
        if let Ok(row) = parse_row(bytes, 1) {
            let _ = assert_write(&row);
        }
        if let Ok(value) = LocalInfile::parse(bytes) {
            assert_write(&value).unwrap();
        }
        for &caps in capabilities {
            if let Ok(value) = OkPacket::parse(bytes, caps) {
                let message = value.message(0, caps).unwrap();
                assert!(message.to_bytes().is_ok(), "{message:?}");
                let _ = assert_write(&message);
                assert_eq!(OkPacket::parse(&message.payload, caps), Ok(value.clone()));
                if let Ok(message) = value.end_message(0, caps) {
                    assert_eq!(OkPacket::parse(&message.payload, caps), Ok(value));
                }
            }
            if let Ok(value) = ErrPacket::parse(bytes, caps) {
                assert_eq!(
                    ErrPacket::parse(&value.message(0, caps).unwrap().payload, caps),
                    Ok(value)
                );
            }
            if let Ok(value) = Eof::parse(bytes, caps) {
                assert_eq!(
                    Eof::parse(&value.message(0, caps).unwrap().payload, caps),
                    Ok(value)
                );
            }
            if let Ok(value) = Command::parse(bytes, caps) {
                assert_eq!(
                    Command::parse(&value.message(0, caps).unwrap().payload, caps),
                    Ok(value)
                );
            }
            let _ = ResultReader::new(caps).push(bytes);
        }
        for columns in 0..4 {
            if let Ok(row) = parse_row(bytes, columns) {
                assert!(row.to_bytes().is_ok(), "{row:?}");
                let _ = assert_write(&row);
            }
        }
    }
}

