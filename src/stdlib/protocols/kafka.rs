//! Apache Kafka: reading and writing the protocol's frames, headers and
//! the ApiVersions and Metadata messages, with no
//! I/O.
//!
//! `Frame` implements `Wire` and supports `codec::Frames<Frame>` stream
//! decoding. Typed bodies cover ApiVersions 0 through 5 and Metadata 0 through
//! 13. Other bodies remain bytes. There is no producer or consumer session,
//! broker server layer, or live transport.
//!
//! Kafka is a log of messages that many services write to and read from.
//! Clients talk to a broker over TCP, usually on port 9092. Every message
//! is a frame: a 4-byte big-endian size, then that many bytes. A request
//! starts with a header that names the API (its key), the API's version,
//! a correlation ID the response copies, and the client's ID. The body
//! that follows depends on the key and version. This module follows the
//! Kafka protocol guide (kafka.apache.org/protocol) and the message
//! definitions in Kafka's source.
//!
//! Nothing here reads a socket. A world that plays a broker passes TCP
//! bytes to [`Stream<codec::Frames<Frame>>`](fictionet::stdlib::codec::Stream), gets each frame's
//! payload back, reads it
//! with [`Request::parse`], and writes the reply from
//! [`Response::to_frame`] back to the connection. Which topics exist,
//! and what the broker says about them, is up to world code.
//!
//! Requests carry their key and version, so [`Request::parse`] reads them
//! on its own. Responses do not: a client matches each response to its
//! request by correlation ID and then calls [`Response::parse`] with the
//! request's key and version. [`ApiVersions`](api_key::API_VERSIONS)
//! versions 0 to 5 and [`Metadata`](api_key::METADATA) versions 0 to 13
//! have full bodies. Every other API, and any other version, keeps its
//! body as bytes.
//!
//! Lengths, counts and frame sizes are bounded by the limits below,
//! and by the bytes that are there. A parsed body can take a few dozen
//! times its size in memory, since each field of a few bytes becomes a
//! struct. A world that wants less sets a lower frame limit with
//! [`codec::Frames<Frame>::with_limit`](fictionet::stdlib::codec::Frames::with_limit).
//! Standalone typed body parsers also reject inputs over [`MAX_FRAME`]
//! before allocating fields. They check the version first. ApiVersions
//! responses retain their version-0 fallback, with the same size limit.
//!
//! Writers refuse with [`Error::Unwritable`] any value that cannot be
//! preserved in its version, including excess lengths, invalid tags, and
//! non-default fields that version lacks. Bounded body appends also return
//! this error if output storage cannot be reserved.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire, finish, pump};
//! use fictionet::stdlib::protocols::kafka::{
//!     api_key, ApiVersion, ApiVersionsResponse, Request, RequestBody, Response, ResponseBody,
//!     ResponseHeader,
//! };
//!
//! let mut stream = Stream::new(Frames::<fictionet::stdlib::protocols::kafka::Frame>::new());
//! let mut frames = Vec::new();
//! // ApiVersions version 0, correlation ID 1, client ID "x".
//! let bytes = [0, 0, 0, 11, 0, 18, 0, 0, 0, 0, 0, 1, 0, 1, b'x'];
//! pump(&mut stream, &bytes, |frame| frames.push(frame)).unwrap();
//! finish(&mut stream, |_| unreachable!()).unwrap();
//! let request = Request::parse(&frames.pop().unwrap().0).unwrap();
//! assert_eq!(request.header.client_id.as_deref(), Some("x"));
//! assert!(matches!(request.body, RequestBody::ApiVersions(_)));
//!
//! // The broker says it speaks ApiVersions versions 0 to 4.
//! let range = ApiVersion { api_key: api_key::API_VERSIONS, min_version: 0, max_version: 4, tagged_fields: vec![] };
//! let versions = ApiVersionsResponse { api_keys: vec![range], ..ApiVersionsResponse::default() };
//! let response = Response {
//!     header: ResponseHeader { correlation_id: request.header.correlation_id, tagged_fields: vec![] },
//!     body: ResponseBody::ApiVersions(versions),
//! };
//! let bytes = response.to_frame(request.header.api_key, request.header.api_version).unwrap().to_bytes().unwrap();
//! assert_eq!(bytes, [0, 0, 0, 16, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 18, 0, 0, 0, 4]);
//! assert_eq!(Response::parse(&bytes[4..], api_key::API_VERSIONS, 0).unwrap(), response);
//! ```

extern crate alloc;

use alloc::{borrow::ToOwned, string::String, vec::Vec};
use fictionet::stdlib::codec::{Reader, Trailing, Truncated, Wire};
use fictionet::stdlib::codec::{append_bounded, leb128, signed_frame_prefix};

/// The TCP port Kafka brokers listen on.
pub const PORT: u16 = 9092;
/// The largest frame payload or standalone body this module reads or writes,
/// in bytes. It is Kafka's default for the broker setting
/// `socket.request.max.bytes`.
pub const MAX_FRAME: usize = 104_857_600;
/// The length of a frame's size prefix.
pub const SIZE_LEN: usize = 4;
/// The longest string, in bytes. Kafka refuses longer strings in both the
/// classic and the compact forms.
pub const MAX_STRING: usize = 32_767;
/// The most elements one array may hold.
pub const MAX_ARRAY: usize = 1 << 20;
/// The most tagged fields one tagged-field section may hold.
pub const MAX_TAGGED_FIELDS: usize = 1024;
/// The highest tag a tagged field may have: tags are 31 bits.
pub const MAX_TAG: u32 = i32::MAX as u32;
/// The highest ApiVersions version with a full body here.
pub const API_VERSIONS_MAX_VERSION: i16 = 5;
/// The highest Metadata version with a full body here.
pub const METADATA_MAX_VERSION: i16 = 13;

/// API keys: the numbers that name each request type.
pub mod api_key {
    /// Produce (0).
    pub const PRODUCE: i16 = 0;
    /// Fetch (1).
    pub const FETCH: i16 = 1;
    /// List offsets (2).
    pub const LIST_OFFSETS: i16 = 2;
    /// Metadata (3).
    pub const METADATA: i16 = 3;
    /// Controlled shutdown (7).
    pub const CONTROLLED_SHUTDOWN: i16 = 7;
    /// Offset commit (8).
    pub const OFFSET_COMMIT: i16 = 8;
    /// Offset fetch (9).
    pub const OFFSET_FETCH: i16 = 9;
    /// Find coordinator (10).
    pub const FIND_COORDINATOR: i16 = 10;
    /// Join group (11).
    pub const JOIN_GROUP: i16 = 11;
    /// Heartbeat (12).
    pub const HEARTBEAT: i16 = 12;
    /// Leave group (13).
    pub const LEAVE_GROUP: i16 = 13;
    /// Sync group (14).
    pub const SYNC_GROUP: i16 = 14;
    /// Describe groups (15).
    pub const DESCRIBE_GROUPS: i16 = 15;
    /// List groups (16).
    pub const LIST_GROUPS: i16 = 16;
    /// Sasl handshake (17).
    pub const SASL_HANDSHAKE: i16 = 17;
    /// Api versions (18).
    pub const API_VERSIONS: i16 = 18;
    /// Create topics (19).
    pub const CREATE_TOPICS: i16 = 19;
    /// Delete topics (20).
    pub const DELETE_TOPICS: i16 = 20;
    /// Init producer id (22).
    pub const INIT_PRODUCER_ID: i16 = 22;
    /// Sasl authenticate (36).
    pub const SASL_AUTHENTICATE: i16 = 36;
}

/// Error codes a broker puts in responses. These are the ones a world
/// playing a broker needs most. Kafka defines many more.
pub mod error_code {
    /// None (0).
    pub const NONE: i16 = 0;
    /// Unknown server error (-1).
    pub const UNKNOWN_SERVER_ERROR: i16 = -1;
    /// Corrupt message (2).
    pub const CORRUPT_MESSAGE: i16 = 2;
    /// Unknown topic or partition (3).
    pub const UNKNOWN_TOPIC_OR_PARTITION: i16 = 3;
    /// Leader not available (5).
    pub const LEADER_NOT_AVAILABLE: i16 = 5;
    /// Not leader or follower (6).
    pub const NOT_LEADER_OR_FOLLOWER: i16 = 6;
    /// Invalid topic exception (17).
    pub const INVALID_TOPIC_EXCEPTION: i16 = 17;
    /// Topic authorization failed (29).
    pub const TOPIC_AUTHORIZATION_FAILED: i16 = 29;
    /// Cluster authorization failed (31).
    pub const CLUSTER_AUTHORIZATION_FAILED: i16 = 31;
    /// Unsupported version (35).
    pub const UNSUPPORTED_VERSION: i16 = 35;
    /// Invalid request (42).
    pub const INVALID_REQUEST: i16 = 42;
    /// Unknown topic id (100).
    pub const UNKNOWN_TOPIC_ID: i16 = 100;
}

/// The first version of each API, by key, that uses the flexible
/// encoding: compact strings and arrays, and tagged fields. -1 means no
/// version does. Keys past the end are flexible from version 0, as every
/// API added since Kafka 2.4 is.
const FIRST_FLEXIBLE: [i16; 55] = [
    9, 12, 6, 9, 4, 2, 6, 3, 8, 6, // 0..=9
    3, 6, 4, 4, 4, 5, 3, -1, 3, 5, // 10..=19
    4, 2, 2, 4, 3, 3, 3, 1, 3, 2, // 20..=29
    2, 2, 4, 2, 2, 2, 2, 2, 2, 2, // 30..=39
    2, 2, 2, 2, 1, 0, 0, 1, 1, 1, // 40..=49
    0, 0, 0, 1, 1, // 50..=54
];

/// Whether version `api_version` of the API `api_key` uses the flexible
/// encoding. A negative key is never flexible.
pub fn is_flexible(api_key: i16, api_version: i16) -> bool {
    if api_key < 0 {
        return false;
    }
    match FIRST_FLEXIBLE.get(api_key as usize) {
        Some(&first) => first >= 0 && api_version >= first,
        None => true,
    }
}

/// The request header version that version `api_version` of `api_key`
/// uses: 0 for ControlledShutdown version 0, 2 for flexible versions, and
/// 1 for the rest. Kafka's newest header version, 3, is written like 2,
/// so this gives 2 for it too.
pub fn request_header_version(api_key: i16, api_version: i16) -> u8 {
    if api_key == api_key::CONTROLLED_SHUTDOWN && api_version == 0 {
        0
    } else if is_flexible(api_key, api_version) {
        2
    } else {
        1
    }
}

/// The response header version that version `api_version` of `api_key`
/// uses: 1 for flexible versions and 0 for the rest. ApiVersions always
/// uses 0, so a client that does not yet know what a broker speaks can
/// read its answer.
pub fn response_header_version(api_key: i16, api_version: i16) -> u8 {
    if api_key != api_key::API_VERSIONS && is_flexible(api_key, api_version) {
        1
    } else {
        0
    }
}

/// Why bytes could not be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes ended in the middle of a field.
    Truncated,
    /// A frame's size was negative or over the limit. The stream cannot be
    /// read any further, and a broker closes the connection.
    FrameSize(i32),
    /// An input exceeds its size limit: [`MAX_FRAME`] for a payload, header or body.
    TooLarge(usize),
    /// A varint ran past its last allowed byte.
    Varint,
    /// A string, bytes or array length was negative, over its limit, or
    /// more than the bytes left could hold.
    Length(i64),
    /// A string was not UTF-8.
    Utf8,
    /// A null where this version does not allow one.
    Null,
    /// A tagged field's tag was not above the one before it.
    TagOrder(u32),
    /// A header version this module does not read: above 2 for a
    /// request header, or above 1 for a response header.
    HeaderVersion(u8),
    /// A body version this module has no full body for.
    UnsupportedVersion {
        /// The API key.
        api_key: i16,
        /// The version asked for.
        api_version: i16,
    },
    /// The value cannot be written without changing it.
    Unwritable,
    /// This many bytes were left after the last field.
    Trailing(usize),
    /// A value Kafka does not allow here: a topic named and identified in
    /// a way that version does not support, a tagged field
    /// whose bytes do not match its defined type, or a tag over 31 bits.
    /// The text names which.
    Invalid(&'static str),
}

fictionet::error_display!(Error, f, {
    Error::Truncated => f.write_str("bytes end in the middle of a field"),
    Error::FrameSize(n) => write!(f, "frame size {n} is negative or over the limit"),
    Error::TooLarge(n) => write!(f, "input of {n} bytes is over its size limit"),
    Error::Varint => f.write_str("varint is too long"),
    Error::Length(n) => write!(f, "length {n} is out of range"),
    Error::Utf8 => f.write_str("string is not UTF-8"),
    Error::Null => f.write_str("null where this version does not allow one"),
    Error::TagOrder(t) => write!(f, "tagged field {t} is out of order"),
    Error::HeaderVersion(v) => write!(f, "header version {v} is not one this module reads"),
    Error::UnsupportedVersion {
        api_key,
        api_version,
    } => {
        write!(f, "no full body for API {api_key} version {api_version}")
    }
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Trailing(n) => write!(f, "{n} bytes left after the last field"),
    Error::Invalid(what) => write!(f, "not allowed: {what}"),
});

/// One tagged field: a tag number and its value's bytes, unread. Flexible
/// versions end each structure with a list of these, so new fields can be
/// added without a new version.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TaggedField {
    /// The field's tag.
    pub tag: u32,
    /// The field's value, as sent.
    pub data: Vec<u8>,
}

trait ReadFields<'a> {
    fn bool(&mut self) -> Result<bool, Error>;
    fn uuid(&mut self) -> Result<[u8; 16], Error>;
    fn uvarint(&mut self) -> Result<u32, Error>;
    fn utf8(&mut self, n: usize) -> Result<String, Error>;
    fn string(&mut self) -> Result<String, Error>;
    fn nullable_string(&mut self) -> Result<Option<String>, Error>;
    fn compact_string(&mut self) -> Result<String, Error>;
    fn compact_nullable_string(&mut self) -> Result<Option<String>, Error>;
    fn count(&self, n: usize) -> Result<usize, Error>;
    fn array_len(&mut self) -> Result<Option<usize>, Error>;
    fn compact_array_len(&mut self) -> Result<Option<usize>, Error>;
    fn tagged_fields(&mut self) -> Result<Vec<TaggedField>, Error>;
    fn str_f(&mut self, flex: bool) -> Result<String, Error>;
    fn nstr_f(&mut self, flex: bool) -> Result<Option<String>, Error>;
    fn arr_f(&mut self, flex: bool) -> Result<Option<usize>, Error>;
    fn tags_f(&mut self, flex: bool) -> Result<Vec<TaggedField>, Error>;
    fn i32s(&mut self, flex: bool) -> Result<Vec<i32>, Error>;
}

impl<'a> ReadFields<'a> for Reader<'a> {
    /// A BOOLEAN: one byte, and any byte but 0 is true.
    fn bool(&mut self) -> Result<bool, Error> {
        Ok(self.u8()? != 0)
    }

    /// A UUID: 16 bytes.
    fn uuid(&mut self) -> Result<[u8; 16], Error> {
        self.array().map_err(Error::from)
    }

    /// An UNSIGNED_VARINT: 7 bits per byte, low bits first, with the top
    /// bit set on every byte but the last. It takes at most 5 bytes, and
    /// the fifth may hold only the top 4 bits of a u32.
    fn uvarint(&mut self) -> Result<u32, Error> {
        leb128::decode_with(
            || self.u8().map_err(Error::from),
            5,
            u64::from(u32::MAX),
            Error::Varint,
        )
        .map(|v| v as u32)
    }



    fn utf8(&mut self, n: usize) -> Result<String, Error> {
        let b = self.take(n)?;
        core::str::from_utf8(b)
            .map(str::to_owned)
            .map_err(|_| Error::Utf8)
    }

    /// A STRING: an INT16 length, then that many bytes of UTF-8.
    fn string(&mut self) -> Result<String, Error> {
        self.nullable_string()?.ok_or(Error::Null)
    }

    /// A NULLABLE_STRING: a STRING, or length -1 for null.
    fn nullable_string(&mut self) -> Result<Option<String>, Error> {
        match self.i16_be()? {
            -1 => Ok(None),
            n if n < 0 => Err(Error::Length(n.into())),
            n => self.utf8(n as usize).map(Some),
        }
    }

    /// A COMPACT_STRING: an unsigned varint holding the length plus 1,
    /// then that many bytes of UTF-8.
    fn compact_string(&mut self) -> Result<String, Error> {
        self.compact_nullable_string()?.ok_or(Error::Null)
    }

    /// A COMPACT_NULLABLE_STRING: a COMPACT_STRING, or 0 for null.
    fn compact_nullable_string(&mut self) -> Result<Option<String>, Error> {
        match self.uvarint()? {
            0 => Ok(None),
            n => {
                let len = (n - 1) as usize;
                if len > MAX_STRING {
                    return Err(Error::Length(len as i64));
                }
                self.utf8(len).map(Some)
            }
        }
    }





    /// Checks an array's element count against [`MAX_ARRAY`] and the bytes
    /// left. Every element takes at least one byte.
    fn count(&self, n: usize) -> Result<usize, Error> {
        if n > MAX_ARRAY || n > self.remaining() {
            Err(Error::Length(n as i64))
        } else {
            Ok(n)
        }
    }

    /// An ARRAY's element count: an INT32, or -1 for a null array. The
    /// elements follow, and the caller reads them.
    fn array_len(&mut self) -> Result<Option<usize>, Error> {
        match self.i32_be()? {
            -1 => Ok(None),
            n if n < 0 => Err(Error::Length(n.into())),
            n => self.count(n as usize).map(Some),
        }
    }

    /// A COMPACT_ARRAY's element count: an unsigned varint holding the
    /// count plus 1, or 0 for a null array.
    fn compact_array_len(&mut self) -> Result<Option<usize>, Error> {
        match self.uvarint()? {
            0 => Ok(None),
            n => self.count((n - 1) as usize).map(Some),
        }
    }

    /// A tagged-field section: an unsigned varint count, then each field's
    /// tag, size and bytes. Tags must rise and fit in 31 bits, and a size
    /// over [`MAX_FRAME`] is an error.
    fn tagged_fields(&mut self) -> Result<Vec<TaggedField>, Error> {
        let n = self.uvarint()? as usize;
        if n > MAX_TAGGED_FIELDS || n > self.remaining() {
            return Err(Error::Length(n as i64));
        }
        let mut out: Vec<TaggedField> = Vec::new();
        for _ in 0..n {
            let tag = self.uvarint()?;
            if tag > MAX_TAG {
                return Err(Error::Invalid("tag over 31 bits"));
            }
            if out.last().is_some_and(|last| tag <= last.tag) {
                return Err(Error::TagOrder(tag));
            }
            let size = self.uvarint()? as usize;
            if size > MAX_FRAME {
                return Err(Error::Length(size as i64));
            }
            let data = self.take(size)?.to_vec();
            out.push(TaggedField { tag, data });
        }
        Ok(out)
    }

    fn str_f(&mut self, flex: bool) -> Result<String, Error> {
        if flex {
            self.compact_string()
        } else {
            self.string()
        }
    }

    fn nstr_f(&mut self, flex: bool) -> Result<Option<String>, Error> {
        if flex {
            self.compact_nullable_string()
        } else {
            self.nullable_string()
        }
    }

    fn arr_f(&mut self, flex: bool) -> Result<Option<usize>, Error> {
        if flex {
            self.compact_array_len()
        } else {
            self.array_len()
        }
    }

    fn tags_f(&mut self, flex: bool) -> Result<Vec<TaggedField>, Error> {
        if flex {
            self.tagged_fields()
        } else {
            Ok(Vec::new())
        }
    }

    fn i32s(&mut self, flex: bool) -> Result<Vec<i32>, Error> {
        let n = self.arr_f(flex)?.ok_or(Error::Null)?;
        let mut out = Vec::new();
        for _ in 0..n {
            out.push(self.i32_be()?);
        }
        Ok(out)
    }
}

/// Builds a bounded encoding for a Wire value.
#[derive(Clone, Debug, Default)]
struct Writer {
    out: Vec<u8>,
    failed: bool,
    limit: usize,
}

impl Writer {
    /// A writer with nothing written.
    fn new() -> Writer {
        Writer {
            out: Vec::new(),
            failed: false,
            limit: MAX_FRAME,
        }
    }

    fn finish(self) -> Result<Vec<u8>, Error> {
        if self.failed {
            Err(Error::Unwritable)
        } else {
            Ok(self.out)
        }
    }

    fn raw(&mut self, bytes: &[u8]) {
        if self.failed || append_bounded::<()>(bytes, 1, &mut self.out, self.limit).is_err() {
            self.failed = true;
        }
    }

    /// A BOOLEAN.
    fn bool(&mut self, v: bool) {
        self.u8(u8::from(v));
    }

    fn u8(&mut self, value: u8) {
        self.raw(&[value]);
    }


    /// An INT16.
    fn i16(&mut self, v: i16) {
        self.raw(&v.to_be_bytes());
    }


    /// An INT32.
    fn i32(&mut self, v: i32) {
        self.raw(&v.to_be_bytes());
    }




    /// A UUID.
    fn uuid(&mut self, v: &[u8; 16]) {
        self.raw(v);
    }

    /// An UNSIGNED_VARINT, in the fewest bytes.
    fn uvarint(&mut self, v: u32) {
        leb128::encode_with(u64::from(v), |b| self.u8(b));
    }



    /// A STRING.
    fn string(&mut self, s: &str) {
        if s.len() > MAX_STRING {
            self.failed = true;
            return;
        }
        self.i16(s.len() as i16);
        self.raw(s.as_bytes());
    }

    /// A NULLABLE_STRING.
    fn nullable_string(&mut self, s: Option<&str>) {
        match s {
            Some(s) => self.string(s),
            None => self.i16(-1),
        }
    }

    /// A COMPACT_STRING.
    fn compact_string(&mut self, s: &str) {
        if s.len() > MAX_STRING {
            self.failed = true;
            return;
        }
        self.uvarint(s.len() as u32 + 1);
        self.raw(s.as_bytes());
    }

    /// A COMPACT_NULLABLE_STRING.
    fn compact_nullable_string(&mut self, s: Option<&str>) {
        match s {
            Some(s) => self.compact_string(s),
            None => self.uvarint(0),
        }
    }





    /// An ARRAY count, refusing counts over MAX_ARRAY.
    fn array_len(&mut self, n: Option<usize>) {
        match n {
            Some(n) if n <= MAX_ARRAY => self.i32(n as i32),
            Some(_) => self.failed = true,
            None => self.i32(-1),
        }
    }

    /// A COMPACT_ARRAY count, refusing counts over MAX_ARRAY.
    fn compact_array_len(&mut self, n: Option<usize>) {
        match n {
            Some(n) if n <= MAX_ARRAY => self.uvarint(n as u32 + 1),
            Some(_) => self.failed = true,
            None => self.uvarint(0),
        }
    }

    fn tagged_fields(&mut self, fields: &[TaggedField]) {
        if fields.len() > MAX_TAGGED_FIELDS
            || fields.windows(2).any(|pair| pair[0].tag >= pair[1].tag)
            || fields
                .iter()
                .any(|field| field.tag > MAX_TAG || field.data.len() > MAX_FRAME)
        {
            self.failed = true;
            return;
        }
        self.uvarint(fields.len() as u32);
        for field in fields {
            self.uvarint(field.tag);
            self.uvarint(field.data.len() as u32);
            self.raw(&field.data);
        }
    }

    // The same writes in the classic or the flexible form.

    fn str_f(&mut self, flex: bool, s: &str) {
        if flex {
            self.compact_string(s)
        } else {
            self.string(s)
        }
    }

    fn nstr_f(&mut self, flex: bool, s: Option<&str>) {
        if flex {
            self.compact_nullable_string(s)
        } else {
            self.nullable_string(s)
        }
    }

    fn arr_f(&mut self, flex: bool, n: Option<usize>) {
        if flex {
            self.compact_array_len(n)
        } else {
            self.array_len(n)
        }
    }

    fn tags_f(&mut self, flex: bool, fields: &[TaggedField]) {
        if flex {
            self.tagged_fields(fields);
        } else if !fields.is_empty() {
            self.failed = true;
        }
    }

    fn i32s(&mut self, flex: bool, v: &[i32]) {
        if v.len() > MAX_ARRAY {
            self.failed = true;
            return;
        }
        self.arr_f(flex, Some(v.len()));
        for &x in v {
            self.i32(x);
        }
    }
}

/// Checks a container count before walking or copying its elements.
fn bounded<T>(values: &[T]) -> Result<&[T], Error> {
    if values.len() > MAX_ARRAY {
        Err(Error::Unwritable)
    } else {
        Ok(values)
    }
}

/// Reads the frame at the start of `b`: a 4-byte size, then the payload.
/// It returns `Ok(None)` if `b` holds only part of one, and otherwise the
/// payload and how many bytes of `b` the frame took. A size that is
/// negative or over `limit` is an error, known from the first 4 bytes.
fn parse_frame(b: &[u8], limit: usize) -> Result<Option<(&[u8], usize)>, Error> {
    signed_frame_prefix(b, limit.min(MAX_FRAME), Error::FrameSize)
}

/// The correlation ID at the start of a response payload, so a client can
/// find the request it answers before reading the rest.
pub fn correlation_id(payload: &[u8]) -> Option<i32> {
    let b = payload.get(..4)?;
    Some(i32::from_be_bytes([b[0], b[1], b[2], b[3]]))
}

/// A Kafka frame payload, bounded by [`MAX_FRAME`].
///
/// [`Wire::parse`] reads exactly one size-prefixed frame. Request and response
/// parsing stays separate because responses need the request's key and version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(
    /// Payload bytes without the four-byte size prefix.
    pub Vec<u8>,
);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one frame. Refuses negative or excess sizes,
    /// incomplete input, and trailing bytes.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match parse_frame(b, MAX_FRAME)? {
            Some((payload, used)) if used == b.len() => Ok(Self(payload.to_vec())),
            Some((_, used)) => Err(Error::Trailing(b.len().saturating_sub(used))),
            None => Err(Error::Truncated),
        }
    }

    /// Appends a length prefix and payload. Refuses payloads over
    /// [`MAX_FRAME`] without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.0.len() > MAX_FRAME {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(&(self.0.len() as i32).to_be_bytes());
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads Kafka frames without holding input bytes.
    ///
    /// Use with [`fictionet::stdlib::codec::Stream`] for input bounded by [`SIZE_LEN`] plus
    /// [`Frames::limit`](fictionet::stdlib::codec::Frames::limit). Partial frames return [`fictionet::stdlib::codec::Step::Need`], including at EOF.
    /// The stream reports truncation at EOF and framing errors once. Map frames
    /// through [`Request::parse`] to receive body errors as items.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::codec::{Decode, Stream, Wire, finish, pump};
    /// use fictionet::stdlib::protocols::kafka::Request;
    ///
    /// let bytes = [0, 0, 0, 11, 0, 18, 0, 0, 0, 0, 0, 1, 0, 1, b'x'];
    /// let mut stream = Stream::new(Frames::<fictionet::stdlib::protocols::kafka::Frame>::new().map(|frame| Request::parse(&frame.0)));
    /// let mut requests = Vec::new();
    /// pump(&mut stream, &bytes[..2], |request| requests.push(request))?;
    /// pump(&mut stream, &bytes[2..], |request| requests.push(request))?;
    /// finish(&mut stream, |request| requests.push(request))?;
    /// assert_eq!(requests.len(), 1);
    /// assert_eq!(requests[0].as_ref().unwrap().header.client_id.as_deref(), Some("x"));
    /// # Ok::<(), fictionet::stdlib::codec::Fail<fictionet::stdlib::protocols::kafka::Error>>(())
    /// ```
    Frame => (Frame, Error, usize);
    name = "Kafka";
    default { MAX_FRAME }
    normalize(limit) { limit.min(MAX_FRAME) }
    capacity(limit) { let limit = *limit;
        SIZE_LEN.saturating_add(limit) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        Ok(parse_frame(input, limit)?.map(|(payload, used)| (Frame(payload.to_vec()), used)))
    }
}

/// A request header. Version 0 has the first three fields, version 1 adds
/// the client ID, and version 2 adds tagged fields. The version follows
/// from the API key and version: see [`request_header_version`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RequestHeader {
    /// Which API the request is for.
    pub api_key: i16,
    /// The version of that API.
    pub api_version: i16,
    /// Chosen by the client and copied into the response.
    pub correlation_id: i32,
    /// The client's name for itself. Version 0 has none. It is never a
    /// compact string, even in version 2.
    pub client_id: Option<String>,
    /// Version 2's tagged fields.
    pub tagged_fields: Vec<TaggedField>,
}

impl RequestHeader {
    /// This header's version.
    pub fn version(&self) -> u8 {
        request_header_version(self.api_key, self.api_version)
    }

    /// Reads a header from `r`, in the version its API key and version
    /// call for.
    fn read(r: &mut Reader<'_>) -> Result<RequestHeader, Error> {
        let mut peek = r.clone();
        let api_key = peek.i16_be()?;
        let api_version = peek.i16_be()?;
        RequestHeader::read_version(r, request_header_version(api_key, api_version))
    }

    /// Reads a header in header version `version` from `r`.
    fn read_version(r: &mut Reader<'_>, version: u8) -> Result<RequestHeader, Error> {
        if version > 2 {
            return Err(Error::HeaderVersion(version));
        }
        let api_key = r.i16_be()?;
        let api_version = r.i16_be()?;
        let correlation_id = r.i32_be()?;
        let client_id = if version >= 1 {
            r.nullable_string()?
        } else {
            None
        };
        let tagged_fields = if version >= 2 {
            r.tagged_fields()?
        } else {
            Vec::new()
        };
        Ok(RequestHeader {
            api_key,
            api_version,
            correlation_id,
            client_id,
            tagged_fields,
        })
    }

    fn encode(&self, w: &mut Writer) {
        let version = self.version();
        if (version == 0 && self.client_id.is_some())
            || (version < 2 && !self.tagged_fields.is_empty())
        {
            w.failed = true;
            return;
        }
        w.i16(self.api_key);
        w.i16(self.api_version);
        w.i32(self.correlation_id);
        if version >= 1 {
            w.nullable_string(self.client_id.as_deref());
        }
        if version >= 2 {
            w.tagged_fields(&self.tagged_fields);
        }
    }
}

/// A response header. Version 0 is the correlation ID alone, and version 1
/// adds tagged fields. The version follows from the request's API key and
/// version: see [`response_header_version`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResponseHeader {
    /// The request's correlation ID.
    pub correlation_id: i32,
    /// Version 1's tagged fields.
    pub tagged_fields: Vec<TaggedField>,
}

impl ResponseHeader {
    /// Reads a header in header version `version` from `r`.
    fn read_version(r: &mut Reader<'_>, version: u8) -> Result<ResponseHeader, Error> {
        if version > 1 {
            return Err(Error::HeaderVersion(version));
        }
        let correlation_id = r.i32_be()?;
        let tagged_fields = if version >= 1 {
            r.tagged_fields()?
        } else {
            Vec::new()
        };
        Ok(ResponseHeader {
            correlation_id,
            tagged_fields,
        })
    }

    fn encode(&self, w: &mut Writer, version: u8) {
        if version > 1 || (version == 0 && !self.tagged_fields.is_empty()) {
            w.failed = true;
            return;
        }
        w.i32(self.correlation_id);
        if version >= 1 {
            w.tagged_fields(&self.tagged_fields);
        }
    }
}

impl Wire for RequestHeader {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one request header. Refuses malformed fields,
    /// excess lengths, input over [`MAX_FRAME`], incomplete input, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_FRAME {
            return Err(Error::TooLarge(bytes.len()));
        }
        let mut reader = Reader::new(bytes);
        let header = Self::read(&mut reader)?;
        reader.finish()?;
        Ok(header)
    }

    /// Appends a header in the version selected by its API key and version.
    /// Refuses excess lengths, invalid tags, and fields absent in that
    /// version without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut writer = Writer::new();
        self.encode(&mut writer);
        out.extend_from_slice(&writer.finish()?);
        Ok(())
    }
}

/// Whether this module has a full body for version `api_version` of
/// `api_key`.
pub fn has_body(api_key: i16, api_version: i16) -> bool {
    match api_key {
        api_key::API_VERSIONS => (0..=API_VERSIONS_MAX_VERSION).contains(&api_version),
        api_key::METADATA => (0..=METADATA_MAX_VERSION).contains(&api_version),
        _ => false,
    }
}

fn check_version(api_key: i16, api_version: i16) -> Result<(), Error> {
    if has_body(api_key, api_version) {
        Ok(())
    } else {
        Err(Error::UnsupportedVersion {
            api_key,
            api_version,
        })
    }
}

fn body_reader(body: &[u8]) -> Result<Reader<'_>, Error> {
    if body.len() > MAX_FRAME {
        return Err(Error::TooLarge(body.len()));
    }
    Ok(Reader::new(body))
}

/// Finishes a body only if its versioned reader preserves the value.
fn finish_body<T: PartialEq>(
    writer: Writer,
    value: &T,
    version: i16,
    parse: impl FnOnce(&[u8], i16) -> Result<T, Error>,
) -> Result<Vec<u8>, Error> {
    let bytes = writer.finish()?;
    if parse(&bytes, version).as_ref() != Ok(value) {
        return Err(Error::Unwritable);
    }
    Ok(bytes)
}

/// An ApiVersions request: a client asking which versions of each API the
/// broker speaks. Versions 0 to 2 have no fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApiVersionsRequest {
    /// The client's software name, from version 3.
    pub client_software_name: String,
    /// The client's software version, from version 3.
    pub client_software_version: String,
    /// The cluster the client means to reach, from version 5.
    pub cluster_id: Option<String>,
    /// The broker the client means to reach, from version 5, or -1.
    pub node_id: i32,
    /// The body's tagged fields, from version 3.
    pub tagged_fields: Vec<TaggedField>,
}

impl Default for ApiVersionsRequest {
    fn default() -> ApiVersionsRequest {
        ApiVersionsRequest {
            client_software_name: String::new(),
            client_software_version: String::new(),
            cluster_id: None,
            node_id: -1,
            tagged_fields: Vec::new(),
        }
    }
}

impl ApiVersionsRequest {
    /// Whether a broker takes this request in version `version`, as
    /// Kafka's does. From version 3 the software name and version must
    /// each be letters and digits, with dots and dashes allowed between
    /// them. From version 5 the cluster ID and node ID come together, or
    /// neither does. A broker answers a request that is not valid with
    /// [`error_code::INVALID_REQUEST`]. Parsing and writing do not check
    /// this, so a world can read such a request and answer it.
    pub fn is_valid(&self, version: i16) -> bool {
        fn software(s: &str) -> bool {
            let b = s.as_bytes();
            let inner = |c: &u8| c.is_ascii_alphanumeric() || *c == b'-' || *c == b'.';
            match (b.first(), b.last()) {
                (Some(f), Some(l)) => {
                    f.is_ascii_alphanumeric() && l.is_ascii_alphanumeric() && b.iter().all(inner)
                }
                _ => false,
            }
        }
        if version >= 5 && self.cluster_id.is_some() != (self.node_id != -1) {
            return false;
        }
        version < 3
            || (software(&self.client_software_name) && software(&self.client_software_version))
    }

    /// Reads the body of an ApiVersions request of version `version`.
    /// Fields the version does not have get their defaults.
    /// A body longer than [`MAX_FRAME`] is [`Error::TooLarge`].
    pub fn parse(body: &[u8], version: i16) -> Result<ApiVersionsRequest, Error> {
        check_version(api_key::API_VERSIONS, version)?;
        let mut r = body_reader(body)?;
        let mut out = ApiVersionsRequest::default();
        if version >= 3 {
            out.client_software_name = r.compact_string()?;
            out.client_software_version = r.compact_string()?;
            if version >= 5 {
                out.cluster_id = r.compact_nullable_string()?;
                out.node_id = r.i32_be()?;
            }
            out.tagged_fields = r.tagged_fields()?;
        }
        r.finish()?;
        Ok(out)
    }

    fn encode(&self, version: i16) -> Result<Vec<u8>, Error> {
        check_version(api_key::API_VERSIONS, version).map_err(|_| Error::Unwritable)?;
        let mut w = Writer::new();
        if version >= 3 {
            w.compact_string(&self.client_software_name);
            w.compact_string(&self.client_software_version);
            if version >= 5 {
                w.compact_nullable_string(self.cluster_id.as_deref());
                w.i32(self.node_id);
            }
            w.tagged_fields(&self.tagged_fields);
        }
        finish_body(w, self, version, Self::parse)
    }
}

/// One API a broker speaks, in an ApiVersions response.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ApiVersion {
    /// The API key.
    pub api_key: i16,
    /// The lowest version the broker speaks.
    pub min_version: i16,
    /// The highest version the broker speaks.
    pub max_version: i16,
    /// The entry's tagged fields, from version 3.
    pub tagged_fields: Vec<TaggedField>,
}

/// An ApiVersions response. A broker that does not speak the version a
/// client asked for answers in version 0 with
/// [`error_code::UNSUPPORTED_VERSION`], so any client can read it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ApiVersionsResponse {
    /// 0, or why the request failed.
    pub error_code: i16,
    /// The APIs the broker speaks.
    pub api_keys: Vec<ApiVersion>,
    /// How long the request was held back by a quota, in milliseconds,
    /// from version 1.
    pub throttle_time_ms: i32,
    /// The body's tagged fields, from version 3: supported features (tag
    /// 0), the finalized features' epoch (1), the finalized features (2)
    /// and whether ZooKeeper migration is ready (3), as bytes. Their
    /// bytes are checked against those types, but not read into fields.
    pub tagged_fields: Vec<TaggedField>,
}

impl ApiVersionsResponse {
    /// Reads the body of an ApiVersions response of version `version`,
    /// one this module speaks. A broker that does not speak that version
    /// answers in version 0 with [`error_code::UNSUPPORTED_VERSION`], so
    /// bytes that do not read in `version` are read again in version 0,
    /// and taken if they carry that error. The body's tagged fields 0 to
    /// 3 must hold what Kafka defines for them.
    /// A body longer than [`MAX_FRAME`] is [`Error::TooLarge`].
    pub fn parse(body: &[u8], version: i16) -> Result<ApiVersionsResponse, Error> {
        check_version(api_key::API_VERSIONS, version)?;
        match ApiVersionsResponse::parse_exact(body, version) {
            Err(e) if version > 0 => match ApiVersionsResponse::parse_exact(body, 0) {
                Ok(r) if r.error_code == error_code::UNSUPPORTED_VERSION => Ok(r),
                _ => Err(e),
            },
            other => other,
        }
    }

    fn parse_exact(body: &[u8], version: i16) -> Result<ApiVersionsResponse, Error> {
        check_version(api_key::API_VERSIONS, version)?;
        let flex = version >= 3;
        let mut r = body_reader(body)?;
        let error_code = r.i16_be()?;
        let n = r.arr_f(flex)?.ok_or(Error::Null)?;
        let mut api_keys = Vec::new();
        for _ in 0..n {
            api_keys.push(ApiVersion {
                api_key: r.i16_be()?,
                min_version: r.i16_be()?,
                max_version: r.i16_be()?,
                tagged_fields: r.tags_f(flex)?,
            });
        }
        let throttle_time_ms = if version >= 1 { r.i32_be()? } else { 0 };
        let tagged_fields = r.tags_f(flex)?;
        r.finish()?;
        check_feature_tags(&tagged_fields)?;
        Ok(ApiVersionsResponse {
            error_code,
            api_keys,
            throttle_time_ms,
            tagged_fields,
        })
    }

    fn encode(&self, version: i16) -> Result<Vec<u8>, Error> {
        check_version(api_key::API_VERSIONS, version).map_err(|_| Error::Unwritable)?;
        if version >= 3 {
            check_feature_tags(&self.tagged_fields).map_err(|_| Error::Unwritable)?;
        }
        let flex = version >= 3;
        let mut w = Writer::new();
        w.i16(self.error_code);
        let keys = bounded(&self.api_keys)?;
        w.arr_f(flex, Some(keys.len()));
        for k in keys {
            w.i16(k.api_key);
            w.i16(k.min_version);
            w.i16(k.max_version);
            w.tags_f(flex, &k.tagged_fields);
        }
        if version >= 1 {
            w.i32(self.throttle_time_ms);
        }
        w.tags_f(flex, &self.tagged_fields);
        finish_body(w, self, version, Self::parse)
    }
}

/// Checks the ApiVersions response's own tagged fields: the supported
/// features (tag 0) and the finalized features (2) are each a compact
/// array of a name, two INT16s and tagged fields, the finalized features'
/// epoch (1) is an INT64, and whether ZooKeeper migration is ready (3) is
/// a BOOLEAN. Other tags are unknown, and anything goes.
fn check_feature_tags(fields: &[TaggedField]) -> Result<(), Error> {
    fn features(r: &mut Reader<'_>) -> Result<(), Error> {
        let n = r.compact_array_len()?.ok_or(Error::Null)?;
        for _ in 0..n {
            r.compact_string()?;
            r.i16_be()?;
            r.i16_be()?;
            r.tagged_fields()?;
        }
        Ok(())
    }
    for f in fields {
        let mut r = Reader::new(&f.data);
        let read = match f.tag {
            0 | 2 => features(&mut r),
            1 => r.i64_be().map(drop).map_err(Error::from),
            3 => r.bool().map(drop),
            _ => continue,
        };
        if read.and_then(|()| r.finish().map_err(Error::from)).is_err() {
            return Err(Error::Invalid(match f.tag {
                0 => "supported features (tag 0)",
                1 => "finalized features epoch (tag 1)",
                2 => "finalized features (tag 2)",
                _ => "ZooKeeper migration ready (tag 3)",
            }));
        }
    }
    Ok(())
}

/// One topic a Metadata request asks about.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MetadataRequestTopic {
    /// The topic's ID, when asking by ID. All zeros when asking by name,
    /// and always before version 12. Versions 10 and 11 carry the field,
    /// but Kafka does not take IDs in them.
    pub topic_id: [u8; 16],
    /// The topic's name, or null when asking by ID. Never null before
    /// version 12, as for the ID.
    pub name: Option<String>,
    /// The entry's tagged fields, from version 9.
    pub tagged_fields: Vec<TaggedField>,
}

/// A Metadata request: a client asking which brokers there are, which
/// topics, and which broker leads each partition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetadataRequest {
    /// The topics to describe, or `None` for every topic from version 1.
    /// Version 0 has no null array: use `Some(vec![])` for every topic.
    /// At version 0, writing `None` returns [`Error::Unwritable`], and
    /// parsing a null array returns [`Error::Null`].
    pub topics: Option<Vec<MetadataRequestTopic>>,
    /// Whether the broker may create topics that do not exist, from
    /// version 4. True by default.
    pub allow_auto_topic_creation: bool,
    /// Whether to say what the client may do to the cluster, in versions 8
    /// to 10.
    pub include_cluster_authorized_operations: bool,
    /// Whether to say what the client may do to each topic, from version 8.
    pub include_topic_authorized_operations: bool,
    /// The body's tagged fields, from version 9.
    pub tagged_fields: Vec<TaggedField>,
}

/// Defaults to `topics: None`, which cannot be encoded at version 0.
/// Set `topics` to `Some(vec![])` to request every topic at version 0.
impl Default for MetadataRequest {
    fn default() -> MetadataRequest {
        MetadataRequest {
            topics: None,
            allow_auto_topic_creation: true,
            include_cluster_authorized_operations: false,
            include_topic_authorized_operations: false,
            tagged_fields: Vec::new(),
        }
    }
}

impl MetadataRequest {
    /// Reads the body of a Metadata request of version `version`. Fields
    /// the version does not have get their defaults.
    /// A body longer than [`MAX_FRAME`] is [`Error::TooLarge`].
    pub fn parse(body: &[u8], version: i16) -> Result<MetadataRequest, Error> {
        check_version(api_key::METADATA, version)?;
        let flex = version >= 9;
        let mut r = body_reader(body)?;
        let topics = match r.arr_f(flex)? {
            None if version == 0 => return Err(Error::Null),
            None => None,
            Some(n) => {
                let mut topics = Vec::new();
                for _ in 0..n {
                    let topic_id = if version >= 10 { r.uuid()? } else { [0; 16] };
                    let name = if version >= 10 {
                        r.nstr_f(flex)?
                    } else {
                        Some(r.str_f(flex)?)
                    };
                    let tagged_fields = r.tags_f(flex)?;
                    topics.push(MetadataRequestTopic {
                        topic_id,
                        name,
                        tagged_fields,
                    });
                }
                Some(topics)
            }
        };
        if let Some(topics) = &topics {
            check_request_topics(topics, version)?;
        }
        let mut out = MetadataRequest {
            topics,
            ..MetadataRequest::default()
        };
        if version >= 4 {
            out.allow_auto_topic_creation = r.bool()?;
        }
        if (8..=10).contains(&version) {
            out.include_cluster_authorized_operations = r.bool()?;
        }
        if version >= 8 {
            out.include_topic_authorized_operations = r.bool()?;
        }
        out.tagged_fields = r.tags_f(flex)?;
        r.finish()?;
        Ok(out)
    }

    fn encode(&self, version: i16) -> Result<Vec<u8>, Error> {
        check_version(api_key::METADATA, version).map_err(|_| Error::Unwritable)?;
        if version < 4 && !self.allow_auto_topic_creation {
            return Err(Error::Unwritable);
        }
        if !(8..=10).contains(&version) && self.include_cluster_authorized_operations {
            return Err(Error::Unwritable);
        }
        if version < 8 && self.include_topic_authorized_operations {
            return Err(Error::Unwritable);
        }
        if let Some(topics) = &self.topics {
            check_request_topics(bounded(topics)?, version).map_err(|_| Error::Unwritable)?;
        }
        let flex = version >= 9;
        let mut w = Writer::new();
        match &self.topics {
            None if version == 0 => return Err(Error::Unwritable),
            None => w.arr_f(flex, None),
            Some(topics) => {
                let topics = bounded(topics)?;
                w.arr_f(flex, Some(topics.len()));
                for t in topics {
                    if version >= 10 {
                        w.uuid(&t.topic_id);
                        w.nstr_f(flex, t.name.as_deref());
                    } else {
                        w.str_f(flex, t.name.as_deref().unwrap_or_default());
                    }
                    w.tags_f(flex, &t.tagged_fields);
                }
            }
        }
        if version >= 4 {
            w.bool(self.allow_auto_topic_creation);
        }
        if (8..=10).contains(&version) {
            w.bool(self.include_cluster_authorized_operations);
        }
        if version >= 8 {
            w.bool(self.include_topic_authorized_operations);
        }
        w.tags_f(flex, &self.tagged_fields);
        finish_body(w, self, version, Self::parse)
    }
}

/// Before version 12 a Metadata request's topics are asked for by name:
/// Kafka's client refuses to write a null name or an ID there, and its
/// broker refuses to read them.
fn check_request_topics(topics: &[MetadataRequestTopic], version: i16) -> Result<(), Error> {
    if version >= 12 {
        return Ok(());
    }
    for t in topics {
        if t.name.is_none() {
            return Err(Error::Invalid("a null topic name needs version 12"));
        }
        if t.topic_id != [0; 16] {
            return Err(Error::Invalid("a topic ID needs version 12"));
        }
    }
    Ok(())
}

/// A Metadata response's topics each have a name or an ID, and a name
/// whenever there is no error. Names are never null before version 12.
fn check_response_topics(topics: &[MetadataTopic], version: i16) -> Result<(), Error> {
    for t in topics {
        if t.name.is_none() {
            if version < 12 {
                return Err(Error::Invalid("a null topic name needs version 12"));
            }
            if t.error_code == error_code::NONE {
                return Err(Error::Invalid("a topic with no error has a name"));
            }
            if t.topic_id == [0; 16] {
                return Err(Error::Invalid("a topic has a name or an ID"));
            }
        }
    }
    Ok(())
}

/// One broker in a Metadata response.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MetadataBroker {
    /// The broker's ID.
    pub node_id: i32,
    /// The host name clients connect to.
    pub host: String,
    /// The port clients connect to.
    pub port: i32,
    /// The broker's rack, from version 1, or `None`.
    pub rack: Option<String>,
    /// The entry's tagged fields, from version 9.
    pub tagged_fields: Vec<TaggedField>,
}

/// One partition of a topic in a Metadata response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetadataPartition {
    /// 0, or what is wrong with the partition.
    pub error_code: i16,
    /// The partition's number.
    pub partition_index: i32,
    /// The broker that leads the partition.
    pub leader_id: i32,
    /// The leader's epoch, from version 7, or -1.
    pub leader_epoch: i32,
    /// Every broker holding a copy.
    pub replica_nodes: Vec<i32>,
    /// The brokers whose copies are in sync with the leader.
    pub isr_nodes: Vec<i32>,
    /// The brokers whose copies are offline, from version 5.
    pub offline_replicas: Vec<i32>,
    /// The entry's tagged fields, from version 9.
    pub tagged_fields: Vec<TaggedField>,
}

impl Default for MetadataPartition {
    fn default() -> MetadataPartition {
        MetadataPartition {
            error_code: 0,
            partition_index: 0,
            leader_id: 0,
            leader_epoch: -1,
            replica_nodes: Vec::new(),
            isr_nodes: Vec::new(),
            offline_replicas: Vec::new(),
            tagged_fields: Vec::new(),
        }
    }
}

/// One topic in a Metadata response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetadataTopic {
    /// 0, or what is wrong with the topic.
    pub error_code: i16,
    /// The topic's name. It may be null from version 12, for a topic asked
    /// for by an ID that does not exist: then the error code is not 0 and
    /// the ID is not all zeros. It is never null before version 12.
    pub name: Option<String>,
    /// The topic's ID, from version 10.
    pub topic_id: [u8; 16],
    /// Whether Kafka uses the topic for itself, from version 1.
    pub is_internal: bool,
    /// The topic's partitions.
    pub partitions: Vec<MetadataPartition>,
    /// What the client may do to the topic, as a bit field, from version
    /// 8. `i32::MIN` when not asked for.
    pub topic_authorized_operations: i32,
    /// The entry's tagged fields, from version 9.
    pub tagged_fields: Vec<TaggedField>,
}

impl Default for MetadataTopic {
    fn default() -> MetadataTopic {
        MetadataTopic {
            error_code: 0,
            name: Some(String::new()),
            topic_id: [0; 16],
            is_internal: false,
            partitions: Vec::new(),
            topic_authorized_operations: i32::MIN,
            tagged_fields: Vec::new(),
        }
    }
}

/// A Metadata response: the brokers, the controller and the topics asked
/// about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetadataResponse {
    /// How long the request was held back by a quota, in milliseconds,
    /// from version 3.
    pub throttle_time_ms: i32,
    /// The brokers in the cluster.
    pub brokers: Vec<MetadataBroker>,
    /// The cluster's ID, from version 2, or `None`.
    pub cluster_id: Option<String>,
    /// The controller's broker ID, from version 1, or -1.
    pub controller_id: i32,
    /// The topics.
    pub topics: Vec<MetadataTopic>,
    /// What the client may do to the cluster, as a bit field, in versions
    /// 8 to 10. `i32::MIN` when not asked for.
    pub cluster_authorized_operations: i32,
    /// 0, or why the whole request failed, from version 13.
    pub error_code: i16,
    /// The body's tagged fields, from version 9.
    pub tagged_fields: Vec<TaggedField>,
}

impl Default for MetadataResponse {
    fn default() -> MetadataResponse {
        MetadataResponse {
            throttle_time_ms: 0,
            brokers: Vec::new(),
            cluster_id: None,
            controller_id: -1,
            topics: Vec::new(),
            cluster_authorized_operations: i32::MIN,
            error_code: 0,
            tagged_fields: Vec::new(),
        }
    }
}

impl MetadataResponse {
    /// Reads the body of a Metadata response of version `version`. Fields
    /// the version does not have get their defaults.
    /// A body longer than [`MAX_FRAME`] is [`Error::TooLarge`].
    pub fn parse(body: &[u8], version: i16) -> Result<MetadataResponse, Error> {
        check_version(api_key::METADATA, version)?;
        let flex = version >= 9;
        let mut r = body_reader(body)?;
        let mut out = MetadataResponse::default();
        if version >= 3 {
            out.throttle_time_ms = r.i32_be()?;
        }
        let n = r.arr_f(flex)?.ok_or(Error::Null)?;
        for _ in 0..n {
            let node_id = r.i32_be()?;
            let host = r.str_f(flex)?;
            let port = r.i32_be()?;
            let rack = if version >= 1 { r.nstr_f(flex)? } else { None };
            let tagged_fields = r.tags_f(flex)?;
            out.brokers.push(MetadataBroker {
                node_id,
                host,
                port,
                rack,
                tagged_fields,
            });
        }
        if version >= 2 {
            out.cluster_id = r.nstr_f(flex)?;
        }
        if version >= 1 {
            out.controller_id = r.i32_be()?;
        }
        let n = r.arr_f(flex)?.ok_or(Error::Null)?;
        for _ in 0..n {
            let mut t = MetadataTopic {
                error_code: r.i16_be()?,
                ..MetadataTopic::default()
            };
            t.name = if version >= 12 {
                r.nstr_f(flex)?
            } else {
                Some(r.str_f(flex)?)
            };
            if version >= 10 {
                t.topic_id = r.uuid()?;
            }
            if version >= 1 {
                t.is_internal = r.bool()?;
            }
            let n = r.arr_f(flex)?.ok_or(Error::Null)?;
            for _ in 0..n {
                let mut p = MetadataPartition {
                    error_code: r.i16_be()?,
                    partition_index: r.i32_be()?,
                    leader_id: r.i32_be()?,
                    ..MetadataPartition::default()
                };
                if version >= 7 {
                    p.leader_epoch = r.i32_be()?;
                }
                p.replica_nodes = r.i32s(flex)?;
                p.isr_nodes = r.i32s(flex)?;
                if version >= 5 {
                    p.offline_replicas = r.i32s(flex)?;
                }
                p.tagged_fields = r.tags_f(flex)?;
                t.partitions.push(p);
            }
            if version >= 8 {
                t.topic_authorized_operations = r.i32_be()?;
            }
            t.tagged_fields = r.tags_f(flex)?;
            out.topics.push(t);
        }
        if (8..=10).contains(&version) {
            out.cluster_authorized_operations = r.i32_be()?;
        }
        if version >= 13 {
            out.error_code = r.i16_be()?;
        }
        out.tagged_fields = r.tags_f(flex)?;
        r.finish()?;
        check_response_topics(&out.topics, version)?;
        Ok(out)
    }

    fn encode(&self, version: i16) -> Result<Vec<u8>, Error> {
        check_version(api_key::METADATA, version).map_err(|_| Error::Unwritable)?;
        check_response_topics(bounded(&self.topics)?, version).map_err(|_| Error::Unwritable)?;
        let flex = version >= 9;
        let mut w = Writer::new();
        if version >= 3 {
            w.i32(self.throttle_time_ms);
        }
        let brokers = bounded(&self.brokers)?;
        w.arr_f(flex, Some(brokers.len()));
        for b in brokers {
            w.i32(b.node_id);
            w.str_f(flex, &b.host);
            w.i32(b.port);
            if version >= 1 {
                w.nstr_f(flex, b.rack.as_deref());
            }
            w.tags_f(flex, &b.tagged_fields);
        }
        if version >= 2 {
            w.nstr_f(flex, self.cluster_id.as_deref());
        }
        if version >= 1 {
            w.i32(self.controller_id);
        }
        let topics = bounded(&self.topics)?;
        w.arr_f(flex, Some(topics.len()));
        for t in topics {
            w.i16(t.error_code);
            if version >= 12 {
                w.nstr_f(flex, t.name.as_deref());
            } else {
                w.str_f(flex, t.name.as_deref().unwrap_or_default());
            }
            if version >= 10 {
                w.uuid(&t.topic_id);
            }
            if version >= 1 {
                w.bool(t.is_internal);
            }
            let partitions = bounded(&t.partitions)?;
            w.arr_f(flex, Some(partitions.len()));
            for p in partitions {
                w.i16(p.error_code);
                w.i32(p.partition_index);
                w.i32(p.leader_id);
                if version >= 7 {
                    w.i32(p.leader_epoch);
                }
                w.i32s(flex, &p.replica_nodes);
                w.i32s(flex, &p.isr_nodes);
                if version >= 5 {
                    w.i32s(flex, &p.offline_replicas);
                }
                w.tags_f(flex, &p.tagged_fields);
            }
            if version >= 8 {
                w.i32(t.topic_authorized_operations);
            }
            w.tags_f(flex, &t.tagged_fields);
        }
        if (8..=10).contains(&version) {
            w.i32(self.cluster_authorized_operations);
        }
        if version >= 13 {
            w.i16(self.error_code);
        }
        w.tags_f(flex, &self.tagged_fields);
        finish_body(w, self, version, Self::parse)
    }
}

/// A request's body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RequestBody {
    /// An ApiVersions request, versions 0 to 5.
    ApiVersions(ApiVersionsRequest),
    /// A Metadata request, versions 0 to 13.
    Metadata(MetadataRequest),
    /// Any other API or version, with its body unread.
    Other(Vec<u8>),
}

/// A whole request: the payload of one frame a client sends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The header.
    pub header: RequestHeader,
    /// The body.
    pub body: RequestBody,
}

impl Wire for Request {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a frame's payload as a request. Refuses malformed fields,
    /// incomplete input, and trailing bytes after known bodies. The header says which body
    /// follows. A body this module reads in full must use every byte, and
    /// a payload longer than [`MAX_FRAME`] is [`Error::TooLarge`].
    fn parse(payload: &[u8]) -> Result<Request, Error> {
        if payload.len() > MAX_FRAME {
            return Err(Error::TooLarge(payload.len()));
        }
        let mut r = Reader::new(payload);
        let header = RequestHeader::read(&mut r)?;
        let rest = r.rest();
        let (key, version) = (header.api_key, header.api_version);
        let body = if !has_body(key, version) {
            RequestBody::Other(rest.to_vec())
        } else if key == api_key::API_VERSIONS {
            RequestBody::ApiVersions(ApiVersionsRequest::parse(rest, version)?)
        } else {
            RequestBody::Metadata(MetadataRequest::parse(rest, version)?)
        };
        Ok(Request { header, body })
    }

    /// Appends the request payload. Refuses mismatched bodies, invalid
    /// fields or tags, excess lengths, and values a version would change
    /// or omit. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let (key, version) = (self.header.api_key, self.header.api_version);
        let body = match &self.body {
            RequestBody::ApiVersions(b) if key == api_key::API_VERSIONS => b.encode(version)?,
            RequestBody::Metadata(b) if key == api_key::METADATA => b.encode(version)?,
            RequestBody::Other(b) if !has_body(key, version) && b.len() <= MAX_FRAME => b.clone(),
            _ => return Err(Error::Unwritable),
        };
        let mut w = Writer::new();
        self.header.encode(&mut w);
        w.raw(&body);
        out.extend_from_slice(&w.finish()?);
        Ok(())
    }
}

impl Request {
    /// Wraps this request's payload in a frame. Refuses values that the
    /// header's version cannot preserve or that exceed their limits.
    pub fn to_frame(&self) -> Result<Frame, Error> {
        Ok(Frame(self.to_bytes()?))
    }
}

/// A response's body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResponseBody {
    /// An ApiVersions response, versions 0 to 5.
    ApiVersions(ApiVersionsResponse),
    /// A Metadata response, versions 0 to 13.
    Metadata(MetadataResponse),
    /// Any other API or version, with its body unread.
    Other(Vec<u8>),
}

/// A whole response: the payload of one frame a broker sends. It does not
/// say which request it answers, so reading and writing it takes the
/// request's API key and version.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    /// The header.
    pub header: ResponseHeader,
    /// The body.
    pub body: ResponseBody,
}

impl Response {
    /// Reads a frame's payload as the response to version `api_version`
    /// of `api_key`. A body this module reads in full must use every byte,
    /// and a payload longer than [`MAX_FRAME`] is [`Error::TooLarge`]. An
    /// ApiVersions response may be in version 0 whatever was asked for:
    /// see [`ApiVersionsResponse::parse`].
    pub fn parse(payload: &[u8], api_key: i16, api_version: i16) -> Result<Response, Error> {
        if payload.len() > MAX_FRAME {
            return Err(Error::TooLarge(payload.len()));
        }
        let mut r = Reader::new(payload);
        let header =
            ResponseHeader::read_version(&mut r, response_header_version(api_key, api_version))?;
        let rest = r.rest();
        let body = if !has_body(api_key, api_version) {
            ResponseBody::Other(rest.to_vec())
        } else if api_key == api_key::API_VERSIONS {
            ResponseBody::ApiVersions(ApiVersionsResponse::parse(rest, api_version)?)
        } else {
            ResponseBody::Metadata(MetadataResponse::parse(rest, api_version)?)
        };
        Ok(Response { header, body })
    }

    /// Wraps the response payload in a frame for the request's API key
    /// and version. Refuses mismatched bodies, invalid fields or tags,
    /// excess lengths, and values that version would change or omit.
    /// ApiVersions errors for unsupported versions should use version 0.
    pub fn to_frame(&self, api_key: i16, api_version: i16) -> Result<Frame, Error> {
        let body = match &self.body {
            ResponseBody::ApiVersions(b) if api_key == api_key::API_VERSIONS => {
                b.encode(api_version)?
            }
            ResponseBody::Metadata(b) if api_key == api_key::METADATA => b.encode(api_version)?,
            ResponseBody::Other(b) if !has_body(api_key, api_version) && b.len() <= MAX_FRAME => {
                b.clone()
            }
            _ => return Err(Error::Unwritable),
        };
        let mut writer = Writer::new();
        self.header
            .encode(&mut writer, response_header_version(api_key, api_version));
        writer.raw(&body);
        Ok(Frame(writer.finish()?))
    }
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

fictionet::codec_from!(Error, Trailing, |error| Error::Trailing(error.0));

