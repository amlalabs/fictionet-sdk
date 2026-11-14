//! Protocol Buffers: reading and writing the wire format, with no schema
//! and no I/O.
//!
//! Protocol Buffers (protobuf) is how gRPC, and many other systems, pack
//! structured data into bytes. A message is a list of fields. Each field
//! starts with a tag: a varint holding the field number and a wire type.
//! The wire type says how long the value is: a varint, 4 bytes, 8 bytes,
//! a length and that many bytes, or a group of fields closed by an end tag.
//! This module follows the encoding documentation at
//! <https://protobuf.dev/programming-guides/encoding/>.
//!
//! The wire format does not say what a field means. A varint may be an
//! `int32`, a `bool` or an enum, and length-delimited bytes may be a
//! string, an embedded message or a packed list. So [`Message::parse`]
//! keeps each field as it came, as a [`Field`] with a [`Value`], and world
//! code that knows the schema reads them with helpers such as
//! [`Message::int32`], [`Message::string`] and [`Message::message`]. The
//! helpers follow the encoding rules for fields that appear more than once:
//! the last scalar wins, embedded messages merge, and repeated numbers may
//! come packed or one by one.
//!
//! Nothing here reads a socket. Use [`Stream<codec::Frames<Frame>>`](fictionet::stdlib::codec::Stream)
//! for varint-delimited messages. For gRPC, use
//! [`codec::Frames<grpc::Message>`](fictionet::stdlib::codec::Frames<grpc::Message>) and parse each uncompressed
//! payload as a [`Message`]. Write replies with [`Wire::write`].
//! Messages are capped at [`MAX_MESSAGE`] bytes and [`MAX_FIELDS`] fields.
//! Groups and embedded messages nest at most [`MAX_DEPTH`] deep.
//!
//! [`Value`] implements `Drop` to release groups without recursion, including
//! hand-built trees beyond [`MAX_DEPTH`]. `Clone`, `Debug`, and equality still
//! recurse. Adding `Drop` is a source compatibility change: patterns cannot
//! move non-`Copy` fields out of a value. Match a reference to inspect fields,
//! or use [`core::mem::take`] through a mutable reference to extract bytes
//! or a group's message. [`Message::fields`] can still be moved out directly:
//!
//! ```
//! use fictionet::stdlib::protocols::protobuf::{Message, Value};
//!
//! let mut message = Message::new();
//! message.push_uint64(1, 7);
//! let mut value = Value::Group(message);
//! let Value::Group(group) = &mut value else { unreachable!() };
//! let owned = core::mem::take(group);
//! assert_eq!(owned.uint64(1), Some(7));
//! assert!(group.fields.is_empty());
//! ```
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire, finish, pump};
//! use fictionet::stdlib::protocols::protobuf::{Frame, Message};
//!
//! // A delimited request carrying `{ name: "tank-3", level: 150 }`, where
//! // name is field 1 (a string) and level is field 2 (an int32).
//! let mut stream = Stream::new(Frames::<Frame>::new());
//! let bytes = [11, 0x0a, 6, b't', b'a', b'n', b'k', b'-', b'3', 0x10, 0x96, 0x01];
//! let mut frames = Vec::new();
//! pump(&mut stream, &bytes, |frame| frames.push(frame)).unwrap();
//! finish(&mut stream, |frame| frames.push(frame)).unwrap();
//! let frame = frames.pop().unwrap();
//! let request = Message::parse(&frame.data).unwrap();
//! assert_eq!(request.string(1), Ok(Some("tank-3")));
//! assert_eq!(request.int32(2), Some(150));
//!
//! // The reply: `{ ok: true, readings: [3, 270] }`, with readings packed.
//! let mut reply = Message::new();
//! reply.push_bool(1, true);
//! reply.push_packed_varints(2, &[3, 270]);
//! let data = reply.to_bytes().unwrap();
//! assert_eq!(data, [0x08, 0x01, 0x12, 0x03, 0x03, 0x8e, 0x02]);
//! let bytes = Frame { data }.to_bytes().unwrap();
//! assert_eq!(bytes[0], 7);
//! ```

extern crate alloc;

use alloc::vec::Vec;
use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::codec::leb128;

/// The largest message, in bytes, that this module reads or writes. It is
/// the default limit on a received message in gRPC (4 MiB).
pub const MAX_MESSAGE: usize = 4 * 1024 * 1024;
/// The most fields one message may hold, counting the fields inside its
/// groups.
pub const MAX_FIELDS: usize = 65_536;
/// How deep groups and embedded messages may nest. It matches the default
/// recursion limit of the protobuf libraries. [`Message::parse_at`],
/// [`Message::message_at`] and [`Message::repeated_messages_at`] take the
/// depth reached so far, so a walk through embedded messages stops here.
pub const MAX_DEPTH: usize = 100;
/// The largest field number: 2^29 - 1.
pub const MAX_FIELD_NUMBER: u32 = (1 << 29) - 1;
/// The longest varint, in bytes. Ten bytes hold 64 bits.
pub const MAX_VARINT_LEN: usize = 10;
/// The wire types a tag can carry.
pub mod wire_type {
    /// A varint: `int32`, `int64`, `uint32`, `uint64`, `sint32`, `sint64`,
    /// `bool` and enums.
    pub const VARINT: u8 = 0;
    /// Eight bytes: `fixed64`, `sfixed64` and `double`.
    pub const I64: u8 = 1;
    /// A varint length, then that many bytes: strings, bytes, embedded
    /// messages and packed repeated fields.
    pub const LEN: u8 = 2;
    /// The start of a group, which the protobuf encoding marks as deprecated.
    pub const SGROUP: u8 = 3;
    /// The end of a group, which the protobuf encoding marks as deprecated.
    pub const EGROUP: u8 = 4;
    /// Four bytes: `fixed32`, `sfixed32` and `float`.
    pub const I32: u8 = 5;
}

/// Why bytes are not a protobuf message, a frame, or the value asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes ended inside a field, a length ran past the end, or a
    /// packed body ended inside a value.
    Truncated,
    /// A varint ran past 10 bytes or past 64 bits.
    VarintOverflow,
    /// A tag held field number 0 or one above [`MAX_FIELD_NUMBER`].
    FieldNumber(u64),
    /// A tag held wire type 6 or 7, which do not exist.
    WireType(u8),
    /// An end-group tag with this field number came with no group of that
    /// number open.
    EndGroup(u32),
    /// The bytes ended while the group with this field number was open.
    UnclosedGroup(u32),
    /// A message or frame was longer than [`MAX_MESSAGE`].
    TooLong,
    /// A message held more than [`MAX_FIELDS`] fields.
    TooManyFields,
    /// Groups nested deeper than [`MAX_DEPTH`].
    TooDeep,
    /// A string field was not UTF-8.
    Utf8,
    /// Bytes followed an exact varint or frame.
    Trailing {
        /// Bytes after the complete value.
        remaining: usize,
    },
}

fictionet::error_display!(Error, f, {
    Error::Truncated => write!(f, "protobuf: the bytes end inside a field"),
    Error::VarintOverflow => write!(f, "protobuf: a varint is longer than 64 bits"),
    Error::FieldNumber(n) => write!(f, "protobuf: field number {n} is out of range"),
    Error::WireType(t) => write!(f, "protobuf: wire type {t} does not exist"),
    Error::EndGroup(n) => write!(f, "protobuf: end of group {n}, which is not open"),
    Error::UnclosedGroup(n) => write!(f, "protobuf: group {n} is never closed"),
    Error::TooLong => write!(f, "protobuf: longer than {MAX_MESSAGE} bytes"),
    Error::TooManyFields => write!(f, "protobuf: more than {MAX_FIELDS} fields"),
    Error::TooDeep => write!(f, "protobuf: groups nest deeper than {MAX_DEPTH}"),
    Error::Utf8 => write!(f, "protobuf: a string is not UTF-8"),
    Error::Trailing { remaining } => {
        write!(f, "protobuf: trailing bytes after the value: {remaining}")
    }
});

/// Reads the varint at the start of `b`. It returns the value and how many
/// bytes it took. Varints may carry extra zero groups (an overlong
/// encoding), and those are read like any other.
pub fn decode_varint(b: &[u8]) -> Result<(u64, usize), Error> {
    let mut bytes = b.iter().copied();
    let value = leb128::decode_with(
        || bytes.next().ok_or(Error::Truncated),
        MAX_VARINT_LEN,
        u64::MAX,
        Error::VarintOverflow,
    )?;
    Ok((value, b.len() - bytes.len()))
}

/// Appends `v` to `out` as a varint, in the shortest form.
fn encode_varint(v: u64, out: &mut Vec<u8>) {
    leb128::encode_with(v, |b| out.push(b));
}

/// One unsigned base-128 integer, with no trailing bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Varint(
    /// The integer value.
    pub u64,
);

impl Wire for Varint {
    type ParseError = Error;
    type WriteError = core::convert::Infallible;

    /// Reads one varint, including overlong zero groups. Refuses truncated
    /// input, values beyond 64 bits, and trailing bytes.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        let (value, used) = decode_varint(input)?;
        if used != input.len() {
            return Err(Error::Trailing {
                remaining: input.len().saturating_sub(used),
            });
        }
        Ok(Self(value))
    }

    /// Appends the shortest encoding. Every `u64` is writable; no value is refused.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Self::WriteError> {
        encode_varint(self.0, out);
        Ok(())
    }
}

pub use fictionet::stdlib::codec::leb128::{
    zigzag_decode32, zigzag_decode64, zigzag_encode32, zigzag_encode64,
};

/// One field's value, as the wire type carries it.
/// Dropping a value uses an explicit work list, even beyond [`MAX_DEPTH`].
/// Take owned fields through a mutable reference with [`core::mem::take`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// Wire type 0.
    Varint(u64),
    /// Wire type 1: eight bytes, little-endian.
    Fixed64(u64),
    /// Wire type 2: the bytes after the length.
    Bytes(Vec<u8>),
    /// Wire types 3 and 4: the fields between the start and end tags.
    Group(Message),
    /// Wire type 5: four bytes, little-endian.
    Fixed32(u32),
}

impl Drop for Value {
    fn drop(&mut self) {
        // Detach groups before dropping their parent. Scalars drop in
        // place, so a group of scalars needs no work list allocation.
        fn detach(value: &mut Value, pending: &mut Vec<Value>) {
            if let Value::Group(group) = value {
                pending.extend(
                    group
                        .fields
                        .drain(..)
                        .map(|f| f.value)
                        .filter(|v| matches!(v, Value::Group(_))),
                );
            }
        }
        let mut pending = Vec::new();
        detach(self, &mut pending);
        while let Some(mut value) = pending.pop() {
            detach(&mut value, &mut pending);
        }
    }
}

impl Value {
    /// The wire type this value is written with. A group's start tag has
    /// [`wire_type::SGROUP`].
    pub fn wire_type(&self) -> u8 {
        match self {
            Value::Varint(_) => wire_type::VARINT,
            Value::Fixed64(_) => wire_type::I64,
            Value::Bytes(_) => wire_type::LEN,
            Value::Group(_) => wire_type::SGROUP,
            Value::Fixed32(_) => wire_type::I32,
        }
    }
}

/// One field: its number and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    /// The field number, from 1 to [`MAX_FIELD_NUMBER`].
    pub number: u32,
    /// The value.
    pub value: Value,
}

/// A message: its fields in the order they came. The same number may
/// appear more than once.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Message {
    /// The fields, in order.
    pub fields: Vec<Field>,
}

impl Message {
    /// A message with no fields.
    pub fn new() -> Message {
        Message::default()
    }

    /// Reads a message that sits `depth` levels inside others, so that
    /// groups inside it count toward [`MAX_DEPTH`] from there. A world that
    /// walks embedded messages by hand passes the depth it has reached.
    pub fn parse_at(b: &[u8], depth: usize) -> Result<Message, Error> {
        if b.len() > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
        if depth > MAX_DEPTH {
            return Err(Error::TooDeep);
        }
        let mut pos = 0;
        let mut count = 0;
        parse_fields(b, &mut pos, depth, None, &mut count)
    }

    /// Every value with field number `number`, in order.
    pub fn all(&self, number: u32) -> impl DoubleEndedIterator<Item = &Value> {
        self.fields
            .iter()
            .filter(move |f| f.number == number)
            .map(|f| &f.value)
    }

    /// The last value with field number `number`. For a scalar field the
    /// last one wins.
    pub fn last(&self, number: u32) -> Option<&Value> {
        self.fields
            .iter()
            .rev()
            .find(|f| f.number == number)
            .map(|f| &f.value)
    }

    /// The last varint with field number `number`, as a `uint64`. Values
    /// of other wire types are skipped.
    pub fn uint64(&self, number: u32) -> Option<u64> {
        self.all(number).rev().find_map(|v| match v {
            Value::Varint(x) => Some(*x),
            _ => None,
        })
    }

    /// The field as an `int64`.
    pub fn int64(&self, number: u32) -> Option<i64> {
        self.uint64(number).map(|v| v as i64)
    }

    /// The field as a `uint32`: the low 32 bits of the varint.
    pub fn uint32(&self, number: u32) -> Option<u32> {
        self.uint64(number).map(|v| v as u32)
    }

    /// The field as an `int32` or an enum: the low 32 bits of the varint.
    pub fn int32(&self, number: u32) -> Option<i32> {
        self.uint64(number).map(|v| v as u32 as i32)
    }

    /// The field as a `sint32`, zigzag-encoded.
    pub fn sint32(&self, number: u32) -> Option<i32> {
        self.uint64(number).map(|v| zigzag_decode32(v as u32))
    }

    /// The field as a `sint64`, zigzag-encoded.
    pub fn sint64(&self, number: u32) -> Option<i64> {
        self.uint64(number).map(zigzag_decode64)
    }

    /// The field as a `bool`: any varint but 0 is true.
    pub fn bool(&self, number: u32) -> Option<bool> {
        self.uint64(number).map(|v| v != 0)
    }

    /// The last four-byte value with field number `number`, as a `fixed32`.
    pub fn fixed32(&self, number: u32) -> Option<u32> {
        self.all(number).rev().find_map(|v| match v {
            Value::Fixed32(x) => Some(*x),
            _ => None,
        })
    }

    /// The field as a `sfixed32`.
    pub fn sfixed32(&self, number: u32) -> Option<i32> {
        self.fixed32(number).map(|v| v as i32)
    }

    /// The field as a `float`.
    pub fn float(&self, number: u32) -> Option<f32> {
        self.fixed32(number).map(f32::from_bits)
    }

    /// The last eight-byte value with field number `number`, as a
    /// `fixed64`.
    pub fn fixed64(&self, number: u32) -> Option<u64> {
        self.all(number).rev().find_map(|v| match v {
            Value::Fixed64(x) => Some(*x),
            _ => None,
        })
    }

    /// The field as a `sfixed64`.
    pub fn sfixed64(&self, number: u32) -> Option<i64> {
        self.fixed64(number).map(|v| v as i64)
    }

    /// The field as a `double`.
    pub fn double(&self, number: u32) -> Option<f64> {
        self.fixed64(number).map(f64::from_bits)
    }

    /// The last length-delimited value with field number `number`, as
    /// `bytes`.
    pub fn bytes(&self, number: u32) -> Option<&[u8]> {
        self.all(number).rev().find_map(|v| match v {
            Value::Bytes(b) => Some(&b[..]),
            _ => None,
        })
    }

    /// The field as a `string`: the last occurrence wins. It fails if the
    /// bytes of any occurrence are not UTF-8, as protobuf parsers reject a
    /// message with a bad string even when a later one replaces it.
    pub fn string(&self, number: u32) -> Result<Option<&str>, Error> {
        let mut last = None;
        for v in self.all(number) {
            if let Value::Bytes(b) = v {
                last = Some(core::str::from_utf8(b).map_err(|_| Error::Utf8)?);
            }
        }
        Ok(last)
    }

    /// The field as an embedded message. When the field appears more than
    /// once, the copies merge, as the encoding rules say: each copy must
    /// be a whole message on its own, and the merged message holds their
    /// fields in order. For a `repeated` message field, use
    /// [`Message::repeated_messages`] instead. The message read sits one
    /// level below `self`; a world that walks a recursive schema uses
    /// [`Message::message_at`], so that the walk stops at [`MAX_DEPTH`].
    pub fn message(&self, number: u32) -> Result<Option<Message>, Error> {
        self.message_at(number, 0)
    }

    /// Like [`Message::message`], for a message `self` that sits `depth`
    /// levels inside others. The message read sits at `depth + 1`, and
    /// groups inside it count toward [`MAX_DEPTH`] from there. It fails
    /// with [`Error::TooDeep`] if the field is present and `depth + 1` is
    /// above [`MAX_DEPTH`].
    pub fn message_at(&self, number: u32, depth: usize) -> Result<Option<Message>, Error> {
        // The merged message must fit in one, as its bytes joined would.
        let len = self
            .all(number)
            .map(|v| if let Value::Bytes(b) = v { b.len() } else { 0 })
            .fold(0, usize::saturating_add);
        if len > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
        let mut merged: Option<Message> = None;
        let mut count = 0;
        for v in self.all(number) {
            if let Value::Bytes(b) = v {
                let m = parse_entry(b, depth, &mut count)?;
                merged
                    .get_or_insert_with(Message::new)
                    .fields
                    .extend(m.fields);
            }
        }
        Ok(merged)
    }

    /// Every entry of a `repeated` embedded message field, each read as its
    /// own message, in order. It fails if any entry is not a message, or if
    /// the entries hold more than [`MAX_FIELDS`] fields between them,
    /// counting the fields inside their groups.
    pub fn repeated_messages(&self, number: u32) -> Result<Vec<Message>, Error> {
        self.repeated_messages_at(number, 0)
    }

    /// Like [`Message::repeated_messages`], for a message `self` that sits
    /// `depth` levels inside others, as with [`Message::message_at`].
    pub fn repeated_messages_at(&self, number: u32, depth: usize) -> Result<Vec<Message>, Error> {
        let mut out = Vec::new();
        let mut count = 0;
        for v in self.all(number) {
            if let Value::Bytes(b) = v {
                out.push(parse_entry(b, depth, &mut count)?);
            }
        }
        Ok(out)
    }

    /// Every entry of a `repeated` string field, in order. It fails if any
    /// entry is not UTF-8.
    pub fn repeated_strings(&self, number: u32) -> Result<Vec<&str>, Error> {
        let mut out = Vec::new();
        for v in self.all(number) {
            if let Value::Bytes(b) = v {
                out.push(core::str::from_utf8(b).map_err(|_| Error::Utf8)?);
            }
        }
        Ok(out)
    }

    /// The field as a singular group. Groups follow the rules of embedded
    /// messages, so when the field appears more than once the copies merge:
    /// the result holds their fields in order. For a `repeated` group
    /// field, read each occurrence from [`Message::all`].
    pub fn group(&self, number: u32) -> Option<Message> {
        let mut merged: Option<Message> = None;
        for v in self.all(number) {
            if let Value::Group(g) = v {
                merged
                    .get_or_insert_with(Message::new)
                    .fields
                    .extend(g.fields.iter().cloned());
            }
        }
        merged
    }

    /// Every number in a repeated varint field, whether it came packed,
    /// one by one, or both. Parsers must accept either form.
    pub fn repeated_varints(&self, number: u32) -> Result<Vec<u64>, Error> {
        let mut out = Vec::new();
        for v in self.all(number) {
            match v {
                Value::Varint(x) => out.push(*x),
                Value::Bytes(b) => {
                    let mut rest = &b[..];
                    while !rest.is_empty() {
                        let (x, n) = decode_varint(rest)?;
                        out.push(x);
                        rest = &rest[n..];
                    }
                }
                _ => {}
            }
        }
        Ok(out)
    }

    /// Every number in a repeated four-byte field, packed or not.
    pub fn repeated_fixed32(&self, number: u32) -> Result<Vec<u32>, Error> {
        let mut out = Vec::new();
        for v in self.all(number) {
            match v {
                Value::Fixed32(x) => out.push(*x),
                Value::Bytes(b) => {
                    if b.len() % 4 != 0 {
                        return Err(Error::Truncated);
                    }
                    out.extend(
                        b.as_chunks::<4>()
                            .0
                            .iter()
                            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])),
                    );
                }
                _ => {}
            }
        }
        Ok(out)
    }

    /// Every number in a repeated eight-byte field, packed or not.
    pub fn repeated_fixed64(&self, number: u32) -> Result<Vec<u64>, Error> {
        let mut out = Vec::new();
        for v in self.all(number) {
            match v {
                Value::Fixed64(x) => out.push(*x),
                Value::Bytes(b) => {
                    if b.len() % 8 != 0 {
                        return Err(Error::Truncated);
                    }
                    out.extend(b.as_chunks::<8>().0.iter().map(|c| {
                        let mut a = [0u8; 8];
                        a.copy_from_slice(c);
                        u64::from_le_bytes(a)
                    }));
                }
                _ => {}
            }
        }
        Ok(out)
    }

    /// Adds a field.
    pub fn push(&mut self, number: u32, value: Value) {
        self.fields.push(Field { number, value });
    }

    /// Adds a `uint64` field.
    pub fn push_uint64(&mut self, number: u32, v: u64) {
        self.push(number, Value::Varint(v));
    }

    /// Adds an `int64` field.
    pub fn push_int64(&mut self, number: u32, v: i64) {
        self.push(number, Value::Varint(v as u64));
    }

    /// Adds a `uint32` field.
    pub fn push_uint32(&mut self, number: u32, v: u32) {
        self.push(number, Value::Varint(u64::from(v)));
    }

    /// Adds an `int32` or enum field. A negative value takes ten bytes, as
    /// the encoding rules say.
    pub fn push_int32(&mut self, number: u32, v: i32) {
        self.push(number, Value::Varint(i64::from(v) as u64));
    }

    /// Adds a `sint32` field.
    pub fn push_sint32(&mut self, number: u32, v: i32) {
        self.push(number, Value::Varint(u64::from(zigzag_encode32(v))));
    }

    /// Adds a `sint64` field.
    pub fn push_sint64(&mut self, number: u32, v: i64) {
        self.push(number, Value::Varint(zigzag_encode64(v)));
    }

    /// Adds a `bool` field.
    pub fn push_bool(&mut self, number: u32, v: bool) {
        self.push(number, Value::Varint(u64::from(v)));
    }

    /// Adds a `fixed32` field.
    pub fn push_fixed32(&mut self, number: u32, v: u32) {
        self.push(number, Value::Fixed32(v));
    }

    /// Adds a `sfixed32` field.
    pub fn push_sfixed32(&mut self, number: u32, v: i32) {
        self.push(number, Value::Fixed32(v as u32));
    }

    /// Adds a `float` field.
    pub fn push_float(&mut self, number: u32, v: f32) {
        self.push(number, Value::Fixed32(v.to_bits()));
    }

    /// Adds a `fixed64` field.
    pub fn push_fixed64(&mut self, number: u32, v: u64) {
        self.push(number, Value::Fixed64(v));
    }

    /// Adds a `sfixed64` field.
    pub fn push_sfixed64(&mut self, number: u32, v: i64) {
        self.push(number, Value::Fixed64(v as u64));
    }

    /// Adds a `double` field.
    pub fn push_double(&mut self, number: u32, v: f64) {
        self.push(number, Value::Fixed64(v.to_bits()));
    }

    /// Adds a `bytes` field.
    pub fn push_bytes(&mut self, number: u32, v: &[u8]) {
        self.push(number, Value::Bytes(v.to_vec()));
    }

    /// Adds a `string` field.
    pub fn push_string(&mut self, number: u32, v: &str) {
        self.push_bytes(number, v.as_bytes());
    }

    /// Adds an embedded message. It fails if `m` cannot be written.
    pub fn push_message(&mut self, number: u32, m: &Message) -> Result<(), Error> {
        let b = m.to_bytes()?;
        self.push(number, Value::Bytes(b));
        Ok(())
    }

    /// Adds a group.
    pub fn push_group(&mut self, number: u32, m: Message) {
        self.push(number, Value::Group(m));
    }

    /// Adds a packed repeated varint field. Nothing is added for an empty
    /// list, as protobuf writers do.
    pub fn push_packed_varints(&mut self, number: u32, vs: &[u64]) {
        if vs.is_empty() {
            return;
        }
        let mut b = Vec::new();
        for &v in vs {
            encode_varint(v, &mut b);
        }
        self.push(number, Value::Bytes(b));
    }

    /// Adds a packed repeated four-byte field.
    pub fn push_packed_fixed32(&mut self, number: u32, vs: &[u32]) {
        if !vs.is_empty() {
            self.push(
                number,
                Value::Bytes(vs.iter().flat_map(|v| v.to_le_bytes()).collect()),
            );
        }
    }

    /// Adds a packed repeated eight-byte field.
    pub fn push_packed_fixed64(&mut self, number: u32, vs: &[u64]) {
        if !vs.is_empty() {
            self.push(
                number,
                Value::Bytes(vs.iter().flat_map(|v| v.to_le_bytes()).collect()),
            );
        }
    }
}

/// Reads one occurrence of an embedded message field of a message at
/// `depth`, adding its fields, group members included, to `count`.
fn parse_entry(b: &[u8], depth: usize, count: &mut usize) -> Result<Message, Error> {
    let depth = depth
        .checked_add(1)
        .filter(|&d| d <= MAX_DEPTH)
        .ok_or(Error::TooDeep)?;
    if b.len() > MAX_MESSAGE {
        return Err(Error::TooLong);
    }
    let mut pos = 0;
    parse_fields(b, &mut pos, depth, None, count)
}

/// Reads fields from `b[*pos..]` until the end, or until the end tag of
/// `group`. The depth check before each group bounds the recursion.
fn parse_fields(
    b: &[u8],
    pos: &mut usize,
    depth: usize,
    group: Option<u32>,
    count: &mut usize,
) -> Result<Message, Error> {
    let mut m = Message::new();
    loop {
        let Some(rest) = b.get(*pos..).filter(|r| !r.is_empty()) else {
            return match group {
                Some(n) => Err(Error::UnclosedGroup(n)),
                None => Ok(m),
            };
        };
        let (key, n) = decode_varint(rest)?;
        *pos += n;
        let number = key >> 3;
        if number == 0 || number > u64::from(MAX_FIELD_NUMBER) {
            return Err(Error::FieldNumber(number));
        }
        let number = number as u32;
        let wire = (key & 7) as u8;
        let rest = &b[*pos..];
        let value = match wire {
            wire_type::VARINT => {
                let (v, n) = decode_varint(rest)?;
                *pos += n;
                Value::Varint(v)
            }
            wire_type::I64 => {
                let a: [u8; 8] = rest
                    .get(..8)
                    .ok_or(Error::Truncated)?
                    .try_into()
                    .map_err(|_| Error::Truncated)?;
                *pos += 8;
                Value::Fixed64(u64::from_le_bytes(a))
            }
            wire_type::LEN => {
                let (len, n) = decode_varint(rest)?;
                let body = usize::try_from(len)
                    .ok()
                    .and_then(|len| rest.get(n..)?.get(..len))
                    .ok_or(Error::Truncated)?;
                *pos += n + body.len();
                Value::Bytes(body.to_vec())
            }
            wire_type::SGROUP => {
                if depth >= MAX_DEPTH {
                    return Err(Error::TooDeep);
                }
                // Count the group before its members, as the writer does.
                *count += 1;
                if *count > MAX_FIELDS {
                    return Err(Error::TooManyFields);
                }
                let inner = parse_fields(b, pos, depth + 1, Some(number), count)?;
                m.fields.push(Field {
                    number,
                    value: Value::Group(inner),
                });
                continue;
            }
            wire_type::EGROUP => {
                if group == Some(number) {
                    return Ok(m);
                }
                return Err(Error::EndGroup(number));
            }
            wire_type::I32 => {
                let a: [u8; 4] = rest
                    .get(..4)
                    .ok_or(Error::Truncated)?
                    .try_into()
                    .map_err(|_| Error::Truncated)?;
                *pos += 4;
                Value::Fixed32(u32::from_le_bytes(a))
            }
            other => return Err(Error::WireType(other)),
        };
        *count += 1;
        if *count > MAX_FIELDS {
            return Err(Error::TooManyFields);
        }
        m.fields.push(Field { number, value });
    }
}

/// Appends the fields of `m` to `out`, checking every limit the parser
/// checks. The depth check before each group bounds the recursion.
fn write_fields(
    m: &Message,
    depth: usize,
    out: &mut Vec<u8>,
    count: &mut usize,
) -> Result<(), Error> {
    for f in &m.fields {
        if f.number == 0 || f.number > MAX_FIELD_NUMBER {
            return Err(Error::FieldNumber(u64::from(f.number)));
        }
        *count += 1;
        if *count > MAX_FIELDS {
            return Err(Error::TooManyFields);
        }
        let tag = |wire: u8| (u64::from(f.number) << 3) | u64::from(wire);
        encode_varint(tag(f.value.wire_type()), out);
        match &f.value {
            Value::Varint(v) => encode_varint(*v, out),
            Value::Fixed64(v) => out.extend_from_slice(&v.to_le_bytes()),
            Value::Fixed32(v) => out.extend_from_slice(&v.to_le_bytes()),
            Value::Bytes(b) => {
                // Check before copying, so a huge value is never copied.
                if out.len().saturating_add(b.len()) > MAX_MESSAGE {
                    return Err(Error::TooLong);
                }
                encode_varint(b.len() as u64, out);
                out.extend_from_slice(b);
            }
            Value::Group(g) => {
                if depth >= MAX_DEPTH {
                    return Err(Error::TooDeep);
                }
                write_fields(g, depth + 1, out, count)?;
                encode_varint(tag(wire_type::EGROUP), out);
            }
        }
        if out.len() > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
    }
    Ok(())
}

/// One varint-delimited message, still as bytes.
/// For gRPC framing use [`grpc::Message`](fictionet::stdlib::protocols::grpc::Message).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The message bytes, bounded by [`MAX_MESSAGE`] on read and write.
    pub data: Vec<u8>,
}

impl Frame {
    /// Wraps a message for a delimited stream. Refuses messages that cannot
    /// be written under the field, size, or nesting limits.
    pub fn from_message(message: &Message) -> Result<Self, Error> {
        Ok(Self {
            data: message.to_bytes()?,
        })
    }
}

fn parse_frame(input: &[u8]) -> Result<Option<(Frame, usize)>, Error> {
    let (length, start) = match decode_varint(input) {
        Ok(header) => header,
        Err(Error::Truncated) => return Ok(None),
        Err(error) => return Err(error),
    };
    let length = usize::try_from(length)
        .ok()
        .filter(|n| *n <= MAX_MESSAGE)
        .ok_or(Error::TooLong)?;
    let end = start.checked_add(length).ok_or(Error::TooLong)?;
    Ok(input.get(start..end).map(|data| {
        (
            Frame {
                data: data.to_vec(),
            },
            end,
        )
    }))
}

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one varint-delimited frame. Refuses incomplete input,
    /// overflowing varints, bodies over [`MAX_MESSAGE`], and trailing bytes.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        match parse_frame(input)? {
            Some((frame, used)) if used == input.len() => Ok(frame),
            Some((_, used)) => Err(Error::Trailing {
                remaining: input.len().saturating_sub(used),
            }),
            None => Err(Error::Truncated),
        }
    }

    /// Appends a varint length and the body. Refuses bodies over
    /// [`MAX_MESSAGE`] before changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.data.len() > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
        encode_varint(self.data.len() as u64, out);
        out.extend_from_slice(&self.data);
        Ok(())
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a whole message. Refuses incomplete fields, invalid tags,
    /// mismatched groups, overflowing varints, and size, count, or depth
    /// limit violations. Every byte must belong to a field.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        Self::parse_at(input, 0)
    }

    /// Appends the fields in order. Refuses invalid field numbers and
    /// messages beyond [`MAX_MESSAGE`], [`MAX_FIELDS`], or [`MAX_DEPTH`].
    /// On error, `out` is unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let mut bytes = Vec::new();
        write_fields(self, 0, &mut bytes, &mut 0)?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads varint-delimited frames without retaining input bytes.
    ///
    /// Malformed lengths and bodies over [`MAX_MESSAGE`] end the stream.
    /// Incomplete frames return [`fictionet::stdlib::codec::Step::Need`], including at EOF.
    /// Map items through [`Message::parse`] to handle payload errors per item.
    /// Drive this decoder with [`Stream<codec::Frames<Frame>>`](fictionet::stdlib::codec::Stream).
    ///
    /// ```
    /// use fictionet::stdlib::codec::{Frames, Stream, finish, pump};
    /// use fictionet::stdlib::protocols::protobuf::Frame;
    ///
    /// let mut stream = Stream::new(Frames::<Frame>::new());
    /// let mut frames = Vec::new();
    /// pump(&mut stream, &[2, 0x08], |frame| frames.push(frame))?;
    /// pump(&mut stream, &[1], |frame| frames.push(frame))?;
    /// finish(&mut stream, |frame| frames.push(frame))?;
    /// assert_eq!(frames, vec![Frame { data: vec![0x08, 1] }]);
    /// # Ok::<(), fictionet::stdlib::codec::Fail<fictionet::stdlib::protocols::protobuf::Error>>(())
    /// ```
    Frame => (Frame, Error, ());
    name = "Protobuf";
    default {}
    capacity(_limit) { MAX_VARINT_LEN.saturating_add(MAX_MESSAGE) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        _limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        parse_frame(input)
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Message, Value};

    /// Counts fields including group members.
    pub fn total_fields(m: &Message) -> usize {
        m.fields
            .iter()
            .map(|f| {
                1 + if let Value::Group(g) = &f.value {
                    total_fields(g)
                } else {
                    0
                }
            })
            .sum()
    }
}

