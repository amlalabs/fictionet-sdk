//! Runtime schemas and messages for FIX Simple Binary Encoding 1.0.
//!
//! This implementation uses the public FIX Trading Community
//! [1.0 standard sources](https://github.com/FIXTradingCommunity/fix-simple-binary-encoding/tree/master/v1-0-STANDARD/doc):
//! section 2 (Field Encoding), section 3 (Message Structure), section 4
//! (Message Schema), and section 5 (Schema Extension Mechanism). No private
//! schemas or licensed documents are needed.
//!
//! [`Schema::parse`] reads a bounded XML subset with
//! [`stdlib::protocols::xml`](fictionet::stdlib::protocols::xml), including
//! namespaces, comments, an XML declaration, and character references.
//! Namespaces and whitespace follow the XML module's validation and
//! normalization. DTDs, entity declarations, processing instructions other than
//! the initial XML declaration, CDATA, and external includes are refused.
//! Metadata such as descriptions and semantic types does not drive application
//! validation. Character arrays and variable data remain bytes; character
//! encoding and FIX business semantics belong to the caller.
//!
//! [`Schema::decode`] reads one exact message. [`Messages`] reads a sequence
//! of header-prefixed messages (section 3.1). It caches a schema walk rather
//! than reparsing an incomplete tree. Larger fixed blocks are skipped
//! (section 5.3). Unknown templates and enum values are refused. Undeclared
//! set bits are refused under section 2.12's rule to clear unassigned bits.
//! Mismatched `numGroups` and `numVarDataFields` counts are refused, unlike
//! section 5's "Number of repeating groups and variable data" extension
//! mechanism. Load the newer schema for those extensions.
//! Without counts, the sender must keep the known group and data layout.
//! Float ranges default to finite values and exclude infinities (section 2.6).
//!
//! [`MessageWire`] supplies the static schema context required by [`Wire`].
//! A runtime caller can use [`Schema::write`] directly. Both writers validate
//! every value and leave the destination unchanged on error. Constants are
//! present in the value tree but occupy no wire bytes. Fields introduced
//! after the acting version become [`Value::Absent`] (section 5.4).
//!
//! See the [differential-testing comparison] for the intentional differences
//! from generated SBE readers: older acting versions and unknown enums.
//!
//! [differential-testing comparison]: https://github.com/amlalabs/fictionet-sdk/blob/main/docs/codegen.md#guarantees-and-checks

use fictionet::stdlib::codec::{Decode, Step, Wire, Work};
use fictionet::stdlib::protocols::xml;
use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;

/// Maximum UTF-8 XML input size in bytes.
pub const MAX_XML_BYTES: usize = 1024 * 1024;
/// Maximum nesting of XML elements.
pub const MAX_XML_DEPTH: usize = 32;
/// Maximum number of XML elements, including metadata elements.
pub const MAX_XML_ELEMENTS: usize = 16_384;
/// Maximum attributes on one XML element.
pub const MAX_XML_ATTRIBUTES: usize = 32;
/// Maximum bytes in an XML name or an SBE symbolic name.
pub const MAX_NAME_BYTES: usize = 128;
/// Maximum nesting of composite references and repeating groups.
pub const MAX_NESTING: usize = 24;
/// Maximum encoded message size, including the schema-defined header.
pub const MAX_MESSAGE_BYTES: usize = 1024 * 1024;
/// Maximum elements in a primitive array or entries in one group.
pub const MAX_ARRAY_LENGTH: usize = 65_536;
/// Maximum values, named members, and group entries visited in one message.
/// Also bounds the block work of one message, including empty groups.
pub const MAX_VALUES: usize = 65_536;
/// Maximum total byte and name storage in one decoded value tree.
pub const MAX_VALUE_BYTES: usize = 4 * 1024 * 1024;
/// Maximum compiled type and block definitions, including inline types.
pub const MAX_SCHEMA_NODES: usize = MAX_XML_ELEMENTS + 16;
/// Maximum version and length entries read while compiling the minimum
/// block lengths of every acting version.
pub const MAX_LAYOUT_ENTRIES: usize = 1 << 18;

/// A schema, wire, or value validation failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// An implementation limit was exceeded. The string names the limit.
    Limit(&'static str),
    /// XML syntax or an unsupported XML construct at this byte offset.
    Xml(usize),
    /// A schema violates an encoding or layout rule from sections 2 through 5.
    Schema(&'static str),
    /// A complete message was required, but bytes were missing.
    Truncated,
    /// Bytes followed the end of the message.
    Trailing,
    /// The header names another schema or an unknown template.
    Header,
    /// A block cannot hold the fields present in the acting version.
    BlockLength,
    /// A group or data count does not match the known schema layout.
    Layout,
    /// A scalar, enum, set, or constant violates its encoding.
    Value,
    /// A tree has missing, extra, reordered, or incorrectly typed members.
    Tree,
}

fictionet::error_display!(Error, f, {
    Self::Limit(name) => write!(f, "SBE limit exceeded: {name}"),
    Self::Xml(at) => write!(f, "unsupported or malformed XML at byte {at}"),
    Self::Schema(reason) => write!(f, "invalid SBE schema: {reason}"),
    Self::Truncated => f.write_str("truncated SBE message"),
    Self::Trailing => f.write_str("bytes after SBE message"),
    Self::Header => f.write_str("unknown SBE schema or template"),
    Self::BlockLength => f.write_str("short SBE fixed block"),
    Self::Layout => f.write_str("unknown SBE variable layout"),
    Self::Value => f.write_str("invalid SBE field value"),
    Self::Tree => f.write_str("SBE value tree does not match schema"),
});

/// Schema-wide byte order (sections 2.3 and 4.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteOrder {
    /// Least significant byte first. The XML default.
    LittleEndian,
    /// Most significant byte first.
    BigEndian,
}

/// Field presence (section 2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Presence {
    /// A non-null value is transmitted.
    Required,
    /// A value or its null sentinel is transmitted.
    Optional,
    /// The schema supplies the value; no bytes are transmitted.
    Constant,
}

/// Primitive encodings from sections 2.3, 2.5, and 2.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primitive {
    /// One US-ASCII character.
    Char,
    /// Signed 8-bit integer.
    Int8,
    /// Signed 16-bit integer.
    Int16,
    /// Signed 32-bit integer.
    Int32,
    /// Signed 64-bit integer.
    Int64,
    /// Unsigned 8-bit integer.
    Uint8,
    /// Unsigned 16-bit integer.
    Uint16,
    /// Unsigned 32-bit integer.
    Uint32,
    /// Unsigned 64-bit integer.
    Uint64,
    /// IEEE 754 binary32.
    Float,
    /// IEEE 754 binary64.
    Double,
}

/// A primitive value. Float variants store IEEE bits so equality is exact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    /// A single character code.
    Char(u8),
    /// A signed integer. Its width comes from the schema.
    Int(i64),
    /// An unsigned integer. Its width comes from the schema.
    Uint(u64),
    /// Binary32 bits, obtainable with `f32::to_bits`.
    Float(u32),
    /// Binary64 bits, obtainable with `f64::to_bits`.
    Double(u64),
}

/// A named field or composite member in schema order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedValue {
    /// The exact schema name.
    pub name: String,
    /// The field value, including constants and unavailable fields.
    pub value: Value,
}

/// A bounded dynamic message value (sections 2 and 3).
///
/// Readers and writers enforce [`MAX_VALUES`], [`MAX_VALUE_BYTES`], and
/// [`MAX_NESTING`]. Public vectors may be constructed freely; writers
/// refuse trees outside those bounds before descending into them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// The field does not exist in the acting version (section 5.4).
    Absent,
    /// An optional scalar or enum holds its null sentinel.
    Null,
    /// A primitive scalar.
    Scalar(Scalar),
    /// A fixed char/uint8 array or variable data, with no text conversion.
    /// Fixed arrays retain padding. Their bytes have no scalar null meaning.
    Bytes(Vec<u8>),
    /// An array of primitives other than char and uint8. Nulls are per element.
    Array(Vec<Value>),
    /// The name of a declared enum value.
    Enum(String),
    /// Choice bits, with bit zero as the least significant bit (section 2.11).
    Set(u64),
    /// Composite members in schema order, including nested composites and refs.
    Composite(Vec<NamedValue>),
    /// A repeating group and its wire block length (section 3.4).
    Group(Group),
}

/// A repeating group. Each entry contains members in schema order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    /// Space reserved for each entry's fixed fields. Extra bytes are skipped
    /// on decode and zero-filled on write (sections 3.4 and 5.3).
    pub block_length: u64,
    /// Entries in wire order, limited by [`MAX_ARRAY_LENGTH`].
    pub entries: Vec<Vec<NamedValue>>,
}

/// Message header values (section 3.2). Widths and offsets come from XML.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// Root fixed block size, excluding the header, groups, and data.
    pub block_length: u64,
    /// The message template identifier.
    pub template_id: u64,
    /// The schema identifier.
    pub schema_id: u64,
    /// The sender's schema version, also called the acting version.
    pub version: u64,
}

/// One header and its decoded fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// Schema-defined header values.
    pub header: Header,
    /// Root members in schema order, including constants and absent fields.
    pub fields: Vec<NamedValue>,
}

impl Primitive {
    /// Width of one value in bytes (section 2).
    pub fn size(self) -> usize {
        match self {
            Self::Char | Self::Int8 | Self::Uint8 => 1,
            Self::Int16 | Self::Uint16 => 2,
            Self::Int32 | Self::Uint32 | Self::Float => 4,
            Self::Int64 | Self::Uint64 | Self::Double => 8,
        }
    }

    /// Default minimum, maximum, and null sentinel (sections 2.3, 2.5, 2.6).
    /// Float ranges cover finite values; their null sentinel is a quiet NaN.
    pub fn bounds(self) -> (Scalar, Scalar, Scalar) {
        use Scalar::{Char, Double, Float, Int, Uint};
        match self {
            Self::Char => (Char(0x20), Char(0x7e), Char(0)),
            Self::Int8 => (Int(-127), Int(127), Int(-128)),
            Self::Int16 => (Int(-32767), Int(32767), Int(-32768)),
            Self::Int32 => (
                Int(i32::MIN as i64 + 1),
                Int(i32::MAX as i64),
                Int(i32::MIN as i64),
            ),
            Self::Int64 => (Int(i64::MIN + 1), Int(i64::MAX), Int(i64::MIN)),
            Self::Uint8 => (Uint(0), Uint(254), Uint(255)),
            Self::Uint16 => (Uint(0), Uint(65534), Uint(65535)),
            Self::Uint32 => (Uint(0), Uint(u32::MAX as u64 - 1), Uint(u32::MAX as u64)),
            Self::Uint64 => (Uint(0), Uint(u64::MAX - 1), Uint(u64::MAX)),
            Self::Float => (
                Float(f32::MIN.to_bits()),
                Float(f32::MAX.to_bits()),
                Float(f32::NAN.to_bits()),
            ),
            Self::Double => (
                Double(f64::MIN.to_bits()),
                Double(f64::MAX.to_bits()),
                Double(f64::NAN.to_bits()),
            ),
        }
    }

    fn named(name: &str) -> Option<Self> {
        Some(match name {
            "char" => Self::Char,
            "int8" => Self::Int8,
            "int16" => Self::Int16,
            "int32" => Self::Int32,
            "int64" => Self::Int64,
            "uint8" => Self::Uint8,
            "uint16" => Self::Uint16,
            "uint32" => Self::Uint32,
            "uint64" => Self::Uint64,
            "float" => Self::Float,
            "double" => Self::Double,
            _ => return None,
        })
    }

    fn unsigned(self) -> bool {
        matches!(
            self,
            Self::Uint8 | Self::Uint16 | Self::Uint32 | Self::Uint64
        )
    }

    fn literal(self, text: &str) -> Result<Scalar, Error> {
        let v = match self {
            Self::Char => {
                let [byte] = text.as_bytes() else {
                    return Err(Error::Schema("char literal"));
                };
                Scalar::Char(*byte)
            }
            Self::Int8 | Self::Int16 | Self::Int32 | Self::Int64 => {
                Scalar::Int(text.parse().map_err(|_| Error::Schema("integer literal"))?)
            }
            Self::Uint8 | Self::Uint16 | Self::Uint32 | Self::Uint64 => {
                Scalar::Uint(text.parse().map_err(|_| Error::Schema("integer literal"))?)
            }
            Self::Float => Scalar::Float(
                text.parse::<f32>()
                    .map_err(|_| Error::Schema("float literal"))?
                    .to_bits(),
            ),
            Self::Double => Scalar::Double(
                text.parse::<f64>()
                    .map_err(|_| Error::Schema("double literal"))?
                    .to_bits(),
            ),
        };
        if !self.fits(v) {
            return Err(Error::Schema("literal outside primitive width"));
        }
        Ok(v)
    }

    fn fits(self, v: Scalar) -> bool {
        match (self, v) {
            (Self::Char, Scalar::Char(_))
            | (Self::Float, Scalar::Float(_))
            | (Self::Double, Scalar::Double(_)) => true,
            (p, Scalar::Uint(n)) if p.unsigned() => p.size() == 8 || n < (1u64 << (p.size() * 8)),
            (Self::Int8, Scalar::Int(n)) => i8::try_from(n).is_ok(),
            (Self::Int16, Scalar::Int(n)) => i16::try_from(n).is_ok(),
            (Self::Int32, Scalar::Int(n)) => i32::try_from(n).is_ok(),
            (Self::Int64, Scalar::Int(_)) => true,
            _ => false,
        }
    }
}

fn scalar_le(a: Scalar, b: Scalar) -> bool {
    match (a, b) {
        (Scalar::Char(a), Scalar::Char(b)) => a <= b,
        (Scalar::Int(a), Scalar::Int(b)) => a <= b,
        (Scalar::Uint(a), Scalar::Uint(b)) => a <= b,
        (Scalar::Float(a), Scalar::Float(b)) => f32::from_bits(a) <= f32::from_bits(b),
        (Scalar::Double(a), Scalar::Double(b)) => f64::from_bits(a) <= f64::from_bits(b),
        _ => false,
    }
}
fn nan(v: Scalar) -> bool {
    match v {
        Scalar::Float(n) => f32::from_bits(n).is_nan(),
        Scalar::Double(n) => f64::from_bits(n).is_nan(),
        _ => false,
    }
}
fn add(a: usize, b: usize) -> Result<usize, Error> {
    a.checked_add(b)
        .filter(|n| *n <= MAX_MESSAGE_BYTES)
        .ok_or(Error::Limit("MAX_MESSAGE_BYTES"))
}
fn size(n: u64) -> Result<usize, Error> {
    usize::try_from(n)
        .ok()
        .filter(|n| *n <= MAX_MESSAGE_BYTES)
        .ok_or(Error::Limit("MAX_MESSAGE_BYTES"))
}
fn nesting(depth: usize) -> Result<(), Error> {
    if depth > MAX_NESTING {
        Err(Error::Limit("MAX_NESTING"))
    } else {
        Ok(())
    }
}

#[derive(Debug)]
struct XmlNode {
    tag: String,
    attrs: BTreeMap<String, String>,
    text: String,
    children: Vec<usize>,
}
impl XmlNode {
    fn attr(&self, name: &str) -> Option<&str> {
        self.attrs.get(name).map(String::as_str)
    }
    fn required(&self, name: &str) -> Result<&str, Error> {
        self.attr(name).ok_or(Error::Schema("missing attribute"))
    }
    fn number(&self, name: &str, default: u64) -> Result<u64, Error> {
        self.attr(name).map_or(Ok(default), |v| {
            v.parse().map_err(|_| Error::Schema("unsigned attribute"))
        })
    }
    fn symbol(&self) -> Result<String, Error> {
        let name = self.required("name")?;
        if name.len() > MAX_NAME_BYTES {
            return Err(Error::Limit("MAX_NAME_BYTES"));
        }
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Err(Error::Schema("symbolic name"));
        }
        Ok(name.to_owned())
    }
    fn since(&self, version: u64) -> Result<u64, Error> {
        let n = self.number("sinceVersion", 0)?;
        if n > version || self.number("deprecated", 0)? > version {
            return Err(Error::Schema("version attribute"));
        }
        Ok(n)
    }
    fn presence(&self) -> Result<Option<Presence>, Error> {
        self.attr("presence")
            .map(|v| match v {
                "required" => Ok(Presence::Required),
                "optional" => Ok(Presence::Optional),
                "constant" => Ok(Presence::Constant),
                _ => Err(Error::Schema("presence")),
            })
            .transpose()
    }
}

fn parse_xml(input: &str) -> Result<Vec<XmlNode>, Error> {
    if input.len() > MAX_XML_BYTES {
        return Err(Error::Limit("MAX_XML_BYTES"));
    }
    let mut parser = xml::Events::new();
    let mut pos = 0;
    let mut nodes: Vec<XmlNode> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    loop {
        let at = pos;
        match parser
            .decode(input.as_bytes().get(pos..).ok_or(Error::Xml(at))?, true)
            .map_err(|_| Error::Xml(at))?
        {
            Step::Item(event, used) => {
                pos += used;
                match event {
                    xml::Event::Start(start) => {
                        if stack.len() >= MAX_XML_DEPTH {
                            return Err(Error::Limit("MAX_XML_DEPTH"));
                        }
                        if nodes.len() >= MAX_XML_ELEMENTS {
                            return Err(Error::Limit("MAX_XML_ELEMENTS"));
                        }
                        if start.attributes.len() > MAX_XML_ATTRIBUTES {
                            return Err(Error::Limit("MAX_XML_ATTRIBUTES"));
                        }
                        if start.name.qname().len() > MAX_NAME_BYTES {
                            return Err(Error::Limit("MAX_NAME_BYTES"));
                        }
                        let mut attrs = BTreeMap::new();
                        for attr in start.attributes {
                            let name = attr.name.qname();
                            if name.len() > MAX_NAME_BYTES {
                                return Err(Error::Limit("MAX_NAME_BYTES"));
                            }
                            attrs.insert(name, attr.value);
                        }
                        let id = nodes.len();
                        if let Some(parent) = stack.last() {
                            nodes
                                .get_mut(*parent)
                                .ok_or(Error::Xml(at))?
                                .children
                                .push(id);
                        }
                        nodes.push(XmlNode {
                            tag: start.name.local,
                            attrs,
                            text: String::new(),
                            children: Vec::new(),
                        });
                        stack.push(id);
                    }
                    xml::Event::End(_) => {
                        stack.pop().ok_or(Error::Xml(at))?;
                    }
                    xml::Event::Text(text) => {
                        let id = stack.last().ok_or(Error::Xml(at))?;
                        nodes
                            .get_mut(*id)
                            .ok_or(Error::Xml(at))?
                            .text
                            .push_str(&text);
                    }
                    xml::Event::Declaration { version, .. } => {
                        if version != "1.0" {
                            return Err(Error::Xml(at));
                        }
                    }
                    xml::Event::Comment(_) => {}
                    xml::Event::Doctype { .. } | xml::Event::Pi { .. } | xml::Event::CData(_) => {
                        return Err(Error::Xml(at));
                    }
                }
            }
            Step::Skip(used) => pos += used,
            Step::Need | Step::End => break,
        }
    }
    if pos != input.len() || !stack.is_empty() || nodes.is_empty() {
        return Err(Error::Xml(pos));
    }
    Ok(nodes)
}

#[derive(Clone, Debug)]
struct Simple {
    primitive: Primitive,
    length: usize,
    array: bool,
    presence: Presence,
    explicit_presence: bool,
    min: Scalar,
    max: Scalar,
    null: Scalar,
    constant: Option<Value>,
    explicit_max: bool,
}
impl Simple {
    fn new(primitive: Primitive) -> Self {
        let (min, max, null) = primitive.bounds();
        Self {
            primitive,
            length: 1,
            array: false,
            presence: Presence::Required,
            explicit_presence: false,
            min,
            max,
            null,
            constant: None,
            explicit_max: false,
        }
    }
    fn valid(&self, v: Scalar) -> bool {
        self.primitive.fits(v) && scalar_le(self.min, v) && scalar_le(v, self.max)
    }
    fn is_null(&self, v: Scalar) -> bool {
        v == self.null || (nan(v) && nan(self.null))
    }
    /// Moves a default bound past an explicit null that sits on it, so
    /// `nullValue="127"` on an int8 leaves -127..=126 (section 2.5 lets a
    /// schema override the default null). Explicit bounds are kept as given.
    fn exclude_null(&mut self, explicit_min: bool, explicit_max: bool) {
        let step = |v: Scalar, up: bool| match v {
            Scalar::Char(n) => if up {
                n.checked_add(1)
            } else {
                n.checked_sub(1)
            }
            .map(Scalar::Char),
            Scalar::Int(n) => if up {
                n.checked_add(1)
            } else {
                n.checked_sub(1)
            }
            .map(Scalar::Int),
            Scalar::Uint(n) => if up {
                n.checked_add(1)
            } else {
                n.checked_sub(1)
            }
            .map(Scalar::Uint),
            _ => None,
        };
        if !explicit_max && self.null == self.max {
            if let Some(v) = step(self.null, false) {
                self.max = v;
            }
        } else if !explicit_min
            && self.null == self.min
            && let Some(v) = step(self.null, true)
        {
            self.min = v;
        }
    }
    fn decode(&self, v: Scalar, presence: Presence) -> Result<Value, Error> {
        if self.is_null(v) {
            if presence == Presence::Optional {
                return Ok(Value::Null);
            }
            return Err(Error::Value);
        }
        if !self.valid(v) {
            return Err(Error::Value);
        }
        Ok(Value::Scalar(v))
    }
}

#[derive(Clone, Debug)]
struct Choice {
    name: String,
    value: Scalar,
    since: u64,
}
#[derive(Clone, Debug)]
struct TypeMember {
    name: String,
    ty: usize,
    offset: usize,
    since: u64,
}
#[derive(Clone, Debug)]
enum Kind {
    Simple(Simple),
    Enum(Simple, Vec<Choice>),
    Set(Primitive, Vec<Choice>),
    Composite(Vec<TypeMember>),
}
#[derive(Clone, Debug)]
struct TypeDef {
    kind: Kind,
    length: Option<usize>,
    since: u64,
    depth: usize,
    work: usize,
    /// Minimum encoded length by acting version: `(since, end)` pairs with
    /// both parts increasing. See [`Block::minimum`].
    ends: Vec<(u64, usize)>,
}
impl TypeDef {
    fn presence(&self) -> Presence {
        match &self.kind {
            Kind::Simple(s) | Kind::Enum(s, _) => s.presence,
            _ => Presence::Required,
        }
    }
    fn member_presence(&self, optional: &mut bool) -> Presence {
        let presence = self.presence();
        if *optional && presence != Presence::Constant {
            *optional = false;
            Presence::Optional
        } else {
            presence
        }
    }
}
#[derive(Clone, Debug)]
struct Field {
    ty: usize,
    offset: usize,
    presence: Presence,
    constant: Option<Value>,
}
#[derive(Clone, Debug)]
enum MemberKind {
    Field(Field),
    Group { block: usize, dimensions: Layout },
    Data { length: Simple, prefix: usize },
}
#[derive(Clone, Debug)]
struct Member {
    name: String,
    since: u64,
    kind: MemberKind,
}
#[derive(Clone, Debug)]
struct Block {
    members: Vec<Member>,
    length: usize,
    tail: usize,
    work: usize,
    minimums: Vec<(u64, usize)>,
}
#[derive(Clone, Debug)]
struct Template {
    name: String,
    block: usize,
    since: u64,
}
#[derive(Clone, Debug)]
struct LayoutField {
    role: usize,
    offset: usize,
    encoding: Simple,
}
#[derive(Clone, Debug)]
struct Layout {
    length: usize,
    fields: Vec<LayoutField>,
}

/// An immutable, validated SBE XML schema (section 4).
///
/// Definitions use an arena so repeated references do not expand the schema.
/// XML is limited by [`MAX_XML_BYTES`] and [`MAX_XML_ELEMENTS`]; compiled
/// definitions by [`MAX_SCHEMA_NODES`]. Reference cycles and excessive
/// combined group/composite nesting are refused. No schema files are loaded
/// implicitly. Resolve external includes before passing the XML here.
#[derive(Clone, Debug)]
pub struct Schema {
    id: u64,
    version: u64,
    order: ByteOrder,
    header: Layout,
    types: Vec<TypeDef>,
    blocks: Vec<Block>,
    messages: BTreeMap<u64, Template>,
}

struct Compiler<'a> {
    xml: &'a [XmlNode],
    names: BTreeMap<String, usize>,
    resolved: BTreeMap<usize, usize>,
    primitives: BTreeMap<String, usize>,
    active: BTreeSet<usize>,
    types: Vec<TypeDef>,
    blocks: Vec<Block>,
    version: u64,
    layout_work: usize,
}
impl Compiler<'_> {
    fn ty(&self, id: usize) -> Result<&TypeDef, Error> {
        self.types.get(id).ok_or(Error::Schema("type reference"))
    }
    fn node(&self, id: usize) -> Result<&XmlNode, Error> {
        self.xml.get(id).ok_or(Error::Schema("XML reference"))
    }
    fn insert(&mut self, t: TypeDef) -> Result<usize, Error> {
        if self.types.len() + self.blocks.len() >= MAX_SCHEMA_NODES {
            return Err(Error::Limit("MAX_SCHEMA_NODES"));
        }
        let id = self.types.len();
        self.types.push(t);
        Ok(id)
    }
    fn named(&mut self, name: &str, depth: usize) -> Result<usize, Error> {
        nesting(depth)?;
        if let Some(id) = self.names.get(name) {
            return self.compile(*id, depth);
        }
        if let Some(id) = self.primitives.get(name) {
            return Ok(*id);
        }
        let p = Primitive::named(name).ok_or(Error::Schema("undefined type"))?;
        let id = self.insert(TypeDef {
            kind: Kind::Simple(Simple::new(p)),
            length: Some(p.size()),
            since: 0,
            depth: 1,
            work: 1,
            ends: vec![(0, p.size())],
        })?;
        self.primitives.insert(name.to_owned(), id);
        Ok(id)
    }
    fn compile(&mut self, node_id: usize, depth: usize) -> Result<usize, Error> {
        nesting(depth)?;
        if let Some(id) = self.resolved.get(&node_id) {
            nesting(depth + self.ty(*id)?.depth - 1)?;
            return Ok(*id);
        }
        if !self.active.insert(node_id) {
            return Err(Error::Schema("cyclic type reference"));
        }
        let n = self
            .xml
            .get(node_id)
            .ok_or(Error::Schema("XML reference"))?;
        n.symbol()?;
        let mut since = n.since(self.version)?;
        let t = match n.tag.as_str() {
            "type" => {
                if !n.children.is_empty() {
                    return Err(Error::Schema("type children"));
                }
                let p = Primitive::named(n.required("primitiveType")?)
                    .ok_or(Error::Schema("primitiveType"))?;
                let mut s = Simple::new(p);
                s.explicit_presence = n.presence()?.is_some();
                s.presence = n.presence()?.unwrap_or(Presence::Required);
                s.length = usize::try_from(n.number("length", 1)?)
                    .map_err(|_| Error::Limit("MAX_ARRAY_LENGTH"))?;
                s.array = n.attr("length").is_some();
                let value_ref = n.attr("valueRef");
                if value_ref.is_some() && s.presence != Presence::Constant {
                    return Err(Error::Schema("valueRef requires constant"));
                }
                if s.presence == Presence::Constant
                    && p == Primitive::Char
                    && n.attr("length").is_none()
                    && value_ref.is_none()
                {
                    s.length = n.text.len();
                    s.array = s.length != 1;
                }
                if s.length > MAX_ARRAY_LENGTH {
                    return Err(Error::Limit("MAX_ARRAY_LENGTH"));
                }
                if n.attr("nullValue").is_some() && s.presence != Presence::Optional {
                    return Err(Error::Schema("nullValue needs optional presence"));
                }
                if let Some(v) = n.attr("minValue") {
                    s.min = p.literal(v)?;
                }
                if let Some(v) = n.attr("maxValue") {
                    s.max = p.literal(v)?;
                    s.explicit_max = true;
                }
                if let Some(v) = n.attr("nullValue") {
                    s.null = p.literal(v)?;
                    s.exclude_null(n.attr("minValue").is_some(), s.explicit_max);
                }
                if !scalar_le(s.min, s.max) {
                    return Err(Error::Schema("inverted value range"));
                }
                if matches!(p, Primitive::Float | Primitive::Double) && !nan(s.null) {
                    return Err(Error::Schema("float null must be NaN"));
                }
                if s.presence == Presence::Optional && s.valid(s.null) {
                    return Err(Error::Schema("null overlaps value range"));
                }
                if let Some(reference) = value_ref {
                    // Section 2's "Timestamp with constant time unit" names an
                    // enum value; the constant takes that value's encoding.
                    if !n.text.trim().is_empty() {
                        return Err(Error::Schema("valueRef with constant text"));
                    }
                    if s.length != 1 {
                        return Err(Error::Schema("constant requires scalar or char array"));
                    }
                    let (_, choice) = self.value_ref(reference, depth)?;
                    if !s.valid(choice.value) || s.is_null(choice.value) {
                        return Err(Error::Schema("constant outside range"));
                    }
                    since = since.max(choice.since);
                    s.constant = Some(match choice.value {
                        Scalar::Char(c) if s.array => Value::Bytes(vec![c]),
                        v => Value::Scalar(v),
                    });
                } else if s.presence == Presence::Constant {
                    let v = if p == Primitive::Char && s.array {
                        if n.text.len() != s.length || s.length == 0 {
                            return Err(Error::Schema("constant array length"));
                        }
                        if !n
                            .text
                            .bytes()
                            .all(|b| (0x20..=0x7e).contains(&b) && s.valid(Scalar::Char(b)))
                        {
                            return Err(Error::Schema("constant outside range"));
                        }
                        Value::Bytes(n.text.as_bytes().to_vec())
                    } else {
                        if s.length != 1 {
                            return Err(Error::Schema("constant requires scalar or char array"));
                        }
                        let v = p.literal(if p == Primitive::Char {
                            &n.text
                        } else {
                            n.text.trim()
                        })?;
                        if !s.valid(v) || s.is_null(v) {
                            return Err(Error::Schema("constant outside range"));
                        }
                        Value::Scalar(v)
                    };
                    s.constant = Some(v);
                } else if !n.text.trim().is_empty() {
                    return Err(Error::Schema("nonconstant type text"));
                }
                let length = if s.presence == Presence::Constant {
                    Some(0)
                } else if s.length == 0 {
                    None
                } else {
                    Some(
                        s.length
                            .checked_mul(p.size())
                            .filter(|n| *n <= MAX_MESSAGE_BYTES)
                            .ok_or(Error::Limit("MAX_MESSAGE_BYTES"))?,
                    )
                };
                let work = if matches!(p, Primitive::Char | Primitive::Uint8) {
                    1
                } else {
                    s.length.max(1)
                };
                TypeDef {
                    kind: Kind::Simple(s),
                    length,
                    since,
                    depth: 1,
                    work,
                    ends: vec![(since, length.unwrap_or(0))],
                }
            }
            "enum" | "set" => {
                if !n.text.trim().is_empty() {
                    return Err(Error::Schema("enum or set text"));
                }
                let encoding = n.required("encodingType")?.to_owned();
                let id = self.named(&encoding, depth + 1)?;
                let Kind::Simple(mut s) = self.ty(id)?.kind.clone() else {
                    return Err(Error::Schema("enum/set scalar encoding"));
                };
                let is_set = n.tag == "set";
                if s.length != 1
                    || s.presence == Presence::Constant
                    || !(s.primitive.unsigned() || (!is_set && s.primitive == Primitive::Char))
                {
                    return Err(Error::Schema("enum/set encodingType"));
                }
                if let Some(p) = n.presence()? {
                    s.presence = p;
                    s.explicit_presence = true;
                }
                if s.presence == Presence::Constant || (is_set && s.presence != Presence::Required)
                {
                    return Err(Error::Schema("enum/set presence"));
                }
                if let Some(v) = n.attr("nullValue") {
                    if s.presence != Presence::Optional || is_set {
                        return Err(Error::Schema("enum nullValue"));
                    }
                    s.null = s.primitive.literal(v)?;
                }
                let mut choices = Vec::new();
                let mut names = BTreeSet::new();
                let mut values = BTreeSet::new();
                for child in &n.children {
                    let c = self.node(*child)?;
                    if c.tag != if is_set { "choice" } else { "validValue" }
                        || !c.children.is_empty()
                    {
                        return Err(Error::Schema("enum/set child"));
                    }
                    let name = c.symbol()?;
                    let since = c.since(self.version)?.max(since);
                    let value = if is_set {
                        let bit = c
                            .text
                            .trim()
                            .parse::<u32>()
                            .map_err(|_| Error::Schema("choice bit"))?;
                        if bit >= (s.primitive.size() * 8) as u32 {
                            return Err(Error::Schema("choice outside bitset"));
                        }
                        Scalar::Uint(1u64.checked_shl(bit).ok_or(Error::Schema("choice bit"))?)
                    } else {
                        s.primitive.literal(if s.primitive == Primitive::Char {
                            &c.text
                        } else {
                            c.text.trim()
                        })?
                    };
                    if !is_set && !s.valid(value) && !s.is_null(value) {
                        return Err(Error::Schema("enum value outside encoding range"));
                    }
                    let key = match value {
                        Scalar::Uint(v) => v,
                        Scalar::Char(v) => u64::from(v),
                        _ => return Err(Error::Schema("enum value")),
                    };
                    if !names.insert(name.clone()) || !values.insert(key) {
                        return Err(Error::Schema("duplicate choice"));
                    }
                    if !is_set && s.presence == Presence::Optional && s.is_null(value) {
                        return Err(Error::Schema("enum value equals null"));
                    }
                    choices.push(Choice { name, value, since });
                }
                if choices.is_empty() {
                    return Err(Error::Schema("empty enum/set"));
                }
                let length = s.primitive.size();
                TypeDef {
                    kind: if is_set {
                        Kind::Set(s.primitive, choices)
                    } else {
                        Kind::Enum(s, choices)
                    },
                    length: Some(length),
                    since,
                    depth: 1,
                    work: 1,
                    ends: vec![(since, length)],
                }
            }
            "composite" => {
                if !n.text.trim().is_empty()
                    || n.presence()?.is_some_and(|p| p != Presence::Required)
                {
                    return Err(Error::Schema("composite content or presence"));
                }
                let mut members = Vec::new();
                let mut names = BTreeSet::new();
                let mut end = 0;
                let mut variable = false;
                let mut tree_depth = 1;
                let mut last_since = 0;
                let mut work = 1usize;
                for child in &n.children {
                    if variable {
                        return Err(Error::Schema("variable member must be last"));
                    }
                    let c = self.xml.get(*child).ok_or(Error::Schema("XML reference"))?;
                    let name = c.symbol()?;
                    if !names.insert(name.clone()) {
                        return Err(Error::Schema("duplicate composite member"));
                    }
                    let ty = if c.tag == "ref" {
                        if !c.children.is_empty() || !c.text.trim().is_empty() {
                            return Err(Error::Schema("ref content"));
                        }
                        self.named(c.required("type")?, depth + 1)?
                    } else {
                        self.compile(*child, depth + 1)?
                    };
                    let t = self.ty(ty)?;
                    let member_since = c.since(self.version)?.max(t.since).max(since);
                    if t.presence() != Presence::Constant {
                        if member_since < last_since {
                            return Err(Error::Schema("sinceVersion order"));
                        }
                        last_since = member_since;
                    }
                    let offset = size(c.number("offset", end as u64)?)?;
                    if offset < end {
                        return Err(Error::Schema("overlapping composite members"));
                    }
                    tree_depth = tree_depth.max(t.depth + 1);
                    work = work
                        .checked_add(t.work + 1)
                        .filter(|n| *n <= MAX_VALUES)
                        .ok_or(Error::Limit("MAX_VALUES"))?;
                    end = add(offset, t.length.unwrap_or(0))?;
                    variable = t.length.is_none();
                    members.push(TypeMember {
                        name,
                        ty,
                        offset,
                        since: member_since,
                    });
                }
                if members.is_empty() {
                    return Err(Error::Schema("empty composite"));
                }
                nesting(tree_depth)?;
                let mut ends = vec![(since, 0)];
                for m in &members {
                    self.extend_ends(m.ty, m.offset, m.since, &mut ends)?;
                }
                TypeDef {
                    kind: Kind::Composite(members),
                    length: if variable { None } else { Some(end) },
                    since,
                    depth: tree_depth,
                    work,
                    ends: minimums(ends),
                }
            }
            _ => return Err(Error::Schema("unknown encoding element")),
        };
        let id = self.insert(t)?;
        self.active.remove(&node_id);
        self.resolved.insert(node_id, id);
        Ok(id)
    }

    /// Resolves a `valueRef` of the form `Enum.value` (section 4) to the
    /// enum's id and the named valid value.
    fn value_ref(&mut self, reference: &str, depth: usize) -> Result<(usize, Choice), Error> {
        let (enum_name, choice_name) =
            reference.split_once('.').ok_or(Error::Schema("valueRef"))?;
        let id = self.named(enum_name, depth + 1)?;
        let t = self.ty(id)?;
        let Kind::Enum(_, choices) = &t.kind else {
            return Err(Error::Schema("valueRef requires enum"));
        };
        let choice = choices
            .iter()
            .find(|c| c.name == choice_name)
            .ok_or(Error::Schema("unknown valueRef"))?;
        Ok((
            id,
            Choice {
                name: choice.name.clone(),
                value: choice.value,
                since: choice.since.max(t.since),
            },
        ))
    }

    fn layout(&mut self, name: &str, header: bool) -> Result<Layout, Error> {
        let id = self.named(name, 1)?;
        let t = self.ty(id)?;
        let Kind::Composite(members) = &t.kind else {
            return Err(Error::Schema("header/dimensions composite"));
        };
        if t.since != 0 {
            return Err(Error::Schema("versioned header/dimensions"));
        }
        let mut fields = Vec::new();
        let mut roles = BTreeSet::new();
        for m in members {
            let role = match m.name.as_str() {
                "blockLength" => 0,
                "templateId" if header => 1,
                "schemaId" if header => 2,
                "version" if header => 3,
                "numInGroup" if !header => 1,
                "numGroups" => 4,
                "numVarDataFields" => 5,
                _ => return Err(Error::Schema("unknown header/dimensions member")),
            };
            let Kind::Simple(mut encoding) = self.ty(m.ty)?.kind.clone() else {
                return Err(Error::Schema("header/dimensions scalar"));
            };
            if !encoding.primitive.unsigned()
                || encoding.length != 1
                || encoding.presence != Presence::Required
                || m.since != 0
            {
                return Err(Error::Schema("header/dimensions unsigned required scalar"));
            }
            // Section 3.4.10 permits the full unsigned range for numInGroup.
            if !header && role == 1 && !encoding.explicit_max {
                encoding.max = encoding.primitive.bounds().2;
            }
            roles.insert(role);
            fields.push(LayoutField {
                role,
                offset: m.offset,
                encoding,
            });
        }
        if !(0..if header { 4 } else { 2 }).all(|r| roles.contains(&r)) {
            return Err(Error::Schema("missing header/dimensions member"));
        }
        Ok(Layout {
            length: t
                .length
                .ok_or(Error::Schema("variable header/dimensions"))?,
            fields,
        })
    }

    fn block(
        &mut self,
        node_id: usize,
        depth: usize,
        inherited_since: u64,
    ) -> Result<usize, Error> {
        nesting(depth)?;
        let n = self
            .xml
            .get(node_id)
            .ok_or(Error::Schema("XML reference"))?;
        if !n.text.trim().is_empty() {
            return Err(Error::Schema("message/group text"));
        }
        let mut members = Vec::new();
        let mut names = BTreeSet::new();
        let mut ids = BTreeSet::new();
        let mut end = 0;
        let mut phase = 0;
        let mut tail = 0;
        let mut last_since = [0; 3];
        for child in &n.children {
            let c = self.xml.get(*child).ok_or(Error::Schema("XML reference"))?;
            let name = c.symbol()?;
            let id = c
                .required("id")?
                .parse::<u16>()
                .map_err(|_| Error::Schema("member id"))?;
            if !names.insert(name.clone()) || !ids.insert(id) {
                return Err(Error::Schema("duplicate block member"));
            }
            let mut since = c.since(self.version)?.max(inherited_since);
            let category = match c.tag.as_str() {
                "field" => 0,
                "group" => 1,
                "data" => 2,
                _ => return Err(Error::Schema("unknown message member")),
            };
            if category < phase {
                return Err(Error::Schema("field/group/data order"));
            }
            phase = category;
            let kind = match c.tag.as_str() {
                "field" => {
                    if !c.children.is_empty() || !c.text.trim().is_empty() {
                        return Err(Error::Schema("field content"));
                    }
                    let ty = self.named(c.required("type")?, 1)?;
                    let t = self.ty(ty)?;
                    nesting(depth + t.depth)?;
                    since = since.max(t.since);
                    let base_presence = t.presence();
                    let presence = c.presence()?.unwrap_or(base_presence);
                    let explicit = match &t.kind {
                        Kind::Simple(s) | Kind::Enum(s, _) => s.explicit_presence,
                        _ => false,
                    };
                    if explicit && presence != base_presence {
                        return Err(Error::Schema("presence mismatch"));
                    }
                    if (matches!(t.kind, Kind::Set(..)) && presence != Presence::Required)
                        || (matches!(t.kind, Kind::Composite(_)) && presence == Presence::Constant)
                    {
                        return Err(Error::Schema("composite/set field presence"));
                    }
                    if presence == Presence::Optional {
                        self.optional(ty, 1)?;
                    }
                    let constant = if presence == Presence::Constant {
                        if let Some(reference) = c.attr("valueRef") {
                            // Section 4 only requires that valueRef name a
                            // valid value. On an enum field it must be that
                            // enum's; on a scalar field it must fit the type.
                            let (enum_id, choice) = self.value_ref(reference, 1)?;
                            since = since.max(choice.since);
                            match &self.ty(ty)?.kind {
                                Kind::Enum(..) => {
                                    if enum_id != ty {
                                        return Err(Error::Schema("valueRef type mismatch"));
                                    }
                                    Some(Value::Enum(choice.name))
                                }
                                Kind::Simple(s) if s.constant.is_none() && s.length == 1 => {
                                    if !s.valid(choice.value) || s.is_null(choice.value) {
                                        return Err(Error::Schema("constant outside range"));
                                    }
                                    Some(match choice.value {
                                        Scalar::Char(v) if s.array => Value::Bytes(vec![v]),
                                        v => Value::Scalar(v),
                                    })
                                }
                                _ => return Err(Error::Schema("valueRef field type")),
                            }
                        } else {
                            // Primitive constants stay in the type arena. A
                            // large string reused by many fields is stored once.
                            None
                        }
                    } else {
                        if c.attr("valueRef").is_some() {
                            return Err(Error::Schema("valueRef requires constant"));
                        }
                        None
                    };
                    let t = self.ty(ty)?;
                    if presence == Presence::Constant
                        && constant.is_none()
                        && !matches!(&t.kind, Kind::Simple(s) if s.constant.is_some())
                    {
                        return Err(Error::Schema("missing constant"));
                    }
                    let len = if presence == Presence::Constant {
                        0
                    } else {
                        t.length.ok_or(Error::Schema("variable fixed field"))?
                    };
                    let offset = size(c.number("offset", end as u64)?)?;
                    if offset < end {
                        return Err(Error::Schema("overlapping fields"));
                    }
                    end = add(offset, len)?;
                    tail += 1;
                    MemberKind::Field(Field {
                        ty,
                        offset,
                        presence,
                        constant,
                    })
                }
                "group" => {
                    if c.presence()?.is_some() || c.attr("offset").is_some() {
                        return Err(Error::Schema("group attributes"));
                    }
                    let dimensions = self.layout(
                        c.attr("dimensionType").unwrap_or("groupSizeEncoding"),
                        false,
                    )?;
                    let block = self.block(*child, depth + 1, since)?;
                    MemberKind::Group { block, dimensions }
                }
                "data" => {
                    if !c.children.is_empty()
                        || !c.text.trim().is_empty()
                        || c.attr("offset").is_some()
                        || c.presence()?.is_some_and(|p| p == Presence::Constant)
                    {
                        return Err(Error::Schema("data attributes/content"));
                    }
                    let ty = self.named(c.required("type")?, 1)?;
                    let t = self.ty(ty)?;
                    since = since.max(t.since);
                    let Kind::Composite(parts) = &t.kind else {
                        return Err(Error::Schema("data composite"));
                    };
                    let [length, data] = parts.as_slice() else {
                        return Err(Error::Schema("data length/varData members"));
                    };
                    let Kind::Simple(length_encoding) = &self.ty(length.ty)?.kind else {
                        return Err(Error::Schema("data length"));
                    };
                    let Kind::Simple(data_encoding) = &self.ty(data.ty)?.kind else {
                        return Err(Error::Schema("varData type"));
                    };
                    if length.name != "length"
                        || !matches!(data.name.as_str(), "varData" | "data")
                        || !length_encoding.primitive.unsigned()
                        || length_encoding.length != 1
                        || length_encoding.presence != Presence::Required
                        || length.offset != 0
                        || data.offset != length_encoding.primitive.size()
                        || data_encoding.length != 0
                        || !matches!(data_encoding.primitive, Primitive::Uint8 | Primitive::Char)
                        || data_encoding.presence == Presence::Constant
                    {
                        return Err(Error::Schema("data length/varData encoding"));
                    }
                    since = since.max(length.since).max(data.since);
                    MemberKind::Data {
                        length: length_encoding.clone(),
                        prefix: data.offset,
                    }
                }
                _ => return Err(Error::Schema("unknown member")),
            };
            if !matches!(&kind, MemberKind::Field(f) if f.presence == Presence::Constant) {
                let last = last_since
                    .get_mut(category)
                    .ok_or(Error::Schema("member category"))?;
                if since < *last {
                    return Err(Error::Schema("sinceVersion order"));
                }
                *last = since;
            }
            members.push(Member { name, since, kind });
        }
        let length = size(n.number("blockLength", end as u64)?)?;
        if length < end {
            return Err(Error::Schema("blockLength below fields"));
        }
        if self.types.len() + self.blocks.len() >= MAX_SCHEMA_NODES {
            return Err(Error::Limit("MAX_SCHEMA_NODES"));
        }
        let mut work = 1usize;
        for m in &members {
            let n = match &m.kind {
                MemberKind::Field(f) => self.ty(f.ty)?.work + 2,
                _ => 2,
            };
            work = work
                .checked_add(n)
                .filter(|n| *n <= MAX_VALUES)
                .ok_or(Error::Limit("MAX_VALUES"))?;
        }
        // Minimum lengths for every acting version, computed once here so
        // that readers never walk composite trees per group entry.
        let mut ends = Vec::new();
        for m in &members {
            if let MemberKind::Field(f) = &m.kind
                && f.presence != Presence::Constant
            {
                self.extend_ends(f.ty, f.offset, m.since, &mut ends)?;
            }
        }
        let minimums = minimums(ends);
        let id = self.blocks.len();
        self.blocks.push(Block {
            members,
            length,
            tail,
            work,
            minimums,
        });
        Ok(id)
    }

    fn optional(&self, id: usize, depth: usize) -> Result<(), Error> {
        nesting(depth)?;
        match &self.ty(id)?.kind {
            Kind::Simple(s) if s.valid(s.null) => Err(Error::Schema("null overlaps value range")),
            Kind::Enum(s, choices) if choices.iter().any(|c| s.is_null(c.value)) => {
                Err(Error::Schema("enum value equals null"))
            }
            Kind::Composite(members) => {
                for m in members {
                    if self.ty(m.ty)?.presence() != Presence::Constant {
                        return self.optional(m.ty, depth + 1);
                    }
                }
                Err(Error::Schema("composite has no null member"))
            }
            Kind::Set(..) => Err(Error::Schema("set has no null encoding")),
            _ => Ok(()),
        }
    }

    /// Appends the minimum-length table of type `id`, placed at `offset`
    /// and available from `since`. Charges every entry read.
    fn extend_ends(
        &mut self,
        id: usize,
        offset: usize,
        since: u64,
        out: &mut Vec<(u64, usize)>,
    ) -> Result<(), Error> {
        let n = self.ty(id)?.ends.len();
        self.layout_work = self
            .layout_work
            .checked_add(n)
            .filter(|n| *n <= MAX_LAYOUT_ENTRIES)
            .ok_or(Error::Limit("MAX_LAYOUT_ENTRIES"))?;
        for &(s, e) in &self.ty(id)?.ends {
            out.push((s.max(since), add(offset, e)?));
        }
        Ok(())
    }
}

/// Sorts `(since, end)` pairs into a table where the minimum length at
/// version `v` is the end of the last pair with `since <= v`, or 0.
fn minimums(mut ends: Vec<(u64, usize)>) -> Vec<(u64, usize)> {
    ends.sort_unstable();
    let mut table: Vec<(u64, usize)> = Vec::new();
    for (since, end) in ends {
        match table.last_mut() {
            Some(last) if end <= last.1 => {}
            Some(last) if last.0 == since => last.1 = end,
            None if end == 0 => {}
            _ => table.push((since, end)),
        }
    }
    table
}

impl Schema {
    /// Parses the public XML schema format from section 4.
    /// Refuses malformed XML, unresolved or cyclic refs, duplicate members,
    /// overlapping layouts, invalid scalar ranges, and all named limits.
    pub fn parse(xml: &str) -> Result<Self, Error> {
        let nodes = parse_xml(xml)?;
        let root = nodes.first().ok_or(Error::Schema("missing root"))?;
        if root.tag != "messageSchema" || !root.text.trim().is_empty() {
            return Err(Error::Schema("messageSchema root"));
        }
        let id = root
            .required("id")?
            .parse::<u32>()
            .map_err(|_| Error::Schema("schema id"))? as u64;
        let version = root.number("version", 0)?;
        let order = match root.attr("byteOrder").unwrap_or("littleEndian") {
            "littleEndian" => ByteOrder::LittleEndian,
            "bigEndian" => ByteOrder::BigEndian,
            _ => return Err(Error::Schema("byteOrder")),
        };
        let mut c = Compiler {
            xml: &nodes,
            names: BTreeMap::new(),
            resolved: BTreeMap::new(),
            primitives: BTreeMap::new(),
            active: BTreeSet::new(),
            types: Vec::new(),
            blocks: Vec::new(),
            version,
            layout_work: 0,
        };
        for child in &root.children {
            let n = nodes.get(*child).ok_or(Error::Schema("XML reference"))?;
            if n.tag == "types" {
                if !n.text.trim().is_empty() {
                    return Err(Error::Schema("types text"));
                }
                for child in &n.children {
                    let t = nodes.get(*child).ok_or(Error::Schema("XML reference"))?;
                    if !matches!(t.tag.as_str(), "type" | "composite" | "enum" | "set") {
                        return Err(Error::Schema("encoding element"));
                    }
                    if c.names.insert(t.symbol()?, *child).is_some() {
                        return Err(Error::Schema("duplicate type"));
                    }
                }
            } else if n.tag != "message" {
                return Err(Error::Schema("root child or external include"));
            }
        }
        // Validate unused definitions too, without expanding repeated references.
        let definitions: Vec<_> = c.names.values().copied().collect();
        for node in definitions {
            c.compile(node, 1)?;
        }
        let header = c.layout(root.attr("headerType").unwrap_or("messageHeader"), true)?;
        let mut messages = BTreeMap::new();
        let mut names = BTreeSet::new();
        for child in &root.children {
            let n = nodes.get(*child).ok_or(Error::Schema("XML reference"))?;
            if n.tag != "message" {
                continue;
            }
            let name = n.symbol()?;
            let since = n.since(version)?;
            let template_id = n
                .required("id")?
                .parse::<u32>()
                .map_err(|_| Error::Schema("template id"))? as u64;
            let block = c.block(*child, 1, since)?;
            if messages
                .insert(
                    template_id,
                    Template {
                        name: name.clone(),
                        block,
                        since,
                    },
                )
                .is_some()
                || !names.insert(name)
            {
                return Err(Error::Schema("duplicate message"));
            }
        }
        if messages.is_empty() {
            return Err(Error::Schema("no messages"));
        }
        let schema = Self {
            id,
            version,
            order,
            header,
            types: c.types,
            blocks: c.blocks,
            messages,
        };
        // Every declared message must have a representable header.
        for (id, template) in &schema.messages {
            let block = schema.block(template.block)?;
            let values = [
                block.length as u64,
                *id,
                schema.id,
                schema.version,
                block.counts(schema.version).0,
                block.counts(schema.version).1,
            ];
            schema
                .header
                .validate(values)
                .map_err(|_| Error::Schema("header range cannot represent schema"))?;
        }
        Ok(schema)
    }

    /// Schema identifier from section 4.3.
    pub fn id(&self) -> u64 {
        self.id
    }
    /// Current schema version from section 5.2.
    pub fn version(&self) -> u64 {
        self.version
    }
    /// Schema-wide wire byte order.
    pub fn byte_order(&self) -> ByteOrder {
        self.order
    }
    /// Encoded header length, including explicit offsets.
    pub fn header_length(&self) -> usize {
        self.header.length
    }
    /// Returns a known template's symbolic name.
    pub fn template_name(&self, id: u64) -> Option<&str> {
        self.messages.get(&id).map(|t| t.name.as_str())
    }
    /// Recommended root block length for the acting version.
    /// Older versions use the end of their known fields; current and newer
    /// versions also include the schema's reserved trailing padding.
    pub fn block_length(&self, template_id: u64, version: u64) -> Result<usize, Error> {
        let t = self.template(template_id, version)?;
        let b = self.block(t.block)?;
        if version >= self.version {
            Ok(b.length)
        } else {
            Ok(b.minimum(version))
        }
    }
    fn ty(&self, id: usize) -> Result<&TypeDef, Error> {
        self.types.get(id).ok_or(Error::Schema("type reference"))
    }
    fn block(&self, id: usize) -> Result<&Block, Error> {
        self.blocks.get(id).ok_or(Error::Schema("block reference"))
    }
    fn template(&self, id: u64, version: u64) -> Result<&Template, Error> {
        self.messages
            .get(&id)
            .filter(|t| t.since <= version)
            .ok_or(Error::Header)
    }
}

impl Block {
    /// The shortest block that holds every field of the acting version,
    /// from the table built at schema compile time. O(log n).
    fn minimum(&self, version: u64) -> usize {
        let n = self
            .minimums
            .partition_point(|(since, _)| *since <= version);
        n.checked_sub(1)
            .and_then(|i| self.minimums.get(i))
            .map_or(0, |(_, end)| *end)
    }

    /// Adds the work of `count` entries to `work`, plus one visit of this
    /// definition, so an empty group still costs its member walk.
    fn charge(&self, work: &mut Work, count: usize) -> Result<(), Error> {
        work.charge_product(count, self.work, self.members.len() + 1)
            .map_err(|_| Error::Limit("MAX_VALUES"))
    }
    fn counts(&self, version: u64) -> (u64, u64) {
        let mut groups = 0;
        let mut data = 0;
        for m in self.members.iter().filter(|m| m.since <= version) {
            match m.kind {
                MemberKind::Group { .. } => groups += 1,
                MemberKind::Data { .. } => data += 1,
                _ => {}
            }
        }
        (groups, data)
    }
}

fn slice(bytes: &[u8], at: usize, length: usize) -> Result<&[u8], Error> {
    bytes.get(at..add(at, length)?).ok_or(Error::Truncated)
}
fn read_scalar(p: Primitive, order: ByteOrder, bytes: &[u8], at: usize) -> Result<Scalar, Error> {
    let b = slice(bytes, at, p.size())?;
    let mut n = 0u64;
    match order {
        ByteOrder::LittleEndian => {
            for byte in b.iter().rev() {
                n = (n << 8) | u64::from(*byte);
            }
        }
        ByteOrder::BigEndian => {
            for byte in b {
                n = (n << 8) | u64::from(*byte);
            }
        }
    }
    Ok(match p {
        Primitive::Char => Scalar::Char(n as u8),
        Primitive::Float => Scalar::Float(n as u32),
        Primitive::Double => Scalar::Double(n),
        p if p.unsigned() => Scalar::Uint(n),
        _ => {
            let shift = 64 - p.size() * 8;
            Scalar::Int(((n << shift) as i64) >> shift)
        }
    })
}
fn write_scalar(
    p: Primitive,
    order: ByteOrder,
    value: Scalar,
    out: &mut [u8],
    at: usize,
) -> Result<(), Error> {
    if !p.fits(value) {
        return Err(Error::Value);
    }
    let n = match value {
        Scalar::Char(n) => u64::from(n),
        Scalar::Int(n) => n as u64,
        Scalar::Uint(n) | Scalar::Double(n) => n,
        Scalar::Float(n) => u64::from(n),
    };
    let bytes = out
        .get_mut(at..add(at, p.size())?)
        .ok_or(Error::BlockLength)?;
    for (i, byte) in bytes.iter_mut().enumerate() {
        let shift = match order {
            ByteOrder::LittleEndian => i * 8,
            ByteOrder::BigEndian => (p.size() - 1 - i) * 8,
        };
        *byte = (n >> shift) as u8;
    }
    Ok(())
}

impl Layout {
    fn validate(&self, values: [u64; 6]) -> Result<(), Error> {
        for f in &self.fields {
            let n = *values.get(f.role).ok_or(Error::Layout)?;
            if !f.encoding.valid(Scalar::Uint(n)) {
                return Err(Error::Value);
            }
        }
        Ok(())
    }
    fn read(&self, bytes: &[u8], at: usize, order: ByteOrder) -> Result<[u64; 6], Error> {
        slice(bytes, at, self.length)?;
        let mut values = [0; 6];
        for f in &self.fields {
            let v = read_scalar(f.encoding.primitive, order, bytes, add(at, f.offset)?)?;
            let Scalar::Uint(n) = v else {
                return Err(Error::Value);
            };
            if !f.encoding.valid(v) {
                return Err(Error::Value);
            }
            *values.get_mut(f.role).ok_or(Error::Layout)? = n;
        }
        Ok(values)
    }
    fn counts(&self, values: [u64; 6], block: &Block, version: u64) -> Result<(), Error> {
        let (groups, data) = block.counts(version);
        for f in &self.fields {
            let expected = match f.role {
                4 => groups,
                5 => data,
                _ => continue,
            };
            if values.get(f.role) != Some(&expected) {
                return Err(Error::Layout);
            }
        }
        Ok(())
    }
    fn write(&self, values: [u64; 6], order: ByteOrder, out: &mut Vec<u8>) -> Result<(), Error> {
        self.validate(values)?;
        let at = extend_zero(out, self.length)?;
        for f in &self.fields {
            write_scalar(
                f.encoding.primitive,
                order,
                Scalar::Uint(*values.get(f.role).ok_or(Error::Layout)?),
                out,
                add(at, f.offset)?,
            )?;
        }
        Ok(())
    }
}

struct Budget {
    nodes: Work,
    bytes: usize,
    work: Work,
}
impl Default for Budget {
    fn default() -> Self {
        Self {
            nodes: Work::new("MAX_VALUES", MAX_VALUES),
            bytes: 0,
            work: Work::new("MAX_VALUES", MAX_VALUES),
        }
    }
}
impl Budget {
    fn nodes(&mut self, n: usize) -> Result<(), Error> {
        self.nodes.charge(n).map_err(|_| Error::Limit("MAX_VALUES"))
    }
    fn bytes(&mut self, n: usize) -> Result<(), Error> {
        self.bytes = self
            .bytes
            .checked_add(n)
            .filter(|v| *v <= MAX_VALUE_BYTES)
            .ok_or(Error::Limit("MAX_VALUE_BYTES"))?;
        Ok(())
    }
    fn name(&mut self, n: &str) -> Result<(), Error> {
        self.nodes(1)?;
        self.bytes(n.len())
    }
    fn constant(&mut self, v: &Value) -> Result<(), Error> {
        self.nodes(1)?;
        match v {
            Value::Bytes(b) => self.bytes(b.len()),
            Value::Enum(s) => self.bytes(s.len()),
            _ => Ok(()),
        }
    }
}

struct Reader<'s, 'b, 'w> {
    schema: &'s Schema,
    input: &'b [u8],
    version: u64,
    budget: &'w mut Budget,
}
impl Reader<'_, '_, '_> {
    fn value(
        &mut self,
        id: usize,
        at: usize,
        end: usize,
        presence: Presence,
        depth: usize,
    ) -> Result<Value, Error> {
        nesting(depth)?;
        self.budget.nodes(1)?;
        let t = self.schema.ty(id)?;
        if t.since > self.version {
            return Ok(Value::Absent);
        }
        match &t.kind {
            Kind::Simple(s) => {
                if let Some(v) = &s.constant {
                    self.budget.constant(v)?;
                    return Ok(v.clone());
                }
                let length = t.length.ok_or(Error::Tree)?;
                if add(at, length)? > end {
                    return Err(Error::BlockLength);
                }
                if s.array && matches!(s.primitive, Primitive::Char | Primitive::Uint8) {
                    self.budget.bytes(length)?;
                    return Ok(Value::Bytes(slice(self.input, at, length)?.to_vec()));
                }
                if !s.array {
                    return s.decode(
                        read_scalar(s.primitive, self.schema.order, self.input, at)?,
                        presence,
                    );
                }
                self.budget.nodes(s.length)?;
                let mut array = Vec::with_capacity(s.length);
                let mut pos = at;
                for _ in 0..s.length {
                    array.push(s.decode(
                        read_scalar(s.primitive, self.schema.order, self.input, pos)?,
                        presence,
                    )?);
                    pos = add(pos, s.primitive.size())?;
                }
                Ok(Value::Array(array))
            }
            Kind::Enum(s, choices) => {
                if add(at, s.primitive.size())? > end {
                    return Err(Error::BlockLength);
                }
                let v = read_scalar(s.primitive, self.schema.order, self.input, at)?;
                if presence == Presence::Optional && s.is_null(v) {
                    return Ok(Value::Null);
                }
                let c = choices
                    .iter()
                    .find(|c| c.value == v && c.since <= self.version)
                    .ok_or(Error::Value)?;
                self.budget.bytes(c.name.len())?;
                Ok(Value::Enum(c.name.clone()))
            }
            Kind::Set(p, choices) => {
                if add(at, p.size())? > end {
                    return Err(Error::BlockLength);
                }
                let Scalar::Uint(bits) = read_scalar(*p, self.schema.order, self.input, at)? else {
                    return Err(Error::Value);
                };
                if bits & !choice_mask(choices, self.version) != 0 {
                    return Err(Error::Value);
                }
                Ok(Value::Set(bits))
            }
            Kind::Composite(members) => {
                let mut values = Vec::new();
                let mut optional = presence == Presence::Optional;
                for m in members {
                    self.budget.name(&m.name)?;
                    let presence = self.schema.ty(m.ty)?.member_presence(&mut optional);
                    let v = if m.since > self.version {
                        Value::Absent
                    } else {
                        self.value(m.ty, add(at, m.offset)?, end, presence, depth + 1)?
                    };
                    values.push(NamedValue {
                        name: m.name.clone(),
                        value: v,
                    });
                }
                Ok(Value::Composite(values))
            }
        }
    }

    fn block(
        &mut self,
        id: usize,
        pos: &mut usize,
        length: usize,
        depth: usize,
    ) -> Result<Vec<NamedValue>, Error> {
        nesting(depth)?;
        self.budget.nodes(1)?;
        let block = self.schema.block(id)?;
        if length < block.minimum(self.version) {
            return Err(Error::BlockLength);
        }
        let start = *pos;
        let end = add(start, length)?;
        slice(self.input, start, length)?;
        *pos = end;
        let mut fields = Vec::new();
        for m in &block.members {
            self.budget.name(&m.name)?;
            let value = if m.since > self.version {
                Value::Absent
            } else {
                match &m.kind {
                    MemberKind::Field(f) => {
                        if let Some(v) = &f.constant {
                            self.budget.constant(v)?;
                            v.clone()
                        } else {
                            self.value(f.ty, add(start, f.offset)?, end, f.presence, depth + 1)?
                        }
                    }
                    MemberKind::Data { length, prefix } => {
                        let n = read_length(length, self.schema.order, self.input, *pos)?;
                        *pos = add(*pos, *prefix)?;
                        self.budget.bytes(n)?;
                        let data = slice(self.input, *pos, n)?.to_vec();
                        *pos = add(*pos, n)?;
                        Value::Bytes(data)
                    }
                    MemberKind::Group {
                        block: id,
                        dimensions,
                    } => {
                        let values = dimensions.read(self.input, *pos, self.schema.order)?;
                        let [block_length, count, _, _, _, _] = values;
                        let count = group_count(count)?;
                        let definition = self.schema.block(*id)?;
                        definition.charge(&mut self.budget.work, count)?;
                        dimensions.counts(values, definition, self.version)?;
                        // Charge entries before allocating, including zero-byte entries.
                        self.budget.nodes(count)?;
                        *pos = add(*pos, dimensions.length)?;
                        let mut entries = Vec::with_capacity(count);
                        let length = size(block_length)?;
                        if length < definition.minimum(self.version) {
                            return Err(Error::BlockLength);
                        }
                        for _ in 0..count {
                            entries.push(self.block(*id, pos, length, depth + 1)?);
                        }
                        Value::Group(Group {
                            block_length,
                            entries,
                        })
                    }
                }
            };
            fields.push(NamedValue {
                name: m.name.clone(),
                value,
            });
        }
        Ok(fields)
    }
}

fn choice_mask(choices: &[Choice], version: u64) -> u64 {
    choices
        .iter()
        .filter(|c| c.since <= version)
        .fold(0, |mask, c| match c.value {
            Scalar::Uint(n) => mask | n,
            _ => mask,
        })
}
fn group_count(n: u64) -> Result<usize, Error> {
    usize::try_from(n)
        .ok()
        .filter(|n| *n <= MAX_ARRAY_LENGTH)
        .ok_or(Error::Limit("MAX_ARRAY_LENGTH"))
}
fn read_length(s: &Simple, order: ByteOrder, input: &[u8], at: usize) -> Result<usize, Error> {
    let v = read_scalar(s.primitive, order, input, at)?;
    if !s.valid(v) || s.is_null(v) {
        return Err(Error::Value);
    }
    let Scalar::Uint(n) = v else {
        return Err(Error::Value);
    };
    size(n)
}
fn extend_zero(out: &mut Vec<u8>, n: usize) -> Result<usize, Error> {
    let start = out.len();
    out.resize(add(start, n)?, 0);
    Ok(start)
}
fn scalar_value(s: &Simple, value: &Value, presence: Presence) -> Result<Scalar, Error> {
    match value {
        Value::Null if presence == Presence::Optional => Ok(s.null),
        Value::Scalar(v) if s.valid(*v) && !s.is_null(*v) => Ok(*v),
        _ => Err(Error::Value),
    }
}

struct Writer<'s> {
    schema: &'s Schema,
    version: u64,
    out: Vec<u8>,
    budget: Budget,
}
impl Writer<'_> {
    fn value(
        &mut self,
        id: usize,
        value: &Value,
        at: usize,
        end: usize,
        presence: Presence,
        depth: usize,
    ) -> Result<(), Error> {
        nesting(depth)?;
        self.budget.nodes(1)?;
        let t = self.schema.ty(id)?;
        if t.since > self.version {
            return if *value == Value::Absent {
                Ok(())
            } else {
                Err(Error::Tree)
            };
        }
        match &t.kind {
            Kind::Simple(s) => {
                if let Some(v) = &s.constant {
                    self.budget.constant(v)?;
                    return if v == value {
                        Ok(())
                    } else {
                        Err(Error::Value)
                    };
                }
                if add(at, t.length.ok_or(Error::Tree)?)? > end {
                    return Err(Error::BlockLength);
                }
                if s.array && matches!(s.primitive, Primitive::Char | Primitive::Uint8) {
                    let Value::Bytes(bytes) = value else {
                        return Err(Error::Tree);
                    };
                    if bytes.len() != s.length {
                        return Err(Error::Tree);
                    }
                    self.budget.bytes(bytes.len())?;
                    self.out
                        .get_mut(at..add(at, bytes.len())?)
                        .ok_or(Error::BlockLength)?
                        .copy_from_slice(bytes);
                } else if !s.array {
                    write_scalar(
                        s.primitive,
                        self.schema.order,
                        scalar_value(s, value, presence)?,
                        &mut self.out,
                        at,
                    )?;
                } else {
                    let Value::Array(array) = value else {
                        return Err(Error::Tree);
                    };
                    if array.len() != s.length {
                        return Err(Error::Tree);
                    }
                    self.budget.nodes(array.len())?;
                    let mut pos = at;
                    for v in array {
                        write_scalar(
                            s.primitive,
                            self.schema.order,
                            scalar_value(s, v, presence)?,
                            &mut self.out,
                            pos,
                        )?;
                        pos = add(pos, s.primitive.size())?;
                    }
                }
            }
            Kind::Enum(s, choices) => {
                let v = match value {
                    Value::Null if presence == Presence::Optional => s.null,
                    Value::Enum(name) => {
                        self.budget.bytes(name.len())?;
                        choices
                            .iter()
                            .find(|c| &c.name == name && c.since <= self.version)
                            .ok_or(Error::Value)?
                            .value
                    }
                    _ => return Err(Error::Tree),
                };
                if add(at, s.primitive.size())? > end {
                    return Err(Error::BlockLength);
                }
                write_scalar(s.primitive, self.schema.order, v, &mut self.out, at)?;
            }
            Kind::Set(p, choices) => {
                let Value::Set(bits) = value else {
                    return Err(Error::Tree);
                };
                if bits & !choice_mask(choices, self.version) != 0 {
                    return Err(Error::Value);
                }
                if add(at, p.size())? > end {
                    return Err(Error::BlockLength);
                }
                write_scalar(
                    *p,
                    self.schema.order,
                    Scalar::Uint(*bits),
                    &mut self.out,
                    at,
                )?;
            }
            Kind::Composite(members) => {
                let Value::Composite(values) = value else {
                    return Err(Error::Tree);
                };
                if values.len() != members.len() {
                    return Err(Error::Tree);
                }
                let mut optional = presence == Presence::Optional;
                for (m, v) in members.iter().zip(values) {
                    self.budget.name(&v.name)?;
                    if m.name != v.name {
                        return Err(Error::Tree);
                    }
                    let presence = self.schema.ty(m.ty)?.member_presence(&mut optional);
                    if m.since > self.version {
                        if v.value != Value::Absent {
                            return Err(Error::Tree);
                        }
                    } else {
                        self.value(m.ty, &v.value, add(at, m.offset)?, end, presence, depth + 1)?;
                    }
                }
            }
        }
        Ok(())
    }
    fn block(
        &mut self,
        id: usize,
        fields: &[NamedValue],
        length: usize,
        depth: usize,
    ) -> Result<(), Error> {
        nesting(depth)?;
        self.budget.nodes(1)?;
        let block = self.schema.block(id)?;
        if fields.len() != block.members.len() {
            return Err(Error::Tree);
        }
        if length < block.minimum(self.version) {
            return Err(Error::BlockLength);
        }
        let start = extend_zero(&mut self.out, length)?;
        let end = self.out.len();
        for (m, v) in block.members.iter().zip(fields) {
            self.budget.name(&v.name)?;
            if m.name != v.name {
                return Err(Error::Tree);
            }
            if m.since > self.version {
                if v.value != Value::Absent {
                    return Err(Error::Tree);
                }
                continue;
            }
            match &m.kind {
                MemberKind::Field(f) => {
                    if let Some(constant) = &f.constant {
                        self.budget.constant(constant)?;
                        if &v.value != constant {
                            return Err(Error::Value);
                        }
                    } else {
                        self.value(
                            f.ty,
                            &v.value,
                            add(start, f.offset)?,
                            end,
                            f.presence,
                            depth + 1,
                        )?;
                    }
                }
                MemberKind::Data { length, prefix } => {
                    let Value::Bytes(bytes) = &v.value else {
                        return Err(Error::Tree);
                    };
                    self.budget.bytes(bytes.len())?;
                    let n = Scalar::Uint(
                        u64::try_from(bytes.len())
                            .map_err(|_| Error::Limit("MAX_MESSAGE_BYTES"))?,
                    );
                    if !length.valid(n) || length.is_null(n) {
                        return Err(Error::Value);
                    }
                    let at = extend_zero(&mut self.out, *prefix)?;
                    write_scalar(length.primitive, self.schema.order, n, &mut self.out, at)?;
                    add(self.out.len(), bytes.len())?;
                    self.out.extend_from_slice(bytes);
                }
                MemberKind::Group { block, dimensions } => {
                    let Value::Group(group) = &v.value else {
                        return Err(Error::Tree);
                    };
                    let count = group_count(group.entries.len() as u64)?;
                    let definition = self.schema.block(*block)?;
                    definition.charge(&mut self.budget.work, count)?;
                    self.budget.nodes(count)?;
                    let (groups, data) = definition.counts(self.version);
                    dimensions.write(
                        [group.block_length, count as u64, 0, 0, groups, data],
                        self.schema.order,
                        &mut self.out,
                    )?;
                    let length = size(group.block_length)?;
                    if length < definition.minimum(self.version) {
                        return Err(Error::BlockLength);
                    }
                    for entry in &group.entries {
                        self.block(*block, entry, length, depth + 1)?;
                    }
                }
            }
        }
        Ok(())
    }
}

impl Schema {
    /// Reads exactly one message, using this schema's header composite.
    /// Refuses truncation, trailing bytes, unknown templates, invalid values,
    /// short blocks, unknown variable layouts, and all message/tree limits.
    pub fn decode(&self, input: &[u8]) -> Result<Message, Error> {
        if input.len() > MAX_MESSAGE_BYTES {
            return Err(Error::Limit("MAX_MESSAGE_BYTES"));
        }
        match Messages::new(self).decode(input, true)? {
            Step::Item(message, used) if used == input.len() => Ok(message),
            Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Truncated),
        }
    }

    /// Appends a header and body after validating the entire tree.
    /// Refuses wrong names, order, types, lengths, constants, versions,
    /// ranges, and limits. On error, `out` is unchanged. Reserved bytes are
    /// zero-filled; null NaNs use the encoding's null bit pattern.
    pub fn write(&self, message: &Message, out: &mut Vec<u8>) -> Result<(), Error> {
        let h = message.header;
        if h.schema_id != self.id {
            return Err(Error::Header);
        }
        let template = self.template(h.template_id, h.version)?;
        let (groups, data) = self.block(template.block)?.counts(h.version);
        let mut w = Writer {
            schema: self,
            version: h.version,
            out: Vec::new(),
            budget: Budget::default(),
        };
        self.block(template.block)?.charge(&mut w.budget.work, 1)?;
        self.header.write(
            [
                h.block_length,
                h.template_id,
                h.schema_id,
                h.version,
                groups,
                data,
            ],
            self.order,
            &mut w.out,
        )?;
        w.block(template.block, &message.fields, size(h.block_length)?, 1)?;
        // This also checks framing work limits before publishing any bytes.
        if self.decode(&w.out)? != *message {
            return Err(Error::Tree);
        }
        out.len()
            .checked_add(w.out.len())
            .filter(|n| *n <= isize::MAX as usize)
            .ok_or(Error::Limit("destination length"))?;
        out.extend_from_slice(&w.out);
        Ok(())
    }

    fn read_message(
        &self,
        input: &[u8],
        header: Header,
        block: usize,
        budget: &mut Budget,
    ) -> Result<Message, Error> {
        let mut reader = Reader {
            schema: self,
            input,
            version: header.version,
            budget,
        };
        self.block(block)?.charge(&mut reader.budget.work, 1)?;
        let mut pos = self.header.length;
        let fields = reader.block(block, &mut pos, size(header.block_length)?, 1)?;
        if pos != input.len() {
            return Err(Error::Trailing);
        }
        Ok(Message { header, fields })
    }
}

/// Supplies a stable schema for a [`MessageWire`] type.
///
/// The schema may be loaded from XML into a `OnceLock` at runtime. It must
/// remain the same for every call. The fallible return lets a source report
/// a bad configuration without panicking. No schema is compiled into this module.
pub trait SchemaSource {
    /// Returns this type's immutable schema, or a schema loading error.
    fn schema() -> Result<&'static Schema, Error>;
}

/// A schema-bound message implementing [`Wire`].
///
/// `S` supplies schema context because `Wire::parse` is an associated
/// function. Use [`Schema::decode`] and [`Schema::write`] when a borrowed
/// runtime schema is more convenient.
pub struct MessageWire<S: SchemaSource> {
    /// The dynamic message. Writing validates it against `S`.
    pub message: Message,
    source: PhantomData<fn() -> S>,
}
impl<S: SchemaSource> MessageWire<S> {
    /// Wraps a message. Validation occurs on write.
    pub fn new(message: Message) -> Self {
        Self {
            message,
            source: PhantomData,
        }
    }
}
impl<S: SchemaSource> Clone for MessageWire<S> {
    fn clone(&self) -> Self {
        Self::new(self.message.clone())
    }
}
impl<S: SchemaSource> core::fmt::Debug for MessageWire<S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.message.fmt(f)
    }
}
impl<S: SchemaSource> PartialEq for MessageWire<S> {
    fn eq(&self, other: &Self) -> bool {
        self.message == other.message
    }
}
impl<S: SchemaSource> Eq for MessageWire<S> {}
impl<S: SchemaSource> Wire for MessageWire<S> {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads exactly one message using `S`. Refuses an unavailable schema,
    /// malformed or truncated messages, trailing bytes, invalid field values,
    /// unknown templates/layouts, and all named limits.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Ok(Self::new(S::schema()?.decode(bytes)?))
    }
    /// Appends this message using `S`. Refuses an unavailable schema or any
    /// tree that does not match it, including wrong types, order, constants,
    /// ranges, lengths, or presence. All errors leave `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        S::schema()?.write(&self.message, out)
    }
}

#[derive(Clone, Copy, Debug)]
struct ScanFrame {
    block: usize,
    left: usize,
    length: usize,
    member: usize,
    fixed: bool,
}

/// Incremental framing of header-prefixed SBE messages (section 3.1).
///
/// The borrowed schema supplies all group and data encodings. A fixed stack
/// stores only positions and counters. No input or partial value tree is
/// retained. Each group dimension is visited once; incomplete data bodies
/// only recheck their fixed-size length prefix. One-byte feeds take linear
/// time under the schema and message work limits.
///
/// Unknown templates and malformed messages end the stream. Partial input
/// returns [`Step::Need`], including at EOF. [`codec::Stream`](fictionet::stdlib::codec::Stream)
/// reports truncation. Use [`Decode::map`] to interpret complete messages.
/// A combinator that makes decoders on demand, such as
/// [`codec::Demux`](fictionet::stdlib::codec::Demux), needs a
/// `&'static Schema`, for example one kept in a `OnceLock`.
#[derive(Clone, Debug)]
pub struct Messages<'s> {
    schema: &'s Schema,
    limit: usize,
    header: Option<Header>,
    root: usize,
    stack: [Option<ScanFrame>; MAX_NESTING],
    level: usize,
    pos: usize,
    work: Work,
    examined: u64,
}
impl<'s> Messages<'s> {
    /// Creates a decoder with a [`MAX_MESSAGE_BYTES`] input bound.
    pub fn new(schema: &'s Schema) -> Self {
        Self::with_limit(schema, MAX_MESSAGE_BYTES)
    }
    /// Creates a decoder that refuses any message longer than `limit`
    /// bytes, header included, from the first length that shows it. Limits
    /// above [`MAX_MESSAGE_BYTES`] are clamped; limits below the header
    /// length are raised to it.
    pub fn with_limit(schema: &'s Schema, limit: usize) -> Self {
        Self {
            schema,
            limit: limit.clamp(schema.header.length, MAX_MESSAGE_BYTES),
            header: None,
            root: 0,
            stack: [None; MAX_NESTING],
            level: 0,
            pos: 0,
            work: Work::new("MAX_VALUES", MAX_VALUES),
            examined: 0,
        }
    }
    /// Cumulative charged scanner and parser work, including failed calls.
    /// Saturates at `u64::MAX`.
    #[inline]
    pub fn examined(&self) -> u64 {
        self.examined
    }
    /// The largest message this decoder accepts, header included.
    pub fn limit(&self) -> usize {
        self.limit
    }
    /// `a + b`, refused when it passes this decoder's message limit.
    fn end(&self, a: usize, b: usize) -> Result<usize, Error> {
        let n = add(a, b)?;
        if n > self.limit {
            return Err(Error::Limit("Messages::limit"));
        }
        Ok(n)
    }
    fn push(&mut self, block: usize, left: usize, length: usize) -> Result<(), Error> {
        let definition = self.schema.block(block)?;
        definition.charge(&mut self.work, left)?;
        if left == 0 {
            return Ok(());
        }
        let slot = self
            .stack
            .get_mut(self.level)
            .ok_or(Error::Limit("MAX_NESTING"))?;
        *slot = Some(ScanFrame {
            block,
            left,
            length,
            member: definition.tail,
            fixed: false,
        });
        self.level += 1;
        Ok(())
    }
    fn update(&mut self, frame: ScanFrame) -> Result<(), Error> {
        let i = self.level.checked_sub(1).ok_or(Error::Layout)?;
        *self.stack.get_mut(i).ok_or(Error::Layout)? = Some(frame);
        Ok(())
    }
    fn scan(&mut self, input: &[u8]) -> Result<Option<usize>, Error> {
        if self.header.is_none() {
            if input.len() < self.schema.header.length {
                return Ok(None);
            }
            let values = self.schema.header.read(input, 0, self.schema.order)?;
            let [block_length, template_id, schema_id, version, _, _] = values;
            if schema_id != self.schema.id {
                return Err(Error::Header);
            }
            let t = self.schema.template(template_id, version)?;
            let b = self.schema.block(t.block)?;
            self.schema.header.counts(values, b, version)?;
            let length = size(block_length)?;
            if length < b.minimum(version) {
                return Err(Error::BlockLength);
            }
            self.root = t.block;
            self.pos = self.schema.header.length;
            self.end(self.pos, length)?;
            self.push(t.block, 1, length)?;
            self.header = Some(Header {
                block_length,
                template_id,
                schema_id,
                version,
            });
        }
        let header = self.header.ok_or(Error::Header)?;
        while self.level != 0 {
            let index = self.level.checked_sub(1).ok_or(Error::Layout)?;
            let mut frame = self
                .stack
                .get(index)
                .copied()
                .flatten()
                .ok_or(Error::Layout)?;
            let block = self.schema.block(frame.block)?;
            if !frame.fixed {
                let end = self.end(self.pos, frame.length)?;
                if end > input.len() {
                    return Ok(None);
                }
                self.pos = end;
                frame.fixed = true;
                self.update(frame)?;
            }
            let Some(m) = block.members.get(frame.member) else {
                frame.left = frame.left.checked_sub(1).ok_or(Error::Layout)?;
                if frame.left == 0 {
                    *self.stack.get_mut(index).ok_or(Error::Layout)? = None;
                    self.level -= 1;
                } else {
                    frame.fixed = false;
                    frame.member = block.tail;
                    self.update(frame)?;
                }
                continue;
            };
            if m.since > header.version {
                frame.member += 1;
                self.update(frame)?;
                continue;
            }
            match &m.kind {
                MemberKind::Field(_) => return Err(Error::Layout),
                MemberKind::Data { length, prefix } => {
                    if self.end(self.pos, *prefix)? > input.len() {
                        return Ok(None);
                    }
                    let n = read_length(length, self.schema.order, input, self.pos)?;
                    let end = self.end(add(self.pos, *prefix)?, n)?;
                    if end > input.len() {
                        return Ok(None);
                    }
                    self.pos = end;
                    frame.member += 1;
                    self.update(frame)?;
                }
                MemberKind::Group { block, dimensions } => {
                    if self.end(self.pos, dimensions.length)? > input.len() {
                        return Ok(None);
                    }
                    let values = dimensions.read(input, self.pos, self.schema.order)?;
                    let [length, count, _, _, _, _] = values;
                    let definition = self.schema.block(*block)?;
                    let length = size(length)?;
                    let count = group_count(count)?;
                    dimensions.counts(values, definition, header.version)?;
                    if length < definition.minimum(header.version) {
                        return Err(Error::BlockLength);
                    }
                    let fixed = length
                        .checked_mul(count)
                        .ok_or(Error::Limit("MAX_MESSAGE_BYTES"))?;
                    self.end(add(self.pos, dimensions.length)?, fixed)?;
                    self.pos = add(self.pos, dimensions.length)?;
                    frame.member += 1;
                    self.update(frame)?;
                    self.push(*block, count, length)?;
                }
            }
        }
        Ok(Some(self.pos))
    }
}
impl Decode for Messages<'_> {
    type Item = Message;
    type Error = Error;
    const NAME: &'static str = "SBE 1.0";
    /// The message limit. Oversized lengths fail as soon as they are read.
    fn capacity(&self) -> usize {
        self.limit
    }
    /// Reads one message. Refuses unknown headers/layouts, invalid values,
    /// short fixed blocks, and all named limits. Incomplete messages return
    /// `Need`, including at EOF. No input bytes are retained.
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Message>, Error> {
        let before = self.work.used();
        let scanned = self.scan(input);
        self.examined = self
            .examined
            .saturating_add((self.work.used() - before) as u64);
        let Some(used) = scanned? else {
            // Every position the scan needs is checked against the limit,
            // so this is only a guard for rule 5 (progress at capacity).
            if !eof && input.len() >= self.limit {
                return Err(Error::Limit("Messages::limit"));
            }
            return Ok(Step::Need);
        };
        let bytes = input.get(..used).ok_or(Error::Truncated)?;
        let mut budget = Budget::default();
        let message = self.schema.read_message(
            bytes,
            self.header.ok_or(Error::Header)?,
            self.root,
            &mut budget,
        );
        self.examined = self
            .examined
            .saturating_add(budget.work.used() as u64)
            .saturating_add(budget.nodes.used() as u64);
        let message = message?;
        let examined = self.examined;
        *self = Self::with_limit(self.schema, self.limit);
        self.examined = examined;
        Ok(Step::Item(message, used))
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Error, Schema, SchemaSource};
    use std::sync::OnceLock;

    // A small rewrite of the public Real Logic car example, with nested refs,
    // explicit version additions, and a smaller set of fields. Test data only.
    // https://github.com/real-logic/simple-binary-encoding/blob/master/sbe-samples/src/main/resources/example-schema.xml
    /// Car example schema.
    pub const CAR: &str = r#"<?xml version="1.0" encoding="UTF-8"?>
    <sbe:messageSchema xmlns:sbe="http://fixprotocol.io/2016/sbe" id="7" version="2" byteOrder="littleEndian">
      <types>
        <composite name="messageHeader">
          <type name="blockLength" primitiveType="uint16"/>
          <type name="templateId" primitiveType="uint16"/>
          <type name="schemaId" primitiveType="uint16"/>
          <type name="version" primitiveType="uint16"/>
        </composite>
        <composite name="groupSizeEncoding">
          <type name="blockLength" primitiveType="uint16"/>
          <type name="numInGroup" primitiveType="uint16"/>
        </composite>
        <composite name="varDataEncoding">
          <type name="length" primitiveType="uint8"/>
          <type name="varData" primitiveType="uint8" length="0"/>
        </composite>
        <enum name="Model" encodingType="char"><validValue name="A">A</validValue><validValue name="B" sinceVersion="2">B</validValue></enum>
        <set name="Extras" encodingType="uint8"><choice name="Cruise">0</choice><choice name="Sports">3</choice><choice name="Roof">7</choice></set>
        <type name="Torque" primitiveType="int16"/>
        <composite name="Engine">
          <type name="capacity" primitiveType="uint16"/>
          <composite name="details"><type name="cylinders" primitiveType="uint8"/><ref name="torque" type="Torque"/></composite>
          <type name="fuel" primitiveType="char" presence="constant">Petrol</type>
        </composite>
        <type name="VehicleCode" primitiveType="char" length="4"/>
        <type name="Gears" primitiveType="uint16" length="2"/>
      </types>
      <sbe:message name="Car" id="1">
        <field name="serial" id="1" type="uint32"/>
        <field name="model" id="2" type="Model"/>
        <field name="extras" id="3" type="Extras"/>
        <field name="engine" id="4" type="Engine"/>
        <field name="code" id="5" type="VehicleCode"/>
        <field name="gears" id="6" type="Gears"/>
        <field name="discount" id="7" type="Model" presence="constant" valueRef="Model.A"/>
        <field name="rating" id="8" type="uint8" sinceVersion="2"/>
        <group name="performance" id="10">
          <field name="speed" id="11" type="uint16"/>
          <group name="acceleration" id="12"><field name="mph" id="13" type="uint8"/><field name="seconds" id="14" type="float"/></group>
          <data name="note" id="15" type="varDataEncoding"/>
        </group>
        <group name="service" id="16" sinceVersion="2"><field name="code" id="17" type="int8"/></group>
        <data name="maker" id="20" type="varDataEncoding"/>
        <data name="notes" id="21" type="varDataEncoding" sinceVersion="2"/>
      </sbe:message>
    </sbe:messageSchema>"#;

    /// Encoded car fixture.
    pub const CAR_BYTES: &[u8] = &[
        20, 0, 1, 0, 7, 0, 2, 0, // header
        0xd2, 4, 0, 0, b'A', 0x89, 0xd0, 7, 4, 0xd4, 0xfe, b'S', b'B', b'E', 0, 3, 0, 5, 0, 9, 2,
        0, 1, 0, 100, 0, // one performance entry
        5, 0, 2, 0, 30, 0, 0, 0xc0, 0x3f, 60, 0, 0, 0x20, 0x40, 2, b'o',
        b'k', // entry's variable data
        1, 0, 0, 0, // empty service group
        3, b'A', b'B', b'C', 0,
    ];
    /// Schema source for the car fixture.
    pub struct Car;
    impl SchemaSource for Car {
        fn schema() -> Result<&'static Schema, Error> {
            static S: OnceLock<Result<Schema, Error>> = OnceLock::new();
            S.get_or_init(|| Schema::parse(CAR))
                .as_ref()
                .map_err(|e| *e)
        }
    }
}

