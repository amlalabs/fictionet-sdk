use fictionet_proto_json::{
    Document, Error as JsonError, Kind as JsonKind, Limits, Node, Order, base64, compare_number,
    string_scalar,
};

use crate::json::ParseObject;
use crate::{Base64Url, Error, JsonObject, Kind, Span, Value};

/// The shared JSON crate's canonical unpadded base64url codec.
pub struct JsonBase64;

impl Base64Url for JsonBase64 {
    fn decode(input: &[u8], output: &mut [u8]) -> Result<usize, Error> {
        match base64::decode(input, output) {
            Ok(written) => Ok(written),
            Err(base64::Error::OutputTooSmall) => Err(Error::Capacity),
            Err(_) => Err(Error::Base64),
        }
    }

    fn encode(input: &[u8], output: &mut [u8]) -> Result<usize, Error> {
        match base64::encode(input, output) {
            Ok(written) => Ok(written),
            Err(_) => Err(Error::Capacity),
        }
    }
}

pub struct IndexedObject<const VALUES: usize> {
    nodes: [Node; VALUES],
    count: usize,
}

impl<const VALUES: usize> IndexedObject<VALUES> {
    const fn node(&self, index: usize) -> Option<Node> {
        if index >= self.count {
            return None;
        }
        Some(self.nodes[index])
    }
}

fn take_node<const VALUES: usize>(
    document: Document<'_, VALUES>,
    index: usize,
) -> (Document<'_, VALUES>, Option<Node>) {
    let node = document.node(index);
    (document, node)
}

fn snapshot<const VALUES: usize>(
    mut document: Document<'_, VALUES>,
    root: Node,
) -> Result<IndexedObject<VALUES>, Error> {
    // Keep source borrows out of the lookup loops. Their shared context
    // cannot be joined by Aeneas when it contains a borrowed document.
    let count = document.value_count();
    if count > VALUES {
        return Err(Error::Capacity);
    }
    let mut nodes = [root; VALUES];
    let mut index = 1;
    while index < count {
        let (returned, node) = take_node(document, index);
        document = returned;
        let Some(node) = node else {
            return Err(Error::Json);
        };
        nodes[index] = node;
        index += 1;
    }
    Ok(IndexedObject { nodes, count })
}

pub fn object<const VALUES: usize>(
    input: &[u8],
    limits: Limits,
) -> Result<IndexedObject<VALUES>, Error> {
    let parsed = match fictionet_proto_json::decode::<VALUES>(input, limits) {
        Ok(parsed) => parsed,
        Err(
            JsonError::InputLimit
            | JsonError::StringLimit
            | JsonError::DepthLimit
            | JsonError::MemberLimit
            | JsonError::ValueLimit
            | JsonError::OutputTooSmall,
        ) => return Err(Error::Capacity),
        Err(_) => return Err(Error::Json),
    };
    let Some(root) = parsed.node(0) else {
        return Err(Error::Json);
    };
    match root.kind() {
        JsonKind::Object => snapshot(parsed, root),
        _ => Err(Error::Json),
    }
}

/// The indexed JSON parser with room for `VALUES` values.
pub struct IndexedParser<const VALUES: usize>;

impl<const VALUES: usize> ParseObject for IndexedParser<VALUES> {
    type Object = IndexedObject<VALUES>;

    fn object(input: &[u8], limits: Limits) -> Result<IndexedObject<VALUES>, Error> {
        object::<VALUES>(input, limits)
    }
}

impl<const VALUES: usize> JsonObject for IndexedObject<VALUES> {
    fn member(&self, source: &[u8], name: &[u8]) -> Option<Value> {
        let Some(root) = self.node(0) else {
            return None;
        };
        let mut cursor = root.first_child();
        while let Some(index) = cursor {
            let Some(node) = self.node(index) else {
                return None;
            };
            let Some(span) = node.name() else {
                return None;
            };
            if text_eq(source, span.start + 1, name) {
                return Some(index);
            }
            cursor = node.next_sibling();
        }
        None
    }

    fn kind(&self, value: Value) -> Kind {
        let Some(node) = self.node(value) else {
            return Kind::Other;
        };
        match node.kind() {
            JsonKind::String => Kind::String,
            JsonKind::Number => Kind::Number,
            JsonKind::Array => Kind::Array,
            _ => Kind::Other,
        }
    }

    fn span(&self, value: Value) -> Span {
        let Some(node) = self.node(value) else {
            return Span { start: 0, end: 0 };
        };
        let span = node.span();
        Span {
            start: span.start,
            end: span.end,
        }
    }

    fn strings(&self, value: Value) -> bool {
        let Some(array) = self.node(value) else {
            return false;
        };
        let mut cursor = array.first_child();
        while let Some(index) = cursor {
            let Some(node) = self.node(index) else {
                return false;
            };
            let kind = node.kind();
            if !matches!(kind, JsonKind::String) {
                return false;
            }
            cursor = node.next_sibling();
        }
        true
    }

    fn string_eq(&self, source: &[u8], value: Value, expected: &[u8]) -> bool {
        let Some(node) = self.node(value) else {
            return false;
        };
        let kind = node.kind();
        if !matches!(kind, JsonKind::String) {
            return false;
        }
        text_eq(source, node.span().start + 1, expected)
    }

    fn has_string(&self, source: &[u8], value: Value, expected: &[u8]) -> bool {
        let Some(array) = self.node(value) else {
            return false;
        };
        let mut cursor = array.first_child();
        while let Some(index) = cursor {
            if self.string_eq(source, index, expected) {
                return true;
            }
            let Some(node) = self.node(index) else {
                return false;
            };
            cursor = node.next_sibling();
        }
        false
    }

    fn copy_text(&self, source: &[u8], value: Value, output: &mut [u8]) -> Result<usize, Error> {
        let Some(node) = self.node(value) else {
            return Err(Error::Json);
        };
        let kind = node.kind();
        if !matches!(kind, JsonKind::String) {
            return Err(Error::Json);
        }
        copy_utf8(source, node.span().start + 1, output)
    }

    fn element(&self, value: Value, index: usize) -> Option<Value> {
        let Some(array) = self.node(value) else {
            return None;
        };
        let mut cursor = array.first_child();
        let mut at = 0;
        while let Some(child) = cursor {
            if at == index {
                return Some(child);
            }
            let Some(node) = self.node(child) else {
                return None;
            };
            cursor = node.next_sibling();
            at += 1;
        }
        None
    }

    fn number_order(&self, source: &[u8], value: Value, integer: u64) -> Result<Order, Error> {
        let Some(node) = self.node(value) else {
            return Err(Error::Json);
        };
        let kind = node.kind();
        if !matches!(kind, JsonKind::Number) {
            return Err(Error::Json);
        }
        match compare_number(source, node.span().start, integer) {
            Ok(order) => Ok(order),
            Err(_) => Err(Error::Json),
        }
    }
}

/// Copies the characters of the JSON string whose body starts at `start`,
/// read with the JSON codec up to the closing quote, as UTF-8.
fn copy_utf8(source: &[u8], start: usize, output: &mut [u8]) -> Result<usize, Error> {
    let mut at = start;
    let mut pos = 0;
    while at < source.len() {
        if source[at] == b'"' {
            return Ok(pos);
        }
        let Ok((next, scalar)) = string_scalar(source, at) else {
            return Err(Error::Json);
        };
        pos = put_utf8(output, pos, scalar)?;
        at = next;
    }
    Err(Error::Json)
}

/// Whether the JSON string whose body starts at `start`, read with the JSON
/// codec up to the closing quote, is the UTF-8 octets `expected` after
/// escape processing (RFC 7515 §10.13).
fn text_eq(source: &[u8], start: usize, expected: &[u8]) -> bool {
    let mut at = start;
    let mut pos = 0;
    while at < source.len() {
        if source[at] == b'"' {
            return pos == expected.len();
        }
        let Ok((next, scalar)) = string_scalar(source, at) else {
            return false;
        };
        let Some(after) = utf8_eq(expected, pos, scalar) else {
            return false;
        };
        at = next;
        pos = after;
    }
    false
}

/// The position after `expected[pos..]`'s first character when that
/// character is the UTF-8 encoding of `scalar`.
const fn utf8_eq(expected: &[u8], pos: usize, scalar: u32) -> Option<usize> {
    let mut octets = [0; 4];
    let Ok(width) = put_utf8(&mut octets, 0, scalar) else {
        return None;
    };
    if expected.len() - pos < width {
        return None;
    }
    let mut k = 0;
    while k < width {
        if octets[k] != expected[pos + k] {
            return None;
        }
        k += 1;
    }
    Some(pos + width)
}

/// Writes the UTF-8 encoding of a Unicode scalar value at `pos`.
const fn put_utf8(output: &mut [u8], pos: usize, scalar: u32) -> Result<usize, Error> {
    let width = utf8_width(scalar);
    if output.len() - pos < width {
        return Err(Error::Capacity);
    }
    if width == 1 {
        output[pos] = scalar as u8;
        return Ok(pos + 1);
    }
    if width == 2 {
        output[pos] = 0xc0 | (scalar >> 6) as u8;
        output[pos + 1] = 0x80 | (scalar & 0x3f) as u8;
        return Ok(pos + 2);
    }
    if width == 3 {
        output[pos] = 0xe0 | (scalar >> 12) as u8;
        output[pos + 1] = 0x80 | ((scalar >> 6) & 0x3f) as u8;
        output[pos + 2] = 0x80 | (scalar & 0x3f) as u8;
        return Ok(pos + 3);
    }
    output[pos] = 0xf0 | (scalar >> 18) as u8;
    output[pos + 1] = 0x80 | ((scalar >> 12) & 0x3f) as u8;
    output[pos + 2] = 0x80 | ((scalar >> 6) & 0x3f) as u8;
    output[pos + 3] = 0x80 | (scalar & 0x3f) as u8;
    Ok(pos + 4)
}

const fn utf8_width(scalar: u32) -> usize {
    if scalar < 0x80 {
        return 1;
    }
    if scalar < 0x800 {
        return 2;
    }
    if scalar < 0x1_0000 {
        return 3;
    }
    4
}
