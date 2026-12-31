//! What the connection reads in field values (`Http1EngineSpec.lean`,
//! "Connection-relevant field semantics"): list members, connection options
//! and the 100-continue expectation. The codec has already checked the
//! syntax of every line; nothing here reads the wire.

use fictionet_proto_http1::http1::Field;

/// A message head the application sends: its octets, and where each field
/// line's name and value are in them. The engine reads the parts and writes
/// the head through the encoder.
pub trait Head {
    /// The octets the spans of this head name.
    fn octets(&self) -> &[u8];
    /// How many field lines.
    fn fields(&self) -> usize;
    /// Field line `index`, in the order to send.
    fn field(&self, index: usize) -> Option<Field>;
}

/// The byte at `at`, or 256 when there is none.
pub fn at(bytes: &[u8], at: usize) -> u16 {
    match bytes.get(at) {
        Some(byte) => u16::from(*byte),
        None => 256,
    }
}

/// `bytes[from..to]`, or nothing when that is not a range of `bytes`.
pub fn part(bytes: &[u8], from: usize, to: usize) -> &[u8] {
    match bytes.get(from..to) {
        Some(part) => part,
        None => &[],
    }
}

/// `bytes` from `from` on, or nothing when `from` is past the end.
pub fn tail(bytes: &[u8], from: usize) -> &[u8] {
    match bytes.get(from..) {
        Some(rest) => rest,
        None => &[],
    }
}

/// An ASCII letter in lower case, any other octet as it is (`lowerByte`).
const fn lower(byte: u16) -> u16 {
    if byte >= b'A' as u16 && byte <= b'Z' as u16 {
        return byte + 32;
    }
    byte
}

/// Whether two octet strings are equal without regard to ASCII case (`ci`).
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    let mut equal = true;
    while equal & (i < a.len()) {
        equal = lower(at(a, i)) == lower(at(b, i));
        i += 1;
    }
    equal
}

/// Whether two octet strings are the same.
pub fn exact(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    let mut equal = true;
    while equal & (i < a.len()) {
        equal = at(a, i) == at(b, i);
        i += 1;
    }
    equal
}

/// Whether there is an octet at `at` and it is SP or HTAB.
fn blank(bytes: &[u8], at_: usize) -> bool {
    let byte = at(bytes, at_);
    (byte == u16::from(b' ')) | (byte == u16::from(b'\t'))
}

/// One member of a list value: its octets are `value[start..end]`, and the
/// next member starts at `next`.
pub struct Member {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) next: usize,
}

enum Quoting {
    Outside,
    Inside,
    Escaped,
}

/// The member of `value` that starts at `from` (`membersAux`): up to the
/// next comma outside a quoted string, without the whitespace at its ends
/// (`trim`; RFC 9110 5.6.1, 5.6.3, 5.6.4).
pub fn member(value: &[u8], from: usize) -> Member {
    const COMMA: u16 = b',' as u16;
    const QUOTE: u16 = b'"' as u16;
    const BACKSLASH: u16 = b'\\' as u16;
    let mut i = from;
    let mut quoting = Quoting::Outside;
    let mut going = true;
    while going & (i < value.len()) {
        quoting = match (quoting, at(value, i)) {
            (Quoting::Outside, COMMA) => {
                going = false;
                Quoting::Outside
            }
            (Quoting::Outside, QUOTE) | (Quoting::Escaped, _) => Quoting::Inside,
            (Quoting::Inside, QUOTE) => Quoting::Outside,
            (Quoting::Inside, BACKSLASH) => Quoting::Escaped,
            (unchanged, _) => unchanged,
        };
        i += 1;
    }
    // The loop stopped one past a comma, or at the end of the value.
    let stop = if going { i } else { i - 1 };
    let mut start = from;
    while (start < stop) & blank(value, start) {
        start += 1;
    }
    let mut end = stop;
    // `&&`: the octet before `end` is looked at only when there is one, so
    // an empty member at the start of the value (`end` zero) is no
    // underflow.
    while (start < end) && blank(value, end - 1) {
        end -= 1;
    }
    Member {
        start,
        end,
        next: stop.saturating_add(1),
    }
}

/// Whether a member of the list `value` is `wanted`, without regard to
/// case (`members`, as `option` and `expects100` use it).
pub fn has_member(value: &[u8], wanted: &[u8]) -> bool {
    let mut found = false;
    let mut from = 0usize;
    while !found & (from <= value.len()) & (from != usize::MAX) {
        let m = member(value, from);
        found = same(part(value, m.start, m.end), wanted);
        from = m.next;
    }
    found
}

/// Whether the list `value` has a member that is not empty.
pub fn has_any(value: &[u8]) -> bool {
    let mut found = false;
    let mut from = 0usize;
    while !found & (from <= value.len()) & (from != usize::MAX) {
        let m = member(value, from);
        found = m.start < m.end;
        from = m.next;
    }
    found
}

/// How many octets of `protocol` come before its first "/".
fn name_length(protocol: &[u8]) -> usize {
    let mut i = 0usize;
    while (i < protocol.len()) & (at(protocol, i) != u16::from(b'/')) {
        i += 1;
    }
    i
}

/// Whether two protocols are the same: the names without regard to case,
/// the versions exactly (`sameProtocol`; RFC 9110 7.8).
pub fn same_protocol(a: &[u8], b: &[u8]) -> bool {
    let an = name_length(a);
    let bn = name_length(b);
    same(part(a, 0, an), part(b, 0, bn)) & exact(tail(a, an), tail(b, bn))
}

/// Whether the list `value` has a member that is `protocol`
/// (`sameProtocol`).
pub fn lists_protocol(value: &[u8], protocol: &[u8]) -> bool {
    let mut found = false;
    let mut from = 0usize;
    while !found & (from <= value.len()) & (from != usize::MAX) {
        let m = member(value, from);
        found = (m.start < m.end) & same_protocol(protocol, part(value, m.start, m.end));
        from = m.next;
    }
    found
}

/// What the connection needs to know of a head's fields.
#[derive(Clone, Copy)]
pub struct Facts {
    /// The Expect field has the member "100-continue" (`expects100`).
    pub(crate) expects: bool,
    /// There is a Transfer-Encoding line (`present fs "transfer-encoding"`).
    pub(crate) coded: bool,
    /// The Upgrade field has a member (`members r.headers "upgrade" ≠ []`).
    pub(crate) protocols: bool,
    pub(crate) connection: ConnectionOptions,
}

#[derive(Clone, Copy)]
pub struct ConnectionOptions {
    /// The Connection field has the option "close" (`option fs "close"`).
    pub(crate) close: bool,
    /// The Connection field has the option "upgrade".
    pub(crate) upgrade: bool,
}

impl Facts {
    pub(crate) const NONE: Self = Self {
        expects: false,
        coded: false,
        protocols: false,
        connection: ConnectionOptions {
            close: false,
            upgrade: false,
        },
    };
}

/// `facts` with what one field line adds.
pub fn line(facts: Facts, name: &[u8], value: &[u8]) -> Facts {
    let mut out = facts;
    if same(name, b"connection") {
        out.connection.close = facts.connection.close | has_member(value, b"close");
        out.connection.upgrade = facts.connection.upgrade | has_member(value, b"upgrade");
        return out;
    }
    if same(name, b"expect") {
        out.expects = facts.expects | has_member(value, b"100-continue");
        return out;
    }
    if same(name, b"transfer-encoding") {
        out.coded = true;
        return out;
    }
    if same(name, b"upgrade") {
        out.protocols = facts.protocols | has_any(value);
        return out;
    }
    out
}

/// The facts of a head the application sends. They end at a field the head
/// announces but cannot hand out; the encoder refuses such a head.
pub fn facts_of<H: Head>(head: &H) -> Facts {
    let octets = head.octets();
    let count = head.fields();
    let mut facts = Facts::NONE;
    let mut i = 0usize;
    while i < count {
        let Some(field) = head.field(i) else {
            return facts;
        };
        facts = line(
            facts,
            part(octets, field.name.start, field.name.end),
            part(octets, field.value.start, field.value.end),
        );
        i += 1;
    }
    facts
}

/// Whether an Upgrade line of `head` lists `protocol`. A field the head
/// announces but cannot hand out ends the search.
pub fn offers<H: Head>(head: &H, protocol: &[u8]) -> bool {
    let octets = head.octets();
    let count = head.fields();
    let mut found = false;
    let mut i = 0usize;
    while !found && (i < count) {
        let Some(field) = head.field(i) else {
            return false;
        };
        found = same(part(octets, field.name.start, field.name.end), b"upgrade")
            & lists_protocol(part(octets, field.value.start, field.value.end), protocol);
        i += 1;
    }
    found
}

/// Whether `head` offers every protocol the list `value` names.
pub fn offers_all<H: Head>(head: &H, value: &[u8]) -> bool {
    let mut all = true;
    let mut from = 0usize;
    while all & (from <= value.len()) & (from != usize::MAX) {
        let m = member(value, from);
        all = (m.start >= m.end) | offers(head, part(value, m.start, m.end));
        from = m.next;
    }
    all
}
