//! RFC 9651 fields. Text and byte payloads are spans in the original input.

// Keeping these comparisons explicit avoids opaque RangeInclusive calls in Lean.
#![allow(clippy::manual_range_contains)]

mod payload;
mod serialize;

pub use payload::{decode_payload, write_bytes, write_display, write_string};
pub use serialize::{round_decimal, write_bare, write_node};

/// Terminator for every node chain.
pub const NONE: usize = usize::MAX;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Invalid wire syntax or an invalid value to serialize.
    Syntax,
    /// Insufficient caller-supplied node or output storage.
    Capacity,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldKind {
    Item,
    List,
    Dictionary,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Truth {
    False,
    True,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const EMPTY: Self = Self { start: 0, end: 0 };

    pub fn of(self, input: &[u8]) -> Result<&[u8], Error> {
        if self.end > input.len() {
            return Err(Error::Syntax);
        }
        if self.start > self.end {
            return Err(Error::Syntax);
        }
        Ok(&input[self.start..self.end])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Bare {
    Integer(i64),
    /// Thousandths, including zero for negative zero on the wire.
    Decimal(i64),
    String(Span),
    Token(Span),
    Bytes(Span),
    Boolean(Truth),
    Date(i64),
    Display(Span),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Value {
    List,
    Dictionary,
    InnerList,
    Item(Bare),
}

/// An arena node. A field starts at index zero. Dictionary members and
/// parameters carry keys. List members and inner-list items have empty keys.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Node {
    pub value: Value,
    pub key: Span,
    pub children: usize,
    pub params: usize,
    pub next: usize,
}

impl Node {
    pub const EMPTY: Self = Self::new(Value::Item(Bare::Boolean(Truth::True)));

    const fn new(value: Value) -> Self {
        Self {
            value,
            key: Span::EMPTY,
            children: NONE,
            params: NONE,
            next: NONE,
        }
    }
}

#[derive(Clone, Copy)]
enum Duplicates {
    Overwrite,
    Reject,
}

struct Chain {
    first: usize,
    last: usize,
}

impl Chain {
    fn new() -> Self {
        Self {
            first: NONE,
            last: NONE,
        }
    }

    fn append(&mut self, nodes: &mut [Node], index: usize) {
        if self.last == NONE {
            self.first = index;
        } else {
            nodes[self.last].next = index;
        }
        self.last = index;
    }

    fn insert(
        &mut self,
        input: &[u8],
        nodes: &mut [Node],
        index: usize,
        duplicates: Duplicates,
    ) -> Result<(), Error> {
        let key = nodes[index].key;
        let mut at = self.first;
        while at != NONE {
            let old = nodes[at];
            if key_eq(input, old.key, key) {
                match duplicates {
                    Duplicates::Reject => return Err(Error::Syntax),
                    Duplicates::Overwrite => {
                        let mut member = nodes[index];
                        member.next = old.next;
                        nodes[at] = member;
                        return Ok(());
                    }
                }
            }
            at = old.next;
        }
        self.append(nodes, index);
        Ok(())
    }
}

fn key_eq(input: &[u8], a: Span, b: Span) -> bool {
    if a.end - a.start != b.end - b.start {
        return false;
    }
    let mut left = a.start;
    let mut right = b.start;
    while left < a.end {
        if input[left] != input[right] {
            return false;
        }
        left += 1;
        right += 1;
    }
    true
}

struct Reader {
    at: usize,
    used: usize,
}

/// Parse one combined HTTP field value. On success the returned length bounds
/// all live arena indices. Each wire member, item, or parameter takes one slot,
/// including occurrences later overwritten. A failed call yields no field.
pub fn parse(input: &[u8], kind: FieldKind, nodes: &mut [Node]) -> Result<usize, Error> {
    parse_field(input, kind, nodes, Duplicates::Overwrite)
}

/// Parse a dictionary whose field definition requires unique member keys.
pub fn parse_unique_dictionary(input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
    parse_field(input, FieldKind::Dictionary, nodes, Duplicates::Reject)
}

fn parse_field(
    input: &[u8],
    kind: FieldKind,
    nodes: &mut [Node],
    duplicates: Duplicates,
) -> Result<usize, Error> {
    let mut reader = Reader { at: 0, used: 0 };
    reader.spaces(input);
    match kind {
        FieldKind::Item => {
            reader.item(input, nodes)?;
        }
        FieldKind::List => reader.collection(input, nodes, FieldKind::List, duplicates)?,
        FieldKind::Dictionary => {
            reader.collection(input, nodes, FieldKind::Dictionary, duplicates)?;
        }
    }
    reader.spaces(input);
    if reader.at != input.len() {
        return Err(Error::Syntax);
    }
    Ok(reader.used)
}

fn byte(input: &[u8], at: usize) -> u8 {
    if at < input.len() { input[at] } else { 0 }
}

fn digit(c: u8) -> bool {
    (c >= b'0') & (c <= b'9')
}

fn lower(c: u8) -> bool {
    (c >= b'a') & (c <= b'z')
}

fn alpha(c: u8) -> bool {
    lower(c) | ((c >= b'A') & (c <= b'Z'))
}

fn printable(c: u8) -> bool {
    (c >= 32) & (c <= 126)
}

fn key_start(c: u8) -> bool {
    lower(c) | (c == b'*')
}

fn key_char(c: u8) -> bool {
    key_start(c) | digit(c) | (c == b'_') | (c == b'-') | (c == b'.')
}

fn token_start(c: u8) -> bool {
    alpha(c) | (c == b'*')
}

fn token_char(c: u8) -> bool {
    if alpha(c) | digit(c) {
        return true;
    }
    matches!(
        c,
        b'!' | b'#'
            | b'$'
            | b'%'
            | b'&'
            | b'\''
            | b'*'
            | b'+'
            | b'-'
            | b'.'
            | b'^'
            | b'_'
            | b'`'
            | b'|'
            | b'~'
            | b':'
            | b'/'
    )
}

impl Reader {
    fn push(&mut self, nodes: &mut [Node], node: Node) -> Result<usize, Error> {
        let index = self.used;
        if index >= nodes.len() {
            return Err(Error::Capacity);
        }
        nodes[index] = node;
        self.used += 1;
        Ok(index)
    }

    fn peek(&self, input: &[u8]) -> u8 {
        byte(input, self.at)
    }

    fn take(&mut self, input: &[u8], expected: u8) -> Result<(), Error> {
        if self.at >= input.len() {
            return Err(Error::Syntax);
        }
        if input[self.at] != expected {
            return Err(Error::Syntax);
        }
        self.at += 1;
        Ok(())
    }

    fn spaces(&mut self, input: &[u8]) {
        while self.peek(input) == b' ' {
            self.at += 1;
        }
    }

    fn ows(&mut self, input: &[u8]) {
        let mut c = self.peek(input);
        while (c == b' ') | (c == b'\t') {
            self.at += 1;
            c = self.peek(input);
        }
    }

    fn key(&mut self, input: &[u8]) -> Result<Span, Error> {
        let start = self.at;
        if !key_start(self.peek(input)) {
            return Err(Error::Syntax);
        }
        while key_char(self.peek(input)) {
            self.at += 1;
        }
        Ok(Span {
            start,
            end: self.at,
        })
    }

    fn collection(
        &mut self,
        input: &[u8],
        nodes: &mut [Node],
        kind: FieldKind,
        duplicates: Duplicates,
    ) -> Result<(), Error> {
        let value = match kind {
            FieldKind::List => Value::List,
            FieldKind::Dictionary => Value::Dictionary,
            FieldKind::Item => return Err(Error::Syntax),
        };
        let root = self.push(nodes, Node::new(value))?;
        let mut members = Chain::new();
        loop {
            if self.at == input.len() {
                nodes[root].children = members.first;
                return Ok(());
            }
            self.collection_member(input, nodes, &mut members, kind, duplicates)?;
            self.ows(input);
            if self.at < input.len() {
                self.take(input, b',')?;
                self.ows(input);
                if self.at == input.len() {
                    return Err(Error::Syntax);
                }
            }
        }
    }

    fn collection_member(
        &mut self,
        input: &[u8],
        nodes: &mut [Node],
        members: &mut Chain,
        kind: FieldKind,
        duplicates: Duplicates,
    ) -> Result<(), Error> {
        match kind {
            FieldKind::List => {
                let member = self.member(input, nodes)?;
                members.append(nodes, member);
                Ok(())
            }
            FieldKind::Dictionary => {
                let member = self.dictionary_member(input, nodes)?;
                members.insert(input, nodes, member, duplicates)
            }
            FieldKind::Item => Err(Error::Syntax),
        }
    }

    fn dictionary_member(&mut self, input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
        let key = self.key(input)?;
        let index = if self.peek(input) == b'=' {
            self.at += 1;
            self.member(input, nodes)?
        } else {
            let index = self.push(nodes, Node::EMPTY)?;
            nodes[index].params = self.params(input, nodes)?;
            index
        };
        nodes[index].key = key;
        Ok(index)
    }

    fn member(&mut self, input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
        if self.peek(input) == b'(' {
            self.inner_list(input, nodes)
        } else {
            self.item(input, nodes)
        }
    }

    fn inner_list(&mut self, input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
        self.take(input, b'(')?;
        let index = self.push(nodes, Node::new(Value::InnerList))?;
        let mut items = Chain::new();
        self.spaces(input);
        loop {
            if self.peek(input) == b')' {
                self.at += 1;
                nodes[index].children = items.first;
                nodes[index].params = self.params(input, nodes)?;
                return Ok(index);
            }
            let item = self.item(input, nodes)?;
            items.append(nodes, item);
            let c = self.peek(input);
            if !((c == b' ') | (c == b')')) {
                return Err(Error::Syntax);
            }
            self.spaces(input);
        }
    }

    fn item(&mut self, input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
        let bare = self.bare(input)?;
        let index = self.push(nodes, Node::new(Value::Item(bare)))?;
        nodes[index].params = self.params(input, nodes)?;
        Ok(index)
    }

    fn params(&mut self, input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
        let mut params = Chain::new();
        while self.peek(input) == b';' {
            let index = self.parameter(input, nodes)?;
            params.insert(input, nodes, index, Duplicates::Overwrite)?;
        }
        Ok(params.first)
    }

    fn parameter(&mut self, input: &[u8], nodes: &mut [Node]) -> Result<usize, Error> {
        self.at += 1;
        self.spaces(input);
        let key = self.key(input)?;
        let value = if self.peek(input) == b'=' {
            self.at += 1;
            self.bare(input)?
        } else {
            Bare::Boolean(Truth::True)
        };
        let mut node = Node::new(Value::Item(value));
        node.key = key;
        self.push(nodes, node)
    }

    fn bare(&mut self, input: &[u8]) -> Result<Bare, Error> {
        let c = self.peek(input);
        match c {
            b'0' | b'1' | b'2' | b'3' | b'4' | b'5' | b'6' | b'7' | b'8' | b'9' | b'-' => {
                self.number(input)
            }
            b'"' => Ok(Bare::String(self.string(input)?)),
            b':' => Ok(Bare::Bytes(self.bytes(input)?)),
            b'?' => self.boolean(input),
            b'@' => self.date(input),
            b'%' => Ok(Bare::Display(self.display(input)?)),
            _ => Ok(Bare::Token(self.token(input)?)),
        }
    }

    fn digits(&mut self, input: &[u8], limit: usize) -> Result<(i64, usize), Error> {
        let start = self.at;
        let mut value = 0;
        let mut c = self.peek(input);
        loop {
            if !digit(c) {
                return finish_digits(start, self.at, value);
            }
            if self.at - start == limit {
                return Err(Error::Syntax);
            }
            value = value * 10 + (c - b'0') as i64;
            self.at += 1;
            c = self.peek(input);
        }
    }

    fn number(&mut self, input: &[u8]) -> Result<Bare, Error> {
        let sign = if self.peek(input) == b'-' {
            self.at += 1;
            -1
        } else {
            1
        };
        let (whole, count) = self.digits(input, 15)?;
        if self.peek(input) != b'.' {
            return Ok(Bare::Integer(sign * whole));
        }
        if count > 12 {
            return Err(Error::Syntax);
        }
        self.at += 1;
        let (fraction, count) = self.digits(input, 3)?;
        let scale = match count {
            1 => 100,
            2 => 10,
            _ => 1,
        };
        Ok(Bare::Decimal(sign * (whole * 1000 + fraction * scale)))
    }

    fn token(&mut self, input: &[u8]) -> Result<Span, Error> {
        let start = self.at;
        if !token_start(self.peek(input)) {
            return Err(Error::Syntax);
        }
        while token_char(self.peek(input)) {
            self.at += 1;
        }
        Ok(Span {
            start,
            end: self.at,
        })
    }

    fn boolean(&mut self, input: &[u8]) -> Result<Bare, Error> {
        self.at += 1;
        let value = match self.peek(input) {
            b'0' => Truth::False,
            b'1' => Truth::True,
            _ => return Err(Error::Syntax),
        };
        self.at += 1;
        Ok(Bare::Boolean(value))
    }

    fn date(&mut self, input: &[u8]) -> Result<Bare, Error> {
        self.at += 1;
        match self.number(input)? {
            Bare::Integer(value) => Ok(Bare::Date(value)),
            _ => Err(Error::Syntax),
        }
    }
}

fn finish_digits(start: usize, end: usize, value: i64) -> Result<(i64, usize), Error> {
    if start == end {
        return Err(Error::Syntax);
    }
    Ok((value, end - start))
}
