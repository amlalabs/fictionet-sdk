use crate::lex::NameOrder;
use crate::{Error, Kind, Limits, NO_NODE, Node, Span, Spelling, lex};

pub struct Index<const VALUES: usize> {
    pub(crate) nodes: [Node; VALUES],
    pub(crate) len: usize,
}

#[derive(Clone, Copy)]
struct Cursor {
    parent: usize,
    position: usize,
    depth: usize,
    phase: Phase,
}

#[derive(Clone, Copy)]
enum Phase {
    First,
    Next,
    After,
}

const NO_NAME: Span = Span { start: 0, end: 0 };

pub fn decode<const VALUES: usize>(
    input: &[u8],
    limits: Limits,
    spelling: Spelling,
) -> Result<Index<VALUES>, Error> {
    if input.len() > limits.input_bytes_max {
        return Err(Error::InputLimit);
    }
    let mut index = Index {
        nodes: [Node::EMPTY; VALUES],
        len: 0,
    };
    let start = skip(input, 0, spelling)?;
    let root = value(input, start, 0, limits, spelling)?;
    index.push(root)?;
    let mut cursor = enter(0, &root, 0);
    loop {
        if cursor.parent == NO_NODE {
            return finish(input, index, cursor.position, spelling);
        }
        cursor = index.step(input, cursor, limits, spelling)?;
    }
}

fn finish<const VALUES: usize>(
    input: &[u8],
    index: Index<VALUES>,
    position: usize,
    spelling: Spelling,
) -> Result<Index<VALUES>, Error> {
    let end = skip(input, position, spelling)?;
    if end == input.len() {
        Ok(index)
    } else {
        Err(Error::Syntax)
    }
}

const fn enter(index: usize, node: &Node, depth: usize) -> Cursor {
    enter_parts(index, node.kind, node.span.end, node.parent, depth)
}

#[inline]
const fn enter_parts(index: usize, kind: Kind, end: usize, parent: usize, depth: usize) -> Cursor {
    match kind {
        Kind::Object | Kind::Array => Cursor {
            parent: index,
            position: end,
            depth: depth + 1,
            phase: Phase::First,
        },
        _ => Cursor {
            parent,
            position: end,
            depth,
            phase: Phase::After,
        },
    }
}

impl<const VALUES: usize> Index<VALUES> {
    const fn push(&mut self, node: Node) -> Result<usize, Error> {
        let index = self.len;
        if index >= VALUES {
            return Err(Error::ValueLimit);
        }
        self.nodes[index] = node;
        self.len = index + 1;
        Ok(index)
    }

    #[inline]
    const fn push_parts(
        &mut self,
        kind: Kind,
        span: Span,
        name: Span,
        parent: usize,
    ) -> Result<usize, Error> {
        let index = self.len;
        if index >= VALUES {
            return Err(Error::ValueLimit);
        }
        let node = &mut self.nodes[index];
        node.kind = kind;
        node.span = span;
        node.name = name;
        node.parent = parent;
        node.first = NO_NODE;
        node.last = NO_NODE;
        node.next = NO_NODE;
        node.members = 0;
        self.len = index + 1;
        Ok(index)
    }

    fn step(
        &mut self,
        input: &[u8],
        cursor: Cursor,
        limits: Limits,
        spelling: Spelling,
    ) -> Result<Cursor, Error> {
        let position = skip(input, cursor.position, spelling)?;
        let close = match self.nodes[cursor.parent].kind {
            Kind::Object => b'}',
            _ => b']',
        };
        let token = byte(input, position);
        if token == close {
            return self.close(cursor, position);
        }
        match cursor.phase {
            Phase::After => {
                if token != b',' {
                    return Err(Error::Syntax);
                }
                Ok(Cursor {
                    position: position + 1,
                    phase: Phase::Next,
                    ..cursor
                })
            }
            _ => self.child(input, cursor, position, limits, spelling),
        }
    }

    const fn close(&mut self, cursor: Cursor, position: usize) -> Result<Cursor, Error> {
        if matches!(cursor.phase, Phase::Next) {
            return Err(Error::Syntax);
        }
        let end = position + 1;
        self.nodes[cursor.parent].span.end = end;
        Ok(Cursor {
            parent: self.nodes[cursor.parent].parent,
            position: end,
            depth: cursor.depth - 1,
            phase: Phase::After,
        })
    }

    fn child(
        &mut self,
        input: &[u8],
        cursor: Cursor,
        position: usize,
        limits: Limits,
        spelling: Spelling,
    ) -> Result<Cursor, Error> {
        let parent = &self.nodes[cursor.parent];
        let (start, name) = child_prefix(input, parent, position, limits, spelling)?;
        // The predecessor uses these fields from before the child is written.
        let order = Node {
            kind: parent.kind,
            first: parent.first,
            last: parent.last,
            ..Node::EMPTY
        };
        let (kind, span) = value_parts(input, start, cursor.depth, limits, spelling)?;
        let child = self.push_parts(kind, span, name, cursor.parent)?;
        let previous = child_predecessor(input, self, &order, name, spelling)?;
        self.link(cursor.parent, child, previous);
        Ok(enter_parts(
            child,
            kind,
            span.end,
            cursor.parent,
            cursor.depth,
        ))
    }

    const fn link(&mut self, parent: usize, child: usize, previous: usize) {
        let next = if previous == NO_NODE {
            let next = self.nodes[parent].first;
            self.nodes[parent].first = child;
            next
        } else {
            let next = self.nodes[previous].next;
            self.nodes[previous].next = child;
            next
        };
        self.nodes[child].next = next;
        if next == NO_NODE {
            self.nodes[parent].last = child;
        }
        self.nodes[parent].members += 1;
    }
}

fn child_prefix(
    input: &[u8],
    parent: &Node,
    position: usize,
    limits: Limits,
    spelling: Spelling,
) -> Result<(usize, Span), Error> {
    if !matches!(parent.kind, Kind::Object) {
        return Ok((position, NO_NAME));
    }
    if parent.members == limits.object_members_max {
        return Err(Error::MemberLimit);
    }
    let end = string(input, position, limits, spelling)?;
    let separator = skip(input, end, spelling)?;
    if byte(input, separator) != b':' {
        return Err(Error::Syntax);
    }
    let start = skip(input, separator + 1, spelling)?;
    Ok((
        start,
        Span {
            start: position,
            end,
        },
    ))
}

#[inline]
fn child_predecessor<const VALUES: usize>(
    input: &[u8],
    index: &Index<VALUES>,
    parent: &Node,
    name: Span,
    spelling: Spelling,
) -> Result<usize, Error> {
    let last = parent.last;
    if last == NO_NODE {
        return Ok(last);
    }
    if !matches!(parent.kind, Kind::Object) {
        return Ok(last);
    }
    let order = lex::compare_strings(input, index.nodes[last].name.start, name.start)?;
    match order {
        NameOrder::Equal => Err(Error::DuplicateName),
        NameOrder::Before => Ok(last),
        NameOrder::After => match spelling {
            Spelling::Canonical => Err(Error::NonCanonical),
            Spelling::Alternate => insert_before(input, index, parent.first, name.start),
        },
    }
}

fn insert_before<const VALUES: usize>(
    input: &[u8],
    index: &Index<VALUES>,
    first: usize,
    name_start: usize,
) -> Result<usize, Error> {
    let mut previous = NO_NODE;
    let mut child = first;
    loop {
        if child == NO_NODE {
            return Ok(previous);
        }
        let node = &index.nodes[child];
        match lex::compare_strings(input, node.name.start, name_start)? {
            NameOrder::Equal => return Err(Error::DuplicateName),
            NameOrder::Before => {
                previous = child;
                child = node.next;
            }
            NameOrder::After => return Ok(previous),
        }
    }
}

fn value(
    input: &[u8],
    start: usize,
    depth: usize,
    limits: Limits,
    spelling: Spelling,
) -> Result<Node, Error> {
    let (kind, span) = value_parts(input, start, depth, limits, spelling)?;
    Ok(Node {
        kind,
        span,
        ..Node::EMPTY
    })
}

#[inline]
fn value_parts(
    input: &[u8],
    start: usize,
    depth: usize,
    limits: Limits,
    spelling: Spelling,
) -> Result<(Kind, Span), Error> {
    let kind = match byte(input, start) {
        b'{' => Kind::Object,
        b'[' => Kind::Array,
        b'"' => Kind::String,
        b'n' => Kind::Null,
        b't' => Kind::True,
        b'f' => Kind::False,
        b'-' | b'0'..=b'9' => Kind::Number,
        _ => return Err(Error::Syntax),
    };
    let end = value_end(input, start, kind, depth, limits, spelling)?;
    Ok((kind, Span { start, end }))
}

fn value_end(
    input: &[u8],
    start: usize,
    kind: Kind,
    depth: usize,
    limits: Limits,
    spelling: Spelling,
) -> Result<usize, Error> {
    match kind {
        Kind::Object | Kind::Array => {
            if depth == limits.depth_max {
                return Err(Error::DepthLimit);
            }
            Ok(start + 1)
        }
        Kind::String => string(input, start, limits, spelling),
        Kind::Number => {
            let number = lex::scan_number(input, start)?;
            check_spelling(spelling, lex::number_spelling(&number))?;
            Ok(number.end)
        }
        Kind::Null => literal(input, start, b"null"),
        Kind::True => literal(input, start, b"true"),
        Kind::False => literal(input, start, b"false"),
    }
}

const fn literal(input: &[u8], start: usize, text: &[u8]) -> Result<usize, Error> {
    if input.len() - start < text.len() {
        return Err(Error::Syntax);
    }
    let mut offset = 0;
    loop {
        if offset == text.len() {
            return Ok(start + text.len());
        }
        if input[start + offset] != text[offset] {
            return Err(Error::Syntax);
        }
        offset += 1;
    }
}

fn string(input: &[u8], start: usize, limits: Limits, spelling: Spelling) -> Result<usize, Error> {
    let (end, actual) = lex::scan_string(input, start, limits.string_bytes_max)?;
    check_spelling(spelling, actual)?;
    Ok(end)
}

const fn check_spelling(required: Spelling, actual: Spelling) -> Result<(), Error> {
    match (required, actual) {
        (Spelling::Canonical, Spelling::Alternate) => Err(Error::NonCanonical),
        _ => Ok(()),
    }
}

const fn skip(input: &[u8], start: usize, spelling: Spelling) -> Result<usize, Error> {
    let mut position = start;
    loop {
        if !matches!(byte(input, position), b' ' | b'\t' | b'\r' | b'\n') {
            return Ok(position);
        }
        if matches!(spelling, Spelling::Canonical) {
            return Err(Error::NonCanonical);
        }
        position += 1;
    }
}

const fn byte(input: &[u8], position: usize) -> u8 {
    if position < input.len() {
        input[position]
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::{Cursor, Error, Index, Kind, Limits, Node, Phase, Span, Spelling};

    #[test]
    fn predecessor_uses_snapshot_when_parent_aliases_new_slot() {
        let mut index = Index {
            nodes: [
                Node {
                    kind: Kind::Object,
                    first: 1,
                    last: 1,
                    members: 1,
                    ..Node::EMPTY
                },
                Node {
                    name: Span { start: 0, end: 3 },
                    ..Node::EMPTY
                },
            ],
            len: 0,
        };
        let cursor = Cursor {
            parent: 0,
            position: 0,
            depth: 1,
            phase: Phase::First,
        };
        let limits = Limits {
            input_bytes_max: 32,
            depth_max: 8,
            object_members_max: 8,
            string_bytes_max: 8,
        };
        let result = index.child(br#""a":true"#, cursor, 0, limits, Spelling::Alternate);
        assert!(matches!(result, Err(Error::DuplicateName)));
        assert_eq!(index.len, 1);
        assert_eq!(index.nodes[0].kind, Kind::True);
    }
}
