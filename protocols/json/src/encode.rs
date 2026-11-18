use crate::{Error, Kind, NO_NODE, Node, Span, lex, parse::Index};

pub struct Writer<'out> {
    output: &'out mut [u8],
    position: usize,
    bytes_max: usize,
}

impl Writer<'_> {
    pub const fn put(&mut self, byte: u8) -> Result<(), Error> {
        let position = self.position;
        if position >= self.bytes_max {
            return Err(Error::InputLimit);
        }
        if position >= self.output.len() {
            return Err(Error::OutputTooSmall);
        }
        self.output[position] = byte;
        self.position = position + 1;
        Ok(())
    }

    fn copy(&mut self, bytes: &[u8], span: Span) -> Result<(), Error> {
        let mut index = span.start;
        loop {
            if index == span.end {
                return Ok(());
            }
            self.put(bytes[index])?;
            index += 1;
        }
    }
}

#[derive(Clone, Copy)]
enum Visit {
    Open,
    Close,
}

pub fn document<const VALUES: usize>(
    input: &[u8],
    index: &Index<VALUES>,
    bytes_max: usize,
    output: &mut [u8],
) -> Result<usize, Error> {
    let mut writer = Writer {
        output,
        position: 0,
        bytes_max,
    };
    let mut current = 0;
    let mut visit = Visit::Open;
    loop {
        if current == NO_NODE {
            return Ok(writer.position);
        }
        let node = index.nodes[current];
        match visit {
            Visit::Open => {
                open(input, &node, &mut writer)?;
                if node.first == NO_NODE {
                    visit = Visit::Close;
                } else {
                    current = node.first;
                }
            }
            Visit::Close => {
                close(node.kind, &mut writer)?;
                if node.next == NO_NODE {
                    current = node.parent;
                } else {
                    writer.put(b',')?;
                    current = node.next;
                    visit = Visit::Open;
                }
            }
        }
    }
}

fn open(input: &[u8], node: &Node, writer: &mut Writer<'_>) -> Result<(), Error> {
    if node.name.end != node.name.start {
        string(input, node.name, writer)?;
        writer.put(b':')?;
    }
    match node.kind {
        Kind::Object => writer.put(b'{'),
        Kind::Array => writer.put(b'['),
        Kind::String => string(input, node.span, writer),
        Kind::Number => {
            let number = lex::scan_number(input, node.span.start)?;
            lex::emit_number(&number, input, writer)
        }
        _ => writer.copy(input, node.span),
    }
}

const fn close(kind: Kind, writer: &mut Writer<'_>) -> Result<(), Error> {
    match kind {
        Kind::Object => writer.put(b'}'),
        Kind::Array => writer.put(b']'),
        _ => Ok(()),
    }
}

fn string(input: &[u8], span: Span, writer: &mut Writer<'_>) -> Result<(), Error> {
    writer.put(b'"')?;
    let mut position = span.start + 1;
    let end_quote = span.end - 1;
    loop {
        if position == end_quote {
            return writer.put(b'"');
        }
        if input[position] == b'\\' {
            let (end, scalar) = lex::decode_scalar(input, position)?;
            escaped(scalar, writer)?;
            position = end;
        } else {
            // The decoder already checked raw UTF-8 and excluded raw controls.
            writer.put(input[position])?;
            position += 1;
        }
    }
}

fn escaped(scalar: u32, writer: &mut Writer<'_>) -> Result<(), Error> {
    match scalar {
        8 => short_escape(b'b', writer),
        9 => short_escape(b't', writer),
        10 => short_escape(b'n', writer),
        12 => short_escape(b'f', writer),
        13 => short_escape(b'r', writer),
        34 => short_escape(b'"', writer),
        92 => short_escape(b'\\', writer),
        0..=31 => control_escape(scalar, writer),
        _ => utf8(scalar, writer),
    }
}

fn short_escape(escaped: u8, writer: &mut Writer<'_>) -> Result<(), Error> {
    writer.put(b'\\')?;
    writer.put(escaped)
}

fn control_escape(scalar: u32, writer: &mut Writer<'_>) -> Result<(), Error> {
    let hex = b"0123456789abcdef";
    writer.put(b'\\')?;
    writer.put(b'u')?;
    writer.put(b'0')?;
    writer.put(b'0')?;
    writer.put(hex[(scalar >> 4) as usize])?;
    writer.put(hex[(scalar & 15) as usize])
}

fn utf8(scalar: u32, writer: &mut Writer<'_>) -> Result<(), Error> {
    let (width, prefix) = utf8_form(scalar);
    let mut shift = (width - 1) * 6;
    writer.put(prefix | (scalar >> shift) as u8)?;
    loop {
        if shift == 0 {
            return Ok(());
        }
        shift -= 6;
        writer.put(0x80 | ((scalar >> shift) & 63) as u8)?;
    }
}

const fn utf8_form(scalar: u32) -> (u32, u8) {
    match scalar {
        0..=0x7f => (1, 0),
        0x80..=0x7ff => (2, 0xc0),
        0x800..=0xffff => (3, 0xe0),
        _ => (4, 0xf0),
    }
}
