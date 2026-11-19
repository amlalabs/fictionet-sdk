use super::{Bare, Error, Reader, Span, printable};

pub(super) struct Writer {
    pub(super) at: usize,
}

impl Writer {
    pub(super) const fn push(&mut self, out: &mut [u8], c: u8) -> Result<(), Error> {
        if self.at >= out.len() {
            return Err(Error::Capacity);
        }
        out[self.at] = c;
        self.at += 1;
        Ok(())
    }

    pub(super) const fn copy(&mut self, out: &mut [u8], bytes: &[u8]) -> Result<(), Error> {
        if bytes.len() > out.len() - self.at {
            return Err(Error::Capacity);
        }
        let mut index = 0;
        while index < bytes.len() {
            out[self.at + index] = bytes[index];
            index += 1;
        }
        self.at += bytes.len();
        Ok(())
    }
}

impl Reader {
    pub(super) fn string(&mut self, input: &[u8]) -> Result<Span, Error> {
        self.take(input, b'"')?;
        let start = self.at;
        while self.peek(input) != b'"' {
            string_byte(input, &mut self.at)?;
        }
        let end = self.at;
        self.at += 1;
        Ok(Span { start, end })
    }

    pub(super) fn display(&mut self, input: &[u8]) -> Result<Span, Error> {
        self.take(input, b'%')?;
        self.take(input, b'"')?;
        let start = self.at;
        let mut utf8 = Utf8::new();
        while self.peek(input) != b'"' {
            let c = display_byte(input, &mut self.at)?;
            utf8.advance(c)?;
        }
        utf8.finish()?;
        let end = self.at;
        self.at += 1;
        Ok(Span { start, end })
    }

    pub(super) fn bytes(&mut self, input: &[u8]) -> Result<Span, Error> {
        self.take(input, b':')?;
        let start = self.at;
        let end = scan_base64(input, &mut self.at);
        check_padding(end - start, self.at - end)?;
        let end = self.at;
        self.take(input, b':')?;
        Ok(Span { start, end })
    }
}

const fn string_byte(input: &[u8], at: &mut usize) -> Result<u8, Error> {
    let c = super::byte(input, *at);
    if !printable(c) {
        return Err(Error::Syntax);
    }
    if c == b'"' {
        return Err(Error::Syntax);
    }
    *at += 1;
    if c != b'\\' {
        return Ok(c);
    }
    let escaped = super::byte(input, *at);
    if !((escaped == b'"') | (escaped == b'\\')) {
        return Err(Error::Syntax);
    }
    *at += 1;
    Ok(escaped)
}

const fn hex_value(c: u8) -> Result<u8, Error> {
    if super::digit(c) {
        return Ok(c - b'0');
    }
    if (c >= b'a') & (c <= b'f') {
        return Ok(c - b'a' + 10);
    }
    Err(Error::Syntax)
}

fn display_byte(input: &[u8], at: &mut usize) -> Result<u8, Error> {
    let c = super::byte(input, *at);
    if !printable(c) {
        return Err(Error::Syntax);
    }
    if c == b'"' {
        return Err(Error::Syntax);
    }
    *at += 1;
    if c != b'%' {
        return Ok(c);
    }
    let high = hex_value(super::byte(input, *at))?;
    *at += 1;
    let low = hex_value(super::byte(input, *at))?;
    *at += 1;
    Ok(high * 16 + low)
}

/// RFC 3629 leading-byte restrictions also exclude overlong sequences,
/// surrogates, and code points past U+10FFFF.
struct Utf8 {
    remaining: u8,
    first: u8,
    last: u8,
}

impl Utf8 {
    const fn new() -> Self {
        Self {
            remaining: 0,
            first: 0x80,
            last: 0xbf,
        }
    }

    const fn advance(&mut self, c: u8) -> Result<(), Error> {
        if self.remaining == 0 {
            return self.leading(c);
        }
        if (c < self.first) | (c > self.last) {
            return Err(Error::Syntax);
        }
        self.remaining -= 1;
        self.first = 0x80;
        self.last = 0xbf;
        Ok(())
    }

    const fn leading(&mut self, c: u8) -> Result<(), Error> {
        if c < 0x80 {
            return Ok(());
        }
        if (c < 0xc2) | (c > 0xf4) {
            return Err(Error::Syntax);
        }
        self.set_leading(c);
        Ok(())
    }

    const fn set_leading(&mut self, c: u8) {
        let (remaining, first, last) = match c {
            0xe0 => (2, 0xa0, 0xbf),
            0xed => (2, 0x80, 0x9f),
            0xf0 => (3, 0x90, 0xbf),
            0xf4 => (3, 0x80, 0x8f),
            _ => {
                let remaining = 1 + (c >= 0xe0) as u8 + (c >= 0xf0) as u8;
                (remaining, 0x80, 0xbf)
            }
        };
        self.remaining = remaining;
        self.first = first;
        self.last = last;
    }

    const fn finish(&self) -> Result<(), Error> {
        if self.remaining == 0 {
            Ok(())
        } else {
            Err(Error::Syntax)
        }
    }
}

const fn sextet(c: u8) -> u8 {
    if (c >= b'A') & (c <= b'Z') {
        return c - b'A';
    }
    if super::lower(c) {
        return c - b'a' + 26;
    }
    if super::digit(c) {
        return c - b'0' + 52;
    }
    match c {
        b'+' => 62,
        b'/' => 63,
        _ => 64,
    }
}

const fn scan_base64(input: &[u8], at: &mut usize) -> usize {
    while sextet(super::byte(input, *at)) < 64 {
        *at += 1;
    }
    let end = *at;
    while super::byte(input, *at) == b'=' {
        *at += 1;
    }
    end
}

const fn check_padding(digits: usize, padding: usize) -> Result<(), Error> {
    let rest = digits % 4;
    if rest == 1 {
        return Err(Error::Syntax);
    }
    if padding != 0 {
        if rest == 0 {
            return Err(Error::Syntax);
        }
        if padding > 4 - rest {
            return Err(Error::Syntax);
        }
    }
    Ok(())
}

fn base64_digits(bytes: &[u8]) -> Result<usize, Error> {
    let mut at = 0;
    let end = scan_base64(bytes, &mut at);
    if at != bytes.len() {
        return Err(Error::Syntax);
    }
    check_padding(end, at - end)?;
    Ok(end)
}

fn decode_base64(bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let end = base64_digits(bytes)?;
    let mut writer = Writer { at: 0 };
    let mut at = 0;
    let mut bits = 0;
    let mut buffer = 0u8;
    while at < end {
        let c = sextet(bytes[at]);
        at += 1;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            writer.push(out, (buffer << (6 - bits)) | (c >> bits))?;
        }
        buffer = (buffer << 6) | c;
    }
    Ok(writer.at)
}

fn decode_string(bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer { at: 0 };
    let mut at = 0;
    while at < bytes.len() {
        let c = string_byte(bytes, &mut at)?;
        writer.push(out, c)?;
    }
    Ok(writer.at)
}

fn decode_display(bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer { at: 0 };
    let mut at = 0;
    let mut utf8 = Utf8::new();
    while at < bytes.len() {
        let c = display_byte(bytes, &mut at)?;
        utf8.advance(c)?;
        writer.push(out, c)?;
    }
    utf8.finish()?;
    Ok(writer.at)
}

/// Decode a String, Token, Byte Sequence, or Display String into `out`.
///
/// Returns the number of bytes written. Display Strings decode to UTF-8.
/// Tokens are copied verbatim from their source span.
///
/// # Errors
///
/// Returns [`Error::Syntax`] for unsupported bare variants, out-of-bounds or
/// reversed spans, or malformed String, Byte Sequence, or Display String
/// payloads. Returns [`Error::Capacity`] if the payload does not fit. An error
/// can leave part of the payload in `out`.
pub fn decode_payload(input: &[u8], bare: Bare, out: &mut [u8]) -> Result<usize, Error> {
    match bare {
        Bare::String(span) => decode_string(span.of(input)?, out),
        Bare::Bytes(span) => decode_base64(span.of(input)?, out),
        Bare::Display(span) => decode_display(span.of(input)?, out),
        Bare::Token(span) => {
            let bytes = span.of(input)?;
            let mut writer = Writer { at: 0 };
            writer.copy(out, bytes)?;
            Ok(writer.at)
        }
        _ => Err(Error::Syntax),
    }
}

static BASE64: [u8; 64] = *b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
static HEX: [u8; 16] = *b"0123456789abcdef";

pub(super) fn emit_string(writer: &mut Writer, out: &mut [u8], wire: &[u8]) -> Result<(), Error> {
    writer.push(out, b'"')?;
    let mut at = 0;
    while at < wire.len() {
        string_byte(wire, &mut at)?;
    }
    writer.copy(out, wire)?;
    writer.push(out, b'"')
}

pub(super) fn emit_display(writer: &mut Writer, out: &mut [u8], wire: &[u8]) -> Result<(), Error> {
    writer.push(out, b'%')?;
    writer.push(out, b'"')?;
    let mut at = 0;
    let mut utf8 = Utf8::new();
    while at < wire.len() {
        let c = display_byte(wire, &mut at)?;
        utf8.advance(c)?;
        emit_display_byte(writer, out, c)?;
    }
    utf8.finish()?;
    writer.push(out, b'"')
}

fn emit_display_byte(writer: &mut Writer, out: &mut [u8], c: u8) -> Result<(), Error> {
    if printable(c) & (c != b'"') & (c != b'%') {
        return writer.push(out, c);
    }
    writer.push(out, b'%')?;
    writer.push(out, HEX[(c >> 4) as usize])?;
    writer.push(out, HEX[(c & 15) as usize])
}

/// Serialize an unescaped ASCII String, including its quotes.
///
/// Returns the number of bytes written, counting any inserted escapes.
///
/// # Errors
///
/// Returns [`Error::Syntax`] for a byte outside printable ASCII or
/// [`Error::Capacity`] if the encoded String does not fit. An error can leave
/// part of the serialization in `out`.
pub fn write_string(value: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer { at: 0 };
    writer.push(out, b'"')?;
    let mut at = 0;
    loop {
        if at == value.len() {
            writer.push(out, b'"')?;
            return Ok(writer.at);
        }
        let c = value[at];
        if !printable(c) {
            return Err(Error::Syntax);
        }
        if (c == b'"') | (c == b'\\') {
            writer.push(out, b'\\')?;
        }
        writer.push(out, c)?;
        at += 1;
    }
}

/// Serialize a Display String from UTF-8 bytes, including its delimiters.
///
/// Returns the number of bytes written, counting any percent escapes.
///
/// # Errors
///
/// Returns [`Error::Syntax`] for ill-formed UTF-8 or [`Error::Capacity`] if the
/// encoded Display String does not fit. An error can leave part of the
/// serialization in `out`.
pub fn write_display(value: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer { at: 0 };
    writer.copy(out, b"%\"")?;
    let mut utf8 = Utf8::new();
    let mut at = 0;
    loop {
        if at == value.len() {
            utf8.finish()?;
            writer.push(out, b'"')?;
            return Ok(writer.at);
        }
        let c = value[at];
        utf8.advance(c)?;
        emit_display_byte(&mut writer, out, c)?;
        at += 1;
    }
}

pub(super) fn emit_base64(writer: &mut Writer, out: &mut [u8], wire: &[u8]) -> Result<(), Error> {
    let end = base64_digits(wire)?;
    let rest = end % 4;
    let mut at = 0;
    writer.push(out, b':')?;
    while at < end {
        let mut c = wire[at];
        at += 1;
        if at == end {
            c = match rest {
                2 => BASE64[(sextet(c) & 0x30) as usize],
                3 => BASE64[(sextet(c) & 0x3c) as usize],
                _ => c,
            };
        }
        writer.push(out, c)?;
    }
    finish_base64(writer, out, rest)
}

const fn finish_base64(writer: &mut Writer, out: &mut [u8], rest: usize) -> Result<(), Error> {
    match rest {
        0 => writer.push(out, b':'),
        2 => writer.copy(out, b"==:"),
        3 => writer.copy(out, b"=:"),
        _ => Err(Error::Syntax),
    }
}

/// Serialize raw octets as a Structured Fields Byte Sequence.
///
/// Returns the number of bytes written, including Base64 padding and the
/// delimiting colons.
///
/// # Errors
///
/// Returns [`Error::Capacity`] if the encoded Byte Sequence does not fit.
/// The output can contain a partial serialization on error.
pub fn write_bytes(value: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let mut writer = Writer { at: 0 };
    writer.push(out, b':')?;
    let mut at = 0;
    let mut buffer = 0u8;
    let mut bits = 0u32;
    loop {
        if at == value.len() {
            return finish_bytes(&mut writer, out, buffer, bits);
        }
        let c = value[at];
        at += 1;
        bits += 8;
        bits -= 6;
        let high = ((buffer << (8 - bits)) | (c >> bits)) & 63;
        writer.push(out, BASE64[high as usize])?;
        if bits >= 6 {
            bits -= 6;
            writer.push(out, BASE64[((c >> bits) & 63) as usize])?;
        }
        buffer = c;
    }
}

fn finish_bytes(
    writer: &mut Writer,
    out: &mut [u8],
    buffer: u8,
    bits: u32,
) -> Result<usize, Error> {
    if bits != 0 {
        writer.push(out, BASE64[((buffer << (6 - bits)) & 63) as usize])?;
    }
    let rest = (writer.at - 1) % 4;
    finish_base64(writer, out, rest)?;
    Ok(writer.at)
}
