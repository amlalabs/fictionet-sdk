//! The encoders of HTTP/1: each writes one line or one chunk, and refuses
//! in `new` what the parser would refuse to read back.

use core::array;

use fictionet_codec::Emit;
use fictionet_codec::ascii::hex_upper;
use fictionet_codec::emit::{Each, PutArray, PutBytes, room};
use fictionet_codec::parse::Seq;

use super::syntax::{field_byte, token, valid_target};
use super::{Error, Version};

/// The empty line that ends a head, and a trailer section.
pub const HEAD_END: &[u8] = b"\r\n";

/// The chunk of no bytes that ends a chunked body. The trailer fields, if
/// any, and then [`HEAD_END`] follow it.
pub const LAST_CHUNK: &[u8] = b"0\r\n";

/// `N` runs of borrowed bytes, written one after another.
type Runs<'a, const N: usize> = Each<array::IntoIter<PutBytes<'a>, N>>;

/// Writes a request line: the method, the target and the version, then
/// CRLF.
#[derive(Clone, Debug)]
pub struct PutRequestLine<'a>(Seq<Runs<'a, 3>, PutArray<11>>);

impl<'a> PutRequestLine<'a> {
    /// An emitter with all of the line left to write. The method must be a
    /// token and the target one the method may have.
    pub fn new(method: &'a [u8], target: &'a [u8], version: Version) -> Result<Self, Error> {
        if !token(method) || !valid_target(method, target) {
            return Err(Error::StartLine);
        }
        let [a, b, c, d, e, f, g, h] = version.as_bytes();
        Ok(PutRequestLine(Seq::new(
            Each::new(
                [
                    PutBytes::new(method),
                    PutBytes::new(b" "),
                    PutBytes::new(target),
                ]
                .into_iter(),
            ),
            PutArray::new([b' ', a, b, c, d, e, f, g, h, b'\r', b'\n']),
        )))
    }
}

impl Emit for PutRequestLine<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        self.0.emit(out)
    }
}

/// Writes a status line: the version, the status code and the reason
/// phrase, then CRLF.
#[derive(Clone, Debug)]
pub struct PutStatusLine<'a>(Seq<PutArray<9>, Seq<PutArray<3>, Runs<'a, 3>>>);

impl<'a> PutStatusLine<'a> {
    /// An emitter with all of the line left to write. The status must be
    /// 100 to 599. The reason phrase may be empty, and may hold tabs,
    /// spaces, visible characters and bytes above ASCII.
    pub fn new(version: Version, status: u16, reason: &'a [u8]) -> Result<Self, Error> {
        if !(100..=599).contains(&status) || !reason.iter().all(|&byte| field_byte(byte)) {
            return Err(Error::StartLine);
        }
        let [a, b, c, d, e, f, g, h] = version.as_bytes();
        let digit = |place: u16| b'0'.saturating_add((status / place % 10) as u8);
        Ok(PutStatusLine(Seq::new(
            PutArray::new([a, b, c, d, e, f, g, h, b' ']),
            Seq::new(
                PutArray::new([digit(100), digit(10), digit(1)]),
                Each::new(
                    [
                        PutBytes::new(b" "),
                        PutBytes::new(reason),
                        PutBytes::new(b"\r\n"),
                    ]
                    .into_iter(),
                ),
            ),
        )))
    }
}

impl Emit for PutStatusLine<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        self.0.emit(out)
    }
}

/// Writes a field line, of a head or of a trailer section: the name, a
/// colon and a space, the value, then CRLF.
#[derive(Clone, Debug)]
pub struct PutField<'a>(Runs<'a, 4>);

impl<'a> PutField<'a> {
    /// An emitter with all of the line left to write. The name must be a
    /// token. The value may hold tabs, spaces, visible characters and
    /// bytes above ASCII, and neither starts nor ends with a space or a
    /// tab, which a reader would drop.
    pub fn new(name: &'a [u8], value: &'a [u8]) -> Result<Self, Error> {
        let outer = |byte: Option<&u8>| matches!(byte, Some(b' ' | b'\t'));
        if !token(name)
            || !value.iter().all(|&byte| field_byte(byte))
            || outer(value.first())
            || outer(value.last())
        {
            return Err(Error::Field);
        }
        Ok(PutField(Each::new(
            [
                PutBytes::new(name),
                PutBytes::new(b": "),
                PutBytes::new(value),
                PutBytes::new(b"\r\n"),
            ]
            .into_iter(),
        )))
    }
}

impl Emit for PutField<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        self.0.emit(out)
    }
}

/// The hex digits of a chunk size, without leading zeros.
#[derive(Clone, Copy, Debug)]
struct Size {
    digits: [u8; 16],
    at: usize,
}

impl Size {
    fn new(mut size: u64) -> Self {
        let mut digits = [b'0'; 16];
        let mut at = digits.len();
        let mut more = true;
        while at != 0 && more {
            at = at.saturating_sub(1);
            if let Some(digit) = digits.get_mut(at) {
                *digit = hex_upper((size & 15) as u8);
            }
            size >>= 4;
            more = size != 0;
        }
        Size { digits, at }
    }
}

impl Emit for Size {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() && self.at < self.digits.len() {
            if let Some(digit) = self.digits.get(self.at).copied() {
                if let Some(slot) = out.get_mut(written) {
                    *slot = digit;
                    self.at = self.at.saturating_add(1);
                    written = written.saturating_add(1);
                }
            }
        }
        (written, self.at >= self.digits.len())
    }
}

/// Writes one chunk of a chunked body: its size in hex, CRLF, its bytes,
/// CRLF.
#[derive(Clone, Debug)]
pub struct PutChunk<'a> {
    size: Size,
    sized: bool,
    rest: Runs<'a, 3>,
}

impl<'a> PutChunk<'a> {
    /// An emitter with all of the chunk left to write. A chunk has at
    /// least one byte: a chunk of none would end the body, which
    /// [`LAST_CHUNK`] does.
    pub fn new(data: &'a [u8]) -> Result<Self, Error> {
        match u64::try_from(data.len()) {
            Ok(size) if size != 0 => Ok(PutChunk {
                size: Size::new(size),
                sized: false,
                rest: Each::new(
                    [
                        PutBytes::new(b"\r\n"),
                        PutBytes::new(data),
                        PutBytes::new(b"\r\n"),
                    ]
                    .into_iter(),
                ),
            }),
            _ => Err(Error::ChunkSize),
        }
    }
}

impl Emit for PutChunk<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        if !self.sized {
            let (count, done) = self.size.emit(out);
            if !done {
                return (count, false);
            }
            written = count;
            self.sized = true;
        }
        let (count, done) = self.rest.emit(room(out, written));
        (written.saturating_add(count), done)
    }
}

#[cfg(test)]
pub(super) mod tests {
    use fictionet_codec::emit::PutBytes;
    use std::vec::Vec;

    use super::*;
    use crate::drive::{Varied, emit_in};

    /// The bytes an emitter writes: the same into rooms of 1, 2, 7 and
    /// 4096 bytes.
    pub fn written<E: Emit + Clone>(emitter: E) -> Vec<u8> {
        let whole = emit_in(emitter.clone(), 4096);
        for size in [1, 2, 7] {
            assert_eq!(emit_in(emitter.clone(), size), whole, "rooms of {size}");
        }
        whole
    }

    #[test]
    fn http1_each_line_is_written_as_its_parts_in_order() {
        let line = PutRequestLine::new(b"GET", b"/a?b=c", Version::Http11).expect("a request");
        assert_eq!(written(line), b"GET /a?b=c HTTP/1.1\r\n");
        let line = PutStatusLine::new(Version::Http10, 404, b"Not Found").expect("a status");
        assert_eq!(written(line), b"HTTP/1.0 404 Not Found\r\n");
        let line = PutStatusLine::new(Version::Http11, 599, b"").expect("a status");
        assert_eq!(written(line), b"HTTP/1.1 599 \r\n");
        let field = PutField::new(b"Content-Type", b"text/plain; charset=utf-8").expect("a field");
        assert_eq!(
            written(field),
            b"Content-Type: text/plain; charset=utf-8\r\n"
        );
        assert_eq!(written(PutBytes::new(HEAD_END)), b"\r\n");
    }

    #[test]
    fn http1_a_chunk_size_is_the_hex_count_of_the_bytes_after_it() {
        let mut varied = Varied(51);
        for length in [1usize, 9, 10, 15, 16, 255, 256, 4095, 70000] {
            let data = varied.bytes(length);
            let chunk = written(PutChunk::new(&data).expect("a chunk with bytes"));
            let line_end = chunk
                .iter()
                .position(|&byte| byte == b'\r')
                .expect("a size line");
            let digits = std::str::from_utf8(&chunk[..line_end]).expect("hex digits");
            assert_eq!(usize::from_str_radix(digits, 16), Ok(length));
            assert!(!digits.starts_with('0'));
            assert_eq!(&chunk[line_end..line_end + 2], b"\r\n");
            assert_eq!(&chunk[line_end + 2..chunk.len() - 2], &data[..]);
            assert_eq!(&chunk[chunk.len() - 2..], b"\r\n");
        }
        assert_eq!(PutChunk::new(b"").err(), Some(Error::ChunkSize));
    }

    #[test]
    fn http1_what_a_reader_would_refuse_is_not_written() {
        for (method, target) in [
            (&b""[..], &b"/"[..]),
            (b"GE T", b"/"),
            (b"GET", b""),
            (b"GET", b"/a b"),
            (b"GET", b"/a#b"),
            (b"GET", b"*"),
            (b"GET", b"example.test:80"),
            (b"CONNECT", b"/"),
            (b"CONNECT", b"example.test"),
            (b"GET", b"ftp://example.test/"),
        ] {
            assert_eq!(
                PutRequestLine::new(method, target, Version::Http11).err(),
                Some(Error::StartLine),
                "{method:?} {target:?}"
            );
        }
        for (status, reason) in [(99, &b"x"[..]), (600, b"x"), (200, b"a\rb"), (200, b"a\nb")] {
            assert_eq!(
                PutStatusLine::new(Version::Http11, status, reason).err(),
                Some(Error::StartLine)
            );
        }
        for (name, value) in [
            (&b""[..], &b"x"[..]),
            (b"a b", b"x"),
            (b"a:", b"x"),
            (b"a", b" x"),
            (b"a", b"x\t"),
            (b"a", b"x\r\ny: z"),
            (b"a", b"x\0"),
        ] {
            assert_eq!(
                PutField::new(name, value).err(),
                Some(Error::Field),
                "{name:?}: {value:?}"
            );
        }
    }
}
