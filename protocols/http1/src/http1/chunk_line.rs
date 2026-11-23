//! The line that starts a chunk (RFC 9112 section 7.1): `chunk-size
//! [ chunk-ext ] CRLF`, the last chunk's `1*"0" [ chunk-ext ] CRLF` included.
//!
//! A recipient parses BWS around extensions and ignores the extensions
//! themselves (RFC 9112 7.1.1, RFC 9110 5.6.3). The size is exact up to a
//! configured limit and otherwise only reported as larger (RFC 9112 7.1:
//! no overflow, no precision loss). A bare CR is rejected or read as SP, as
//! the recipient chose (RFC 9112 2.2); the line ends at CRLF only.
//!
//! The reader holds no bytes. It refuses the first byte after which no line
//! can follow, so nothing past a malformed prefix is taken.

use super::numeral::{Amount, Numeral, digit};
use fictionet_codec::Parse;
use fictionet_codec::ascii::{Class, Token, leading, leading_short};
use fictionet_codec::parse::{Bytewise, Fed, pull};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

/// The size a chunk line gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChunkSize {
    /// The exact size, at most the limit.
    Exact(u64),
    /// The size is more than the limit.
    TooLarge,
}

/// Why a chunk line is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChunkLineError {
    /// No chunk line starts with the bytes read.
    Malformed,
    /// The input ended inside the line.
    Cut,
}

/// Where in `chunk-size [ chunk-ext ]` the bytes read so far end.
#[derive(Clone, Copy, Debug)]
enum Spot {
    /// Nothing yet: a hex digit must come.
    Start,
    /// In the hex digits of the size.
    Size,
    /// In BWS after the size or a value: a ";" must come.
    Gap,
    /// After ";" and any BWS: an extension name must come.
    Semi,
    /// In an extension name.
    Name,
    /// In BWS after a name: ";" or "=" must come.
    NameGap,
    /// After "=" and any BWS: a value must come.
    Equals,
    /// In a token value.
    Word,
    /// Inside a quoted value.
    Quoted,
    /// After a backslash inside a quoted value.
    Escape,
    /// After a quoted value's closing quote.
    Closed,
    /// No line starts with the bytes read.
    Bad,
}

/// Whether `byte` is SP or HTAB.
#[inline]
fn is_ws(byte: u8) -> bool {
    (byte == b' ') | (byte == b'\t')
}

/// Whether `byte` is qdtext: HTAB, SP, %x21, %x23-5B, %x5D-7E or obs-text
/// (RFC 9110 5.6.4).
#[inline]
fn is_qdtext(byte: u8) -> bool {
    (byte == b'\t') | ((byte >= b' ') & (byte != 0x7f) & (byte != b'"') & (byte != b'\\'))
}

/// Whether `byte` may follow a backslash in a quoted-pair: HTAB, SP, VCHAR
/// or obs-text (RFC 9110 5.6.4).
#[inline]
fn is_pair(byte: u8) -> bool {
    (byte == b'\t') | ((byte >= b' ') & (byte != 0x7f))
}

/// Whether `byte` is a hex digit.
#[inline]
fn is_hex(byte: u8) -> bool {
    digit(byte, 16) < 16
}

/// Whether there is a byte and it is `want`.
#[inline]
fn is(byte: Option<&u8>, want: u8) -> bool {
    match byte {
        Some(byte) => *byte == want,
        None => false,
    }
}

/// SP and HTAB: the BWS around extensions.
struct Ws;
impl Class for Ws {
    #[inline]
    fn has(byte: u8) -> bool {
        is_ws(byte)
    }
}

/// The bytes a quoted extension value holds without a backslash or the
/// closing quote.
struct Qdtext;
impl Class for Qdtext {
    #[inline]
    fn has(byte: u8) -> bool {
        is_qdtext(byte)
    }
}

/// The digit zero, which does not change a size of zero.
struct Zero;
impl Class for Zero {
    #[inline]
    fn has(byte: u8) -> bool {
        byte == b'0'
    }
}

/// The hex digits, which do not change a size already past the limit.
struct Hex;
impl Class for Hex {
    #[inline]
    fn has(byte: u8) -> bool {
        (byte.wrapping_sub(b'0') < 10) | ((byte | 0x20).wrapping_sub(b'a') < 6)
    }
}

/// After a size digit or the end of a token value: more of it, BWS, or ";".
#[inline]
fn after_run(byte: u8, more: bool, same: Spot) -> Spot {
    if more {
        return same;
    }
    if is_ws(byte) {
        return Spot::Gap;
    }
    if byte == b';' {
        return Spot::Semi;
    }
    Spot::Bad
}

/// The spot after `byte`, from `spot`. A CR or LF is never given here.
fn advance(spot: Spot, byte: u8) -> Spot {
    match spot {
        Spot::Start => {
            if is_hex(byte) {
                return Spot::Size;
            }
            Spot::Bad
        }
        Spot::Size => after_run(byte, is_hex(byte), Spot::Size),
        Spot::Gap => {
            if is_ws(byte) {
                return Spot::Gap;
            }
            if byte == b';' {
                return Spot::Semi;
            }
            Spot::Bad
        }
        Spot::Semi => {
            if is_ws(byte) {
                return Spot::Semi;
            }
            if Token::has(byte) {
                return Spot::Name;
            }
            Spot::Bad
        }
        Spot::Name => {
            if Token::has(byte) {
                return Spot::Name;
            }
            if is_ws(byte) {
                return Spot::NameGap;
            }
            if byte == b';' {
                return Spot::Semi;
            }
            if byte == b'=' {
                return Spot::Equals;
            }
            Spot::Bad
        }
        Spot::NameGap => {
            if is_ws(byte) {
                return Spot::NameGap;
            }
            if byte == b';' {
                return Spot::Semi;
            }
            if byte == b'=' {
                return Spot::Equals;
            }
            Spot::Bad
        }
        Spot::Equals => {
            if is_ws(byte) {
                return Spot::Equals;
            }
            if Token::has(byte) {
                return Spot::Word;
            }
            if byte == b'"' {
                return Spot::Quoted;
            }
            Spot::Bad
        }
        Spot::Word => after_run(byte, Token::has(byte), Spot::Word),
        Spot::Quoted => {
            if byte == b'"' {
                return Spot::Closed;
            }
            if byte == b'\\' {
                return Spot::Escape;
            }
            if is_qdtext(byte) {
                return Spot::Quoted;
            }
            Spot::Bad
        }
        Spot::Escape => {
            if is_pair(byte) {
                return Spot::Quoted;
            }
            Spot::Bad
        }
        Spot::Closed => after_run(byte, false, Spot::Closed),
        Spot::Bad => Spot::Bad,
    }
}

/// Whether the line may end at `spot`.
fn ends(spot: Spot) -> bool {
    matches!(spot, Spot::Size | Spot::Name | Spot::Word | Spot::Closed)
}

/// Whether `spot` is `Bad`.
fn is_bad(spot: Spot) -> bool {
    matches!(spot, Spot::Bad)
}

/// Whether `spot` is `Start`.
fn is_start(spot: Spot) -> bool {
    matches!(spot, Spot::Start)
}

/// Reads one chunk line.
#[derive(Clone, Copy, Debug)]
pub struct ChunkLine {
    spot: Spot,
    /// A CR was read and the byte after it decides what it was.
    cr: bool,
    /// A bare CR is read as SP; otherwise it is refused (RFC 9112 2.2).
    cr_as_space: bool,
    size: Numeral,
    given: bool,
    out: Option<Result<Fed<ChunkSize>, ChunkLineError>>,
}

impl ChunkLine {
    /// A reader that keeps sizes up to `most` exactly, and reads a bare CR
    /// as SP when `cr_as_space` is set.
    pub const fn new(most: u64, cr_as_space: bool) -> Self {
        Self {
            spot: Spot::Start,
            cr: false,
            cr_as_space,
            size: Numeral::new(most),
            given: false,
            out: None,
        }
    }

    fn give(&mut self, out: Result<Fed<ChunkSize>, ChunkLineError>) {
        self.out = Some(out);
        self.given = true;
    }

    /// Size digits from the start or in the size, each pushed as the byte
    /// transition pushes it. Digits that cannot change the size are scanned:
    /// any past the limit, and zeros while it is zero (the first of them
    /// sets the size to zero, the rest leave it so).
    fn digits(&mut self, bytes: &[u8]) -> usize {
        if self.size.settled() {
            return leading::<Hex>(bytes);
        }
        if self.size.zeroable() {
            let zeros = leading::<Zero>(bytes);
            if zeros != 0 {
                self.size.push(0, 16);
                self.spot = Spot::Size;
                return zeros;
            }
        }
        let taken = self.size.hex(bytes);
        if taken != 0 {
            self.spot = Spot::Size;
        }
        taken
    }

    /// The leading size digits, or the bytes that leave the reader as it is.
    fn lead(&mut self, bytes: &[u8]) -> usize {
        match self.spot {
            Spot::Start | Spot::Size => self.digits(bytes),
            _ => self.idle(bytes),
        }
    }

    /// A CRLF at `at`, taken through the byte transition: it ends an
    /// acceptable line.
    fn close(&mut self, bytes: &[u8], at: usize) -> usize {
        if self.given {
            return 0;
        }
        if !is(bytes.get(at), b'\r') {
            return 0;
        }
        if !is(bytes.get(at.wrapping_add(1)), b'\n') {
            return 0;
        }
        self.on_byte(b'\r');
        if self.given {
            return 1;
        }
        self.on_byte(b'\n');
        2
    }

    /// The byte transition: what `Bytewise::byte` does.
    fn on_byte(&mut self, byte: u8) {
        if self.given {
            return;
        }
        if self.cr {
            self.after_carriage(byte);
            return;
        }
        if byte == b'\r' {
            self.carriage();
            return;
        }
        self.take(byte);
    }

    /// Off the size, the leading bytes of `bytes` after which the reader is
    /// as it is now, with no CR waiting.
    fn idle(&self, bytes: &[u8]) -> usize {
        match self.spot {
            Spot::Gap | Spot::Semi | Spot::NameGap | Spot::Equals => leading::<Ws>(bytes),
            Spot::Name | Spot::Word => leading_short::<Token>(bytes),
            Spot::Quoted => leading::<Qdtext>(bytes),
            _ => 0,
        }
    }

    /// The CRLF after an acceptable line: the size.
    fn finish(&mut self) {
        match self.size.amount() {
            Amount::Value(size) => self.give(Ok(Fed::Last(ChunkSize::Exact(size)))),
            Amount::Exceeds => self.give(Ok(Fed::Last(ChunkSize::TooLarge))),
            Amount::Empty => self.give(Err(ChunkLineError::Malformed)),
        }
    }

    /// A byte that is not CR, and no CR waiting.
    fn take(&mut self, byte: u8) {
        if byte == b'\n' {
            self.give(Err(ChunkLineError::Malformed));
            return;
        }
        let next = advance(self.spot, byte);
        if is_bad(next) {
            self.give(Err(ChunkLineError::Malformed));
            return;
        }
        if let Spot::Size = next {
            self.size.push(digit(byte, 16) as u64, 16);
        }
        self.spot = next;
    }

    /// A CR, with none waiting: it may end the line, or be a bare CR read
    /// as SP.
    fn carriage(&mut self) {
        if ends(self.spot) {
            self.cr = true;
            return;
        }
        if !self.cr_as_space {
            self.give(Err(ChunkLineError::Malformed));
            return;
        }
        if is_bad(advance(self.spot, b' ')) {
            self.give(Err(ChunkLineError::Malformed));
            return;
        }
        self.cr = true;
    }

    /// The byte after a waiting CR.
    fn after_carriage(&mut self, byte: u8) {
        if byte == b'\n' {
            if ends(self.spot) {
                self.finish();
            } else {
                self.give(Err(ChunkLineError::Malformed));
            }
            return;
        }
        if !self.cr_as_space {
            self.give(Err(ChunkLineError::Malformed));
            return;
        }
        let spaced = advance(self.spot, b' ');
        if is_bad(spaced) {
            self.give(Err(ChunkLineError::Malformed));
            return;
        }
        self.spot = spaced;
        self.cr = false;
        if byte == b'\r' {
            self.carriage();
        } else {
            self.take(byte);
        }
    }
}

impl Bytewise for ChunkLine {
    fn full(&self) -> bool {
        self.given
    }

    fn byte(&mut self, byte: u8) {
        self.on_byte(byte);
    }

    /// Takes the size digits, or the bytes that leave the reader as it is
    /// (BWS, the rest of an extension name or value), and then a CRLF.
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.given {
            return 0;
        }
        if self.cr {
            return 0;
        }
        let lead = self.lead(bytes);
        lead + self.close(bytes, lead)
    }
}

impl SM<u8> for ChunkLine {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}

impl Source<Result<Fed<ChunkSize>, ChunkLineError>> for ChunkLine {
    fn next(&mut self) -> Option<Result<Fed<ChunkSize>, ChunkLineError>> {
        self.out.take()
    }
}

impl Parse for ChunkLine {
    type Out = ChunkSize;
    type Error = ChunkLineError;

    fn end(&mut self) -> Result<(), ChunkLineError> {
        if self.given {
            return Ok(());
        }
        if self.cr {
            return Err(ChunkLineError::Cut);
        }
        if is_start(self.spot) {
            return Ok(());
        }
        Err(ChunkLineError::Cut)
    }

    fn reset(&mut self) {
        *self = Self::new(self.size.most(), self.cr_as_space);
    }

    fn show<V: View>(&self, found: &ChunkSize, place: Place<'_>, output: &mut V) {
        match found {
            ChunkSize::Exact(size) => output.field(
                Name::Is("chunk-size"),
                place.at,
                Value::Number(*size as u128),
            ),
            ChunkSize::TooLarge => {
                output.field(Name::Is("chunk-size"), place.at, Value::Word("too large"))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ChunkLine, ChunkLineError, ChunkSize};
    use fictionet_codec::Parse;
    use fictionet_codec::Source;
    use fictionet_codec::parse::{Bytewise, Fed};

    /// Feeds `bytes` one at a time until the reader is full; gives what it
    /// gave and how many bytes it took.
    fn read(
        bytes: &[u8],
        most: u64,
        cr_as_space: bool,
    ) -> (Option<Result<Fed<ChunkSize>, ChunkLineError>>, usize) {
        let mut line = ChunkLine::new(most, cr_as_space);
        let mut taken = 0;
        while taken < bytes.len() && !line.full() {
            line.byte(bytes[taken]);
            taken += 1;
        }
        if !line.full() {
            return (line.end().err().map(Err), taken);
        }
        (line.next(), taken)
    }

    fn size(n: u64) -> Option<Result<Fed<ChunkSize>, ChunkLineError>> {
        Some(Ok(Fed::Last(ChunkSize::Exact(n))))
    }

    const BAD: Option<Result<Fed<ChunkSize>, ChunkLineError>> =
        Some(Err(ChunkLineError::Malformed));

    #[test]
    fn sizes() {
        assert_eq!(read(b"0\r\n", 100, false), (size(0), 3));
        assert_eq!(read(b"1a\r\nxyz", 100, false), (size(26), 4));
        assert_eq!(read(b"000\r\n", 100, false), (size(0), 5));
        assert_eq!(
            read(b"65\r\n", 100, false),
            (Some(Ok(Fed::Last(ChunkSize::TooLarge))), 4)
        );
        assert_eq!(
            read(b"ffffffffffffffffff\r\n", u64::MAX, false).0,
            Some(Ok(Fed::Last(ChunkSize::TooLarge)))
        );
    }

    #[test]
    fn extensions() {
        assert_eq!(read(b"5;a\r\n", 100, false), (size(5), 5));
        assert_eq!(read(b"5 ; a = b ;c\r\n", 100, false).0, size(5));
        assert_eq!(read(b"5;a=\"x\\\"y\"\r\n", 100, false).0, size(5));
        assert_eq!(read(b"5;a=\"\"\r\n", 100, false).0, size(5));
        // a quote holding a semicolon and CR-free text
        assert_eq!(read(b"5;a=\";=\" ; b\r\n", 100, false).0, size(5));
    }

    #[test]
    fn refusals_stop_at_the_first_bad_byte() {
        assert_eq!(read(b"\r\n", 100, false), (BAD, 1));
        assert_eq!(read(b"g\r\n", 100, false), (BAD, 1));
        assert_eq!(read(b"5 \r\n", 100, false), (BAD, 3));
        assert_eq!(read(b"5;\r\n", 100, false), (BAD, 3));
        assert_eq!(read(b"5;a=\r\n", 100, false), (BAD, 5));
        assert_eq!(read(b"5\n", 100, false), (BAD, 2));
        assert_eq!(read(b"5;a=\"x\r\n", 100, false), (BAD, 7));
        assert_eq!(read(b"5\rx", 100, false), (BAD, 3));
        assert_eq!(read(b"5;a b\r\n", 100, false), (BAD, 5));
    }

    #[test]
    fn bare_cr_as_space() {
        assert_eq!(read(b"5\r;a\r\n", 100, true), (size(5), 6));
        assert_eq!(read(b"5;a=\"\r\"\r\n", 100, true).0, size(5));
        assert_eq!(read(b"5\r\r\n", 100, true), (BAD, 4));
        assert_eq!(read(b"5\r\r;a\r\n", 100, true).0, size(5));
        assert_eq!(read(b"5;\r\r\n", 100, true), (BAD, 5));
        assert_eq!(read(b"\r", 100, true), (BAD, 1));
    }

    /// Pulls `bytes` through the shared driver in pieces of `width`, so the
    /// reader's runs are used; gives what it gave and how many bytes it took.
    fn pulled(
        bytes: &[u8],
        width: usize,
        most: u64,
        cr_as_space: bool,
    ) -> (Option<Result<Fed<ChunkSize>, ChunkLineError>>, usize) {
        let mut line = ChunkLine::new(most, cr_as_space);
        let mut taken = 0;
        for part in bytes.chunks(width.max(1)) {
            let mut piece = fictionet_core::Piece::new(part);
            fictionet_codec::SM::step(&mut line, fictionet_core::Time(0), &mut piece);
            taken += part.len() - piece.ready().len();
            if line.full() {
                break;
            }
        }
        if !line.full() {
            return (line.end().err().map(Err), taken);
        }
        (line.next(), taken)
    }

    #[test]
    fn runs_agree_with_bytes() {
        let lines: [&[u8]; 14] = [
            b"0\r\n",
            b"000000000000000000000000000000000000000000000000000000000000000000000001a\r\n",
            b"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff\r\n",
            b"5      \t   ;   name    =    value   ;  b\r\n",
            b"5;averyveryverylongextensionnamethatgoesonandonandonforawhile=tokenvaluetoo\r\n",
            b"5;a=\"a quoted value that is long enough to fill a wide window of sixty-four\"\r\n",
            b"5;a=\"x\\\"y\\\\z\" ; b = \"\"\r\n",
            b"5;a=\"x\r\n",
            b"5;a b\r\n",
            b"5\r;a\r\n",
            b"5;a=\"\r\"\r\n",
            b"5\r\r;a\r\n",
            b"00000\r\n",
            b"10000000000000000000000000\r\n",
        ];
        for line in lines {
            for most in [0, 100, u64::MAX] {
                for cr in [false, true] {
                    let want = read(line, most, cr);
                    for width in [1, 2, 3, 7, 31, 64, 65, 1000] {
                        assert_eq!(pulled(line, width, most, cr), want, "{line:?} {width}");
                    }
                }
            }
        }
    }

    #[test]
    fn cut() {
        assert_eq!(read(b"", 100, false), (None, 0));
        assert_eq!(read(b"5", 100, false), (Some(Err(ChunkLineError::Cut)), 1));
        assert_eq!(
            read(b"5\r", 100, false),
            (Some(Err(ChunkLineError::Cut)), 2)
        );
    }
}
