//! The byte classes of RFC 5234 appendix B.1, RFC 9110 section 5 and
//! RFC 3986, and the small scans over them.
//!
//! Every class is written with `|` and `&` on compares, so a scan over it
//! compiles to vector code (see `fictionet_codec::ascii::leading`).

use fictionet_codec::ascii::{Class, leading};

/// The byte at `at`, or 256 when there is none: a value no byte has, so one
/// compare tells a wanted byte from both another byte and the end.
#[inline]
pub(super) fn at(bytes: &[u8], at: usize) -> u16 {
    match bytes.get(at) {
        Some(byte) => *byte as u16,
        None => 256,
    }
}

/// Whether there is a byte at `at` and it is SP or HTAB.
#[inline]
fn ws_at(bytes: &[u8], at: usize) -> bool {
    match bytes.get(at) {
        Some(byte) => is_ws(*byte),
        None => false,
    }
}

/// Writes `byte` at `at`, when `bytes` is that long.
#[inline]
pub(super) fn put(bytes: &mut [u8], at: usize, byte: u8) {
    if let Some(slot) = bytes.get_mut(at) {
        *slot = byte;
    }
}

/// The number at `at`, or zero when there is none.
#[inline]
pub(super) fn word(words: &[u32], at: usize) -> u32 {
    match words.get(at) {
        Some(word) => *word,
        None => 0,
    }
}

/// Writes `word` at `at`, when `words` is that long.
#[inline]
pub(super) fn set_word(words: &mut [u32], at: usize, word: u32) {
    if let Some(slot) = words.get_mut(at) {
        *slot = word;
    }
}

/// `bytes` from `from` on, or nothing when `from` is past the end.
#[inline]
pub(super) fn tail(bytes: &[u8], from: usize) -> &[u8] {
    match bytes.get(from..) {
        Some(rest) => rest,
        None => &[],
    }
}

/// `bytes[from..to]`, or nothing when that is not a range of `bytes`.
#[inline]
pub(super) fn part(bytes: &[u8], from: usize, to: usize) -> &[u8] {
    match bytes.get(from..to) {
        Some(part) => part,
        None => &[],
    }
}

/// Copies `bytes` into `room` at `to`, when they fit there.
#[inline]
pub(super) fn keep(room: &mut [u8], to: usize, bytes: &[u8]) {
    if bytes.len() == 1 {
        // One octet is a store; a copy of unknown length is a call.
        put(room, to, at(bytes, 0) as u8);
        return;
    }
    if let Some(space) = room.get_mut(to..to.wrapping_add(bytes.len())) {
        space.copy_from_slice(bytes);
    }
}

/// How many octets `leading` looks at together.
const BLOCK: usize = 64;

/// The count of leading bytes of `bytes[from..]` that are in `C`. `leading`
/// compares a block at a time only where a whole block is left; the last
/// octets of a slice it would take one by one. Here they are copied into a
/// block first, and the count is cut to how many there were (the octets
/// that fill up the block may be in `C`).
#[inline]
pub(super) fn scan<C: Class>(bytes: &[u8], from: usize) -> usize {
    let rest = tail(bytes, from);
    if rest.len() >= BLOCK {
        return leading::<C>(rest);
    }
    if rest.len() <= 1 {
        // A stream that comes an octet at a time: no block for one octet.
        let byte = at(rest, 0);
        if byte > 255 {
            return 0;
        }
        if C::has(byte as u8) {
            return 1;
        }
        return 0;
    }
    let mut block = [0u8; BLOCK];
    keep(&mut block, 0, rest);
    let count = leading::<C>(&block);
    if count < rest.len() {
        return count;
    }
    rest.len()
}

/// DIGIT (`isDigit`).
#[inline]
pub(super) fn is_digit(byte: u8) -> bool {
    byte.wrapping_sub(b'0') < 10
}

/// ALPHA (`isAlpha`).
#[inline]
pub(super) fn is_alpha(byte: u8) -> bool {
    (byte | 0x20).wrapping_sub(b'a') < 26
}

/// HEXDIG, either case (`isHexdig`).
#[inline]
pub(super) fn is_hex(byte: u8) -> bool {
    is_digit(byte) | ((byte | 0x20).wrapping_sub(b'a') < 6)
}

/// SP or HTAB (`isWsp`).
#[inline]
pub(super) fn is_ws(byte: u8) -> bool {
    (byte == b' ') | (byte == b'\t')
}

/// ASCII lower case of `byte` (`lowerByte`).
#[inline]
pub(super) fn lower(byte: u8) -> u8 {
    if byte.wrapping_sub(b'A') < 26 {
        return byte | 0x20;
    }
    byte
}

/// HTAB, SP, VCHAR or obs-text: the octets a line holds when it has no
/// control character (`isFieldVchar x || isWsp x`).
#[inline]
pub(super) fn is_field_byte(byte: u8) -> bool {
    (byte == b'\t') | ((byte >= b' ') & (byte != 0x7f))
}

/// The octets of a line with no control character.
pub(super) struct FieldByte;
impl Class for FieldByte {
    #[inline]
    fn has(byte: u8) -> bool {
        is_field_byte(byte)
    }
}

/// The octets of a line with no control character, but SP: those inside a
/// word of a start-line.
pub(super) struct WordByte;
impl Class for WordByte {
    #[inline]
    fn has(byte: u8) -> bool {
        is_field_byte(byte) & (byte != b' ')
    }
}

/// Every octet but CR and LF.
pub(super) struct NotCrLf;
impl Class for NotCrLf {
    #[inline]
    fn has(byte: u8) -> bool {
        (byte != b'\r') & (byte != b'\n')
    }
}

/// Every octet but LF.
pub(super) struct NotLf;
impl Class for NotLf {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != b'\n'
    }
}

/// Every octet but SP.
pub(super) struct NotSp;
impl Class for NotSp {
    #[inline]
    fn has(byte: u8) -> bool {
        byte != b' '
    }
}

/// unreserved / sub-delims (RFC 3986 2.2, 2.3): the single octets of
/// reg-name (`isUnreserved x || isSubDelim x`).
#[inline]
pub(super) fn is_name_byte(byte: u8) -> bool {
    // "&'()*+,-." are %x26-2E; ";" and "=" stand alone.
    is_alpha(byte)
        | is_digit(byte)
        | (byte.wrapping_sub(0x26) < 9)
        | (byte == b'!')
        | (byte == b'$')
        | (byte == b';')
        | (byte == b'=')
        | (byte == b'_')
        | (byte == b'~')
}

/// The single octets of pchar (unreserved / sub-delims / ":" / "@") and "/":
/// what a path holds besides pct-encoded (RFC 3986 3.3).
#[inline]
pub(super) fn is_path_byte(byte: u8) -> bool {
    // %x26-3B is "&'()*+,-./", the digits, ":" and ";".
    is_alpha(byte)
        | (byte.wrapping_sub(0x26) < 22)
        | (byte == b'!')
        | (byte == b'$')
        | (byte == b'=')
        | (byte == b'@')
        | (byte == b'_')
        | (byte == b'~')
}

/// The single octets of a path.
pub(super) struct PathByte;
impl Class for PathByte {
    #[inline]
    fn has(byte: u8) -> bool {
        is_path_byte(byte)
    }
}

/// The single octets of a query: those of a path, and "?" (RFC 3986 3.4).
pub(super) struct QueryByte;
impl Class for QueryByte {
    #[inline]
    fn has(byte: u8) -> bool {
        is_path_byte(byte) | (byte == b'?')
    }
}

/// The count of leading SP and HTAB octets of `bytes` from `from`.
#[inline]
pub(super) fn spaces(bytes: &[u8], from: usize) -> usize {
    let mut n = 0usize;
    let mut going = true;
    while going {
        going = ws_at(bytes, from.wrapping_add(n));
        if going {
            n = n.wrapping_add(1);
        }
    }
    n
}

/// The end of `bytes[from..to]` without its trailing SP and HTAB octets.
#[inline]
pub(super) fn trimmed(bytes: &[u8], from: usize, to: usize) -> usize {
    let mut end = to;
    let mut going = true;
    while going {
        going = (end > from) & ws_at(bytes, end.wrapping_sub(1));
        if going {
            end = end.wrapping_sub(1);
        }
    }
    end
}

/// Whether `bytes` is `word` without regard to ASCII case (`ciEq`). `word`
/// is given in lower case.
pub(super) fn same(bytes: &[u8], word: &[u8]) -> bool {
    if bytes.len() != word.len() {
        return false;
    }
    let mut i = 0usize;
    let mut equal = true;
    while equal & (i < word.len()) {
        equal = lower(at(bytes, i) as u8) as u16 == at(word, i);
        i = i.wrapping_add(1);
    }
    equal
}

/// Whether `bytes` is exactly `word` (`lit`).
pub(super) fn exact(bytes: &[u8], word: &[u8]) -> bool {
    if bytes.len() != word.len() {
        return false;
    }
    let mut i = 0usize;
    let mut equal = true;
    while equal & (i < word.len()) {
        equal = at(bytes, i) == at(word, i);
        i = i.wrapping_add(1);
    }
    equal
}
