//! The byte classes of RFC 5234 appendix B.1, RFC 9110 section 5 and
//! RFC 3986, and the small scans over them.
//!
//! Every class is written with `|` and `&` on compares, so a scan over it
//! compiles to vector code (see `fictionet_codec::ascii::leading`).

use fictionet_codec::ascii::{Class, leading, leading_short};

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

/// Whether every byte of `bytes` is in `C`. Every byte is looked at, with
/// no early stop, so the check compiles to vector code.
#[inline]
pub(super) fn all<C: Class>(bytes: &[u8]) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < bytes.len() {
        ok = ok & (at(bytes, i) < 256) & C::has(at(bytes, i) as u8);
        i = i.wrapping_add(1);
    }
    ok
}

/// How many octets a short scan looks at together.
const LANE: usize = 16;

/// How a scan finds the run's end inside a lane.
#[derive(Clone, Copy, Debug)]
pub(super) enum Lanes {
    /// Every octet of the lane is looked at and the count is read off one
    /// mask: for a class the compiler compares as a vector, on runs that
    /// are mostly long.
    Masked,
    /// Octet by octet, up to the first octet not in the class: for a class
    /// looked up in a table, which the compiler cannot compare as a
    /// vector, or a run that is mostly short.
    Listed,
}

/// The count of leading bytes in `C` among the `LANE` bytes of `bytes` from
/// `from`, which are there. They are copied to an array of that size, so
/// the compiler may read all of them at once.
#[inline]
fn lane<C: Class>(bytes: &[u8], from: usize, lanes: Lanes) -> usize {
    let mut window = [0u8; LANE];
    window.copy_from_slice(part(bytes, from, from.wrapping_add(LANE)));
    if let Lanes::Listed = lanes {
        let mut i = 0usize;
        while in_lane::<C>(&window, i) {
            i = i.wrapping_add(1);
        }
        return i;
    }
    // One bit per octet in `C`; bit 16, clear, stands for the end of the
    // lane.
    let mut ins = 0u32;
    let mut i = 0usize;
    while i < LANE {
        ins |= u32::from(in_lane::<C>(&window, i)) << i;
        i = i.wrapping_add(1);
    }
    // The set bits below the lowest clear one, counted by where the
    // highest of them is.
    let below = ins & !ins.wrapping_add(1);
    (32 - below.leading_zeros()) as usize
}

/// Whether `window` has a byte at `at` and it is in `C`.
#[inline]
fn in_lane<C: Class>(window: &[u8; LANE], at: usize) -> bool {
    match window.get(at) {
        Some(byte) => C::has(*byte),
        None => false,
    }
}

/// How many octets `leading` looks at together.
const BLOCK: usize = 64;

/// The count of leading bytes of `bytes[from..]` that are in `C`, read with
/// masked lanes.
#[inline]
pub(super) fn scan<C: Class>(bytes: &[u8], from: usize) -> usize {
    scan_by::<C>(bytes, from, Lanes::Masked)
}

/// `scan` with listed lanes.
#[inline]
pub(super) fn scan_listed<C: Class>(bytes: &[u8], from: usize) -> usize {
    scan_by::<C>(bytes, from, Lanes::Listed)
}

/// The count of leading bytes of `bytes[from..]` that are in `C`. Masked
/// lanes read the first block, where most runs end, as each lane finds its
/// end in a few instructions; `leading` reads on from there. Listed lanes
/// read only what `leading` leaves after its last whole block.
#[cfg_attr(not(feature = "small"), inline(always))]
fn scan_by<C: Class>(bytes: &[u8], from: usize, lanes: Lanes) -> usize {
    let rest = tail(bytes, from);
    if rest.len() >= BLOCK {
        if matches!(lanes, Lanes::Listed) {
            return leading::<C>(rest);
        }
        let first = in_lanes::<C>(part(rest, 0, BLOCK), lanes);
        if first < BLOCK {
            return first;
        }
        return BLOCK.wrapping_add(leading::<C>(tail(rest, BLOCK)));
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
    if rest.len() < LANE {
        return leading_short::<C>(rest);
    }
    in_lanes::<C>(rest, lanes)
}

/// The count of leading bytes of `rest`, at least `LANE` of them, that are
/// in `C`: lanes read in place, then the last lane of the rest, which
/// overlaps octets already found in `C`.
#[cfg_attr(not(feature = "small"), inline(always))]
fn in_lanes<C: Class>(rest: &[u8], lanes: Lanes) -> usize {
    let last = rest.len().wrapping_sub(LANE);
    let mut n = 0usize;
    while n < last {
        let count = lane::<C>(rest, n, lanes);
        if count < LANE {
            return n.wrapping_add(count);
        }
        n = n.wrapping_add(LANE);
    }
    last.wrapping_add(lane::<C>(rest, last, lanes))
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

/// unreserved / sub-delims (RFC 3986 2.2, 2.3), by octet value: the
/// letters, the digits, and ``!$&'()*+,-.;=_~``. Each row holds eight
/// octets and starts at the value in its comment.
#[rustfmt::skip]
const NAME: [bool; 256] = [
    false, false, false, false, false, false, false, false, // 0x00
    false, false, false, false, false, false, false, false, // 0x08
    false, false, false, false, false, false, false, false, // 0x10
    false, false, false, false, false, false, false, false, // 0x18
    false, true,  false, false, true,  false, true,  true,  // 0x20
    true,  true,  true,  true,  true,  true,  true,  false, // 0x28
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x30
    true,  true,  false, true,  false, true,  false, false, // 0x38
    false, true,  true,  true,  true,  true,  true,  true,  // 0x40
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x48
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x50
    true,  true,  true,  false, false, false, false, true,  // 0x58
    false, true,  true,  true,  true,  true,  true,  true,  // 0x60
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x68
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x70
    true,  true,  true,  false, false, false, true,  false, // 0x78
    false, false, false, false, false, false, false, false, // 0x80
    false, false, false, false, false, false, false, false, // 0x88
    false, false, false, false, false, false, false, false, // 0x90
    false, false, false, false, false, false, false, false, // 0x98
    false, false, false, false, false, false, false, false, // 0xA0
    false, false, false, false, false, false, false, false, // 0xA8
    false, false, false, false, false, false, false, false, // 0xB0
    false, false, false, false, false, false, false, false, // 0xB8
    false, false, false, false, false, false, false, false, // 0xC0
    false, false, false, false, false, false, false, false, // 0xC8
    false, false, false, false, false, false, false, false, // 0xD0
    false, false, false, false, false, false, false, false, // 0xD8
    false, false, false, false, false, false, false, false, // 0xE0
    false, false, false, false, false, false, false, false, // 0xE8
    false, false, false, false, false, false, false, false, // 0xF0
    false, false, false, false, false, false, false, false, // 0xF8
];

/// unreserved / sub-delims (RFC 3986 2.2, 2.3): the single octets of
/// reg-name (`isUnreserved x || isSubDelim x`). One lookup: the list of
/// ranges and octets compiles to a dozen compares per octet.
#[inline]
pub(super) fn is_name_byte(byte: u8) -> bool {
    NAME[byte as usize]
}

/// `is_name_byte` as RFC 3986 lists it.
#[cfg(test)]
fn is_name_byte_listed(byte: u8) -> bool {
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

#[cfg(test)]
#[test]
fn the_name_table_is_the_listed_class() {
    for byte in 0..=255u8 {
        assert_eq!(is_name_byte(byte), is_name_byte_listed(byte), "{byte}");
    }
}

/// The single octets of pchar (unreserved / sub-delims / ":" / "@") and
/// "/", by octet value: those of `NAME`, and ``/:@``. Each row holds eight
/// octets and starts at the value in its comment.
#[rustfmt::skip]
const PATH: [bool; 256] = [
    false, false, false, false, false, false, false, false, // 0x00
    false, false, false, false, false, false, false, false, // 0x08
    false, false, false, false, false, false, false, false, // 0x10
    false, false, false, false, false, false, false, false, // 0x18
    false, true,  false, false, true,  false, true,  true,  // 0x20
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x28
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x30
    true,  true,  true,  true,  false, true,  false, false, // 0x38
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x40
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x48
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x50
    true,  true,  true,  false, false, false, false, true,  // 0x58
    false, true,  true,  true,  true,  true,  true,  true,  // 0x60
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x68
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x70
    true,  true,  true,  false, false, false, true,  false, // 0x78
    false, false, false, false, false, false, false, false, // 0x80
    false, false, false, false, false, false, false, false, // 0x88
    false, false, false, false, false, false, false, false, // 0x90
    false, false, false, false, false, false, false, false, // 0x98
    false, false, false, false, false, false, false, false, // 0xA0
    false, false, false, false, false, false, false, false, // 0xA8
    false, false, false, false, false, false, false, false, // 0xB0
    false, false, false, false, false, false, false, false, // 0xB8
    false, false, false, false, false, false, false, false, // 0xC0
    false, false, false, false, false, false, false, false, // 0xC8
    false, false, false, false, false, false, false, false, // 0xD0
    false, false, false, false, false, false, false, false, // 0xD8
    false, false, false, false, false, false, false, false, // 0xE0
    false, false, false, false, false, false, false, false, // 0xE8
    false, false, false, false, false, false, false, false, // 0xF0
    false, false, false, false, false, false, false, false, // 0xF8
];

/// The single octets of pchar (unreserved / sub-delims / ":" / "@") and "/":
/// what a path holds besides pct-encoded (RFC 3986 3.3). One lookup.
#[inline]
pub(super) fn is_path_byte(byte: u8) -> bool {
    PATH[byte as usize]
}

/// `is_path_byte` as RFC 3986 lists it.
#[cfg(test)]
fn is_path_byte_listed(byte: u8) -> bool {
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

#[cfg(test)]
#[test]
fn the_path_table_is_the_listed_class() {
    for byte in 0..=255u8 {
        assert_eq!(is_path_byte(byte), is_path_byte_listed(byte), "{byte}");
    }
}

/// The single octets of a path.
pub(super) struct PathByte;
impl Class for PathByte {
    #[inline]
    fn has(byte: u8) -> bool {
        is_path_byte(byte)
    }
}

/// The single octets of a query, by octet value: those of `PATH`, and "?"
/// (RFC 3986 3.4). Each row holds eight octets and starts at the value in
/// its comment.
#[rustfmt::skip]
const QUERY: [bool; 256] = [
    false, false, false, false, false, false, false, false, // 0x00
    false, false, false, false, false, false, false, false, // 0x08
    false, false, false, false, false, false, false, false, // 0x10
    false, false, false, false, false, false, false, false, // 0x18
    false, true,  false, false, true,  false, true,  true,  // 0x20
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x28
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x30
    true,  true,  true,  true,  false, true,  false, true,  // 0x38
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x40
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x48
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x50
    true,  true,  true,  false, false, false, false, true,  // 0x58
    false, true,  true,  true,  true,  true,  true,  true,  // 0x60
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x68
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x70
    true,  true,  true,  false, false, false, true,  false, // 0x78
    false, false, false, false, false, false, false, false, // 0x80
    false, false, false, false, false, false, false, false, // 0x88
    false, false, false, false, false, false, false, false, // 0x90
    false, false, false, false, false, false, false, false, // 0x98
    false, false, false, false, false, false, false, false, // 0xA0
    false, false, false, false, false, false, false, false, // 0xA8
    false, false, false, false, false, false, false, false, // 0xB0
    false, false, false, false, false, false, false, false, // 0xB8
    false, false, false, false, false, false, false, false, // 0xC0
    false, false, false, false, false, false, false, false, // 0xC8
    false, false, false, false, false, false, false, false, // 0xD0
    false, false, false, false, false, false, false, false, // 0xD8
    false, false, false, false, false, false, false, false, // 0xE0
    false, false, false, false, false, false, false, false, // 0xE8
    false, false, false, false, false, false, false, false, // 0xF0
    false, false, false, false, false, false, false, false, // 0xF8
];

/// The single octets of a query: those of a path, and "?" (RFC 3986 3.4).
/// One lookup.
pub(super) struct QueryByte;
impl Class for QueryByte {
    #[inline]
    fn has(byte: u8) -> bool {
        QUERY[byte as usize]
    }
}

#[cfg(test)]
#[test]
fn the_query_table_is_a_path_octet_or_a_question_mark() {
    for byte in 0..=255u8 {
        assert_eq!(
            QueryByte::has(byte),
            is_path_byte_listed(byte) | (byte == b'?'),
            "{byte}"
        );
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
