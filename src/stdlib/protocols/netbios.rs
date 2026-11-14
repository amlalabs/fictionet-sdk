//! NetBIOS name primitives shared by the name, datagram and session services.
//!
//! First-level encoding maps each byte of a 16-byte name to two letters
//! from `A` to `P`. An uncompressed wire name holds that 32-byte label,
//! optional scope labels, and a final zero. [`write_name`] appends one
//! complete name and leaves the destination unchanged on error.
//!
//! Protocols choose where to truncate text before calling [`name_bytes`].
//! [`read_name`] reads an uncompressed prefix with caller-supplied errors.
//! Compressed names stay in the name service, which retains its existing
//! helper paths for compatibility.
//!
//! ```
//! use fictionet::stdlib::protocols::netbios::{decode_first_level, encode_first_level, write_name};
//!
//! let name = *b"FRED            ";
//! let label = encode_first_level(&name);
//! assert_eq!(&label, b"EGFCEFEECACACACACACACACACACACACA");
//! assert_eq!(decode_first_level(&label), Some(name));
//! let mut wire = Vec::new();
//! write_name(&mut wire, &name, &[b"NETBIOS".to_vec()]).unwrap();
//! assert_eq!(&wire[33..], b"\x07NETBIOS\x00");
//! let prefix = fictionet::stdlib::protocols::netbios::read_name(&wire, "truncated", "invalid").unwrap();
//! assert_eq!(prefix.bytes, name);
//! assert_eq!(prefix.len, wire.len());
//! ```

/// The length of a NetBIOS name: 15 characters and a suffix byte.
pub const NAME_LEN: usize = 16;
/// The length of a NetBIOS name in the first-level encoding.
pub const ENCODED_LEN: usize = 2 * NAME_LEN;
/// The longest label in a name's scope.
pub const MAX_LABEL: usize = 63;
/// The longest name on the wire: every label with its length byte, and
/// the zero byte that ends the name.
pub const MAX_NAME_LEN: usize = 255;

/// Uppercases ASCII letters in the first 15 bytes, pads with spaces, and
/// sets the suffix. Other bytes are kept. Callers that require a UTF-8
/// character boundary must cut their input at that boundary first.
pub fn name_bytes(name: &[u8], suffix: u8) -> [u8; NAME_LEN] {
    let mut bytes = [b' '; NAME_LEN];
    for (slot, b) in bytes.iter_mut().zip(name.iter().take(NAME_LEN - 1)) {
        *slot = b.to_ascii_uppercase();
    }
    bytes[NAME_LEN - 1] = suffix;
    bytes
}

/// The wildcard name: `*` followed by zero bytes, including the suffix.
pub fn wildcard_bytes() -> [u8; NAME_LEN] {
    let mut bytes = [0u8; NAME_LEN];
    bytes[0] = b'*';
    bytes
}

/// Splits text at dots and skips empty labels. Other labels are kept as
/// given; their lengths are checked when writing the name.
pub fn dotted_labels(text: &str) -> Vec<Vec<u8>> {
    text.split('.')
        .filter(|l| !l.is_empty())
        .map(|l| l.as_bytes().to_vec())
        .collect()
}

/// The first 15 bytes without trailing spaces. The suffix is excluded;
/// zero bytes and other non-space bytes are kept.
pub fn base(bytes: &[u8; NAME_LEN]) -> &[u8] {
    let chars = &bytes[..NAME_LEN - 1];
    let end = chars.iter().rposition(|&b| b != b' ').map_or(0, |i| i + 1);
    &chars[..end]
}

/// Writes bytes as text. Backslashes and bytes outside printable ASCII
/// are escaped as `\xNN`, with lowercase hex digits. Output errors are
/// returned after any text already written.
pub fn write_text(out: &mut impl std::fmt::Write, bytes: &[u8]) -> std::fmt::Result {
    for &b in bytes {
        if (0x20..0x7f).contains(&b) && b != b'\\' {
            write!(out, "{}", b as char)?;
        } else {
            write!(out, "\\x{b:02x}")?;
        }
    }
    Ok(())
}

/// Writes a name as Windows tools print it, such as `FILES<20>`, with
/// scope labels after dots. Name and scope bytes use [`write_text`]; the
/// suffix uses uppercase hex digits. Output errors keep earlier text.
pub fn write_display(
    out: &mut impl std::fmt::Write,
    bytes: &[u8; NAME_LEN],
    scope: &[Vec<u8>],
) -> std::fmt::Result {
    write_text(out, base(bytes))?;
    write!(out, "<{:02X}>", bytes[NAME_LEN - 1])?;
    for label in scope {
        out.write_str(".")?;
        write_text(out, label)?;
    }
    Ok(())
}

/// An uncompressed name and the number of wire bytes it occupies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamePrefix {
    /// The decoded 16-byte name, including its suffix.
    pub bytes: [u8; NAME_LEN],
    /// Scope labels, without their length bytes or the terminal zero.
    pub scope: Vec<Vec<u8>>,
    /// Bytes through the terminal zero. Bytes after this are not inspected.
    pub len: usize,
}

/// Reads an uncompressed name from the start of `b` without moving a cursor.
/// The caller advances by [`NamePrefix::len`] only on success.
///
/// Returns `truncated` if a length byte or label is missing. Returns `invalid`
/// for a first label other than 32 letters from `A` to `P`, a scope label
/// above [`MAX_LABEL`] (including compression pointers), or a name above
/// [`MAX_NAME_LEN`]. Length limits are checked before fetching label bytes;
/// first-level letters are checked only once all 32 are present.
pub fn read_name<E: Copy>(b: &[u8], truncated: E, invalid: E) -> Result<NamePrefix, E> {
    let first = *b.first().ok_or(truncated)?;
    if usize::from(first) != ENCODED_LEN {
        return Err(invalid);
    }
    let label = b.get(1..1 + ENCODED_LEN).ok_or(truncated)?;
    let bytes = decode_first_level(label).ok_or(invalid)?;
    let mut at = 1 + ENCODED_LEN;
    let mut scope = Vec::new();
    loop {
        let len = usize::from(*b.get(at).ok_or(truncated)?);
        if len == 0 {
            at += 1;
            break;
        }
        // The label, its length byte, and the final zero must fit.
        if len > MAX_LABEL || at + 1 + len + 1 > MAX_NAME_LEN {
            return Err(invalid);
        }
        let label = b.get(at + 1..at + 1 + len).ok_or(truncated)?;
        scope.push(label.to_vec());
        at += 1 + len;
    }
    Ok(NamePrefix {
        bytes,
        scope,
        len: at,
    })
}

/// Why an uncompressed name could not be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// An empty or oversized scope label, or a name above [`MAX_NAME_LEN`].
    Unwritable,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unwritable => f.write_str("invalid NetBIOS name or scope"),
        }
    }
}

impl std::error::Error for Error {}

/// The first-level encoding of a 16-byte NetBIOS name: each byte becomes
/// two letters, `A` plus its high half, then `A` plus its low half.
#[inline]
pub fn encode_first_level(name: &[u8; NAME_LEN]) -> [u8; ENCODED_LEN] {
    let mut out = [0u8; ENCODED_LEN];
    for (i, b) in name.iter().enumerate() {
        out[2 * i] = b'A' + (b >> 4);
        out[2 * i + 1] = b'A' + (b & 0x0f);
    }
    out
}

/// The 16-byte name a first-level label encodes. It returns `None` unless
/// the label is 32 bytes, each an uppercase letter from `A` to `P`.
#[inline]
pub fn decode_first_level(label: &[u8]) -> Option<[u8; NAME_LEN]> {
    if label.len() != ENCODED_LEN {
        return None;
    }
    let half = |c: u8| {
        if (b'A'..=b'P').contains(&c) {
            Some(c - b'A')
        } else {
            None
        }
    };
    let mut out = [0u8; NAME_LEN];
    for (i, pair) in label.as_chunks::<2>().0.iter().enumerate() {
        out[i] = half(pair[0])? << 4 | half(pair[1])?;
    }
    Some(out)
}

/// Appends labels and the final zero to an unfinished name in `out`.
/// `out` must contain only that name, with room for its final zero.
/// Each label must have 1 to [`MAX_LABEL`] bytes and leave room within
/// [`MAX_NAME_LEN`] for the final zero, counting bytes already in `out`.
/// Errors leave earlier labels in `out`.
pub fn write_labels<'a>(
    out: &mut Vec<u8>,
    labels: impl Iterator<Item = &'a [u8]>,
) -> Result<(), Error> {
    for label in labels {
        if label.is_empty() || label.len() > MAX_LABEL || out.len() + label.len() + 2 > MAX_NAME_LEN
        {
            return Err(Error::Unwritable);
        }
        out.push(label.len() as u8);
        out.extend_from_slice(label);
    }
    out.push(0);
    Ok(())
}

/// Appends an uncompressed NetBIOS name and scope.
/// Refuses empty or oversized labels and names above [`MAX_NAME_LEN`].
/// Errors leave the destination unchanged.
pub fn write_name(
    dst: &mut Vec<u8>,
    bytes: &[u8; NAME_LEN],
    scope: &[Vec<u8>],
) -> Result<(), Error> {
    let mut out = Vec::with_capacity(ENCODED_LEN + 2);
    out.push(ENCODED_LEN as u8);
    out.extend_from_slice(&encode_first_level(bytes));
    write_labels(&mut out, scope.iter().map(Vec::as_slice))?;
    dst.extend_from_slice(&out);
    Ok(())
}

