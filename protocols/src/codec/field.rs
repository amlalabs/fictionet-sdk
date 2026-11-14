//! Fixed-point decimal text, space-padded printable ASCII fields and
//! [`Alpha`], the fixed-width field the market data protocols share.

use core::fmt;

/// Invalid field text, width, or decimal scale.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Invalid digits, excess fractional places, or an unrepresentable value or scale.
    Decimal,
    /// Text has more bytes than the fixed field can hold.
    Length,
    /// A byte is outside printable ASCII (0x20..=0x7e).
    Printable,
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Decimal => "invalid fixed-point decimal",
            Self::Length => "text exceeds field width",
            Self::Printable => "field contains non-printable ASCII",
        })
    }
}
impl core::error::Error for Error {}

/// Validates and returns an exact field without changing its bytes.
/// Every byte must be printable ASCII (0x20..=0x7e), including spaces.
/// An empty array is valid. Invalid bytes return [`Error::Printable`].
///
/// ```
/// use fictionet_protocols::codec::field::validate_printable;
/// assert_eq!(validate_printable(*b" A~ ")?, *b" A~ ");
/// assert!(validate_printable(*b"A\0").is_err());
/// # Ok::<(), fictionet_protocols::codec::field::Error>(())
/// ```
pub fn validate_printable<const N: usize>(bytes: [u8; N]) -> Result<[u8; N], Error> {
    if bytes.iter().all(|b| (0x20..=0x7e).contains(b)) {
        Ok(bytes)
    } else {
        Err(Error::Printable)
    }
}

/// Pads `text` on the left with spaces to exactly `N` bytes.
/// Text longer than `N` bytes returns [`Error::Length`]. Otherwise, a byte
/// outside printable ASCII (0x20..=0x7e) returns [`Error::Printable`].
/// Existing spaces are preserved. Empty text produces all spaces, and
/// `N = 0` accepts only empty text. This does not consume a reader cursor.
///
/// ```
/// use fictionet_protocols::codec::field::left_padded;
/// assert_eq!(left_padded::<4>("AB")?, *b"  AB");
/// # Ok::<(), fictionet_protocols::codec::field::Error>(())
/// ```
pub fn left_padded<const N: usize>(text: &str) -> Result<[u8; N], Error> {
    padded(text, true)
}

/// Pads `text` on the right with spaces to exactly `N` bytes.
/// Text longer than `N` bytes returns [`Error::Length`]. Otherwise, a byte
/// outside printable ASCII (0x20..=0x7e) returns [`Error::Printable`].
/// Existing spaces are preserved. Empty text produces all spaces, and
/// `N = 0` accepts only empty text. This does not consume a reader cursor.
///
/// ```
/// use fictionet_protocols::codec::field::right_padded;
/// assert_eq!(right_padded::<4>("AB")?, *b"AB  ");
/// # Ok::<(), fictionet_protocols::codec::field::Error>(())
/// ```
pub fn right_padded<const N: usize>(text: &str) -> Result<[u8; N], Error> {
    padded(text, false)
}

fn padded<const N: usize>(text: &str, left: bool) -> Result<[u8; N], Error> {
    let pad = N.checked_sub(text.len()).ok_or(Error::Length)?;
    let start = if left { pad } else { 0 };
    let mut bytes = [b' '; N];
    bytes[start..start + text.len()].copy_from_slice(text.as_bytes());
    validate_printable(bytes)
}

/// A fixed-width text field: `N` bytes, spaces included. Padding is part
/// of the value, so fields round-trip byte for byte. [`new`](Self::new)
/// and the padded constructors accept only printable ASCII (0x20..=0x7e).
/// `From<[u8; N]>` keeps any bytes, for a protocol whose fields may hold
/// reserved or NUL-filled bytes; [`trimmed`](Self::trimmed) stops at the
/// first such byte.
///
/// ```
/// use fictionet_protocols::codec::field::Alpha;
/// let stock = Alpha::<8>::right_padded("ZVZZT")?;
/// assert_eq!(stock.as_bytes(), b"ZVZZT   ");
/// assert_eq!(stock.trimmed(), "ZVZZT");
/// # Ok::<(), fictionet_protocols::codec::field::Error>(())
/// ```
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Alpha<const N: usize>([u8; N]);
impl<const N: usize> Alpha<N> {
    /// All spaces.
    pub const fn blank() -> Self {
        Self([b' '; N])
    }
    /// The field's exact bytes. Refuses a byte outside 0x20..=0x7e.
    pub fn new(bytes: [u8; N]) -> Result<Self, Error> {
        validate_printable(bytes).map(Self)
    }
    /// `text` padded on the left with spaces, as [`left_padded`] pads it.
    pub fn left_padded(text: &str) -> Result<Self, Error> {
        left_padded(text).map(Self)
    }
    /// `text` padded on the right with spaces, as [`right_padded`] pads it.
    pub fn right_padded(text: &str) -> Result<Self, Error> {
        right_padded(text).map(Self)
    }
    /// The field's bytes, padding included.
    pub fn as_bytes(&self) -> &[u8; N] {
        &self.0
    }
    /// The text: the bytes up to the first one outside printable ASCII,
    /// without leading or trailing spaces.
    pub fn trimmed(&self) -> &str {
        let end = self
            .0
            .iter()
            .position(|b| !(0x20..=0x7e).contains(b))
            .unwrap_or(N);
        // Every byte before `end` is printable ASCII, so this is UTF-8.
        core::str::from_utf8(self.0.get(..end).unwrap_or_default())
            .unwrap_or_default()
            .trim_matches(' ')
    }
    /// Whether every byte is a space.
    pub fn is_blank(&self) -> bool {
        self.0.iter().all(|b| *b == b' ')
    }
    /// The same text in a field of `M` bytes, padded on the right. Refuses
    /// text that does not fit.
    pub fn resized<const M: usize>(&self) -> Result<Alpha<M>, Error> {
        Alpha::right_padded(self.trimmed())
    }
    /// Whether two fields hold the same text, ignoring padding.
    pub fn same_text(&self, other: &Self) -> bool {
        self.trimmed() == other.trimmed()
    }
    /// Whether two fields hold the same text, ignoring padding and ASCII
    /// case.
    pub fn matches(&self, other: &Self) -> bool {
        self.trimmed().eq_ignore_ascii_case(other.trimmed())
    }
}
impl<const N: usize> From<[u8; N]> for Alpha<N> {
    fn from(bytes: [u8; N]) -> Self {
        Self(bytes)
    }
}
impl<const N: usize> fmt::Debug for Alpha<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\"{}\"", self.0.escape_ascii())
    }
}

/// Writes `raw` with exactly `places` fractional digits. Zero places writes an integer.
/// Returns an error if `10^places` exceeds `u64` or the output fails.
///
/// ```
/// use fictionet_protocols::codec::field::write_decimal;
/// let mut out = String::new();
/// write_decimal(&mut out, 102500, 4)?;
/// assert_eq!(out, "10.2500");
/// # Ok::<(), core::fmt::Error>(())
/// ```
pub fn write_decimal(out: &mut impl fmt::Write, raw: u64, places: u32) -> fmt::Result {
    let scale = 10u64.checked_pow(places).ok_or(fmt::Error)?;
    if places == 0 {
        return write!(out, "{raw}");
    }
    write!(
        out,
        "{}.{:0width$}",
        raw / scale,
        raw % scale,
        width = places as usize
    )
}

/// Reads unsigned ASCII decimal text with at most `places` fractional digits.
/// Signs, empty parts, and trailing decimal points are rejected. The value and
/// `10^places` must fit in `u64`.
///
/// ```
/// use fictionet_protocols::codec::field::parse_decimal;
/// assert_eq!(parse_decimal("10.25", 4)?, 102500);
/// assert!(parse_decimal("10.", 4).is_err());
/// # Ok::<(), fictionet_protocols::codec::field::Error>(())
/// ```
pub fn parse_decimal(text: &str, places: u32) -> Result<u64, Error> {
    let scale = 10u64.checked_pow(places).ok_or(Error::Decimal)?;
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits = |t: &str| !t.is_empty() && t.bytes().all(|c| c.is_ascii_digit());
    if !digits(whole)
        || (!fraction.is_empty() && !digits(fraction))
        || text.ends_with('.')
        || fraction.len() > places as usize
    {
        return Err(Error::Decimal);
    }
    let whole: u64 = whole.parse().map_err(|_| Error::Decimal)?;
    let mut frac: u64 = if fraction.is_empty() {
        0
    } else {
        fraction.parse().map_err(|_| Error::Decimal)?
    };
    for _ in fraction.len()..places as usize {
        frac = frac.checked_mul(10).ok_or(Error::Decimal)?;
    }
    whole
        .checked_mul(scale)
        .and_then(|w| w.checked_add(frac))
        .ok_or(Error::Decimal)
}

