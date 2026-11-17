//! Numerals as HTTP/1 reads them: Content-Length's decimal digits (RFC 9110
//! section 8.6) and a chunk-size's hexadecimal digits (RFC 9112 section 7.1).
//!
//! A numeral's value is exact and unbounded in the RFCs. A reader keeps only
//! the configured largest value it will act on: digits arrive in any number
//! of pieces, leading zeros never grow the state, and a value past the limit
//! is reported as such, never wrapped or taken as bad syntax.

/// What a numeral read so far comes to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Amount {
    /// No digit has been read.
    Empty,
    /// The exact value, at most the limit.
    Value(u64),
    /// The value is more than the limit.
    Exceeds,
}

/// A numeral read in pieces, against a fixed limit.
#[derive(Clone, Copy, Debug)]
pub struct Numeral {
    most: u64,
    value: u64,
    seen: bool,
    over: bool,
}

/// The value of `byte` as a digit of `base` (10 or 16), or `base` or more
/// if it is not one.
#[inline]
pub(super) fn digit(byte: u8, base: u64) -> u8 {
    let decimal = byte.wrapping_sub(b'0');
    if decimal < 10 {
        return decimal;
    }
    if base != 16 {
        return decimal;
    }
    let upper = byte.wrapping_sub(b'A');
    if upper < 6 {
        return upper + 10;
    }
    let lower = byte.wrapping_sub(b'a');
    if lower < 6 {
        return lower + 10;
    }
    16
}

impl Numeral {
    /// A numeral with no digits yet, whose values above `most` are only
    /// reported as exceeding it.
    pub const fn new(most: u64) -> Self {
        Self {
            most,
            value: 0,
            seen: false,
            over: false,
        }
    }

    /// The largest value this numeral keeps exactly.
    pub const fn most(&self) -> u64 {
        self.most
    }

    /// Whether digits were read and the value is past the limit: no later
    /// digit changes the numeral.
    #[inline]
    pub(super) fn settled(&self) -> bool {
        self.seen & self.over
    }

    /// Whether the value is zero, digits read or not: a zero sets it to zero
    /// with a digit read, and later zeros leave it so.
    #[inline]
    pub(super) fn zeroable(&self) -> bool {
        !self.over & (self.value == 0)
    }

    /// Appends one digit of `base`.
    #[inline]
    pub(super) fn push(&mut self, digit: u64, base: u64) {
        self.seen = true;
        if self.over {
            return;
        }
        if digit > self.most {
            self.over = true;
            return;
        }
        if self.value > (self.most - digit) / base {
            self.over = true;
            return;
        }
        self.value = self.value * base + digit;
    }

    /// Reads the digits of `base` at the front of `bytes`, and gives how
    /// many there were.
    #[inline]
    fn digits(&mut self, bytes: &[u8], base: u64) -> usize {
        let mut taken = 0usize;
        let mut going = true;
        while going {
            going = false;
            if let Some(byte) = bytes.get(taken) {
                let value = digit(*byte, base) as u64;
                if value < base {
                    self.push(value, base);
                    taken += 1;
                    going = true;
                }
            }
        }
        taken
    }

    /// Reads the decimal digits at the front of `bytes`, and gives how many
    /// there were.
    pub fn decimal(&mut self, bytes: &[u8]) -> usize {
        self.digits(bytes, 10)
    }

    /// Reads the hexadecimal digits at the front of `bytes`, and gives how
    /// many there were.
    pub fn hex(&mut self, bytes: &[u8]) -> usize {
        self.digits(bytes, 16)
    }

    /// What the digits read so far come to.
    pub fn amount(&self) -> Amount {
        if !self.seen {
            return Amount::Empty;
        }
        if self.over {
            return Amount::Exceeds;
        }
        Amount::Value(self.value)
    }
}

#[cfg(test)]
mod tests {
    use super::{Amount, Numeral};

    fn decimal(pieces: &[&[u8]], most: u64) -> (Amount, usize) {
        let mut numeral = Numeral::new(most);
        let mut taken = 0;
        for piece in pieces {
            taken += numeral.decimal(piece);
        }
        (numeral.amount(), taken)
    }

    #[test]
    fn decimal_values_are_exact_up_to_the_limit() {
        assert_eq!(decimal(&[b""], 10), (Amount::Empty, 0));
        assert_eq!(decimal(&[b"0"], 0), (Amount::Value(0), 1));
        assert_eq!(decimal(&[b"10"], 10), (Amount::Value(10), 2));
        assert_eq!(decimal(&[b"11"], 10), (Amount::Exceeds, 2));
        assert_eq!(
            decimal(&[b"1", b"2", b"3x4"], 1000),
            (Amount::Value(123), 3)
        );
        let zeros = [b'0'; 4096];
        assert_eq!(decimal(&[&zeros, b"42"], 42), (Amount::Value(42), 4098));
        let max = b"18446744073709551615";
        assert_eq!(decimal(&[max], u64::MAX), (Amount::Value(u64::MAX), 20));
        let past = b"18446744073709551616";
        assert_eq!(decimal(&[past], u64::MAX), (Amount::Exceeds, 20));
        assert_eq!(decimal(&[b"+1"], 9), (Amount::Empty, 0));
    }

    #[test]
    fn decimal_matches_wide_arithmetic() {
        for most in [0u64, 1, 9, 10, 99, 1000, 65535, u64::MAX / 10, u64::MAX] {
            for value in [0u128, 1, 9, 10, 11, 99, 100, 1000, 65535, 65536] {
                let text = std::format!("{value}");
                let want = if value > u128::from(most) {
                    Amount::Exceeds
                } else {
                    Amount::Value(value as u64)
                };
                assert_eq!(decimal(&[text.as_bytes()], most).0, want);
            }
        }
    }

    #[test]
    fn pieces_do_not_change_the_amount() {
        let text = b"000184467440737095516150";
        for most in [0u64, 99, u64::MAX / 10, u64::MAX] {
            let whole = decimal(&[text], most);
            for cut in 0..=text.len() {
                let (left, right) = text.split_at(cut);
                assert_eq!(decimal(&[left, right], most), whole);
            }
            let bytes: std::vec::Vec<&[u8]> = text.chunks(1).collect();
            assert_eq!(decimal(&bytes, most), whole);
        }
    }

    #[test]
    fn hex_values_are_exact_up_to_the_limit() {
        let mut numeral = Numeral::new(u64::MAX);
        assert_eq!(numeral.hex(b"fFfF"), 4);
        assert_eq!(numeral.hex(b"ffffffffffff;ext"), 12);
        assert_eq!(numeral.amount(), Amount::Value(u64::MAX));
        assert_eq!(numeral.hex(b"0"), 1);
        assert_eq!(numeral.amount(), Amount::Exceeds);
        let mut numeral = Numeral::new(0x1000);
        assert_eq!(numeral.hex(b"0001000\r\n"), 7);
        assert_eq!(numeral.amount(), Amount::Value(0x1000));
        let mut numeral = Numeral::new(9);
        assert_eq!(numeral.hex(b"gA"), 0);
        assert_eq!(numeral.amount(), Amount::Empty);
        assert_eq!(numeral.hex(b"A"), 1);
        assert_eq!(numeral.amount(), Amount::Exceeds);
    }
}
