//! UTF-8 (RFC 3629 section 4) checked one octet at a time, without the
//! standard library's string machinery, which Aeneas leaves as axioms.

/// An octet that cannot come next in UTF-8.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadUtf8;

/// Where a UTF-8 check stands between two octets: how many continuation
/// octets the current character still needs, and the range the next one
/// must fall in (RFC 3629 section 4, `UTF8-2` to `UTF8-4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Utf8 {
    left: u8,
    low: u8,
    high: u8,
}

impl Default for Utf8 {
    fn default() -> Self {
        Self::new()
    }
}

impl Utf8 {
    /// A check at the start of the text.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            left: 0,
            low: 0x80,
            high: 0xbf,
        }
    }

    /// Takes the next octet.
    ///
    /// # Errors
    ///
    /// Returns [`BadUtf8`] if the octet cannot follow the octets taken so
    /// far. The check is then in no defined state.
    pub const fn step(&mut self, byte: u8) -> Result<(), BadUtf8> {
        if self.left != 0 {
            if byte < self.low {
                return Err(BadUtf8);
            }
            if byte > self.high {
                return Err(BadUtf8);
            }
            self.left -= 1;
            self.low = 0x80;
            self.high = 0xbf;
            return Ok(());
        }
        match byte {
            0..=0x7f => {}
            0xc2..=0xdf => self.left = 1,
            0xe0 => {
                self.left = 2;
                self.low = 0xa0;
            }
            0xe1..=0xec | 0xee..=0xef => self.left = 2,
            0xed => {
                self.left = 2;
                self.high = 0x9f;
            }
            0xf0 => {
                self.left = 3;
                self.low = 0x90;
            }
            0xf1..=0xf3 => self.left = 3,
            0xf4 => {
                self.left = 3;
                self.high = 0x8f;
            }
            _ => return Err(BadUtf8),
        }
        Ok(())
    }

    /// Whether the octets taken so far end at the end of a character.
    #[must_use]
    pub const fn complete(&self) -> bool {
        self.left == 0
    }
}

/// Whether `bytes` is UTF-8 (RFC 3629 section 4, `UTF8-octets`).
#[must_use]
pub const fn valid(bytes: &[u8]) -> bool {
    let mut check = Utf8::new();
    let mut at = 0;
    while at < bytes.len() {
        if let Err(BadUtf8) = check.step(bytes[at]) {
            return false;
        }
        at += 1;
    }
    check.complete()
}

#[cfg(test)]
mod tests {
    use super::valid;

    // Every sequence of up to three octets drawn from the boundaries of
    // every UTF-8 range, and every four-octet sequence over a smaller set,
    // against the language's own validator.
    #[test]
    fn agrees_with_the_language_validator() {
        const EDGES: [u8; 20] = [
            0x00, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1,
            0xec, 0xed, 0xee, 0xef, 0xf0, 0xf4,
        ];
        for first in 0..=u8::MAX {
            assert_eq!(
                valid(&[first]),
                core::str::from_utf8(&[first]).is_ok(),
                "{first:#x}"
            );
            for second in EDGES {
                let two = [first, second];
                assert_eq!(valid(&two), core::str::from_utf8(&two).is_ok(), "{two:x?}");
                for third in EDGES {
                    let three = [first, second, third];
                    assert_eq!(
                        valid(&three),
                        core::str::from_utf8(&three).is_ok(),
                        "{three:x?}"
                    );
                    for fourth in [0x7f, 0x80, 0xbf, 0xc0, 0xf5] {
                        let four = [first, second, third, fourth];
                        assert_eq!(
                            valid(&four),
                            core::str::from_utf8(&four).is_ok(),
                            "{four:x?}"
                        );
                    }
                }
            }
        }
        assert!(valid(&[]));
        assert!(valid("€𐀀\u{10ffff}".as_bytes()));
        assert!(!valid(&[0xf4, 0x90, 0x80, 0x80]));
        assert!(!valid(&[0xed, 0xa0, 0x80]));
    }
}
