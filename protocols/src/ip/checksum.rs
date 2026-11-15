//! Internet checksums for IP, ICMP and UDP encoders, after RFC 1071.
//! An odd octet is paired across input cuts and padded only at the end.

/// A one's complement sum and an optional high octet.
#[derive(Clone, Copy, Debug, Default)]
pub struct Checksum {
    sum: u16,
    high: u8,
    odd: bool,
}

impl Checksum {
    pub const fn new() -> Self {
        Self {
            sum: 0,
            high: 0,
            odd: false,
        }
    }

    /// Include consecutive octets without padding at input cuts.
    pub fn add(&mut self, bytes: &[u8]) {
        let mut at = 0usize;
        while at < bytes.len() {
            if let Some(byte) = bytes.get(at).copied() {
                if self.odd {
                    self.sum = add_word(self.sum, u16::from_be_bytes([self.high, byte]));
                    self.odd = false;
                } else {
                    self.high = byte;
                    self.odd = true;
                }
            }
            at = at.saturating_add(1);
        }
    }

    /// Complement the sum after padding a final odd octet with zero.
    pub fn finish(self) -> u16 {
        let sum = if self.odd {
            add_word(self.sum, u16::from(self.high) << 8)
        } else {
            self.sum
        };
        !sum
    }
}

fn add_word(sum: u16, word: u16) -> u16 {
    let (sum, carry) = sum.overflowing_add(word);
    sum.wrapping_add(u16::from(carry))
}

/// Compute the Internet checksum; a correctly checksummed message yields zero.
pub fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = Checksum::new();
    sum.add(bytes);
    sum.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn checksums_are_independent_of_cuts_and_agree_with_an_independent_sum() {
        for length in [1, 2, 7, 4095, 4096, 65535] {
            let bytes: std::vec::Vec<u8> = (0..length)
                .map(|n: usize| n.wrapping_mul(37) as u8)
                .collect();
            let whole = checksum(&bytes);
            assert!(whole == pnet_packet::util::checksum(&bytes, usize::MAX));
            for cut in [0, 1, length / 2, length] {
                let (first, last) = bytes.split_at(cut);
                let mut sum = Checksum::new();
                sum.add(first);
                sum.add(&[]);
                sum.add(last);
                assert!(sum.finish() == whole);
            }
        }
    }
}
