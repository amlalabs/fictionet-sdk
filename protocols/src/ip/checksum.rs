//! Internet checksums for IP, ICMP and UDP encoders, after RFC 1071.
//! There is no message here. An odd octet is paired with the first octet
//! of the next input, and padded only when the checksum is finished.

/// A one's complement sum that keeps at most one unpaired octet.
#[derive(Clone, Copy, Debug, Default)]
pub struct Checksum {
    sum: u16,
    high: Option<u8>,
}

impl Checksum {
    pub const fn new() -> Self {
        Self { sum: 0, high: None }
    }

    /// Include more consecutive octets, without padding at input cuts.
    pub fn add(&mut self, mut bytes: &[u8]) {
        let mut sum = u64::from(self.sum);
        if let Some(high) = self.high.take() {
            let Some((&low, rest)) = bytes.split_first() else {
                self.high = Some(high);
                return;
            };
            sum += u64::from(u16::from_be_bytes([high, low]));
            bytes = rest;
        }
        let (words, last) = bytes.as_chunks::<2>();
        // At most 2048 words are added before folding. Even with the
        // incoming word, the accumulator stays below two to the twenty eight.
        for block in words.chunks(2048) {
            for word in block {
                sum += u64::from(u16::from_be_bytes(*word));
            }
            sum = u64::from(fold(sum));
        }
        self.sum = fold(sum);
        self.high = last.first().copied();
    }

    /// Complement the sum, padding a final odd octet with a zero octet.
    pub fn finish(self) -> u16 {
        let high = match self.high {
            Some(byte) => u64::from(byte) << 8,
            None => 0,
        };
        let sum = u64::from(self.sum) + high;
        !fold(sum)
    }
}

fn fold(mut sum: u64) -> u16 {
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    sum as u16
}

/// The Internet checksum of a complete range, including an existing
/// checksum field when verifying it. A correct encoding gives zero.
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
