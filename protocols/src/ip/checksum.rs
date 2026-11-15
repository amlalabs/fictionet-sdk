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
    use std::vec::Vec;

    #[test]
    fn checksum_is_independent_of_input_partitions_and_odd_cuts() {
        let bytes: Vec<u8> = (0..513).map(|n| (n * 37) as u8).collect();
        for length in 0..=bytes.len() {
            let input = &bytes[..length];
            let whole = checksum(input);
            for cut in 0..=length {
                let mut sum = Checksum::new();
                sum.add(&input[..cut]);
                sum.add(&[]);
                sum.add(&input[cut..]);
                assert_eq!(sum.finish(), whole);
            }
            for room in [1, 2, 7, 4096] {
                let mut sum = Checksum::new();
                for part in input.chunks(room) {
                    sum.add(part);
                }
                assert_eq!(sum.finish(), whole);
            }
        }
    }

    #[test]
    fn checksum_agrees_with_pnet_for_nonempty_ranges_and_handles_repeated_carry() {
        // The independent implementation special cases empty input as zero.
        // RFC 1071 complements the empty sum too, so compare nonempty ranges.
        for size in [1, 2, 7, 4095, 4096, 4097, 65535, 131073] {
            for fill in [0, 1, 0x7f, 0xff] {
                let bytes = vec![fill; size];
                assert_eq!(
                    checksum(&bytes),
                    pnet_packet::util::checksum(&bytes, usize::MAX)
                );
            }
        }
    }

    #[test]
    fn checksum_covers_each_octet_and_odd_padding_is_not_transmitted() {
        for size in [0, 1, 2, 7, 4096] {
            let mut message = vec![0, 0];
            message.extend((0..size).map(|n| (n * 13) as u8));
            let sum = checksum(&message);
            message[..2].copy_from_slice(&sum.to_be_bytes());
            assert_eq!(checksum(&message), 0);
            if !message.len().is_multiple_of(2) {
                let mut padded = message.clone();
                padded.push(0);
                assert_eq!(checksum(&padded), checksum(&message));
            }
            for at in 0..message.len() {
                let mut damaged = message.clone();
                damaged[at] ^= 1;
                assert_ne!(checksum(&damaged), 0);
            }
        }
        assert_eq!(checksum(&[]), !0u16);
    }
}
