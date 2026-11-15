//! Internet checksums across arbitrary input cuts.

#[derive(Clone, Copy, Debug, Default)]
pub struct Checksum {
    sum: u16,
    high: Option<u8>,
}

impl Checksum {
    pub const fn new() -> Self {
        Self { sum: 0, high: None }
    }

    /// Include consecutive octets, keeping a final odd octet for the next call.
    pub fn add(&mut self, mut bytes: &[u8]) {
        let mut sum = u64::from(self.sum);
        if let Some(high) = self.high {
            if let Some((&low, rest)) = bytes.split_first() {
                sum = sum.saturating_add(u64::from(u16::from_be_bytes([high, low])));
                bytes = rest;
                self.high = None;
            } else {
                return;
            }
        }
        let mut words = 0usize;
        while bytes.len() >= 2 {
            if let (Some(&high), Some(&low)) = (bytes.first(), bytes.get(1)) {
                sum = sum.saturating_add(u64::from(u16::from_be_bytes([high, low])));
            }
            bytes = fictionet_codec::parse::rest(bytes, 2);
            words = words.saturating_add(1);
            if words == 2048 {
                sum = u64::from(fold(sum));
                words = 0;
            }
        }
        self.sum = fold(sum);
        self.high = bytes.first().copied();
    }

    /// Complement the sum after padding an odd final octet with zero.
    pub fn finish(self) -> u16 {
        let high = match self.high {
            Some(byte) => u64::from(byte) << 8,
            None => 0,
        };
        !fold(u64::from(self.sum).saturating_add(high))
    }
}

fn fold(mut sum: u64) -> u16 {
    while sum >> 16 != 0 {
        sum = (sum & 0xffff).saturating_add(sum >> 16);
    }
    sum as u16
}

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
