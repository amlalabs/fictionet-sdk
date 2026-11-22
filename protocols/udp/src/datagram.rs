//! Whole UDP datagrams after RFC 768.
//!
//! The octets IP delivered are read as a header and its data. The checksum
//! is over the IP pseudo-header (RFC 768 Fields; RFC 8200 section 8.1). A
//! datagram is written with its checksum.
//!
//! The receive and send rules over the IP context (which ports take a zero
//! checksum, the application's choices) are the caller's: [`read`] and
//! [`verify`] give what the octets say, and [`write`] writes the Checksum
//! field it is asked for.

use crate::udp::{self, HEADER_LEN, Header};
use fictionet_codec::checksum::{Internet, internet};
use fictionet_codec::parse::Bytewise;

/// UDP's protocol number in IPv4 and its Next Header value in IPv6, in the
/// pseudo-header (RFC 768 Fields; RFC 8200 section 8.1).
const PROTOCOL: u8 = 17;

/// The largest Length: the field has 16 bits (RFC 768 Format).
pub const LENGTH_MAX: usize = 65535;

/// The Source and Destination Address fields of the IP header the
/// pseudo-header carries (RFC 768 Fields; RFC 8200 section 8.1, where the
/// destination is the final one).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Addresses {
    /// IPv4 source and destination.
    V4 {
        /// The source address.
        source: [u8; 4],
        /// The destination address.
        destination: [u8; 4],
    },
    /// IPv6 source and final destination.
    V6 {
        /// The source address.
        source: [u8; 16],
        /// The final destination address.
        destination: [u8; 16],
    },
}

/// Why the octets IP delivered are not a datagram (RFC 768 Format and
/// Fields).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Fewer than 8 octets: no whole header.
    Short,
    /// Length is below 8: "the minimum value of the length is eight".
    Length,
    /// Length is past the octets IP delivered: the datagram is not whole.
    Exceeds,
}

/// A datagram read from the octets IP delivered.
///
/// Its octets are the first Length octets: "Length is the length in octets
/// of this user datagram including this header and the data" (RFC 768
/// Fields). Its data is those octets after the header. Octets past Length
/// are not part of it.
pub struct Datagram<'a> {
    /// The header.
    pub header: Header,
    /// The header and the data, Length octets.
    pub octets: &'a [u8],
    /// The data.
    pub data: &'a [u8],
}

/// The checksum field to write (RFC 768 Fields).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checksum {
    /// The computed checksum, all ones for a computed zero.
    Computed,
    /// Zero: "the transmitter generated no checksum". Whether that is
    /// allowed is the sender's rule (RFC 768; RFC 1122 4.1.3.4; RFC 8200
    /// section 8.1; RFC 6936).
    Omitted,
}

/// The datagram at the front of `bytes`, the octets IP delivered.
///
/// # Errors
///
/// [`Refusal::Short`] below 8 octets, [`Refusal::Length`] for a Length below
/// 8, [`Refusal::Exceeds`] for a Length past the octets.
pub fn read(bytes: &[u8]) -> Result<Datagram<'_>, Refusal> {
    let header = match Header::parse(bytes) {
        Ok((header, _)) => header,
        Err(udp::Error::Short) => return Err(Refusal::Short),
        Err(udp::Error::Length) => return Err(Refusal::Length),
    };
    let length = usize::from(header.length.get());
    if bytes.len() < length {
        return Err(Refusal::Exceeds);
    }
    Ok(Datagram {
        header,
        octets: &bytes[..length],
        data: &bytes[HEADER_LEN..length],
    })
}

/// Four big-endian octets as a 32-bit number widened to `u64`.
const fn quad_be(b: [u8; 4]) -> u64 {
    u32::from_be_bytes(b) as u64
}

/// Sixteen big-endian octets as the sum of their four 32-bit words, equal
/// modulo 65535 to the sum of their eight 16-bit words.
const fn quads16_be(b: [u8; 16]) -> u64 {
    quad_be([b[0], b[1], b[2], b[3]])
        + quad_be([b[4], b[5], b[6], b[7]])
        + quad_be([b[8], b[9], b[10], b[11]])
        + quad_be([b[12], b[13], b[14], b[15]])
}

/// The pseudo-header of a UDP datagram of `length` octets between
/// `addresses`, as a number equal modulo 65535 to the sum of its 16-bit
/// words (RFC 768 Fields; RFC 8200 section 8.1).
const fn pseudo_sum(addresses: &Addresses, length: usize) -> u64 {
    match addresses {
        Addresses::V4 {
            source,
            destination,
        } => {
            quad_be(*source) + quad_be(*destination) + (PROTOCOL as u64) + ((length as u16) as u64)
        }
        Addresses::V6 {
            source,
            destination,
        } => {
            quads16_be(*source)
                + quads16_be(*destination)
                + (PROTOCOL as u64)
                + ((length as u32) as u64)
        }
    }
}

/// The checksum state over the pseudo-header and UDP header (with zero
/// Checksum field) for a datagram of `length` octets from `source` to
/// `destination` between `addresses`.
#[inline]
#[must_use]
pub const fn begin(
    addresses: &Addresses,
    source: u16,
    destination: u16,
    length: usize,
) -> Internet {
    Internet::of_total(
        pseudo_sum(addresses, length)
            + (source as u64)
            + (destination as u64)
            + ((length as u16) as u64),
    )
}

/// Writes the 8-octet UDP header into the front of `out` in one 64-bit
/// store, using `sum` for the Checksum field when `checksum` is `Computed`.
#[inline]
pub fn seal(
    source: u16,
    destination: u16,
    length: u16,
    checksum: Checksum,
    sum: &Internet,
    out: &mut [u8],
) {
    let field = match checksum {
        Checksum::Computed => transmitted(sum.value()),
        Checksum::Omitted => 0,
    };
    let word = (u64::from(source) << 48)
        + (u64::from(destination) << 32)
        + (u64::from(length) << 16)
        + u64::from(field);
    out[..HEADER_LEN].copy_from_slice(&word.to_be_bytes());
}

/// The checksum of the datagram `octets` between `addresses`.
///
/// It is the 16-bit one's complement of the one's complement sum of the
/// pseudo-header, the header and the data, padded at the end, with the
/// Checksum field taken as zero (RFC 768 Fields; RFC 9293 section 3.1).
///
/// `octets` holds at least the 8 octets of a header.
#[inline]
#[must_use]
pub fn computed(addresses: &Addresses, octets: &[u8]) -> u16 {
    let w0 = u64::from(u16::from_be_bytes([octets[0], octets[1]]));
    let w1 = u64::from(u16::from_be_bytes([octets[2], octets[3]]));
    let w2 = u64::from(u16::from_be_bytes([octets[4], octets[5]]));
    let mut sum = Internet::of_total(pseudo_sum(addresses, octets.len()) + w0 + w1 + w2);
    sum.run(&octets[HEADER_LEN..]);
    sum.value()
}

/// The Checksum field for a computed checksum.
///
/// "If the computed checksum is zero, it is transmitted as all ones" (RFC
/// 768 Fields; RFC 8200 section 8.1).
#[must_use]
pub const fn transmitted(computed: u16) -> u16 {
    if computed == 0 { 0xffff } else { computed }
}

/// Whether the datagram `octets` between `addresses` carries its checksum.
///
/// That is, its Checksum field is the one a sender places for it. A zero
/// field never is: it says no checksum was generated. `octets` holds at
/// least the 8 octets of a header.
#[inline]
#[must_use]
pub fn verify(addresses: &Addresses, octets: &[u8]) -> bool {
    let field = u16::from_be_bytes([octets[6], octets[7]]);
    if field == 0 {
        return false;
    }
    let sum = pseudo_sum(addresses, octets.len()) + u64::from(!internet(octets));
    Internet::of_total(sum).value() == 0
}

/// Writes a datagram's header in front of its data.
///
/// The datagram is from port `source` to port `destination` between
/// `addresses`. The header goes into the first 8 of `octets`, whose other
/// octets are its data. Length is the length of `octets`, and the Checksum
/// field is as `checksum` says (RFC 768 Format and Fields).
///
/// `false`, and nothing is written, when `octets` is shorter than a header
/// or longer than Length can say.
#[must_use]
pub fn write(
    addresses: &Addresses,
    source: u16,
    destination: u16,
    checksum: Checksum,
    octets: &mut [u8],
) -> bool {
    let length = octets.len();
    if length < HEADER_LEN {
        return false;
    }
    if LENGTH_MAX < length {
        return false;
    }
    let mut sum = begin(addresses, source, destination, length);
    if matches!(checksum, Checksum::Computed) {
        sum.run(&octets[HEADER_LEN..]);
    }
    seal(source, destination, length as u16, checksum, &sum, octets);
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_pz::IntoBytes;

    /// The IPv4 addresses of the tests.
    const V4: Addresses = Addresses::V4 {
        source: [192, 0, 2, 1],
        destination: [198, 51, 100, 7],
    };

    /// The IPv6 addresses of the tests.
    const V6: Addresses = Addresses::V6 {
        source: [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        destination: [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    };

    fn etherparse_checksum(addresses: &Addresses, header: Header, data: &[u8]) -> u16 {
        let theirs = etherparse::UdpHeader {
            source_port: header.source.get(),
            destination_port: header.destination.get(),
            length: header.length.get(),
            checksum: 0,
        };
        let sum = match addresses {
            Addresses::V4 {
                source,
                destination,
            } => theirs.calc_checksum_ipv4_raw(*source, *destination, data),
            Addresses::V6 {
                source,
                destination,
            } => theirs.calc_checksum_ipv6_raw(*source, *destination, data),
        };
        sum.unwrap_or(0)
    }

    #[test]
    fn written_datagrams_read_back_with_etherparse_checksums() {
        for addresses in [V4, V6] {
            for size in [0usize, 1, 2, 7, 64, 1471] {
                let mut octets = std::vec![0u8; HEADER_LEN + size];
                for (i, b) in octets[HEADER_LEN..].iter_mut().enumerate() {
                    *b = (i * 37 + 11) as u8;
                }
                assert!(write(&addresses, 5353, 53, Checksum::Computed, &mut octets));
                let found = read(&octets).ok();
                let Some(found) = found else {
                    panic!("a written datagram reads back");
                };
                assert_eq!(found.octets, &octets[..]);
                assert_eq!(found.data, &octets[HEADER_LEN..]);
                assert_eq!(usize::from(found.header.length.get()), octets.len());
                let theirs = etherparse_checksum(&addresses, found.header, found.data);
                assert_eq!(found.header.checksum.get(), theirs);
                assert!(verify(&addresses, found.octets));
                let flipped = HEADER_LEN.min(octets.len() - 1);
                octets[flipped] ^= 1;
                assert!(!verify(&addresses, &octets));
            }
        }
    }

    #[test]
    fn octets_past_length_are_not_the_datagram() {
        let mut octets = [9u8; 20];
        assert!(write(&V4, 1, 2, Checksum::Computed, &mut octets[..12]));
        let Ok(found) = read(&octets) else {
            panic!("the datagram reads");
        };
        assert_eq!(found.octets, &octets[..12]);
        assert_eq!(found.data, &[9; 4]);
        assert!(verify(&V4, found.octets));
    }

    #[test]
    fn refusals() {
        assert!(matches!(read(&[0; 7]), Err(Refusal::Short)));
        assert!(matches!(
            read(&Header::new(1, 2, 7, 0).as_bytes()),
            Err(Refusal::Length)
        ));
        let mut octets = std::vec::Vec::from(Header::new(1, 2, 9, 0).as_bytes());
        assert!(matches!(read(&octets), Err(Refusal::Exceeds)));
        octets.push(0);
        assert!(read(&octets).is_ok());
        assert!(!write(&V4, 1, 2, Checksum::Computed, &mut [0; 7]));
        assert!(!write(
            &V4,
            1,
            2,
            Checksum::Computed,
            &mut std::vec![0; LENGTH_MAX + 1]
        ));
    }

    #[test]
    fn an_omitted_checksum_is_zero_and_never_verifies() {
        let mut octets = [5u8; 13];
        assert!(write(&V6, 7, 8, Checksum::Omitted, &mut octets));
        assert_eq!(&octets[..HEADER_LEN], &[0, 7, 0, 8, 0, 13, 0, 0]);
        assert!(!verify(&V6, &octets));
    }

    #[test]
    fn a_computed_zero_goes_out_as_all_ones() {
        assert_eq!(transmitted(0), 0xffff);
        assert_eq!(transmitted(0x1234), 0x1234);
    }
}
