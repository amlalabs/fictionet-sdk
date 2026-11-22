//! UDP headers after RFC 768. The checksum over the pseudo-header and the
//! data is in `crate::datagram`.
use fictionet_pz::network_endian::U16;
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// The header takes 8 octets (RFC 768 Format).
pub const HEADER_LEN: usize = 8;

/// Failure to read a UDP header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer than 8 octets: no whole header (RFC 768 Format).
    Short,
    /// Length is below 8: "the minimum value of the length is eight"
    /// (RFC 768 Fields).
    Length,
}

/// The four 16-bit fields of the header, in network order (RFC 768
/// Format). Length counts the header and the data.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Short)]
pub struct Header {
    /// Sending port. Zero indicates that a source port was omitted.
    pub source: U16,
    /// Receiving port.
    pub destination: U16,
    /// Octet length of the header and data.
    #[pz(check(>= 8, else Error::Length))]
    pub length: U16,
    /// Checksum carried by the datagram.
    pub checksum: U16,
}

impl Header {
    /// The header of the four fields.
    #[inline]
    #[must_use]
    pub const fn new(source: u16, destination: u16, length: u16, checksum: u16) -> Self {
        Self {
            source: U16::new(source),
            destination: U16::new(destination),
            length: U16::new(length),
            checksum: U16::new(checksum),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fields_round_trip_leaving_the_data() -> Result<(), Error> {
        for length in [8, 9, 4096, u16::MAX] {
            for checksum in [0, 17, u16::MAX] {
                let header = Header::new(53, u16::MAX, length, checksum);
                let bytes = header.as_bytes();
                let theirs =
                    etherparse::UdpHeaderSlice::from_slice(&bytes).map_err(|_| Error::Short)?;
                assert_eq!(theirs.length(), length);
                assert_eq!(theirs.source_port(), 53);
                assert_eq!(theirs.destination_port(), u16::MAX);
                assert_eq!(theirs.checksum(), checksum);
                let mut joined = std::vec::Vec::from(bytes);
                joined.extend([42; 9]);
                let (found, rest) = Header::parse(&joined)?;
                assert_eq!(found, header);
                assert_eq!(rest, &[42; 9]);
                for cut in 0..bytes.len() {
                    assert_eq!(Header::parse(&bytes[..cut]), Err(Error::Short));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn a_length_below_eight_is_refused() {
        for length in 0u16..8 {
            let [hi, lo] = length.to_be_bytes();
            assert_eq!(
                Header::parse(&[0, 0, 0, 0, hi, lo, 0, 0]),
                Err(Error::Length)
            );
            assert_eq!(Header::new(0, 0, length, 0).validate(), Err(Error::Length));
        }
    }
}
