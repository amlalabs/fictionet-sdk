//! One TCP option written, and the control bits of the header.
//!
//! The options are End of Option List, No Operation, Maximum Segment Size,
//! Window Scale, Timestamps and unknown options (RFC 9293 section 3.1,
//! RFC 7323, RFC 2018).
//!
//! Segments are read and written by [`crate::segment`]. The option emitter
//! derives lengths, and sends a Window Scale shift only up to fourteen.

use fictionet_codec::emit::Emit;
use fictionet_codec::emit::{PutArray, PutBytes};
use fictionet_codec::parse::{Seq, Span};

use crate::segment;

/// The most option bytes in a header.
pub const MAX_OPTIONS: usize = 40;

/// TCP control bits in the order specified by the header.
pub mod flags {
    /// Sender has finished sending data.
    pub const FIN: u8 = 0x01;
    /// Synchronizes sequence numbers when opening a connection.
    pub const SYN: u8 = 0x02;
    /// Resets the connection.
    pub const RST: u8 = 0x04;
    /// Requests prompt delivery of the data to the receiver.
    pub const PSH: u8 = 0x08;
    /// The acknowledgment number is valid.
    pub const ACK: u8 = 0x10;
    /// The urgent pointer is valid.
    pub const URG: u8 = 0x20;
    /// Echoes congestion notification or negotiates ECN.
    pub const ECE: u8 = 0x40;
    /// Signals a reduced congestion window or negotiates ECN.
    pub const CWR: u8 = 0x80;
}

/// Why an option has no encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A length is wrong for the option kind, or longer than the header's
    /// option area.
    Length,
    /// A value has no permitted encoding.
    Value,
    /// A span is outside the supplied bytes.
    Span,
}

/// An option, as `TcpOption::emitter` writes it. Unknown data is a codec
/// span into the bytes given to the emitter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpOption {
    /// Marks the end of options before any zero padding.
    End,
    /// One-byte padding option that can align later options.
    Nop,
    /// Maximum TCP payload the sender can receive, in bytes.
    MaximumSegmentSize(u16),
    /// Receive-window scaling shift as carried on the wire.
    WindowScale(u8),
    /// Timestamp value and echo carried by the segment.
    Timestamp {
        /// Timestamp supplied by the sender.
        value: u32,
        /// Echo of a received timestamp.
        echo: u32,
    },
    /// Option with an unrecognized kind.
    Other {
        /// Kind number from the wire.
        kind: u8,
        /// Span of the option's data after its kind and length.
        data: Span,
    },
}

impl TcpOption {
    /// Writes one option using any opaque data from `bytes`.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid kind or scale, an out-of-bounds data
    /// span, or an option longer than the header's option area.
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<OptionEncoder<'a>, Error> {
        Ok(match *self {
            Self::End => OptionEncoder::Single(PutArray::new([0])),
            Self::Nop => OptionEncoder::Single(PutArray::new([1])),
            Self::MaximumSegmentSize(value) => {
                let [a, b] = value.to_be_bytes();
                OptionEncoder::MaximumSegmentSize(PutArray::new([2, 4, a, b]))
            }
            Self::WindowScale(shift) => {
                if shift > 14 {
                    return Err(Error::Value);
                }
                OptionEncoder::WindowScale(PutArray::new([3, 3, shift]))
            }
            Self::Timestamp { value, echo } => {
                let [value0, value1, value2, value3] = value.to_be_bytes();
                let [echo0, echo1, echo2, echo3] = echo.to_be_bytes();
                OptionEncoder::Timestamp(PutArray::new([
                    8, 10, value0, value1, value2, value3, echo0, echo1, echo2, echo3,
                ]))
            }
            Self::Other { kind, data } => {
                if kind <= 3 {
                    return Err(Error::Value);
                }
                if kind == 8 {
                    return Err(Error::Value);
                }
                let data = data.of(bytes).ok_or(Error::Span)?;
                let length = data.len().checked_add(2).ok_or(Error::Length)?;
                if length > MAX_OPTIONS {
                    return Err(Error::Length);
                }
                // SACK-Permitted and SACK have a length rule (RFC 2018).
                if segment::wrong_length(kind, length) {
                    return Err(Error::Length);
                }
                // At most forty, so it fits a byte.
                let length = length as u8;
                OptionEncoder::Other(Seq::new(PutArray::new([kind, length]), PutBytes::new(data)))
            }
        })
    }
}

/// The emitter's alternatives have only fixed fields and borrowed data.
pub enum OptionEncoder<'a> {
    /// End of Option List or No Operation.
    Single(PutArray<1>),
    /// Maximum Segment Size option.
    MaximumSegmentSize(PutArray<4>),
    /// Window Scale option.
    WindowScale(PutArray<3>),
    /// Timestamps option.
    Timestamp(PutArray<10>),
    /// Kind and length followed by opaque option data.
    Other(Seq<PutArray<2>, PutBytes<'a>>),
}

impl Emit for OptionEncoder<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Single(e) => e.emit(out),
            Self::MaximumSegmentSize(e) => e.emit(out),
            Self::WindowScale(e) => e.emit(out),
            Self::Timestamp(e) => e.emit(out),
            Self::Other(e) => e.emit(out),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::emit_in;
    use crate::segment::{Summary, Timestamps, options};

    /// The octets `option`'s emitter writes, through a one-byte room.
    fn written(option: TcpOption, bytes: &[u8]) -> Result<std::vec::Vec<u8>, Error> {
        Ok(emit_in(option.emitter(bytes)?, 1))
    }

    #[test]
    fn options_are_written_as_rfc_9293_lays_them_out() -> Result<(), Error> {
        assert_eq!(written(TcpOption::End, &[])?, [0]);
        assert_eq!(written(TcpOption::Nop, &[])?, [1]);
        assert_eq!(
            written(TcpOption::MaximumSegmentSize(1460), &[])?,
            [2, 4, 5, 180]
        );
        assert_eq!(written(TcpOption::WindowScale(14), &[])?, [3, 3, 14]);
        assert_eq!(
            written(
                TcpOption::Timestamp {
                    value: u32::MAX,
                    echo: 123
                },
                &[]
            )?,
            [8, 10, 255, 255, 255, 255, 0, 0, 0, 123]
        );
        assert_eq!(
            written(
                TcpOption::Other {
                    kind: 254,
                    data: Span { start: 2, end: 6 },
                },
                &[9, 9, 1, 2, 3, 4]
            )?,
            [254, 6, 1, 2, 3, 4]
        );
        Ok(())
    }

    #[test]
    fn the_segment_decoder_reads_what_the_emitter_writes() -> Result<(), Error> {
        let mut area = std::vec::Vec::new();
        area.extend(written(TcpOption::MaximumSegmentSize(536), &[])?);
        area.extend(written(TcpOption::WindowScale(7), &[])?);
        area.extend(written(TcpOption::Nop, &[])?);
        area.extend(written(TcpOption::Nop, &[])?);
        area.extend(written(TcpOption::Timestamp { value: 5, echo: 6 }, &[])?);
        let summary: Summary = options(&area).map_err(|_| Error::Value)?;
        assert_eq!(summary.mss, Some(536));
        assert_eq!(summary.window_scale, Some(7));
        assert_eq!(summary.timestamps, Some(Timestamps { value: 5, echo: 6 }));
        Ok(())
    }

    #[test]
    fn kinds_with_a_variant_and_large_shifts_are_refused() {
        assert!(TcpOption::WindowScale(15).emitter(&[]).is_err());
        for kind in [0, 1, 2, 3, 8] {
            let other = TcpOption::Other {
                kind,
                data: Span::EMPTY,
            };
            assert!(other.emitter(&[]).is_err());
        }
        let long = TcpOption::Other {
            kind: 254,
            data: Span { start: 0, end: 39 },
        };
        assert!(long.emitter(&[0; 39]).is_err());
        let outside = TcpOption::Other {
            kind: 254,
            data: Span { start: 0, end: 4 },
        };
        assert!(outside.emitter(&[0; 3]).is_err());
    }

    #[test]
    fn sack_permitted_and_sack_are_sent_only_with_their_lengths() {
        // RFC 2018: SACK-Permitted is two octets, SACK eight per block and two.
        let permitted = |end| TcpOption::Other {
            kind: 4,
            data: Span { start: 0, end },
        };
        let sack = |end| TcpOption::Other {
            kind: 5,
            data: Span { start: 0, end },
        };
        let data = [7; 32];
        assert!(permitted(0).emitter(&data).is_ok());
        assert!(permitted(1).emitter(&data).is_err());
        for blocks in 1..=4 {
            assert!(sack(8 * blocks).emitter(&data).is_ok());
        }
        for end in [0, 1, 7, 9, 15, 17] {
            assert!(sack(end).emitter(&data).is_err());
        }
    }
}
