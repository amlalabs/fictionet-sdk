//! Modbus application messages and TCP framing, following the Modbus
//! Application Protocol and Messaging on TCP/IP specifications.

use fictionet_codec::parse::{Borrowed, Span};
use fictionet_codec::{Fed, Layout, layout};
use fictionet_core::{Piece, SM, Source, Time};

/// The mandatory Modbus TCP service port.
pub const PORT: u16 = 502;
/// Maximum application PDU length, including its function code.
pub const MAX_PDU: usize = 253;
/// The MBAP header includes the unit identifier.
pub const HEADER_LEN: usize = 7;

layout! {
    /// The MBAP fields, in wire order. Framing preserves the protocol
    /// identifier; the messaging engine decides whether to accept it.
    pub struct Header {
        transaction: u16 be,
        protocol: u16 be,
        length: u16 be,
        unit: u8,
    }
}

/// What is at the head of a TCP receive buffer. Payload bytes stay with
/// their owner; a complete frame gives their range and the first unread byte.
#[derive(Clone, Copy, Debug)]
pub enum Frame {
    NeedMore,
    LengthTooSmall(u16),
    LengthTooLarge(u16),
    Adu {
        header: Header,
        pdu: Span,
        end: usize,
    },
}

/// Read one frame, leaving any following ADUs outside the returned span.
/// An impossible length is refused as soon as the seven header bytes exist.
/// A nonzero protocol identifier does not change the stream boundary.
pub fn frame(bytes: &[u8]) -> Frame {
    if bytes.len() < HEADER_LEN {
        return Frame::NeedMore;
    }
    let mut parser = Header::parser();
    let mut input = Piece::new(Borrowed(bytes));
    parser.step(Time(0), &mut input);
    match parser.next() {
        Some(Ok(Fed::Last(header))) => frame_header(header, bytes.len()),
        _ => Frame::NeedMore,
    }
}

/// Finish framing from a complete MBAP header and the receive buffer size.
fn frame_header(header: Header, available: usize) -> Frame {
    if header.length < 2 {
        return Frame::LengthTooSmall(header.length);
    }
    if header.length > 254 {
        return Frame::LengthTooLarge(header.length);
    }
    let end = 6 + header.length as usize;
    if available < end {
        return Frame::NeedMore;
    }
    Frame::Adu {
        header,
        pdu: Span {
            start: HEADER_LEN,
            end,
        },
        end,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};

    #[test]
    fn mbap_fields_round_trip_at_every_cut() {
        for transaction in [0, 0x1501, u16::MAX] {
            for protocol in [0, 1, u16::MAX] {
                for length in [0, 1, 2, 254, 255, u16::MAX] {
                    let header = Header {
                        transaction,
                        protocol,
                        length,
                        unit: 255,
                    };
                    let bytes = emit_in(Header::emitter(&header, &[]).unwrap(), 1);
                    assert_eq!(bytes.len(), HEADER_LEN);
                    assert!(
                        same_however_cut(Header::parser, &bytes)
                            .unwrap()
                            .into_iter()
                            .all(|fed| fed.found() == header)
                    );
                }
            }
        }
    }

    #[test]
    fn framing_preserves_protocol_and_leaves_following_bytes() {
        let bytes = [0x15, 1, 0x12, 0x34, 0, 6, 255, 3, 0, 4, 0, 1, 42, 43];
        for cut in 0..12 {
            assert!(matches!(frame(&bytes[..cut]), Frame::NeedMore));
        }
        let Frame::Adu { header, pdu, end } = frame(&bytes) else {
            panic!("a complete ADU must be framed");
        };
        assert_eq!(header.transaction, 0x1501);
        assert_eq!(header.protocol, 0x1234);
        assert_eq!(header.unit, 255);
        assert_eq!(pdu.of(&bytes), Some(&bytes[7..12]));
        assert_eq!(&bytes[end..], &[42, 43]);
    }

    #[test]
    fn every_length_obeys_the_wire_boundary() {
        for length in 0..=u16::MAX {
            let [hi, lo] = length.to_be_bytes();
            let mut bytes = [0; 261];
            bytes[4] = hi;
            bytes[5] = lo;
            for cut in 0..7 {
                assert!(matches!(frame(&bytes[..cut]), Frame::NeedMore));
            }
            match length {
                0..=1 => assert!(matches!(frame(&bytes), Frame::LengthTooSmall(n) if n == length)),
                2..=254 => {
                    let end = 6 + usize::from(length);
                    assert!(matches!(frame(&bytes[..end - 1]), Frame::NeedMore));
                    assert!(matches!(frame(&bytes[..end]), Frame::Adu { end: n, .. } if n == end));
                }
                _ => assert!(matches!(frame(&bytes), Frame::LengthTooLarge(n) if n == length)),
            }
        }
    }
}
