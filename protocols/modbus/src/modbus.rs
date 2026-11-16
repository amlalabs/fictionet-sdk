//! Modbus application messages and TCP framing, following the Modbus
//! Application Protocol and Messaging on TCP/IP specifications.

use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::{Borrowed, Seq, Span};
use fictionet_codec::{Fed, Flaw, Layout, layout};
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

/// An MBAP header followed by a borrowed application PDU.
pub type AduEmitter<'a> = Seq<<Header as Layout<'a>>::Emitter, PutBytes<'a>>;

/// Emit one ADU, deriving its Length from the PDU. The caller retains the
/// payload until the emitter finishes. Empty and oversized PDUs are refused.
pub fn encode_adu(transaction: u16, protocol: u16, unit: u8, pdu: &[u8]) -> Option<AduEmitter<'_>> {
    if pdu.is_empty() {
        return None;
    }
    if pdu.len() > MAX_PDU {
        return None;
    }
    let header = Header {
        transaction,
        protocol,
        length: (pdu.len() + 1) as u16,
        unit,
    };
    let head = match Header::emitter(&header, pdu) {
        Ok(head) => head,
        Err(_) => return None,
    };
    Some(Seq::new(head, PutBytes::new(pdu)))
}

layout! {
    /// Exception responses carry the response function byte with its high
    /// bit set, followed by the exception code. The messaging engine
    /// chooses the code from the actual service outcome.
    pub struct ExceptionPdu {
        function: u8 where { function >= 128, else Flaw::Tag },
        code: u8,
    }
}

/// The two bytes of an exception response.
pub type ExceptionEmitter = <ExceptionPdu as Layout<'static>>::Emitter;

/// Emit an exception PDU, including for a rejected request whose function
/// byte already had its high bit set. Invalid response function bytes are
/// refused; exception-code policy belongs to the engine.
pub fn encode_exception(function: u8, code: u8) -> Option<ExceptionEmitter> {
    let pdu = ExceptionPdu { function, code };
    match ExceptionPdu::emitter(&pdu, &[]) {
        Ok(emitter) => Some(emitter),
        Err(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};

    #[test]
    fn exceptions_preserve_every_response_byte_and_code() {
        for function in 0..=u8::MAX {
            for code in 0..=u8::MAX {
                let result = encode_exception(function, code);
                if function < 128 {
                    assert!(result.is_none());
                } else {
                    assert_eq!(emit_in(result.unwrap(), 1), [function, code]);
                }
            }
        }
    }

    #[test]
    fn adu_emission_uses_the_derived_length_and_borrows_the_pdu() {
        for length in [1, 2, 5, 252, 253] {
            let pdu = vec![42; length];
            for room in [1, 2, 7, 260] {
                let emitter = encode_adu(0x1501, 0x1234, 255, &pdu).unwrap();
                let wire = emit_in(emitter, room);
                assert_eq!(&wire[..4], &[0x15, 1, 0x12, 0x34]);
                assert_eq!(&wire[4..6], &((length + 1) as u16).to_be_bytes());
                assert_eq!(wire[6], 255);
                assert_eq!(&wire[7..], pdu.as_slice());
                assert!(matches!(frame(&wire), Frame::Adu { end, .. } if end == wire.len()));
            }
        }
        assert!(encode_adu(0, 0, 0, &[]).is_none());
        assert!(encode_adu(0, 0, 0, &[0; 254]).is_none());
    }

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
