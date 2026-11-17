//! RFC 826 packets for arbitrary hardware and protocol address spaces.
//! Decoding preserves the operation and returns address spans, excluding
//! Ethernet padding. Encoding borrows the addresses and checks their lengths.

use fictionet_codec::emit::{Emit, PutBytes};
use fictionet_codec::layout;
use fictionet_codec::parse::{Borrowed, Seq, Span};
use fictionet_codec::{Fed, Layout};
use fictionet_core::{Piece, SM, Source, Time};

layout! {
    /// RFC 826's fixed fields, independent of address family and operation.
    pub struct Header {
        hardware: u16 be,
        protocol: u16 be,
        hardware_len: u8,
        protocol_len: u8,
        operation: u16 be,
    }
}

/// Address positions in the input frame's client data. Padding after the
/// target protocol address is excluded.
#[derive(Debug)]
pub struct Decoded {
    pub header: Header,
    pub sender_hardware: Span,
    pub sender_protocol: Span,
    pub target_hardware: Span,
    pub target_protocol: Span,
}

/// RFC 826 has one wire rejection: not enough bytes for the given lengths.
#[derive(Debug)]
pub enum Error {
    Truncated,
}

/// Read the fixed fields using the shared layout driver.
fn header(bytes: &[u8]) -> Result<Header, Error> {
    if bytes.len() < 8 {
        return Err(Error::Truncated);
    }
    let mut parser = Header::parser();
    parser.step(Time(0), &mut Piece::new(Borrowed(bytes)));
    match parser.next() {
        Some(Ok(Fed::Last(found))) => Ok(found),
        Some(Ok(Fed::More(_))) => Err(Error::Truncated),
        Some(Err(_)) => Err(Error::Truncated),
        None => Err(Error::Truncated),
    }
}

/// Decode every hardware and protocol type and preserve the operation.
/// The addresses stay in the caller's input, with no scan or allocation.
pub fn decode(bytes: &[u8]) -> Result<Decoded, Error> {
    let found = header(bytes)?;
    let hardware = found.hardware_len as usize;
    let protocol = found.protocol_len as usize;
    let sender_protocol = 8 + hardware;
    let target_hardware = sender_protocol + protocol;
    let target_protocol = target_hardware + hardware;
    let end = target_protocol + protocol;
    if bytes.len() < end {
        return Err(Error::Truncated);
    }
    Ok(Decoded {
        header: found,
        sender_hardware: Span {
            start: 8,
            end: sender_protocol,
        },
        sender_protocol: Span {
            start: sender_protocol,
            end: target_hardware,
        },
        target_hardware: Span {
            start: target_hardware,
            end: target_protocol,
        },
        target_protocol: Span {
            start: target_protocol,
            end,
        },
    })
}

/// A packet to send. The four addresses can come from separate buffers;
/// the two address lengths are checked before an emitter is returned.
pub struct Request<'a> {
    pub hardware: u16,
    pub protocol: u16,
    pub operation: u16,
    pub sender_hardware: &'a [u8],
    pub sender_protocol: &'a [u8],
    pub target_hardware: &'a [u8],
    pub target_protocol: &'a [u8],
}

/// Encode exactly the fixed fields and addresses, without Ethernet padding.
/// An invalid address length is refused before any bytes are written.
pub fn encode<'a>(request: &Request<'a>) -> Option<impl Emit + 'a> {
    if request.sender_hardware.len() != request.target_hardware.len() {
        return None;
    }
    if request.sender_protocol.len() != request.target_protocol.len() {
        return None;
    }
    if request.sender_hardware.len() >= 256 {
        return None;
    }
    if request.sender_protocol.len() >= 256 {
        return None;
    }
    let fixed = Header {
        hardware: request.hardware,
        protocol: request.protocol,
        hardware_len: request.sender_hardware.len() as u8,
        protocol_len: request.sender_protocol.len() as u8,
        operation: request.operation,
    };
    let emitter = match Header::emitter(&fixed, &[]) {
        Ok(emitter) => emitter,
        Err(_) => return None,
    };
    Some(Seq::new(
        emitter,
        Seq::new(
            PutBytes::new(request.sender_hardware),
            Seq::new(
                PutBytes::new(request.sender_protocol),
                Seq::new(
                    PutBytes::new(request.target_hardware),
                    PutBytes::new(request.target_protocol),
                ),
            ),
        ),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::emit_in;

    #[test]
    fn generic_addresses_and_operations_preserve_exact_fields() {
        let hardware = [17; 255];
        let protocol = [23; 255];
        for hln in [0, 1, 6, 255] {
            for pln in [0, 1, 4, 255] {
                for operation in [0, 1, 2, 3, u16::MAX] {
                    let request = Request {
                        hardware: 0x1234,
                        protocol: 0xabcd,
                        operation,
                        sender_hardware: &hardware[..hln],
                        sender_protocol: &protocol[..pln],
                        target_hardware: &hardware[..hln],
                        target_protocol: &protocol[..pln],
                    };
                    let emitter = encode(&request).expect("valid address lengths");
                    let mut bytes = emit_in(emitter, 1);
                    assert_eq!(bytes.len(), 8 + 2 * hln + 2 * pln);
                    for cut in 0..bytes.len() {
                        assert!(matches!(decode(&bytes[..cut]), Err(Error::Truncated)));
                    }
                    bytes.extend([0; 18]);
                    let found = decode(&bytes).expect("complete packet");
                    assert_eq!(found.header.hardware, request.hardware);
                    assert_eq!(found.header.protocol, request.protocol);
                    assert_eq!(found.header.operation, operation);
                    assert_eq!(
                        found.sender_hardware.of(&bytes),
                        Some(request.sender_hardware)
                    );
                    assert_eq!(
                        found.sender_protocol.of(&bytes),
                        Some(request.sender_protocol)
                    );
                    assert_eq!(
                        found.target_hardware.of(&bytes),
                        Some(request.target_hardware)
                    );
                    assert_eq!(
                        found.target_protocol.of(&bytes),
                        Some(request.target_protocol)
                    );
                    assert_eq!(found.target_protocol.end, bytes.len() - 18);
                }
            }
        }
    }

    #[test]
    fn generic_encoding_refuses_mismatched_or_unrepresentable_lengths() {
        let bytes = [0; 256];
        let mut request = Request {
            hardware: 1,
            protocol: 0x800,
            operation: 1,
            sender_hardware: &bytes[..6],
            sender_protocol: &bytes[..4],
            target_hardware: &bytes[..5],
            target_protocol: &bytes[..4],
        };
        assert!(encode(&request).is_none());
        request.target_hardware = request.sender_hardware;
        request.target_protocol = &bytes[..3];
        assert!(encode(&request).is_none());
        request.target_protocol = request.sender_protocol;
        request.sender_hardware = &bytes;
        request.target_hardware = &bytes;
        assert!(encode(&request).is_none());
        request.sender_hardware = &bytes[..6];
        request.target_hardware = &bytes[..6];
        request.sender_protocol = &bytes;
        request.target_protocol = &bytes;
        assert!(encode(&request).is_none());
    }

    #[test]
    fn requests_replies_probes_and_announcements_preserve_their_fields() {
        for operation in [1, 2, 3] {
            for sender_ip in [[0; 4], [192, 0, 2, 1]] {
                let packet = Request {
                    hardware: 1,
                    protocol: 0x0800,
                    operation,
                    sender_hardware: &[2; 6],
                    sender_protocol: &sender_ip,
                    target_hardware: &[255; 6],
                    target_protocol: &[192, 0, 2, 1],
                };
                let bytes = emit_in(encode(&packet).expect("valid packet"), 1);
                assert_eq!(bytes.len(), 28);
                let theirs =
                    etherparse::ArpPacketSlice::from_slice(&bytes).expect("RFC 826 packet");
                assert_eq!(theirs.operation().0, operation);
                for cut in 0..bytes.len() {
                    assert!(matches!(decode(&bytes[..cut]), Err(Error::Truncated)));
                }
                let mut padded = bytes;
                padded.extend([0; 16]);
                let found = decode(&padded).expect("padding is excluded");
                assert_eq!(found.header.operation, operation);
                assert_eq!(
                    found.sender_hardware.of(&padded),
                    Some(packet.sender_hardware)
                );
                assert_eq!(
                    found.sender_protocol.of(&padded),
                    Some(packet.sender_protocol)
                );
                assert_eq!(
                    found.target_hardware.of(&padded),
                    Some(packet.target_hardware)
                );
                assert_eq!(
                    found.target_protocol.of(&padded),
                    Some(packet.target_protocol)
                );
                assert_eq!(found.target_protocol.end, 28);
            }
        }
    }
}
