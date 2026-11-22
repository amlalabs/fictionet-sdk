//! Whole Ethernet frames without FCS, after IEEE 802.3 clause 3 and
//! IEEE 802.1Q clause 9. Receive uses the envelope capacity. Addresses,
//! tags and client data are preserved; length frames exclude padding.

use fictionet_codec::emit::{Emit, PutArray, PutBytes};
use fictionet_codec::parse::{Seq, Span};
use fictionet_pz::network_endian::U16;
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// Raw MAC fields. Reception retains every source address.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Header {
    pub destination: [u8; 6],
    pub source: [u8; 6],
    pub length_type: U16,
}

/// Fields after the outer C-tag identifier. Control holds PCP, DEI, VID.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Tag {
    pub control: U16,
    pub length_type: U16,
}

#[derive(Debug)]
pub enum Error {
    TooShort,
    TooLong,
    UndefinedLengthType,
    LengthMismatch,
    ReservedVid,
}

/// Positions in the caller's frame. Typed data includes padding.
#[derive(Debug)]
pub enum Payload {
    Typed(u16, Span),
    Llc(Span),
}

#[derive(Debug)]
pub struct Frame {
    pub destination: [u8; 6],
    pub source: [u8; 6],
    pub tag: Option<u16>,
    pub payload: Payload,
}

fn header(bytes: &[u8]) -> Result<Header, Error> {
    match Header::read_from_prefix(bytes) {
        Ok((found, _)) => Ok(found),
        Err(_) => Err(Error::TooShort),
    }
}

fn tag(bytes: &[u8]) -> Result<Tag, Error> {
    match Tag::read_from_prefix(bytes) {
        Ok((found, _)) => Ok(found),
        Err(_) => Err(Error::TooShort),
    }
}

/// The two permitted pads cover direct padding and insertion of a C-tag.
fn payload(length_type: u16, tagged: bool, available: usize) -> Result<Payload, Error> {
    if available < 60 {
        return Err(Error::TooShort);
    }
    let start = if tagged { 18 } else { 14 };
    if length_type <= 1500 {
        let length = length_type as usize;
        let end = start + length;
        if available < end {
            return Err(Error::LengthMismatch);
        }
        if end < available {
            let minimum_pad = (end < 60) & (available == 60);
            let inserted_pad = tagged & (end < 64) & (available == 64);
            if !(minimum_pad | inserted_pad) {
                return Err(Error::LengthMismatch);
            }
        }
        return Ok(Payload::Llc(Span { start, end }));
    }
    if length_type < 1536 {
        return Err(Error::UndefinedLengthType);
    }
    Ok(Payload::Typed(
        length_type,
        Span {
            start,
            end: available,
        },
    ))
}

/// Decode at the envelope capacity, 1996 octets without FCS. Inner tags
/// remain opaque client data.
pub fn decode(bytes: &[u8]) -> Result<Frame, Error> {
    if bytes.len() < 60 {
        return Err(Error::TooShort);
    }
    if bytes.len() > 1996 {
        return Err(Error::TooLong);
    }
    let fixed = header(bytes)?;
    if fixed.length_type.get() == 0x8100 {
        let extra = tag(&bytes[14..])?;
        let control = extra.control.get();
        if control & 0x0fff == 0x0fff {
            return Err(Error::ReservedVid);
        }
        return Ok(Frame {
            destination: fixed.destination,
            source: fixed.source,
            tag: Some(control),
            payload: payload(extra.length_type.get(), true, bytes.len())?,
        });
    }
    Ok(Frame {
        destination: fixed.destination,
        source: fixed.source,
        tag: None,
        payload: payload(fixed.length_type.get(), false, bytes.len())?,
    })
}

pub enum Client {
    Typed(u16),
    Llc,
}

pub struct Request<'a> {
    pub destination: [u8; 6],
    pub source: [u8; 6],
    pub tag: Option<u16>,
    pub body: Client,
    pub data: &'a [u8],
}

type Data<'a> = Seq<PutBytes<'a>, PutBytes<'a>>;

/// The fixed headers' octets followed by borrowed client data and zero
/// padding.
pub enum FrameEmitter<'a> {
    Plain(Seq<PutArray<14>, Data<'a>>),
    Tagged(Seq<PutArray<14>, Seq<PutArray<4>, Data<'a>>>),
}

impl Emit for FrameEmitter<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Plain(emitter) => emitter.emit(out),
            Self::Tagged(emitter) => emitter.emit(out),
        }
    }
}

const PAD: [u8; 46] = [0; 46];

struct Encoding {
    header: Header,
    tag: Option<Tag>,
    padding: usize,
}

fn frame_width(control: Option<u16>) -> Option<usize> {
    match control {
        Some(control) => {
            if control & 0x0fff == 0x0fff {
                return None;
            }
            Some(18)
        }
        None => Some(14),
    }
}

fn client_type(client: &Client, tagged: bool, length: usize) -> Option<u16> {
    match client {
        Client::Typed(kind) => {
            if *kind < 1536 {
                return None;
            }
            if !tagged {
                if *kind == 0x8100 {
                    return None;
                }
            }
            Some(*kind)
        }
        Client::Llc => {
            if length > 1500 {
                return None;
            }
            Some(length as u16)
        }
    }
}

fn minimum_padding(frame_end: usize) -> usize {
    if frame_end < 60 { 60 - frame_end } else { 0 }
}

fn outer_type(tagged: bool, length_type: u16) -> u16 {
    if tagged { 0x8100 } else { length_type }
}

/// Validate the request and choose its fixed fields and minimum padding.
fn prepare(request: &Request<'_>) -> Option<Encoding> {
    if request.source[0] & 1 != 0 {
        return None;
    }
    let start = match frame_width(request.tag) {
        Some(start) => start,
        None => return None,
    };
    let tagged = start == 18;
    let bytes = request.data;
    let length_type = match client_type(&request.body, tagged, bytes.len()) {
        Some(length_type) => length_type,
        None => return None,
    };
    if bytes.len() > 1996 - start {
        return None;
    }
    let end = start + bytes.len();
    let padding = minimum_padding(end);
    let outer = outer_type(tagged, length_type);
    let fixed = Header {
        destination: request.destination,
        source: request.source,
        length_type: U16::new(outer),
    };
    let tag = match request.tag {
        Some(control) => Some(Tag {
            control: U16::new(control),
            length_type: U16::new(length_type),
        }),
        None => None,
    };
    Some(Encoding {
        header: fixed,
        tag,
        padding,
    })
}

/// Refuse invalid requests before writing; pad short frames to 60 octets.
pub fn encode<'a>(request: &Request<'a>) -> Option<FrameEmitter<'a>> {
    let prepared = match prepare(request) {
        Some(prepared) => prepared,
        None => return None,
    };
    let tail = Seq::new(
        PutBytes::new(request.data),
        PutBytes::new(&PAD[..prepared.padding]),
    );
    let first = PutArray::new(prepared.header.pz_write());
    match prepared.tag {
        Some(extra) => {
            let second = PutArray::new(extra.pz_write());
            Some(FrameEmitter::Tagged(Seq::new(
                first,
                Seq::new(second, tail),
            )))
        }
        None => Some(FrameEmitter::Plain(Seq::new(first, tail))),
    }
}

/// Errors when decoding an Ethernet frame that carries its 4-octet FCS.
#[derive(Debug)]
pub enum FcsError {
    /// A frame framing or length error (IEEE 802.3 / 802.1Q).
    Frame(Error),
    /// The 4-octet Frame Check Sequence does not match the CRC-32 (IEEE 802.3 clause 3.2.9).
    BadFcs,
}

/// Reflected IEEE 802.3 CRC-32 generator polynomial (bits reversed from `0x04C11DB7`).
const CRC32_POLY: u32 = 0xedb8_8320;

/// Updates a running inverted IEEE 802.3 CRC-32 state with `bytes`
/// (IEEE 802.3 clause 3.2.9, LSB-first octet transmission order).
#[must_use]
pub fn fcs_update(mut crc: u32, bytes: &[u8]) -> u32 {
    let mut i = 0;
    while i < bytes.len() {
        crc ^= bytes[i] as u32;
        let mut bit = 0;
        while bit < 8 {
            let low = crc & 1;
            crc >>= 1;
            if low != 0 {
                crc ^= CRC32_POLY;
            }
            bit += 1;
        }
        i += 1;
    }
    crc
}

/// The four IEEE 802.3 clause 3.2.9 Frame Check Sequence octets for `bytes`
/// (destination address through the end of the pad), in wire transmission order.
#[must_use]
pub fn fcs(bytes: &[u8]) -> [u8; 4] {
    let final_crc = fcs_update(0xffff_ffff, bytes) ^ 0xffff_ffff;
    final_crc.to_le_bytes()
}

/// Decodes a whole Ethernet frame ending with its 4-octet FCS, at the envelope
/// capacity (1996 octets without FCS, 2000 with FCS; IEEE 802.3 clauses 3.2.7,
/// 3.2.9, 4.2.4.2.1, and 4.2.9).
pub fn decode_with_fcs(bytes: &[u8]) -> Result<Frame, FcsError> {
    if bytes.len() < 64 {
        return Err(FcsError::Frame(Error::TooShort));
    }
    let body_len = bytes.len() - 4;
    if body_len > 1996 {
        return Err(FcsError::Frame(Error::TooLong));
    }
    let body = &bytes[..body_len];
    let expected = fcs(body);
    if (bytes[body_len] != expected[0])
        | (bytes[body_len + 1] != expected[1])
        | (bytes[body_len + 2] != expected[2])
        | (bytes[body_len + 3] != expected[3])
    {
        return Err(FcsError::BadFcs);
    }
    match decode(body) {
        Ok(frame) => Ok(frame),
        Err(e) => Err(FcsError::Frame(e)),
    }
}

/// An Ethernet frame emitter followed by its 4-octet IEEE 802.3 FCS.
pub struct FcsFrameEmitter<'a>(Seq<FrameEmitter<'a>, PutArray<4>>);

impl Emit for FcsFrameEmitter<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        self.0.emit(out)
    }
}

/// Refuse invalid requests before writing; pad short frames to 60 octets and
/// append the 4-octet IEEE 802.3 CRC-32 FCS (64 octets minimum).
pub fn encode_with_fcs<'a>(request: &Request<'a>) -> Option<FcsFrameEmitter<'a>> {
    let prepared = match prepare(request) {
        Some(prepared) => prepared,
        None => return None,
    };
    let hdr_bytes = prepared.header.pz_write();
    let mut crc = fcs_update(0xffff_ffff, &hdr_bytes);
    let pad_slice = &PAD[..prepared.padding];
    let tail = Seq::new(PutBytes::new(request.data), PutBytes::new(pad_slice));
    let first = PutArray::new(hdr_bytes);
    let frame_emitter = match prepared.tag {
        Some(extra) => {
            let tag_bytes = extra.pz_write();
            crc = fcs_update(crc, &tag_bytes);
            let second = PutArray::new(tag_bytes);
            FrameEmitter::Tagged(Seq::new(first, Seq::new(second, tail)))
        }
        None => FrameEmitter::Plain(Seq::new(first, tail)),
    };
    crc = fcs_update(crc, request.data);
    crc = fcs_update(crc, pad_slice);
    let fcs_bytes = (crc ^ 0xffff_ffff).to_le_bytes();
    Some(FcsFrameEmitter(Seq::new(
        frame_emitter,
        PutArray::new(fcs_bytes),
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::emit_in;

    #[test]
    fn fcs_matches_ieee_802_3_vectors_and_round_trips() {
        assert_eq!(fcs(b"123456789"), [0x26, 0x39, 0xf4, 0xcb]);
        assert_eq!(fcs(&[0u8; 60]), [0x08, 0x89, 0x12, 0x04]);
        let req = Request {
            destination: [0xff; 6],
            source: [2, 0, 0, 0, 0, 1],
            tag: None,
            body: Client::Typed(0x0800),
            data: &[0x45; 20],
        };
        let wire = emit_in(encode_with_fcs(&req).unwrap(), 1);
        assert_eq!(wire.len(), 64);
        assert_eq!(&wire[60..64], &fcs(&wire[..60]));
        let decoded = decode_with_fcs(&wire).unwrap();
        assert_eq!(decoded.destination, req.destination);
        assert_eq!(decoded.source, req.source);
        let mut bad = wire.clone();
        bad[63] ^= 1;
        assert!(matches!(decode_with_fcs(&bad), Err(FcsError::BadFcs)));
        assert!(matches!(
            decode_with_fcs(&wire[..63]),
            Err(FcsError::Frame(Error::TooShort))
        ));
    }

    #[test]
    fn raw_headers_preserve_every_source_and_length_type() {
        for length_type in [0, 1500, 1501, 1535, 1536, 0x8100, u16::MAX] {
            for source in [[1; 6], [2; 6], [255; 6]] {
                let fixed = Header {
                    destination: [255; 6],
                    source,
                    length_type: U16::new(length_type),
                };
                let bytes = fixed.pz_write();
                assert_eq!(bytes[12..14], length_type.to_be_bytes());
                assert_eq!(header(&bytes).unwrap(), fixed);
                for cut in 0..bytes.len() {
                    assert!(matches!(header(&bytes[..cut]), Err(Error::TooShort)));
                }
            }
        }
        for control in [0, 4094, 4095, u16::MAX] {
            let extra = Tag {
                control: U16::new(control),
                length_type: U16::new(0x86dd),
            };
            let bytes = extra.pz_write();
            assert_eq!(bytes[..2], control.to_be_bytes());
            assert_eq!(tag(&bytes).unwrap(), extra);
            for cut in 0..bytes.len() {
                assert!(matches!(tag(&bytes[..cut]), Err(Error::TooShort)));
            }
        }
    }

    fn client_span(frame: Frame) -> Span {
        match frame.payload {
            Payload::Typed(_, span) | Payload::Llc(span) => span,
        }
    }

    #[test]
    fn whole_frames_preserve_fields_and_have_exact_client_or_pad_lengths() {
        let bytes = [17; 1997];
        for control in [None, Some(0), Some(0xfffe)] {
            let start = if control.is_some() { 18 } else { 14 };
            for size in [0, 1, 41, 42, 45, 46, 47, 1500, 1996 - start] {
                for typed in [false, true] {
                    let body = if typed {
                        Client::Typed(0x86dd)
                    } else {
                        Client::Llc
                    };
                    let request = Request {
                        destination: [255; 6],
                        source: [2; 6],
                        tag: control,
                        body,
                        data: &bytes[..size],
                    };
                    if !typed && size > 1500 {
                        assert!(encode(&request).is_none());
                        continue;
                    }
                    let encoded = emit_in(encode(&request).unwrap(), 1);
                    assert_eq!(encoded.len(), 60.max(start + size));
                    let frame = decode(&encoded).unwrap();
                    assert_eq!(frame.destination, request.destination);
                    assert_eq!(frame.source, request.source);
                    assert_eq!(frame.tag, control);
                    let span = client_span(frame);
                    assert_eq!(span.start, start);
                    assert_eq!(&encoded[span.start..span.start + size], &bytes[..size]);
                    assert_eq!(span.end, if typed { encoded.len() } else { start + size });
                    assert!(encoded[start + size..].iter().all(|&byte| byte == 0));
                    for cut in 0..60 {
                        assert!(matches!(decode(&encoded[..cut]), Err(Error::TooShort)));
                    }
                    let mut group = encoded;
                    group[6] = 1;
                    assert!(decode(&group).is_ok());
                }
            }
        }
    }

    #[test]
    fn receive_checks_lengths_capacity_and_both_tagged_padding_rules() {
        let mut bytes = vec![0; 60];
        bytes[12..14].copy_from_slice(&46u16.to_be_bytes());
        assert_eq!(client_span(decode(&bytes).unwrap()).end, 60);
        bytes[13] = 47;
        assert!(matches!(decode(&bytes), Err(Error::LengthMismatch)));
        bytes[13] = 0;
        bytes.push(0);
        assert!(matches!(decode(&bytes), Err(Error::LengthMismatch)));
        bytes.resize(64, 0);
        bytes[12..18].copy_from_slice(&[0x81, 0, 0, 0, 0, 0]);
        assert_eq!(client_span(decode(&bytes).unwrap()).end, 18);
        bytes.truncate(60);
        assert!(decode(&bytes).is_ok());
        bytes[14..16].copy_from_slice(&4095u16.to_be_bytes());
        assert!(matches!(decode(&bytes), Err(Error::ReservedVid)));
        bytes[12..14].copy_from_slice(&1501u16.to_be_bytes());
        assert!(matches!(decode(&bytes), Err(Error::UndefinedLengthType)));
        bytes.resize(1997, 0);
        assert!(matches!(decode(&bytes), Err(Error::TooLong)));
    }

    #[test]
    fn send_refuses_each_unencodable_request() {
        let bytes = [0; 1997];
        let mut request = Request {
            destination: [0; 6],
            source: [1; 6],
            tag: None,
            body: Client::Llc,
            data: &[],
        };
        assert!(encode(&request).is_none());
        request.source = [2; 6];
        request.tag = Some(4095);
        assert!(encode(&request).is_none());
        request.tag = None;
        for kind in [0, 1500, 1501, 1535, 0x8100] {
            request.body = Client::Typed(kind);
            assert!(encode(&request).is_none());
        }
        request.body = Client::Llc;
        request.data = &bytes[..1501];
        assert!(encode(&request).is_none());
        request.body = Client::Typed(0x800);
        request.data = &bytes[..1983];
        assert!(encode(&request).is_none());
        request.tag = Some(0);
        request.body = Client::Typed(0x8100);
        request.data = &bytes[..1979];
        assert!(encode(&request).is_none());
        request.data = &bytes[..1978];
        assert!(encode(&request).is_some());
    }
}
