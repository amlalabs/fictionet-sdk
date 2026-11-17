//! Whole Ethernet frames without FCS, after IEEE 802.3 clause 3 and
//! IEEE 802.1Q clause 9. Receive uses the envelope capacity. Addresses,
//! tags and client data are preserved; length frames exclude padding.

use fictionet_codec::emit::{Emit, PutBytes};
use fictionet_codec::parse::{Borrowed, Seq, Span};
use fictionet_codec::{Fed, Layout, layout};
use fictionet_core::{Piece, SM, Source, Time};

layout! {
    /// Raw MAC fields. Reception retains every source address.
    pub struct Header {
        destination: [u8; 6],
        source: [u8; 6],
        length_type: u16 be,
    }
}

layout! {
    /// Fields after the outer C-tag identifier. Control holds PCP, DEI, VID.
    pub struct Tag {
        control: u16 be,
        length_type: u16 be,
    }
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
    if bytes.len() < 14 {
        return Err(Error::TooShort);
    }
    let mut parser = Header::parser();
    parser.step(Time(0), &mut Piece::new(Borrowed(bytes)));
    match parser.next() {
        Some(Ok(Fed::Last(found))) => Ok(found),
        _ => Err(Error::TooShort),
    }
}

fn tag(bytes: &[u8]) -> Result<Tag, Error> {
    if bytes.len() < 4 {
        return Err(Error::TooShort);
    }
    let mut parser = Tag::parser();
    parser.step(Time(0), &mut Piece::new(Borrowed(bytes)));
    match parser.next() {
        Some(Ok(Fed::Last(found))) => Ok(found),
        _ => Err(Error::TooShort),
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
    if fixed.length_type == 0x8100 {
        let extra = tag(&bytes[14..])?;
        if extra.control & 0x0fff == 0x0fff {
            return Err(Error::ReservedVid);
        }
        return Ok(Frame {
            destination: fixed.destination,
            source: fixed.source,
            tag: Some(extra.control),
            payload: payload(extra.length_type, true, bytes.len())?,
        });
    }
    Ok(Frame {
        destination: fixed.destination,
        source: fixed.source,
        tag: None,
        payload: payload(fixed.length_type, false, bytes.len())?,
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

/// Fixed layouts followed by borrowed client data and zero padding.
pub enum FrameEmitter<'a> {
    Plain(Seq<<Header as Layout<'a>>::Emitter, Data<'a>>),
    Tagged(Seq<<Header as Layout<'a>>::Emitter, Seq<<Tag as Layout<'a>>::Emitter, Data<'a>>>),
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
        length_type: outer,
    };
    let tag = match request.tag {
        Some(control) => Some(Tag {
            control,
            length_type,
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
    let first = match Header::emitter(&prepared.header, &[]) {
        Ok(emitter) => emitter,
        Err(_) => return None,
    };
    match prepared.tag {
        Some(extra) => {
            let second = match Tag::emitter(&extra, &[]) {
                Ok(emitter) => emitter,
                Err(_) => return None,
            };
            Some(FrameEmitter::Tagged(Seq::new(
                first,
                Seq::new(second, tail),
            )))
        }
        None => Some(FrameEmitter::Plain(Seq::new(first, tail))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};

    #[test]
    fn raw_headers_preserve_every_source_and_length_type() {
        for length_type in [0, 1500, 1501, 1535, 1536, 0x8100, u16::MAX] {
            for source in [[1; 6], [2; 6], [255; 6]] {
                let fixed = Header {
                    destination: [255; 6],
                    source,
                    length_type,
                };
                let bytes = emit_in(Header::emitter(&fixed, &[]).unwrap(), 1);
                assert!(
                    same_however_cut(Header::parser, &bytes)
                        .unwrap()
                        .into_iter()
                        .all(|event| event.found() == fixed)
                );
            }
        }
        for control in [0, 4094, 4095, u16::MAX] {
            let extra = Tag {
                control,
                length_type: 0x86dd,
            };
            let bytes = emit_in(Tag::emitter(&extra, &[]).unwrap(), 1);
            assert!(
                same_however_cut(Tag::parser, &bytes)
                    .unwrap()
                    .into_iter()
                    .all(|event| event.found() == extra)
            );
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
