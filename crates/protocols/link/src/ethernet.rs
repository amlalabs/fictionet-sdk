//! Whole Ethernet frames, after IEEE 802.3 clause 3 and IEEE 802.1Q
//! clause 9, without their FCS or with it (IEEE 802.3 clause 3.2.9).
//! Receive uses the envelope capacity, or a configured longest frame.
//! Addresses, tags and client data are preserved; length frames exclude
//! padding.

use fictionet_codec::checksum::Crc32;
use fictionet_codec::emit::{Emit, PutArray, PutBytes, room};
use fictionet_codec::parse::{Bytewise, Seq, Span};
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
#[inline]
pub fn decode(bytes: &[u8]) -> Result<Frame, Error> {
    decode_up_to(bytes, 1996)
}

/// Decode a frame of at most `longest` octets without FCS, refusing a
/// longer one as too long; within the bound, fields and lengths are read as
/// [`decode`] reads them within the envelope. A station on a link with a
/// jumbo MTU takes typed frames past the 1996-octet envelope up to its
/// configured MTU (`rfc/link/DEVIATIONS.md`, jumbo Ethernet frames; IEEE
/// 802.3 clause 4.2.4.2.1 leaves the longest frame taken to the receiver).
pub fn decode_up_to(bytes: &[u8], longest: usize) -> Result<Frame, Error> {
    if bytes.len() < 60 {
        return Err(Error::TooShort);
    }
    if bytes.len() > longest {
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

/// The DEI bit of a tag's control field (IEEE 802.1Q clause 9.6).
const DEI: u16 = 0x1000;

/// `control` with its DEI bit set to `dei`.
const fn with_dei(control: u16, dei: bool) -> u16 {
    if dei { control | DEI } else { control & !DEI }
}

/// The client a request names, as a value of its own.
const fn client_of(client: &Client) -> Client {
    match client {
        Client::Typed(kind) => Client::Typed(*kind),
        Client::Llc => Client::Llc,
    }
}

/// Encode at a port whose Use_DEI parameter is `use_dei`, for a service
/// request whose drop_eligible parameter is `drop_eligible` (IEEE 802.1Q
/// clause 6.9.3): when Use_DEI is true the DEI of the tag carries
/// drop_eligible, and when it is false the DEI is sent as zero. The DEI bit
/// of `request.tag` is not used. Otherwise as [`encode`].
pub fn encode_at_port<'a>(
    request: &Request<'a>,
    use_dei: bool,
    drop_eligible: bool,
) -> Option<FrameEmitter<'a>> {
    let dei = if use_dei { drop_eligible } else { false };
    let given = request.tag;
    let tag = match given {
        Some(control) => Some(with_dei(control, dei)),
        None => None,
    };
    let at_port = Request {
        destination: request.destination,
        source: request.source,
        tag,
        body: client_of(&request.body),
        data: request.data,
    };
    encode(&at_port)
}

/// The FCS of the frame `frame`, destination address to pad: the CRC-32 of
/// IEEE 802.3 clause 3.2.9, its x^31 term in the first bit sent. Octets
/// are sent least significant bit first (clause 3.3), so these are the
/// CRC's value in little-endian order.
#[must_use]
pub fn fcs(frame: &[u8]) -> [u8; 4] {
    let mut crc = Crc32::new();
    crc.run(frame);
    crc.value().to_le_bytes()
}

/// Why a frame that ends with its FCS is refused.
#[derive(Debug)]
pub enum FcsError {
    /// The frame before the FCS is refused, or the whole frame is too short
    /// or too long (IEEE 802.3 clauses 3.2.7, 4.2.4.2.1 and 4.2.4.2.2).
    Frame(Error),
    /// The FCS is not the CRC of the fields before it (IEEE 802.3 clause
    /// 3.2.9).
    BadFcs,
}

/// Decode a frame that ends with its 4-octet FCS, at the envelope capacity:
/// a frame shorter than 64 octets, or longer than 1996 before its FCS, is
/// refused first; then one whose FCS does not match (IEEE 802.3 clauses
/// 3.2.9 and 4.2.9); then the frame before the FCS decodes as [`decode`]
/// decodes it. Spans are positions in `bytes`, all before the FCS.
pub fn decode_with_fcs(bytes: &[u8]) -> Result<Frame, FcsError> {
    if bytes.len() < 64 {
        return Err(FcsError::Frame(Error::TooShort));
    }
    let end = bytes.len() - 4;
    if end > 1996 {
        return Err(FcsError::Frame(Error::TooLong));
    }
    let body = &bytes[..end];
    let sent = u32::from_le_bytes([bytes[end], bytes[end + 1], bytes[end + 2], bytes[end + 3]]);
    let mut crc = Crc32::new();
    crc.run(body);
    if crc.value() != sent {
        return Err(FcsError::BadFcs);
    }
    match decode(body) {
        Ok(frame) => Ok(frame),
        Err(error) => Err(FcsError::Frame(error)),
    }
}

/// A frame and then its FCS. The CRC is taken over the frame's octets as
/// they are written, and its four octets follow them.
pub struct FcsEmitter<'a> {
    frame: FrameEmitter<'a>,
    crc: Crc32,
    fcs: PutArray<4>,
    on_fcs: bool,
}

impl Emit for FcsEmitter<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0;
        if !self.on_fcs {
            let (count, done) = self.frame.emit(out);
            if let Some(frame) = out.get(..count) {
                self.crc.run(frame);
            }
            if !done {
                return (count, false);
            }
            written = count;
            self.fcs = PutArray::new(self.crc.value().to_le_bytes());
            self.on_fcs = true;
        }
        let (count, done) = self.fcs.emit(room(out, written));
        (written.saturating_add(count), done)
    }
}

/// [`encode`], with the FCS after the frame (IEEE 802.3 clause 3.2.9).
pub fn encode_with_fcs<'a>(request: &Request<'a>) -> Option<FcsEmitter<'a>> {
    match encode(request) {
        Some(frame) => Some(FcsEmitter {
            frame,
            crc: Crc32::new(),
            fcs: PutArray::new([0; 4]),
            on_fcs: false,
        }),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::emit_in;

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

    /// IEEE 802.3 clause 3.2.9 steps a) to e), one bit at a time: the bits
    /// in transmission order (each octet least significant bit first), the
    /// first 32 complemented, times x^32, divided by G(x), the remainder
    /// complemented; the x^31 term is the first bit of the first FCS octet.
    fn clause_fcs(frame: &[u8]) -> [u8; 4] {
        const G: u64 = 0x1_04c1_1db7;
        let mut bits = std::vec::Vec::new();
        for byte in frame {
            for i in 0..8 {
                bits.push((byte >> i) & 1 == 1);
            }
        }
        for bit in bits.iter_mut().take(32) {
            *bit = !*bit;
        }
        bits.extend([false; 32]);
        let mut remainder = 0u64;
        for bit in bits {
            remainder = (remainder << 1) | u64::from(bit);
            if remainder & (1 << 32) != 0 {
                remainder ^= G;
            }
        }
        let crc = !(remainder as u32);
        let mut octets = [0u8; 4];
        for (k, octet) in octets.iter_mut().enumerate() {
            for i in 0..8 {
                if crc >> (31 - (8 * k + i)) & 1 == 1 {
                    *octet |= 1 << i;
                }
            }
        }
        octets
    }

    /// Octets that are no simple pattern.
    fn octets(count: usize, seed: u32) -> std::vec::Vec<u8> {
        let mut state = seed;
        (0..count)
            .map(|_| {
                state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
                (state >> 16) as u8
            })
            .collect()
    }

    #[test]
    fn fcs_is_the_crc_clause_3_2_9_defines() {
        // The CRC-32 check value: "123456789" gives 0xCBF43926.
        assert_eq!(fcs(b"123456789"), 0xcbf4_3926u32.to_le_bytes());
        // The clause complements the first 32 bits: frames of at least four
        // octets, as every frame is.
        for count in [4, 7, 8, 9, 60, 64, 1514, 1996] {
            for seed in [1, 2, 3] {
                let frame = octets(count, seed);
                assert_eq!(fcs(&frame), clause_fcs(&frame));
                // A frame followed by its FCS leaves the CRC register at the
                // residue 0xC704DD7B: its CRC is that complemented and
                // reflected, 0x2144DF1C.
                let mut whole = frame.clone();
                whole.extend(fcs(&frame));
                assert_eq!(fcs(&whole), 0x2144_df1cu32.to_le_bytes());
            }
        }
    }

    #[test]
    fn decode_with_fcs_checks_lengths_then_the_fcs_then_the_frame() {
        let request = Request {
            destination: [255; 6],
            source: [2; 6],
            tag: None,
            body: Client::Typed(0x0800),
            data: &[7; 46],
        };
        let frame = emit_in(encode(&request).unwrap(), 1);
        let mut bytes = frame.clone();
        bytes.extend(fcs(&frame));
        let found = decode_with_fcs(&bytes).unwrap();
        assert_eq!(found.source, [2; 6]);
        assert_eq!(client_span(found).end, 60);
        for bit in 0..8 * bytes.len() {
            let mut damaged = bytes.clone();
            damaged[bit / 8] ^= 1 << (bit % 8);
            assert!(matches!(decode_with_fcs(&damaged), Err(FcsError::BadFcs)));
        }
        for cut in 0..64 {
            assert!(matches!(
                decode_with_fcs(&bytes[..cut]),
                Err(FcsError::Frame(Error::TooShort))
            ));
        }
        let mut long = vec![0; 1997];
        long.extend(fcs(&long.clone()));
        assert!(matches!(
            decode_with_fcs(&long),
            Err(FcsError::Frame(Error::TooLong))
        ));
        let mut undefined = frame;
        undefined[12..14].copy_from_slice(&1501u16.to_be_bytes());
        let sum = fcs(&undefined);
        undefined.extend(sum);
        assert!(matches!(
            decode_with_fcs(&undefined),
            Err(FcsError::Frame(Error::UndefinedLengthType))
        ));
    }

    #[test]
    fn encode_with_fcs_writes_the_frame_then_its_fcs_in_any_rooms() {
        let data = octets(1600, 9);
        for control in [None, Some(0x2005)] {
            for size in [0, 1, 46, 47, 1500] {
                let request = Request {
                    destination: [1, 2, 3, 4, 5, 6],
                    source: [2; 6],
                    tag: control,
                    body: Client::Typed(0x86dd),
                    data: &data[..size],
                };
                let frame = emit_in(encode(&request).unwrap(), 1);
                let mut expected = frame.clone();
                expected.extend(clause_fcs(&frame));
                for room in [1, 3, 4, 5, 64, 2000] {
                    let written = emit_in(encode_with_fcs(&request).unwrap(), room);
                    assert_eq!(written, expected);
                }
                assert!(decode_with_fcs(&expected).is_ok());
            }
        }
        let refused = Request {
            destination: [0; 6],
            source: [1; 6],
            tag: None,
            body: Client::Llc,
            data: &[],
        };
        assert!(encode_with_fcs(&refused).is_none());
    }

    #[test]
    fn encode_at_port_sends_dei_only_when_use_dei_is_true() {
        for control in [0x0000, 0x1000, 0xe005, 0xf005] {
            for use_dei in [false, true] {
                for drop_eligible in [false, true] {
                    let request = Request {
                        destination: [255; 6],
                        source: [2; 6],
                        tag: Some(control),
                        body: Client::Typed(0x0800),
                        data: &[0; 46],
                    };
                    let emitter = encode_at_port(&request, use_dei, drop_eligible).unwrap();
                    let bytes = emit_in(emitter, 1);
                    let sent = u16::from_be_bytes([bytes[14], bytes[15]]);
                    assert_eq!(sent & 0x1000 != 0, use_dei && drop_eligible);
                    assert_eq!(sent & !0x1000, control & !0x1000);
                }
            }
        }
        let untagged = Request {
            destination: [255; 6],
            source: [2; 6],
            tag: None,
            body: Client::Llc,
            data: &[0; 10],
        };
        let bytes = emit_in(encode_at_port(&untagged, true, true).unwrap(), 1);
        assert_eq!(bytes, emit_in(encode(&untagged).unwrap(), 1));
        let reserved = Request {
            tag: Some(0x1fff),
            ..untagged
        };
        assert!(encode_at_port(&reserved, true, true).is_none());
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
