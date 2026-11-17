//! DHCPv4 messages (RFC 2131, RFC 2132, RFC 3396), read whole from one UDP
//! payload. A reading keeps the fixed fields and the facts the format rules
//! need; 'chaddr', 'sname', 'file' and every option value stay in the
//! payload, at the positions RFC 2131 Figure 1 fixes.

use fictionet_codec::ascii::{Class, leading};
use fictionet_codec::parse::{Borrowed, Bytewise, pull};
use fictionet_core::{Piece, Time};

/// The UDP port of a DHCP server (RFC 2131 §4.1).
pub const SERVER_PORT: u16 = 67;
/// The UDP port of a DHCP client (RFC 2131 §4.1).
pub const CLIENT_PORT: u16 = 68;
/// 'chaddr', 16 octets (RFC 2131 Figure 1).
pub const CHADDR_AT: usize = 28;
/// 'sname', 64 octets.
pub const SNAME_AT: usize = 44;
/// 'file', 128 octets.
pub const FILE_AT: usize = 108;
/// The options field, which begins with the magic cookie.
pub const OPTIONS_AT: usize = 236;
/// The fixed header and the magic cookie (RFC 2131 §3).
pub const MIN_MESSAGE: usize = 240;
/// The largest UDP payload over IPv4: 65535 octets (RFC 791 §3.1) less 20
/// of IP header and 8 of UDP header.
pub const MAX_MESSAGE: usize = 65_507;

/// Why a payload has no reading. Each is a rule of RFC 2131 or RFC 2132.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Shorter than the fixed header and the magic cookie (§3).
    TooShort,
    /// Longer than a UDP payload over IPv4 can be.
    TooLong,
    /// 'op' is neither BOOTREQUEST (1) nor BOOTREPLY (2) (Table 1).
    BadOp,
    /// 'hlen' is above 16, the size of 'chaddr' (Figure 1).
    BadHlen,
    /// The options field does not begin with 99, 130, 83, 99 (§3).
    BadCookie,
    /// An option runs past the end of the options field (§4.1).
    OptionsOverrun,
    /// Option 52 is not one octet of 1, 2 or 3 (RFC 2132 §9.3).
    BadOverload,
    /// An option runs past the end of an overloaded 'file' (§4.1).
    FileOverrun,
    /// An option runs past the end of an overloaded 'sname' (§4.1).
    SnameOverrun,
    /// Option 52 in 'file' or 'sname': it "MUST appear in the 'options'
    /// field" (§4.1).
    OverloadOutsideOptions,
    /// No option 53, which "must be included in every DHCP message" (§3).
    NoMessageType,
    /// Option 53 is not one octet of 1 to 8 (RFC 2132 §9.6).
    BadMessageType,
}

/// The fixed fields before 'chaddr' (RFC 2131 Figure 1, Table 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub op: u8,
    pub htype: u8,
    pub hlen: u8,
    pub hops: u8,
    pub xid: u32,
    pub secs: u16,
    pub flags: u16,
    pub ciaddr: u32,
    pub yiaddr: u32,
    pub siaddr: u32,
    pub giaddr: u32,
}

/// The big-endian 16-bit field at `at`.
fn be16(bytes: &[u8], at: usize) -> u16 {
    bytes[at] as u16 * 256 + bytes[at + 1] as u16
}

/// The big-endian 32-bit field at `at`.
fn be32(bytes: &[u8], at: usize) -> u32 {
    be16(bytes, at) as u32 * 65536 + be16(bytes, at + 2) as u32
}

/// The fixed fields of a payload of at least 28 octets, in network order.
fn header(bytes: &[u8]) -> Header {
    Header {
        op: bytes[0],
        htype: bytes[1],
        hlen: bytes[2],
        hops: bytes[3],
        xid: be32(bytes, 4),
        secs: be16(bytes, 8),
        flags: be16(bytes, 10),
        ciaddr: be32(bytes, 12),
        yiaddr: be32(bytes, 16),
        siaddr: be32(bytes, 20),
        giaddr: be32(bytes, 24),
    }
}

impl Header {
    /// The BROADCAST bit, the leftmost bit of 'flags' (RFC 2131 Figure 2).
    pub const fn broadcast(&self) -> bool {
        self.flags >= 0x8000
    }

    /// The other 15 bits of 'flags', which must be zero (RFC 2131 §2).
    pub const fn reserved_flags(&self) -> u16 {
        self.flags % 0x8000
    }
}

/// Which fields hold options besides the options field (RFC 2132 §9.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overload {
    None,
    File,
    Sname,
    Both,
}

impl Overload {
    /// 'file' holds options.
    pub const fn file(self) -> bool {
        match self {
            Self::File => true,
            Self::Both => true,
            Self::None => false,
            Self::Sname => false,
        }
    }

    /// 'sname' holds options.
    pub const fn sname(self) -> bool {
        match self {
            Self::Sname => true,
            Self::Both => true,
            Self::None => false,
            Self::File => false,
        }
    }
}

/// The DHCP message types of RFC 2132 §9.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MessageType {
    Discover,
    Offer,
    Request,
    Decline,
    Ack,
    Nak,
    Release,
    Inform,
}

impl MessageType {
    /// The type of a value octet, if it names one.
    pub const fn of(code: u8) -> Option<Self> {
        match code {
            1 => Some(Self::Discover),
            2 => Some(Self::Offer),
            3 => Some(Self::Request),
            4 => Some(Self::Decline),
            5 => Some(Self::Ack),
            6 => Some(Self::Nak),
            7 => Some(Self::Release),
            8 => Some(Self::Inform),
            _ => None,
        }
    }
}

/// One option code's value joined over its instances (RFC 3396 §7): whether
/// an instance came, the first octet, and the length counted up to 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Joined {
    pub seen: bool,
    pub first: u8,
    pub len: u8,
}

impl Joined {
    pub const NONE: Self = Self {
        seen: false,
        first: 0,
        len: 0,
    };

    /// `n` more octets, the first of them `first`.
    const fn add(self, first: u8, n: usize) -> Self {
        let len = if n >= 2 {
            2
        } else if self.len as usize + n >= 2 {
            2
        } else {
            self.len + n as u8
        };
        let first = if self.len == 0 { first } else { self.first };
        Self {
            seen: self.seen,
            first,
            len,
        }
    }

    /// The value of `self` followed by the value of `later`.
    pub const fn then(self, later: Self) -> Self {
        let seen = self.seen | later.seen;
        let joined = if later.len == 0 {
            self
        } else {
            self.add(later.first, later.len as usize)
        };
        Self {
            seen,
            first: joined.first,
            len: joined.len,
        }
    }

    /// The value, when it is exactly one octet.
    pub const fn octet(self) -> Option<u8> {
        if self.len == 1 {
            Some(self.first)
        } else {
            None
        }
    }
}

/// Where the scan of an option area stands (RFC 2132 §2: pad and end are
/// one octet, every other option is a code, a length and that many
/// octets).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Code,
    Length,
    Value,
    Ended,
}

/// How the scan of an option area stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// At an 'end' option.
    Ended,
    /// The area ran out between options, with no 'end'.
    Unterminated,
    /// An option ran past the end of the area (RFC 2131 §4.1).
    Overrun,
}

/// The scan of one option area: options 52 and 53 joined over it. Option
/// values are skipped whatever their length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Area {
    phase: Phase,
    code: u8,
    left: usize,
    pub overload: Joined,
    pub kind: Joined,
}

impl Area {
    pub const START: Self = Self {
        phase: Phase::Code,
        code: 0,
        left: 0,
        overload: Joined::NONE,
        kind: Joined::NONE,
    };

    fn code(&mut self, byte: u8) {
        if byte == 0 {
            return;
        }
        if byte == 255 {
            self.phase = Phase::Ended;
            return;
        }
        self.code = byte;
        self.phase = Phase::Length;
        if byte == 52 {
            self.overload.seen = true;
        }
        if byte == 53 {
            self.kind.seen = true;
        }
    }

    fn length(&mut self, byte: u8) {
        self.left = byte as usize;
        self.phase = if byte == 0 { Phase::Code } else { Phase::Value };
    }

    /// `n` octets of the current value, the first of them `first`.
    fn value(&mut self, first: u8, n: usize) {
        if self.code == 52 {
            self.overload = self.overload.add(first, n);
        }
        if self.code == 53 {
            self.kind = self.kind.add(first, n);
        }
        if n >= self.left {
            self.left = 0;
            self.phase = Phase::Code;
        } else {
            self.left -= n;
        }
    }

    /// How the scan stopped, once the area is all taken.
    pub const fn stop(&self) -> Stop {
        match self.phase {
            Phase::Ended => Stop::Ended,
            Phase::Code => Stop::Unterminated,
            Phase::Length => Stop::Overrun,
            Phase::Value => Stop::Overrun,
        }
    }

    /// An option ran past the end of the area, once it is all taken.
    pub const fn overran(&self) -> bool {
        match self.phase {
            Phase::Length => true,
            Phase::Value => true,
            Phase::Code => false,
            Phase::Ended => false,
        }
    }
}

impl Bytewise for Area {
    fn full(&self) -> bool {
        match self.phase {
            Phase::Ended => true,
            Phase::Code => false,
            Phase::Length => false,
            Phase::Value => false,
        }
    }

    fn byte(&mut self, byte: u8) {
        match self.phase {
            Phase::Code => self.code(byte),
            Phase::Length => self.length(byte),
            Phase::Value => self.value(byte, 1),
            Phase::Ended => {}
        }
    }

    /// Takes a run of pads, scanned in blocks, then up to eight options, as
    /// far as `bytes` shows them. Other pads and 'end' go byte by byte.
    /// Each name is the count taken so far.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let p = self.pads(bytes);
        let a = p + self.one(bytes, p);
        if a == p {
            return a;
        }
        let b = a + self.one(bytes, a);
        if b == a {
            return b;
        }
        let c = b + self.one(bytes, b);
        if c == b {
            return c;
        }
        let d = c + self.one(bytes, c);
        if d == c {
            return d;
        }
        let e = d + self.one(bytes, d);
        if e == d {
            return e;
        }
        let f = e + self.one(bytes, e);
        if f == e {
            return f;
        }
        let g = f + self.one(bytes, f);
        if g == f {
            return g;
        }
        g + self.one(bytes, g)
    }
}

/// The pad option, 0 (RFC 2132 §3.1).
struct Pad;

impl Class for Pad {
    fn has(byte: u8) -> bool {
        byte == 0
    }
}

impl Area {
    /// The pads `bytes` begins with, when an option code comes next.
    fn pads(&self, bytes: &[u8]) -> usize {
        match self.phase {
            Phase::Code => leading::<Pad>(bytes),
            Phase::Length => 0,
            Phase::Value => 0,
            Phase::Ended => 0,
        }
    }

    /// Takes at most one option from `bytes[at..]`: its code, its length and
    /// its value, as far as they are shown. `at` is at most `bytes.len()`.
    fn one(&mut self, bytes: &[u8], at: usize) -> usize {
        if at >= bytes.len() {
            return 0;
        }
        match self.phase {
            Phase::Code => {
                if bytes.len() - at < 2 {
                    return 0;
                }
                let code = bytes[at];
                if code == 0 {
                    return 0;
                }
                if code == 255 {
                    return 0;
                }
                self.code(code);
                self.length(bytes[at + 1]);
                2 + self.rest(bytes, at + 2)
            }
            Phase::Length => {
                self.length(bytes[at]);
                1 + self.rest(bytes, at + 1)
            }
            Phase::Value => self.rest(bytes, at),
            Phase::Ended => 0,
        }
    }

    /// Takes the octets of the current value that `bytes[at..]` shows.
    fn rest(&mut self, bytes: &[u8], at: usize) -> usize {
        match self.phase {
            Phase::Value => {
                if at >= bytes.len() {
                    return 0;
                }
                let shown = bytes.len() - at;
                let n = if self.left < shown { self.left } else { shown };
                self.value(bytes[at], n);
                n
            }
            Phase::Code => 0,
            Phase::Length => 0,
            Phase::Ended => 0,
        }
    }
}

/// Scans the option area `bytes[start..end]`.
fn scan(bytes: &[u8], start: usize, end: usize) -> Area {
    let mut area = Area::START;
    let mut piece = Piece::new(Borrowed(&bytes[start..end]));
    let _ = pull(&mut area, Time(0), &mut piece);
    area
}

/// The magic cookie begins the options field (RFC 2131 §3).
fn cookie(bytes: &[u8]) -> bool {
    if bytes[OPTIONS_AT] != 99 {
        return false;
    }
    if bytes[OPTIONS_AT + 1] != 130 {
        return false;
    }
    if bytes[OPTIONS_AT + 2] != 83 {
        return false;
    }
    bytes[OPTIONS_AT + 3] == 99
}

/// The overload an options field gives (RFC 2132 §9.3).
const fn overload(joined: Joined) -> Option<Overload> {
    if !joined.seen {
        return Some(Overload::None);
    }
    match joined.octet() {
        Some(1) => Some(Overload::File),
        Some(2) => Some(Overload::Sname),
        Some(3) => Some(Overload::Both),
        _ => None,
    }
}

/// The reading of a DHCP message: its fixed fields and the facts the
/// options give the format. 'chaddr', 'sname', 'file' and option values
/// are read from the payload at their fixed positions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub header: Header,
    pub overload: Overload,
    pub kind: MessageType,
}

/// 'op' is BOOTREQUEST (1) or BOOTREPLY (2) (RFC 2131 Table 1).
const fn known_op(op: u8) -> bool {
    match op {
        1 => true,
        2 => true,
        _ => false,
    }
}

/// The fixed fields of a payload, or the rule its size, fixed fields or
/// magic cookie break (RFC 2131 Figure 1, Table 1, §3).
fn fixed(bytes: &[u8]) -> Result<Header, Reject> {
    if bytes.len() < MIN_MESSAGE {
        return Err(Reject::TooShort);
    }
    if bytes.len() > MAX_MESSAGE {
        return Err(Reject::TooLong);
    }
    let header = header(bytes);
    if !known_op(header.op) {
        return Err(Reject::BadOp);
    }
    if header.hlen > 16 {
        return Err(Reject::BadHlen);
    }
    if !cookie(bytes) {
        return Err(Reject::BadCookie);
    }
    Ok(header)
}

/// An overloaded field at `start..end` scanned, or nothing when the
/// field is not overloaded.
fn field(bytes: &[u8], used: bool, start: usize, end: usize) -> Area {
    if used {
        scan(bytes, start, end)
    } else {
        Area::START
    }
}

/// The overload and option 53 joined over every option area, in the
/// order of interpretation: options, then 'file', then 'sname' (RFC 2131
/// §4.1, RFC 3396 §5); or the rule an area breaks.
fn areas(bytes: &[u8]) -> Result<(Overload, Joined), Reject> {
    let options = scan(bytes, MIN_MESSAGE, bytes.len());
    if options.overran() {
        return Err(Reject::OptionsOverrun);
    }
    let overload = match overload(options.overload) {
        Some(found) => found,
        None => return Err(Reject::BadOverload),
    };
    let file = field(bytes, overload.file(), FILE_AT, OPTIONS_AT);
    if file.overran() {
        return Err(Reject::FileOverrun);
    }
    let sname = field(bytes, overload.sname(), SNAME_AT, FILE_AT);
    if sname.overran() {
        return Err(Reject::SnameOverrun);
    }
    if file.overload.seen {
        return Err(Reject::OverloadOutsideOptions);
    }
    if sname.overload.seen {
        return Err(Reject::OverloadOutsideOptions);
    }
    Ok((overload, options.kind.then(file.kind).then(sname.kind)))
}

/// The message type option 53 gives (RFC 2131 §3, RFC 2132 §9.6).
fn kind(joined: Joined) -> Result<MessageType, Reject> {
    if !joined.seen {
        return Err(Reject::NoMessageType);
    }
    let code = match joined.octet() {
        Some(code) => code,
        None => return Err(Reject::BadMessageType),
    };
    match MessageType::of(code) {
        Some(kind) => Ok(kind),
        None => Err(Reject::BadMessageType),
    }
}

/// Reads one UDP payload as a DHCP message, or names a rule it breaks
/// (RFC 2131 §3, §4.1; RFC 2132 §9.3, §9.6).
pub fn decode(bytes: &[u8]) -> Result<Message, Reject> {
    let header = match fixed(bytes) {
        Ok(found) => found,
        Err(reason) => return Err(reason),
    };
    let (overload, joined) = match areas(bytes) {
        Ok(found) => found,
        Err(reason) => return Err(reason),
    };
    match kind(joined) {
        Ok(kind) => Ok(Message {
            header,
            overload,
            kind,
        }),
        Err(reason) => Err(reason),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dhcproto::v4;
    use dhcproto::{Decodable, Decoder, Encodable, Encoder};
    use std::vec::Vec;

    fn fixture(options: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0; MIN_MESSAGE];
        bytes[..4].copy_from_slice(&[1, 1, 6, 3]);
        bytes[4..8].copy_from_slice(&0x1234_5678u32.to_be_bytes());
        bytes[8..10].copy_from_slice(&7u16.to_be_bytes());
        bytes[10] = 0x80;
        bytes[12..16].copy_from_slice(&[10, 0, 0, 9]);
        bytes[28..34].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
        bytes[OPTIONS_AT..MIN_MESSAGE].copy_from_slice(&[99, 130, 83, 99]);
        bytes.extend_from_slice(options);
        bytes
    }

    #[test]
    fn fixed_fields_agree_with_an_independent_codec() {
        let types = [
            v4::MessageType::Discover,
            v4::MessageType::Offer,
            v4::MessageType::Request,
            v4::MessageType::Decline,
            v4::MessageType::Ack,
            v4::MessageType::Nak,
            v4::MessageType::Release,
            v4::MessageType::Inform,
        ];
        for kind in types {
            let mut theirs = v4::Message::default();
            theirs
                .set_xid(0xdead_beef)
                .set_secs(9)
                .set_flags(v4::Flags::default().set_broadcast())
                .set_ciaddr([10, 0, 0, 1])
                .set_yiaddr([10, 0, 0, 2])
                .set_siaddr([10, 0, 0, 3])
                .set_giaddr([10, 0, 0, 4])
                .set_chaddr(&[1, 2, 3, 4, 5, 6]);
            theirs.opts_mut().insert(v4::DhcpOption::MessageType(kind));
            let mut wire = Vec::new();
            assert!(theirs.encode(&mut Encoder::new(&mut wire)).is_ok());
            let ours = decode(&wire);
            assert!(ours.is_ok());
            let Ok(ours) = ours else { return };
            let back = v4::Message::decode(&mut Decoder::new(&wire));
            assert!(back.is_ok());
            let Ok(back) = back else { return };
            assert_eq!(ours.header.xid, back.xid());
            assert_eq!(ours.header.secs, back.secs());
            assert_eq!(ours.header.broadcast(), back.flags().broadcast());
            assert_eq!(ours.header.ciaddr.to_be_bytes(), back.ciaddr().octets());
            assert_eq!(ours.header.giaddr.to_be_bytes(), back.giaddr().octets());
            assert_eq!(usize::from(ours.header.hlen), back.chaddr().len());
            assert_eq!(MessageType::of(u8::from(kind)), Some(ours.kind));
        }
    }

    #[test]
    fn options_split_into_portions_are_joined() {
        let split = fixture(&[53, 0, 52, 1, 3, 53, 1, 5, 255]);
        let mut wire = split.clone();
        wire[SNAME_AT..SNAME_AT + 3].copy_from_slice(&[0, 0, 255]);
        wire[FILE_AT..FILE_AT + 4].copy_from_slice(&[224, 1, 7, 255]);
        let read = decode(&wire);
        assert!(
            matches!(read, Ok(m) if m.overload == Overload::Both && m.kind == MessageType::Ack)
        );
        let mut doubled = fixture(&[53, 1, 5, 53, 1, 5, 255]);
        assert_eq!(decode(&doubled), Err(Reject::BadMessageType));
        doubled.truncate(MIN_MESSAGE);
        assert_eq!(decode(&doubled), Err(Reject::NoMessageType));
    }

    #[test]
    fn each_rule_names_its_reason() {
        assert_eq!(decode(&fixture(&[])[..239]), Err(Reject::TooShort));
        assert_eq!(decode(&fixture(&[0; 65_268])), Err(Reject::TooLong));
        let mut op = fixture(&[53, 1, 1, 255]);
        op[0] = 3;
        assert_eq!(decode(&op), Err(Reject::BadOp));
        let mut hlen = fixture(&[53, 1, 1, 255]);
        hlen[2] = 17;
        assert_eq!(decode(&hlen), Err(Reject::BadHlen));
        let mut magic = fixture(&[53, 1, 1, 255]);
        magic[OPTIONS_AT] = 98;
        assert_eq!(decode(&magic), Err(Reject::BadCookie));
        assert_eq!(decode(&fixture(&[53, 2, 1])), Err(Reject::OptionsOverrun));
        assert_eq!(
            decode(&fixture(&[53, 1, 1, 52])),
            Err(Reject::OptionsOverrun)
        );
        assert_eq!(
            decode(&fixture(&[53, 1, 1, 52, 1, 4])),
            Err(Reject::BadOverload)
        );
        let mut file = fixture(&[53, 1, 1, 52, 1, 1, 255]);
        file[OPTIONS_AT - 2..OPTIONS_AT].copy_from_slice(&[224, 9]);
        assert_eq!(decode(&file), Err(Reject::FileOverrun));
        let mut sname = fixture(&[53, 1, 1, 52, 1, 2, 255]);
        sname[FILE_AT - 1] = 224;
        assert_eq!(decode(&sname), Err(Reject::SnameOverrun));
        let mut inside = fixture(&[53, 1, 1, 52, 1, 1, 255]);
        inside[FILE_AT..FILE_AT + 4].copy_from_slice(&[52, 1, 1, 255]);
        assert_eq!(decode(&inside), Err(Reject::OverloadOutsideOptions));
        assert_eq!(decode(&fixture(&[255])), Err(Reject::NoMessageType));
        assert_eq!(
            decode(&fixture(&[53, 1, 9, 255])),
            Err(Reject::BadMessageType)
        );
        assert!(decode(&fixture(&[53, 1, 1])).is_ok());
    }

    #[test]
    fn values_are_skipped_whatever_the_cut() {
        let mut area = Area::START;
        let options = [53, 3, 1, 2, 3, 224, 2, 0, 0, 0, 255, 9];
        let mut piece = Piece::new(Borrowed(&options));
        let _ = pull(&mut area, Time(0), &mut piece);
        let mut bytewise = Area::START;
        for byte in options {
            if !bytewise.full() {
                bytewise.byte(byte);
            }
        }
        assert_eq!(area, bytewise);
        assert_eq!(area.stop(), Stop::Ended);
        assert_eq!(piece.len(), 1);
    }
}
