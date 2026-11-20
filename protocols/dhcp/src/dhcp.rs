//! `DHCPv4` messages parsed from a single UDP payload.
//!
//! The parser keeps the fixed fields and the facts the format rules need.
//! `chaddr`, `sname`, `file` and `option` read the remaining values from the
//! payload at the positions in RFC 2131 Figure 1.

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
    /// Message operation, BOOTREQUEST (1) or BOOTREPLY (2).
    pub op: u8,
    /// Hardware address type.
    pub htype: u8,
    /// Hardware address length, in octets.
    pub hlen: u8,
    /// Relay hops made by the message.
    pub hops: u8,
    /// Transaction identifier selected by the client.
    pub xid: u32,
    /// Seconds since the client began acquiring or renewing an address.
    pub secs: u16,
    /// Broadcast bit and reserved flag bits.
    pub flags: u16,
    /// Client IPv4 address.
    pub ciaddr: u32,
    /// IPv4 address offered or assigned to the client.
    pub yiaddr: u32,
    /// IPv4 address of the next server to use for bootstrapping.
    pub siaddr: u32,
    /// IPv4 address of the relay agent.
    pub giaddr: u32,
}

/// The big-endian 16-bit field at `at`.
const fn be16(bytes: &[u8], at: usize) -> u16 {
    bytes[at] as u16 * 256 + bytes[at + 1] as u16
}

/// The big-endian 32-bit field at `at`.
const fn be32(bytes: &[u8], at: usize) -> u32 {
    be16(bytes, at) as u32 * 65536 + be16(bytes, at + 2) as u32
}

/// The fixed fields of a payload of at least 28 octets, in network order.
const fn header(bytes: &[u8]) -> Header {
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
    #[must_use]
    pub const fn broadcast(&self) -> bool {
        self.flags >= 0x8000
    }

    /// The other 15 bits of 'flags', which must be zero (RFC 2131 §2).
    #[must_use]
    pub const fn reserved_flags(&self) -> u16 {
        self.flags % 0x8000
    }
}

/// Which fields hold options besides the options field (RFC 2132 §9.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overload {
    /// Only the options field holds options.
    None,
    /// The boot file field also holds options.
    File,
    /// The server host name field also holds options.
    Sname,
    /// Both the boot file and the server host name fields also hold options.
    Both,
}

impl Overload {
    /// 'file' holds options.
    #[must_use]
    pub const fn file(self) -> bool {
        matches!(self, Self::File | Self::Both)
    }

    /// 'sname' holds options.
    #[must_use]
    pub const fn sname(self) -> bool {
        matches!(self, Self::Sname | Self::Both)
    }
}

/// The DHCP message types of RFC 2132 §9.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MessageType {
    /// Client searches for servers that can offer configuration.
    Discover,
    /// Server offers an address and configuration.
    Offer,
    /// Client requests or renews an address.
    Request,
    /// Client reports that the offered address is in use.
    Decline,
    /// Server acknowledges a request and supplies configuration.
    Ack,
    /// Server rejects an address request.
    Nak,
    /// Client relinquishes its address.
    Release,
    /// Client requests configuration for an address it already has.
    Inform,
}

impl MessageType {
    /// The type of a value octet, if it names one.
    #[must_use]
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

    /// Whether a client sends this type (RFC 2131 §3), so its 'op' is
    /// BOOTREQUEST.
    #[must_use]
    pub const fn from_client(self) -> bool {
        match self {
            Self::Discover | Self::Request | Self::Decline | Self::Release | Self::Inform => true,
            Self::Offer | Self::Ack | Self::Nak => false,
        }
    }
}

/// One option code's value joined over its instances (RFC 3396 §7): whether
/// an instance came, the first octet, and the length counted up to 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Joined {
    /// Whether at least one instance appeared, including an empty instance.
    pub seen: bool,
    /// First value octet, meaningful when the joined length is positive.
    pub first: u8,
    /// Joined value length in octets, capped at two.
    pub len: u8,
}

impl Joined {
    /// The option before any instance has appeared.
    pub const NONE: Self = Self {
        seen: false,
        first: 0,
        len: 0,
    };

    /// `n` more octets, the first of them `first`.
    const fn add(self, first: u8, n: usize) -> Self {
        let len = if n >= 2 || self.len as usize + n >= 2 {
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
    #[must_use]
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
    #[must_use]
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
    /// Waiting for the next option code.
    Code,
    /// Waiting for the length of the current option.
    Length,
    /// Reading the remaining value octets of the current option.
    Value,
    /// An end option stopped the scan.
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
    /// Joined value for option 52, option overload.
    pub overload: Joined,
    /// Joined value for option 53, message type.
    pub kind: Joined,
}

impl Area {
    /// The scan state before reading the first octet.
    pub const START: Self = Self {
        phase: Phase::Code,
        code: 0,
        left: 0,
        overload: Joined::NONE,
        kind: Joined::NONE,
    };

    const fn code(&mut self, byte: u8) {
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

    const fn length(&mut self, byte: u8) {
        self.left = byte as usize;
        self.phase = if byte == 0 { Phase::Code } else { Phase::Value };
    }

    /// `n` octets of the current value, the first of them `first`.
    const fn value(&mut self, first: u8, n: usize) {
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
    #[must_use]
    pub const fn stop(&self) -> Stop {
        match self.phase {
            Phase::Ended => Stop::Ended,
            Phase::Code => Stop::Unterminated,
            Phase::Length | Phase::Value => Stop::Overrun,
        }
    }

    /// An option ran past the end of the area, once it is all taken.
    #[must_use]
    pub const fn overran(&self) -> bool {
        matches!(self.phase, Phase::Length | Phase::Value)
    }
}

impl Bytewise for Area {
    fn full(&self) -> bool {
        matches!(self.phase, Phase::Ended)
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
        let after_pads = self.pads(bytes);
        let after_first = after_pads + self.one(bytes, after_pads);
        if after_first == after_pads {
            return after_first;
        }
        let after_second = after_first + self.one(bytes, after_first);
        if after_second == after_first {
            return after_second;
        }
        let after_third = after_second + self.one(bytes, after_second);
        if after_third == after_second {
            return after_third;
        }
        let after_fourth = after_third + self.one(bytes, after_third);
        if after_fourth == after_third {
            return after_fourth;
        }
        let after_fifth = after_fourth + self.one(bytes, after_fourth);
        if after_fifth == after_fourth {
            return after_fifth;
        }
        let after_sixth = after_fifth + self.one(bytes, after_fifth);
        if after_sixth == after_fifth {
            return after_sixth;
        }
        let after_seventh = after_sixth + self.one(bytes, after_sixth);
        if after_seventh == after_sixth {
            return after_seventh;
        }
        after_seventh + self.one(bytes, after_seventh)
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
            Phase::Length | Phase::Value | Phase::Ended => 0,
        }
    }

    /// Takes at most one option from `bytes[at..]`: its code, its length and
    /// its value, as far as they are shown. `at` is at most `bytes.len()`.
    const fn one(&mut self, bytes: &[u8], at: usize) -> usize {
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
    const fn rest(&mut self, bytes: &[u8], at: usize) -> usize {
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
            Phase::Code | Phase::Length | Phase::Ended => 0,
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
const fn cookie(bytes: &[u8]) -> bool {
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
    /// Fixed fields preceding the variable data.
    pub header: Header,
    /// Fixed fields that also carry options.
    pub overload: Overload,
    /// Message type from option 53.
    pub kind: MessageType,
}

impl Message {
    /// Whether 'op' agrees with the message type: BOOTREQUEST from
    /// clients, BOOTREPLY from servers (RFC 2131 §3). A reading where it
    /// does not has the deviation `opMismatch`.
    #[must_use]
    pub const fn direction_ok(&self) -> bool {
        (self.header.op == 1) == self.kind.from_client()
    }
}

/// 'op' is BOOTREQUEST (1) or BOOTREPLY (2) (RFC 2131 Table 1).
const fn known_op(op: u8) -> bool {
    matches!(op, 1 | 2)
}

/// The fixed fields of a payload, or the rule its size, fixed fields or
/// magic cookie break (RFC 2131 Figure 1, Table 1, §3).
const fn fixed(bytes: &[u8]) -> Result<Header, Reject> {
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
    let Some(overload) = overload(options.overload) else {
        return Err(Reject::BadOverload);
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
const fn kind(joined: Joined) -> Result<MessageType, Reject> {
    if !joined.seen {
        return Err(Reject::NoMessageType);
    }
    let Some(code) = joined.octet() else {
        return Err(Reject::BadMessageType);
    };
    let Some(kind) = MessageType::of(code) else {
        return Err(Reject::BadMessageType);
    };
    Ok(kind)
}

/// Reads one UDP payload as a DHCP message.
///
/// # Errors
///
/// Returns the first violation of the fixed fields, option boundaries, overload,
/// or message type rules (RFC 2131 §3, §4.1 and RFC 2132 §9.3, §9.6).
pub fn decode(bytes: &[u8]) -> Result<Message, Reject> {
    let header = fixed(bytes)?;
    let (overload, joined) = areas(bytes)?;
    let kind = kind(joined)?;
    Ok(Message {
        header,
        overload,
        kind,
    })
}

/// What begins at a position of an option area (RFC 2132 §2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Next {
    /// An 'end' option, the end of the area, or an option that runs past
    /// the end of the area: nothing more is read.
    Stop,
    /// A pad option, one octet.
    Pad,
    /// An option with this code, whose value is `len` octets from `at`.
    Instance { code: u8, at: usize, len: usize },
}

/// What begins at `at` in the area `bytes[..end]`. `end` is at most
/// `bytes.len()`.
const fn next(bytes: &[u8], at: usize, end: usize) -> Next {
    if at >= end {
        return Next::Stop;
    }
    let code = bytes[at];
    if code == 0 {
        return Next::Pad;
    }
    if code == 255 {
        return Next::Stop;
    }
    if end - at < 2 {
        return Next::Stop;
    }
    let len = bytes[at + 1] as usize;
    if end - at - 2 < len {
        return Next::Stop;
    }
    Next::Instance {
        code,
        at: at + 2,
        len,
    }
}

/// One option code's value as it is gathered from the option areas: whether
/// an instance came, the octets written to the front of the output so far,
/// and whether every one of them fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Gathered {
    seen: bool,
    len: usize,
    fits: bool,
}

impl Gathered {
    const NONE: Self = Self {
        seen: false,
        len: 0,
        fits: true,
    };
}

/// One more instance, the `n` octets of `bytes` from `at`, written to `out`
/// after the octets gathered so far.
fn keep(bytes: &[u8], at: usize, n: usize, out: &mut [u8], found: Gathered) -> Gathered {
    if !found.fits {
        return found;
    }
    if found.len > out.len() {
        return Gathered {
            seen: true,
            len: found.len,
            fits: false,
        };
    }
    if out.len() - found.len < n {
        return Gathered {
            seen: true,
            len: found.len,
            fits: false,
        };
    }
    out[found.len..found.len + n].copy_from_slice(&bytes[at..at + n]);
    Gathered {
        seen: true,
        len: found.len + n,
        fits: true,
    }
}

/// The instances of option `code` in the area `bytes[start..end]`, each
/// written to `out` after the octets gathered so far, in the order they
/// come (RFC 3396 §7). `end` is at most `bytes.len()`.
fn gather(
    bytes: &[u8],
    start: usize,
    end: usize,
    code: u8,
    out: &mut [u8],
    so_far: Gathered,
) -> Gathered {
    let mut found = so_far;
    let mut at = start;
    let mut going = true;
    while going {
        match next(bytes, at, end) {
            Next::Stop => going = false,
            Next::Pad => at += 1,
            Next::Instance {
                code: this,
                at: value,
                len,
            } => {
                if this == code {
                    found = keep(bytes, value, len, out, found);
                }
                at = value + len;
            }
        }
    }
    found
}

/// An overloaded field at `start..end` gathered, or nothing more when the
/// field is not overloaded.
fn gather_field(
    bytes: &[u8],
    used: bool,
    start: usize,
    end: usize,
    code: u8,
    out: &mut [u8],
    so_far: Gathered,
) -> Gathered {
    if used {
        gather(bytes, start, end, code, out, so_far)
    } else {
        so_far
    }
}

/// The value `option` finds for a code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    /// No instance of the option is in the message.
    Absent,
    /// The value is this many octets at the front of the output.
    Held(usize),
    /// The output is shorter than the value. A value is never longer than
    /// its payload.
    NoRoom,
}

/// Writes the joined value of option `code` to the front of `out`.
///
/// Pass the `overload` reported by `decode` for this payload. Instances are
/// joined from the options field, then `file`, then `sname`
/// (RFC 2131 §4.1 and RFC 3396 §5, §7).
pub fn option(bytes: &[u8], overload: Overload, code: u8, out: &mut [u8]) -> Value {
    if bytes.len() < MIN_MESSAGE {
        return Value::Absent;
    }
    let options = gather(bytes, MIN_MESSAGE, bytes.len(), code, out, Gathered::NONE);
    let file = gather_field(
        bytes,
        overload.file(),
        FILE_AT,
        OPTIONS_AT,
        code,
        out,
        options,
    );
    let sname = gather_field(bytes, overload.sname(), SNAME_AT, FILE_AT, code, out, file);
    if !sname.seen {
        return Value::Absent;
    }
    if !sname.fits {
        return Value::NoRoom;
    }
    Value::Held(sname.len)
}

/// Where every option's value is in one payload, from one pass over its
/// option areas (RFC 2131 §4.1, RFC 3396 §5).
///
/// For each code: its instances counted up to two, and the position and
/// length of the first. A value of one instance is read where it is; only a
/// value split over several instances (RFC 3396 §7) is gathered, by `option`.
#[derive(Clone, Debug)]
pub struct Index {
    count: [u8; 256],
    at: [u16; 256],
    len: [u8; 256],
}

impl Default for Index {
    fn default() -> Self {
        Self::new()
    }
}

impl Index {
    /// An index of no instances.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            count: [0; 256],
            at: [0; 256],
            len: [0; 256],
        }
    }

    /// One more instance of `code`, its value the `len` octets from `at`.
    /// `at` is below 65536 and `len` below 256.
    const fn note(&mut self, code: u8, at: usize, len: usize) {
        let i = code as usize;
        if self.count[i] == 0 {
            self.count[i] = 1;
            self.at[i] = at as u16;
            self.len[i] = len as u8;
        } else {
            self.count[i] = 2;
        }
    }

    /// The instances of the area `bytes[start..end]`, in the order they
    /// come. `end` is at most `bytes.len()`.
    const fn area(&mut self, bytes: &[u8], start: usize, end: usize) {
        let mut at = start;
        let mut going = true;
        while going {
            match next(bytes, at, end) {
                Next::Stop => going = false,
                Next::Pad => at += 1,
                Next::Instance {
                    code,
                    at: value,
                    len,
                } => {
                    self.note(code, value, len);
                    at = value + len;
                }
            }
        }
    }

    /// Indexes a payload `decode` read with `overload`: the options field,
    /// then 'file', then 'sname' when they hold options. A payload `decode`
    /// rejects for its size indexes as no instances.
    pub const fn build(&mut self, bytes: &[u8], overload: Overload) {
        self.count = [0; 256];
        if bytes.len() < MIN_MESSAGE {
            return;
        }
        if bytes.len() > MAX_MESSAGE {
            return;
        }
        self.area(bytes, MIN_MESSAGE, bytes.len());
        if overload.file() {
            self.area(bytes, FILE_AT, OPTIONS_AT);
        }
        if overload.sname() {
            self.area(bytes, SNAME_AT, FILE_AT);
        }
    }

    /// Whether the indexed payload has an instance of option `code`, so
    /// that `locate` does not find it `Absent`: one table read, with no
    /// look at the payload.
    #[must_use]
    pub const fn has(&self, code: u8) -> bool {
        self.count[code as usize] != 0
    }
}

/// Where `locate` finds a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Located {
    /// No instance of the option is in the message.
    Absent,
    /// One instance: the value is the payload's octets from the first
    /// position, the second many.
    At(usize, usize),
    /// Several instances: the value, joined, is this many octets at the
    /// front of the output.
    Held(usize),
    /// Several instances, and the output is shorter than their value.
    NoRoom,
}

/// The value of option `code` in a payload that `index` indexes and
/// `decode` read with `overload` (RFC 3396 §7): in place when one instance
/// holds it, else gathered to the front of `out` by `option`.
pub fn locate(
    bytes: &[u8],
    overload: Overload,
    index: &Index,
    code: u8,
    out: &mut [u8],
) -> Located {
    let i = code as usize;
    let count = index.count[i];
    if count == 0 {
        return Located::Absent;
    }
    if count == 1 {
        return Located::At(index.at[i] as usize, index.len[i] as usize);
    }
    match option(bytes, overload, code, out) {
        Value::Held(n) => Located::Held(n),
        Value::Absent => Located::Absent,
        Value::NoRoom => Located::NoRoom,
    }
}

/// Every octet but NUL: the text of 'sname' and 'file' ends at the first
/// NUL (RFC 2131 Table 1, "null terminated string").
struct Text;

impl Class for Text {
    fn has(byte: u8) -> bool {
        byte != 0
    }
}

/// The octets of the field `bytes[start..end]` before its first NUL, or
/// the whole field when it has none.
fn text(bytes: &[u8], start: usize, end: usize) -> &[u8] {
    let field = &bytes[start..end];
    let n = leading::<Text>(field);
    &field[..n]
}

/// 'chaddr', all 16 octets (RFC 2131 Figure 1), of a payload `decode` read.
#[must_use]
pub fn chaddr(bytes: &[u8]) -> &[u8] {
    &bytes[CHADDR_AT..SNAME_AT]
}

/// The text of 'sname' (RFC 2131 Table 1) of a payload `decode` read, when
/// its overload leaves 'sname' a server host name.
#[must_use]
pub fn sname(bytes: &[u8]) -> &[u8] {
    text(bytes, SNAME_AT, FILE_AT)
}

/// The text of 'file' (RFC 2131 Table 1) of a payload `decode` read, when
/// its overload leaves 'file' a boot file name.
#[must_use]
pub fn file(bytes: &[u8]) -> &[u8] {
    text(bytes, FILE_AT, OPTIONS_AT)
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
        let mut wire = fixture(&[53, 0, 52, 1, 3, 53, 1, 5, 255]);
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
        let mut too_long = fixture(&[]);
        too_long.resize(MAX_MESSAGE + 1, 0);
        assert_eq!(decode(&too_long), Err(Reject::TooLong));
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
    fn option_values_agree_with_an_independent_codec() {
        let mut theirs = v4::Message::default();
        theirs.set_chaddr(&[1, 2, 3, 4, 5, 6]);
        theirs
            .opts_mut()
            .insert(v4::DhcpOption::MessageType(v4::MessageType::Request));
        theirs
            .opts_mut()
            .insert(v4::DhcpOption::RequestedIpAddress([10, 0, 0, 7].into()));
        theirs
            .opts_mut()
            .insert(v4::DhcpOption::ClientIdentifier(vec![1, 2, 3, 4, 5, 6, 7]));
        let mut wire = Vec::new();
        assert!(theirs.encode(&mut Encoder::new(&mut wire)).is_ok());
        let ours = decode(&wire);
        assert!(ours.is_ok());
        let Ok(ours) = ours else { return };
        let back = v4::Message::decode(&mut Decoder::new(&wire));
        assert!(back.is_ok());
        let Ok(back) = back else { return };
        let mut out = vec![0; wire.len()];
        let address = option(&wire, ours.overload, 50, &mut out);
        let Value::Held(n) = address else {
            panic!("option 50 is absent")
        };
        assert!(matches!(
            back.opts().get(v4::OptionCode::RequestedIpAddress),
            Some(v4::DhcpOption::RequestedIpAddress(a)) if a.octets() == out[..n]
        ));
        let identifier = option(&wire, ours.overload, 61, &mut out);
        let Value::Held(n) = identifier else {
            panic!("option 61 is absent")
        };
        assert!(matches!(
            back.opts().get(v4::OptionCode::ClientIdentifier),
            Some(v4::DhcpOption::ClientIdentifier(id)) if id[..] == out[..n]
        ));
        assert_eq!(option(&wire, ours.overload, 12, &mut out), Value::Absent);
        assert_eq!(chaddr(&wire)[..6], back.chaddr()[..6]);
        assert_eq!(
            option(&wire, ours.overload, 61, &mut out[..3]),
            Value::NoRoom
        );
    }

    #[test]
    fn split_values_join_across_the_areas() {
        // One value in one instance, and the same value split over the
        // options field, 'file' and 'sname' (RFC 3396 §5).
        let whole = fixture(&[53, 1, 5, 224, 5, 1, 2, 3, 4, 5, 255]);
        let mut split = fixture(&[53, 1, 5, 52, 1, 3, 224, 2, 1, 2, 255]);
        split[FILE_AT..FILE_AT + 5].copy_from_slice(&[224, 2, 3, 4, 255]);
        split[SNAME_AT..SNAME_AT + 5].copy_from_slice(&[0, 224, 1, 5, 255]);
        let (Ok(a), Ok(b)) = (decode(&whole), decode(&split)) else {
            panic!("a payload has no reading")
        };
        let mut first = vec![0; whole.len()];
        let mut second = vec![0; split.len()];
        let one = option(&whole, a.overload, 224, &mut first);
        let two = option(&split, b.overload, 224, &mut second);
        let (Value::Held(n), Value::Held(m)) = (one, two) else {
            panic!("option 224 is absent")
        };
        assert_eq!(first[..n], second[..m]);
        assert_eq!(option(&split, b.overload, 0, &mut second), Value::Absent);
        assert_eq!(option(&split, b.overload, 255, &mut second), Value::Absent);
    }

    #[test]
    fn located_values_are_the_gathered_values() {
        // Every code of a payload with whole values and one with a value
        // split over the three areas: `locate` finds what `option` gathers.
        let whole = fixture(&[53, 1, 5, 224, 5, 1, 2, 3, 4, 5, 0, 54, 4, 10, 0, 0, 1, 255]);
        let mut split = fixture(&[53, 1, 5, 52, 1, 3, 224, 2, 1, 2, 51, 0, 255]);
        split[FILE_AT..FILE_AT + 5].copy_from_slice(&[224, 2, 3, 4, 255]);
        split[SNAME_AT..SNAME_AT + 5].copy_from_slice(&[0, 224, 1, 5, 255]);
        for wire in [whole, split] {
            let Ok(reading) = decode(&wire) else {
                panic!("a payload has no reading")
            };
            let mut index = Index::new();
            index.build(&wire, reading.overload);
            let mut gathered = vec![0; wire.len()];
            let mut out = vec![0; wire.len()];
            for code in 0..=255u8 {
                let expected = match option(&wire, reading.overload, code, &mut gathered) {
                    Value::Held(n) => Some(gathered[..n].to_vec()),
                    Value::Absent => None,
                    Value::NoRoom => panic!("the output is as long as the payload"),
                };
                let found = match locate(&wire, reading.overload, &index, code, &mut out) {
                    Located::At(at, n) => Some(wire[at..at + n].to_vec()),
                    Located::Held(n) => Some(out[..n].to_vec()),
                    Located::Absent => None,
                    Located::NoRoom => panic!("the output is as long as the payload"),
                };
                assert_eq!(found, expected, "option {code}");
            }
        }
    }

    #[test]
    fn text_ends_at_the_first_nul() {
        let mut wire = fixture(&[53, 1, 1, 255]);
        wire[SNAME_AT..SNAME_AT + 4].copy_from_slice(b"host");
        wire[FILE_AT..OPTIONS_AT].fill(b'f');
        assert_eq!(sname(&wire), b"host");
        assert_eq!(file(&wire).len(), OPTIONS_AT - FILE_AT);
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
