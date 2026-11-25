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

/// Option kinds defined by RFC 2132 §§3-9.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OptionKind {
    /// Code not assigned a rule by RFC 2132 (62, 63, 77..=127, 0, 255).
    Undefined,
    /// §3.3 subnet mask: 4-octet non-zero contiguous CIDR mask.
    SubnetMask,
    /// Single 4-octet address.
    Addr,
    /// Multiple of 4 octets, at least `min`.
    Addrs(usize),
    /// §4.3 policy filter: address/mask pairs, multiple of 8, at least 8.
    Pairs,
    /// §5.8 static routes: non-zero destination / router pairs, multiple of 8, at least 8.
    StaticRoutes,
    /// 4-octet integer or duration.
    Word,
    /// 2-octet unsigned integer, at least `lo`.
    U16Min(u16),
    /// 1-octet unsigned integer, at least `lo`.
    U8Min(u8),
    /// 1-octet switch: 0 or 1.
    Flag,
    /// Non-empty text; NVT ASCII when `true`.
    Text(bool),
    /// Opaque octets, at least `min`.
    Opaque(usize),
    /// §4.7 MTU plateau: nondecreasing 16-bit values >= 68, multiple of 2, at least 2.
    Plateau,
    /// §9.6 DHCP message type: 1..=8.
    MessageType,
    /// §9.3 option overload: 1..=3.
    Overload,
    /// §8.7 `NetBIOS` node type: 1, 2, 4 or 8.
    NodeType,
    /// §9.14 client identifier: at least 2 octets.
    ClientId,
    /// §9.8 parameter request list: at least 1 octet, no pad (0) or end (255).
    Codes,
    /// §3.14 host name: RFC 1035 characters after stripping trailing NULs.
    HostName,
    /// §8.8 `NetBIOS` scope name (RFC 1001 §§9, 14.1).
    NetbiosScope,
}

/// Maps an option code to its RFC 2132 kind (`Dhcp.kindOf`).
const fn option_kind(code: u8) -> OptionKind {
    match code {
        1 => OptionKind::SubnetMask,
        2 | 24 | 35 | 38 | 51 | 58 | 59 => OptionKind::Word,
        3..=11 | 41 | 42 | 44 | 45 | 48 | 49 | 65 | 69..=76 => OptionKind::Addrs(4),
        12 => OptionKind::HostName,
        13 => OptionKind::U16Min(0),
        14 | 17 | 40 | 56 | 64 => OptionKind::Text(true),
        15 | 18 | 66 | 67 => OptionKind::Text(false),
        16 | 28 | 32 | 50 | 54 => OptionKind::Addr,
        19 | 20 | 27 | 29..=31 | 34 | 36 | 39 => OptionKind::Flag,
        21 => OptionKind::Pairs,
        22 | 57 => OptionKind::U16Min(576),
        23 | 37 => OptionKind::U8Min(1),
        25 => OptionKind::Plateau,
        26 => OptionKind::U16Min(68),
        33 => OptionKind::StaticRoutes,
        43 | 60 => OptionKind::Opaque(1),
        46 => OptionKind::NodeType,
        47 => OptionKind::NetbiosScope,
        52 => OptionKind::Overload,
        53 => OptionKind::MessageType,
        55 => OptionKind::Codes,
        61 => OptionKind::ClientId,
        68 => OptionKind::Addrs(0),
        128..=254 => OptionKind::Opaque(0),
        _ => OptionKind::Undefined,
    }
}

/// Whether `code` is an NVT ASCII text option (RFC 2132 §2: codes 14, 17, 40,
/// 56 and 64).
#[must_use]
pub const fn is_nvt_text_option(code: u8) -> bool {
    matches!(code, 14 | 17 | 40 | 56 | 64)
}

/// Whether a joined value length `len` meets the RFC 2132 length rule of
/// option `code` (`Dhcp.Kind.lengthOk`), or `true` when RFC 2132 defines no
/// rule for `code`.
#[must_use]
pub const fn option_length_ok(code: u8, len: usize) -> bool {
    match option_kind(code) {
        OptionKind::Undefined => true,
        OptionKind::SubnetMask | OptionKind::Addr | OptionKind::Word => len == 4,
        OptionKind::Addrs(min) => (len >= min) & len.is_multiple_of(4),
        OptionKind::Pairs | OptionKind::StaticRoutes => (len >= 8) & len.is_multiple_of(8),
        OptionKind::U16Min(_) => len == 2,
        OptionKind::U8Min(_)
        | OptionKind::Flag
        | OptionKind::MessageType
        | OptionKind::Overload
        | OptionKind::NodeType => len == 1,
        OptionKind::Text(_)
        | OptionKind::Codes
        | OptionKind::HostName
        | OptionKind::NetbiosScope => len >= 1,
        OptionKind::Opaque(min) => len >= min,
        OptionKind::Plateau => (len >= 2) & len.is_multiple_of(2),
        OptionKind::ClientId => len >= 2,
    }
}

/// Length of `value` with trailing NUL octets removed (RFC 2132 §2).
const fn stripped_len(value: &[u8]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < value.len() {
        if value[i] != 0 {
            n = i + 1;
        }
        i += 1;
    }
    n
}

/// Every octet of `value[..n]` is non-zero NVT ASCII (`1..=127`).
const fn ascii_ok(value: &[u8], n: usize) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < n {
        let b = value[i];
        ok &= (b > 0) & (b < 128);
        i += 1;
    }
    ok
}

/// RFC 1035 §2.3.1 host name character: letter, digit, '-' or '.'.
const fn host_char(x: u8) -> bool {
    if x == 45 {
        return true;
    }
    if x == 46 {
        return true;
    }
    if x < 48 {
        return false;
    }
    if x <= 57 {
        return true;
    }
    if x < 65 {
        return false;
    }
    if x <= 90 {
        return true;
    }
    if x < 97 {
        return false;
    }
    x <= 122
}

/// Every octet of `value[..n]` is an RFC 1035 host name character.
const fn host_chars_ok(value: &[u8], n: usize) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < n {
        ok &= host_char(value[i]);
        i += 1;
    }
    ok
}

/// `NetBIOS` scope name check (RFC 2132 §8.8, RFC 1001 §§9 and 14.1).
const fn netbios_ok(value: &[u8], n: usize) -> bool {
    if !host_chars_ok(value, n) {
        return false;
    }
    let mut label = 0usize;
    let mut ok = true;
    let mut i = 0;
    while i < n {
        if value[i] == 46 {
            ok &= (label > 0) & (label <= 63);
            label = 0;
        } else {
            label += 1;
        }
        i += 1;
    }
    if !ok {
        return false;
    }
    if label > 63 {
        return false;
    }
    if n == 0 {
        return true;
    }
    let dot = if value[n - 1] == 46 { 1 } else { 0 };
    n + 35 - dot <= 255
}

/// RFC 2132 §5.8: no static route destination is 0.0.0.0.
const fn routes_ok(value: &[u8]) -> bool {
    let mut ok = true;
    let mut at = 0;
    while at + 8 <= value.len() {
        ok &= be32(value, at) != 0;
        at += 8;
    }
    ok
}

/// RFC 2132 §4.7: MTU plateau sizes are >= 68 and nondecreasing.
const fn plateau_ok(value: &[u8]) -> bool {
    let mut ok = true;
    let mut previous = 0u16;
    let mut at = 0;
    while at + 2 <= value.len() {
        let size = be16(value, at);
        ok &= (size >= 68) & (size >= previous);
        previous = size;
        at += 2;
    }
    ok
}

/// RFC 2132 §9.8: parameter request list carries no pad (0) or end (255).
const fn codes_ok(value: &[u8]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < value.len() {
        let b = value[i];
        ok &= (b != 0) & (b != 255);
        i += 1;
    }
    ok
}

/// Whether `value` is a valid non-zero contiguous CIDR subnet mask (RFC 2132 §3.3).
const fn subnet_mask_ok(value: &[u8]) -> bool {
    let w = be32(value, 0);
    if w == 0 {
        return false;
    }
    let inv = !w;
    (inv & (inv + 1)) == 0
}

/// Whether `value` begins with the magic cookie 99, 130, 83, 99 (RFC 2131
/// §3).
const fn begins_with_cookie(value: &[u8]) -> bool {
    if value.len() < 4 {
        return false;
    }
    if value[0] != 99 {
        return false;
    }
    if value[1] != 130 {
        return false;
    }
    if value[2] != 83 {
        return false;
    }
    value[3] == 99
}

/// Whether `value` is "Encapsulated vendor-specific options" (RFC 2132 §8.4).
///
/// That is code/length/value fields "of identical syntax to the DHCP
/// options field", no option running past the end of `value`, and no
/// "magic cookie" field at its start.
#[must_use]
pub fn encapsulated(value: &[u8]) -> bool {
    if begins_with_cookie(value) {
        return false;
    }
    let area = scan(value, 0, value.len());
    !area.overran()
}

/// Whether RFC 2132 defines option `code` (`Dhcp.kindOf` gives it a rule):
/// codes 1 to 61 and 64 to 76, and the site-specific codes 128 to 254
/// (§2).
#[must_use]
pub const fn option_defined(code: u8) -> bool {
    !matches!(option_kind(code), OptionKind::Undefined)
}

/// Whether `value` meets the RFC 2132 length and value rules for option `code`
/// (`Dhcp.Kind.decode` succeeds), or `true` when RFC 2132 defines no rule for
/// `code`.
#[must_use]
pub const fn option_valid(code: u8, value: &[u8]) -> bool {
    if !option_length_ok(code, value.len()) {
        return false;
    }
    match option_kind(code) {
        OptionKind::Undefined
        | OptionKind::Addr
        | OptionKind::Addrs(_)
        | OptionKind::Pairs
        | OptionKind::Word
        | OptionKind::Opaque(_)
        | OptionKind::ClientId => true,
        OptionKind::SubnetMask => subnet_mask_ok(value),
        OptionKind::StaticRoutes => routes_ok(value),
        OptionKind::U16Min(lo) => be16(value, 0) >= lo,
        OptionKind::U8Min(lo) => value[0] >= lo,
        OptionKind::Flag => value[0] <= 1,
        OptionKind::Text(nvt) => {
            let s = stripped_len(value);
            if s == 0 {
                false
            } else if nvt {
                ascii_ok(value, s)
            } else {
                true
            }
        }
        OptionKind::Plateau => plateau_ok(value),
        OptionKind::MessageType => matches!(value[0], 1..=8),
        OptionKind::Overload => matches!(value[0], 1..=3),
        OptionKind::NodeType => matches!(value[0], 1 | 2 | 4 | 8),
        OptionKind::Codes => codes_ok(value),
        OptionKind::HostName => {
            let s = stripped_len(value);
            if s == 0 {
                false
            } else {
                host_chars_ok(value, s)
            }
        }
        OptionKind::NetbiosScope => netbios_ok(value, stripped_len(value)),
    }
}

/// Whether `addr` is a host address before subnet checks (RFC 1122 §3.2.1.3).
const fn host_address(addr: u32) -> bool {
    let first = addr >> 24;
    (first != 0) & (first != 127) & ((addr >> 28) < 14)
}

/// Whether `addr` is a legal broadcast address under optional subnet `mask`
/// (RFC 2132 §5.3, RFC 1122 §3.2.1.3, RFC 1812 §4.2.2.11).
#[must_use]
pub const fn legal_broadcast(mask: Option<u32>, addr: u32) -> bool {
    if addr == 0xffff_ffff {
        return true;
    }
    if !host_address(addr) {
        return false;
    }
    match mask {
        Some(sm) => {
            let host = !sm;
            if host == 0 {
                return false;
            }
            let net = addr & sm;
            let reserved_net = (net == 0) | (net == sm);
            ((host & (host - 1)) != 0) & ((addr | sm) == 0xffff_ffff) & !reserved_net
        }
        None => (addr & 3) == 3,
    }
}

/// Fixed fields of a DHCP message to encode (RFC 2131 Figure 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fixed {
    /// Fixed header fields before 'chaddr'.
    pub header: Header,
    /// All 16 octets of 'chaddr'.
    pub chaddr: [u8; 16],
    /// Which fixed fields hold options besides the options field.
    pub overload: Overload,
}

/// One option to encode: its code (`1..=254`) and its value range inside a
/// caller-supplied value buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionEntry {
    /// Option code (`1..=254`).
    pub code: u8,
    /// Start offset of the value inside the values slice.
    pub start: usize,
    /// Length of the value in octets.
    pub len: usize,
}

/// Why a DHCP message cannot be encoded into the output buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// Output buffer is too small for the message or requested minimum length.
    NoRoom,
    /// 'op' is neither BOOTREQUEST (1) nor BOOTREPLY (2).
    BadOp,
    /// 'hlen' is above 16.
    BadHlen,
    /// 'sname' or 'file' text is too long or contains an embedded NUL.
    BadText,
    /// An option code is 0, 255, duplicated, or its slice is out of bounds.
    BadOption,
    /// Option 52 disagrees with `Fixed::overload`.
    BadOverload,
    /// Option 53 is absent or invalid, or disagrees with 'op'.
    BadMessageType,
    /// An option value fails RFC 2132 length/value or broadcast-address rules.
    BadValue,
}

/// Whether `bytes` contains no NUL octet.
const fn no_nul(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether one option entry violates RFC 2132 §2 by ending an NVT ASCII value
/// with a NUL octet.
const fn entry_has_trailing_nul(entry: OptionEntry, values: &[u8]) -> bool {
    if !is_nvt_text_option(entry.code) {
        return false;
    }
    if entry.len == 0 {
        return false;
    }
    if entry.start > values.len() {
        return false;
    }
    if entry.len > values.len() - entry.start {
        return false;
    }
    values[entry.start + entry.len - 1] == 0
}

/// Checks RFC 2132 §2: no NVT ASCII option in `options` ends with a NUL octet
/// (`Dhcp.TextNulFree`).
#[must_use]
pub const fn text_nul_free(options: &[OptionEntry], values: &[u8]) -> bool {
    let mut i = 0;
    while i < options.len() {
        if entry_has_trailing_nul(options[i], values) {
            return false;
        }
        i += 1;
    }
    true
}

/// Writes a big-endian 16-bit integer at `out[at..at + 2]`.
const fn write_be16(out: &mut [u8], at: usize, value: u16) {
    out[at] = (value >> 8) as u8;
    out[at + 1] = value as u8;
}

/// Writes a big-endian 32-bit integer at `out[at..at + 4]`.
const fn write_be32(out: &mut [u8], at: usize, value: u32) {
    out[at] = (value >> 24) as u8;
    out[at + 1] = (value >> 16) as u8;
    out[at + 2] = (value >> 8) as u8;
    out[at + 3] = value as u8;
}

/// The wire value octet of option 52 for `overload`, or 0 for `Overload::None`.
const fn overload_octet(overload: Overload) -> u8 {
    match overload {
        Overload::None => 0,
        Overload::File => 1,
        Overload::Sname => 2,
        Overload::Both => 3,
    }
}

/// Validates and writes the 236-octet fixed header and 4-octet magic cookie
/// into `out[..MIN_MESSAGE]`.
fn write_fixed(
    fixed: &Fixed,
    sname: &[u8],
    file: &[u8],
    out: &mut [u8],
) -> Result<(), EncodeError> {
    if out.len() < MIN_MESSAGE {
        return Err(EncodeError::NoRoom);
    }
    if !known_op(fixed.header.op) {
        return Err(EncodeError::BadOp);
    }
    if fixed.header.hlen > 16 {
        return Err(EncodeError::BadHlen);
    }
    let ov = fixed.overload;
    if !ov.sname() {
        if sname.len() > 63 {
            return Err(EncodeError::BadText);
        }
        if !no_nul(sname) {
            return Err(EncodeError::BadText);
        }
    }
    if !ov.file() {
        if file.len() > 127 {
            return Err(EncodeError::BadText);
        }
        if !no_nul(file) {
            return Err(EncodeError::BadText);
        }
    }
    write_header_bytes(fixed, sname, file, out);
    Ok(())
}

/// Writes validated fixed header bytes, 'chaddr', 'sname', 'file' and cookie.
fn write_header_bytes(fixed: &Fixed, sname: &[u8], file: &[u8], out: &mut [u8]) {
    out[0] = fixed.header.op;
    out[1] = fixed.header.htype;
    out[2] = fixed.header.hlen;
    out[3] = fixed.header.hops;
    write_be32(out, 4, fixed.header.xid);
    write_be16(out, 8, fixed.header.secs);
    write_be16(out, 10, fixed.header.flags);
    write_be32(out, 12, fixed.header.ciaddr);
    write_be32(out, 16, fixed.header.yiaddr);
    write_be32(out, 20, fixed.header.siaddr);
    write_be32(out, 24, fixed.header.giaddr);
    out[CHADDR_AT..SNAME_AT].copy_from_slice(&fixed.chaddr);
    out[SNAME_AT..OPTIONS_AT].fill(0);
    let ov = fixed.overload;
    if !ov.sname() {
        out[SNAME_AT..SNAME_AT + sname.len()].copy_from_slice(sname);
    }
    if !ov.file() {
        out[FILE_AT..FILE_AT + file.len()].copy_from_slice(file);
    }
    out[OPTIONS_AT] = 99;
    out[OPTIONS_AT + 1] = 130;
    out[OPTIONS_AT + 2] = 83;
    out[OPTIONS_AT + 3] = 99;
}

/// Writes one TLV chunk `[code, chunk.len(), chunk...]` at `out[pos..]`.
fn write_tlv(out: &mut [u8], pos: usize, code: u8, chunk: &[u8]) -> usize {
    out[pos] = code;
    out[pos + 1] = chunk.len() as u8;
    out[pos + 2..pos + 2 + chunk.len()].copy_from_slice(chunk);
    pos + 2 + chunk.len()
}

/// Incremental wire writer for a DHCP message (RFC 2131 §4.1, RFC 2132,
/// RFC 3396). Holds write cursors into the options, 'file' and 'sname' areas;
/// pass the same output buffer to every call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Writer {
    limit: usize,
    opt_pos: usize,
    file_pos: usize,
    sname_pos: usize,
    overload: Overload,
}

impl Writer {
    /// Starts a DHCP message in `out`, writing the fixed header, magic cookie,
    /// and option 52 when `fixed.overload` uses 'file' or 'sname'.
    ///
    /// # Errors
    ///
    /// Returns [`EncodeError`] if `out` is too small or the fixed fields or
    /// text fields are invalid.
    pub fn start(
        fixed: &Fixed,
        sname: &[u8],
        file: &[u8],
        out: &mut [u8],
    ) -> Result<Self, EncodeError> {
        write_fixed(fixed, sname, file, out)?;
        let limit = if out.len() > MAX_MESSAGE {
            MAX_MESSAGE
        } else {
            out.len()
        };
        if limit <= MIN_MESSAGE {
            return Err(EncodeError::NoRoom);
        }
        let ov = fixed.overload;
        let mut opt_pos = MIN_MESSAGE;
        if ov.file() | ov.sname() {
            if limit - opt_pos < 4 {
                return Err(EncodeError::NoRoom);
            }
            let code_byte = [overload_octet(ov)];
            opt_pos = write_tlv(out, opt_pos, 52, &code_byte);
        }
        Ok(Self {
            limit,
            opt_pos,
            file_pos: FILE_AT,
            sname_pos: SNAME_AT,
            overload: ov,
        })
    }

    /// Writes as many chunks of `value[from..]` as fit into the area
    /// `out[*pos..end]` (reserving one octet at `end` for the 'end' option),
    /// returning the new offset into `value`.
    fn spill_area(
        code: u8,
        value: &[u8],
        from: usize,
        pos: &mut usize,
        end: usize,
        out: &mut [u8],
    ) -> usize {
        let mut at = from;
        if value.is_empty() {
            if end - *pos >= 2 {
                *pos = write_tlv(out, *pos, code, &[]);
                return 1;
            }
            return 0;
        }
        while at < value.len() {
            let room = end - *pos;
            if room < 3 {
                return at;
            }
            let max_data = room - 2;
            let rem = value.len() - at;
            let cap = if max_data < 255 { max_data } else { 255 };
            let take = if rem < cap { rem } else { cap };
            *pos = write_tlv(out, *pos, code, &value[at..at + take]);
            at += take;
        }
        at
    }

    /// Appends option `code` with `value`, splitting into <= 255-octet chunks
    /// and spilling into overloaded 'file' and 'sname' when needed
    /// (RFC 3396 §§5-6).
    ///
    /// # Errors
    ///
    /// Returns [`EncodeError::BadOption`] for codes 0, 52 or 255, or
    /// [`EncodeError::NoRoom`] if the value does not fit; the message then
    /// holds none of it (RFC 3396, abstract: the parts are "concatenated
    /// together to form a single option prior to processing", so a part
    /// alone would be read as the whole value).
    pub fn option(&mut self, code: u8, value: &[u8], out: &mut [u8]) -> Result<(), EncodeError> {
        if (code == 0) | (code == 52) | (code == 255) {
            return Err(EncodeError::BadOption);
        }
        if out.len() < self.limit {
            return Err(EncodeError::NoRoom);
        }
        let before = *self;
        let target = if value.is_empty() { 1 } else { value.len() };
        let mut at = Self::spill_area(code, value, 0, &mut self.opt_pos, self.limit - 1, out);
        if (at < target) & self.overload.file() {
            at = Self::spill_area(code, value, at, &mut self.file_pos, OPTIONS_AT - 1, out);
        }
        if (at < target) & self.overload.sname() {
            at = Self::spill_area(code, value, at, &mut self.sname_pos, FILE_AT - 1, out);
        }
        if at < target {
            // The parts written are past the cursors: the next option, or
            // 'end' and its padding, writes over them.
            *self = before;
            return Err(EncodeError::NoRoom);
        }
        Ok(())
    }

    /// Terminates every active option area with 'end' (255), zero-pads the
    /// remainder of overloaded 'file'/'sname' and any trailing padding up to
    /// `min_len` (`PadsAfterEnd`, RFC 2132 §3.2), and returns the message
    /// length.
    ///
    /// # Errors
    ///
    /// Returns [`EncodeError::NoRoom`] if `out` is too short for `min_len` or
    /// the 'end' octet.
    pub fn finish(self, min_len: usize, out: &mut [u8]) -> Result<usize, EncodeError> {
        if out.len() < self.limit {
            return Err(EncodeError::NoRoom);
        }
        if self.opt_pos >= self.limit {
            return Err(EncodeError::NoRoom);
        }
        out[self.opt_pos] = 255;
        let mut total = self.opt_pos + 1;
        if min_len > total {
            if min_len > self.limit {
                return Err(EncodeError::NoRoom);
            }
            out[total..min_len].fill(0);
            total = min_len;
        }
        if self.overload.file() {
            out[self.file_pos] = 255;
            out[self.file_pos + 1..OPTIONS_AT].fill(0);
        }
        if self.overload.sname() {
            out[self.sname_pos] = 255;
            out[self.sname_pos + 1..FILE_AT].fill(0);
        }
        Ok(total)
    }
}

/// Minimum TLV wire octets needed to encode an option value of length `len`
/// (each chunk holds at most 255 octets, plus 2 header octets per chunk).
const fn min_tlv_cost(len: usize) -> usize {
    if len == 0 {
        2
    } else {
        let chunks = (len - 1) / 255 + 1;
        len + 2 * chunks
    }
}

/// Remainder chunk length `1..=255` for `len > 0`, or `0` for `len == 0`.
const fn chunk_rem(len: usize) -> usize {
    if len == 0 { 0 } else { (len - 1) % 255 + 1 }
}

/// Data capacity of `space` TLV octets in one overloaded area.
const fn area_cap(space: usize) -> usize {
    space.saturating_sub(2)
}

/// State accumulated while scanning `options` in `validate_options`.
struct ValidatedOptions {
    has_52: bool,
    has_53: bool,
    mask: Option<u32>,
    bcast: Option<u32>,
    total_cost: usize,
}

/// Validates one option entry and updates `acc`.
fn validate_one_option(
    fixed: &Fixed,
    e: OptionEntry,
    values: &[u8],
    seen: &mut [bool; 256],
    acc: &mut ValidatedOptions,
) -> Result<(), EncodeError> {
    if (e.code == 0) | (e.code == 255) {
        return Err(EncodeError::BadOption);
    }
    if seen[e.code as usize] {
        return Err(EncodeError::BadOption);
    }
    seen[e.code as usize] = true;
    if e.start > values.len() {
        return Err(EncodeError::BadOption);
    }
    if e.len > values.len() - e.start {
        return Err(EncodeError::BadOption);
    }
    let val = &values[e.start..e.start + e.len];
    if !option_valid(e.code, val) {
        return Err(EncodeError::BadValue);
    }
    if e.code == 52 {
        acc.has_52 = true;
        if val[0] != overload_octet(fixed.overload) {
            return Err(EncodeError::BadOverload);
        }
    } else if e.code == 53 {
        acc.has_53 = true;
        let Some(mt) = MessageType::of(val[0]) else {
            return Err(EncodeError::BadMessageType);
        };
        if (fixed.header.op == 1) != mt.from_client() {
            return Err(EncodeError::BadMessageType);
        }
    } else if e.code == 1 {
        acc.mask = Some(be32(val, 0));
    } else if e.code == 28 {
        acc.bcast = Some(be32(val, 0));
    }
    let cost = min_tlv_cost(e.len);
    if cost > MAX_MESSAGE - acc.total_cost {
        return Err(EncodeError::NoRoom);
    }
    acc.total_cost += cost;
    Ok(())
}

/// Validates all entries in `options` against `values`, `fixed.header.op` and
/// `fixed.overload`, returning the sum of `min_tlv_cost` across all entries.
fn validate_options(
    fixed: &Fixed,
    options: &[OptionEntry],
    values: &[u8],
) -> Result<usize, EncodeError> {
    let mut seen = [false; 256];
    let mut acc = ValidatedOptions {
        has_52: false,
        has_53: false,
        mask: None,
        bcast: None,
        total_cost: 0,
    };
    let mut i = 0;
    while i < options.len() {
        validate_one_option(fixed, options[i], values, &mut seen, &mut acc)?;
        i += 1;
    }
    if !acc.has_53 {
        return Err(EncodeError::BadMessageType);
    }
    let expect_52 = fixed.overload.file() | fixed.overload.sname();
    if acc.has_52 != expect_52 {
        return Err(EncodeError::BadOverload);
    }
    if let Some(a) = acc.bcast
        && !legal_broadcast(acc.mask, a)
    {
        return Err(EncodeError::BadValue);
    }
    Ok(acc.total_cost)
}

/// Writes `value` into `out[pos..]` in chunks of at most 255 octets (or one
/// empty chunk if `value` is empty), returning the new offset.
fn write_chunks(out: &mut [u8], mut pos: usize, code: u8, value: &[u8]) -> usize {
    if value.is_empty() {
        return write_tlv(out, pos, code, &[]);
    }
    let mut at = 0;
    while at < value.len() {
        let rem = value.len() - at;
        let take = if rem < 255 { rem } else { 255 };
        pos = write_tlv(out, pos, code, &value[at..at + take]);
        at += take;
    }
    pos
}

/// DP index into the 4 × 128 × 64 table `(ef, es, f, s)`.
const fn dp_idx(ef: usize, es: usize, f: usize, s: usize) -> usize {
    ((ef * 2 + es) * 128 + f) * 64 + s
}

/// Records `val` in `table[idx]` if `val` improves the stored gain (255 = unreachable).
const fn relax(table: &mut [u8; 32_768], idx: usize, val: u8) {
    let cur = table[idx];
    if (cur == 255) | (val > cur) {
        table[idx] = val;
    }
}

/// Applies one option (length `len`) to the bonus DP table `dp -> next`.
const fn dp_step(
    dp: &[u8; 32_768],
    next: &mut [u8; 32_768],
    len: usize,
    f_cap: usize,
    s_cap: usize,
) {
    next.copy_from_slice(dp);
    let weight = chunk_rem(len) + 2;
    let exp = (len > 255) as usize;
    let mut idx = 0;
    while idx < 32_768 {
        let gain = dp[idx];
        let sname_used = idx % 64;
        let file_used = (idx / 64) % 128;
        let es = (idx / 8192) % 2;
        let ef = idx / 16_384;
        if (gain != 255) & (file_used <= f_cap) & (sname_used <= s_cap) {
            if weight <= f_cap - file_used {
                relax(
                    next,
                    dp_idx(ef | exp, es, file_used + weight, sname_used),
                    gain + weight as u8,
                );
            }
            if weight <= s_cap - sname_used {
                relax(
                    next,
                    dp_idx(ef, es | exp, file_used, sname_used + weight),
                    gain + weight as u8,
                );
            }
        }
        idx += 1;
    }
}

/// Computes the bonus DP over `options[..count]`, skipping code 52 and `skip`.
fn dp_prefix(
    options: &[OptionEntry],
    skip: usize,
    count: usize,
    f_cap: usize,
    s_cap: usize,
    dp: &mut [u8; 32_768],
    next: &mut [u8; 32_768],
) {
    dp.fill(255);
    dp[dp_idx(0, 0, 0, 0)] = 0;
    let mut i = 0;
    while i < count {
        if (i != skip) & (options[i].code != 52) {
            dp_step(dp, next, options[i].len, f_cap, s_cap);
            dp.copy_from_slice(next);
        }
        i += 1;
    }
}

/// Split allocation `(bf, bs)` for one optional split item `len` given
/// remaining space `(rem_f, rem_s)` and expandability `(ef, es)`.
const fn split_item_alloc(
    len: usize,
    rem_f: usize,
    rem_s: usize,
    ef: bool,
    es: bool,
) -> Option<(usize, usize)> {
    let r = chunk_rem(len);
    let cap_sum = area_cap(rem_f) + area_cap(rem_s);
    if r > cap_sum {
        return None;
    }
    if ef & !es {
        if rem_s >= r + 2 {
            Some((0, r + 2))
        } else if (rem_s >= 2) & (rem_f >= 2) {
            let bs = rem_s;
            let bf = r + 4 - bs;
            if bf <= rem_f { Some((bf, bs)) } else { None }
        } else {
            None
        }
    } else if rem_f >= r + 2 {
        Some((r + 2, 0))
    } else if (rem_f >= 2) & (rem_s >= 2) {
        let bf = rem_f;
        let bs = r + 4 - bf;
        if bs <= rem_s { Some((bf, bs)) } else { None }
    } else {
        None
    }
}

/// Achievable total gain from DP state `(ef, es, f, s)` with gain `g` and
/// optional skipped split item `split_len`.
const fn state_total_gain(
    g: usize,
    ef: usize,
    es: usize,
    rem_f: usize,
    rem_s: usize,
    split_len: Option<usize>,
) -> usize {
    match split_len {
        None => {
            let add_f = if ef == 1 { rem_f } else { area_cap(rem_f) };
            let add_s = if es == 1 { rem_s } else { area_cap(rem_s) };
            g + add_f + add_s
        }
        Some(len) => {
            let Some((bf, bs)) = split_item_alloc(len, rem_f, rem_s, ef == 1, es == 1) else {
                return 0;
            };
            let left_file = rem_f - bf;
            let left_sname = rem_s - bs;
            let exp = len > 255;
            let file_exp = (ef == 1) | ((bf >= 2) & exp);
            let sname_exp = (es == 1) | ((bs >= 2) & exp);
            let add_f = if file_exp {
                left_file
            } else {
                area_cap(left_file)
            };
            let add_s = if sname_exp {
                left_sname
            } else {
                area_cap(left_sname)
            };
            g + (chunk_rem(len) + 2) + add_f + add_s
        }
    }
}

/// Winning DP state `(ef, es, f, s, g)` achieving total gain >= `need`.
#[derive(Clone, Copy)]
struct DpWin {
    ef: usize,
    es: usize,
    f: usize,
    s: usize,
    g: u8,
}

/// Searches `dp` for a reachable state achieving total gain >= `need`.
const fn find_win(
    dp: &[u8; 32_768],
    f_cap: usize,
    s_cap: usize,
    need: usize,
    split_len: Option<usize>,
) -> Option<DpWin> {
    let mut idx = 0;
    while idx < 32_768 {
        let gain = dp[idx];
        let sname_used = idx % 64;
        let file_used = (idx / 64) % 128;
        let es = (idx / 8192) % 2;
        let ef = idx / 16_384;
        if (gain != 255) & (file_used <= f_cap) & (sname_used <= s_cap) {
            let total = state_total_gain(
                gain as usize,
                ef,
                es,
                f_cap - file_used,
                s_cap - sname_used,
                split_len,
            );
            if total >= need {
                return Some(DpWin {
                    ef,
                    es,
                    f: file_used,
                    s: sname_used,
                    g: gain,
                });
            }
        }
        idx += 1;
    }
    None
}

/// Finds a predecessor `(ef_prev, es_prev)` in `dp` for transitioning option
/// `len` into `file` (`in_file = true`) or `sname` (`in_file = false`).
const fn find_prev(dp: &[u8; 32_768], win: DpWin, len: usize, in_file: bool) -> Option<DpWin> {
    let w = chunk_rem(len) + 2;
    if (win.g as usize) < w {
        return None;
    }
    let exp = if len > 255 { 1 } else { 0 };
    let need_g = win.g - w as u8;
    if in_file {
        if win.f < w {
            return None;
        }
        let mut ef0 = 0;
        while ef0 < 2 {
            if (ef0 | exp) == win.ef {
                let pg = dp[dp_idx(ef0, win.es, win.f - w, win.s)];
                if (pg != 255) & (pg >= need_g) {
                    return Some(DpWin {
                        ef: ef0,
                        es: win.es,
                        f: win.f - w,
                        s: win.s,
                        g: pg,
                    });
                }
            }
            ef0 += 1;
        }
    } else {
        if win.s < w {
            return None;
        }
        let mut es0 = 0;
        while es0 < 2 {
            if (es0 | exp) == win.es {
                let pg = dp[dp_idx(win.ef, es0, win.f, win.s - w)];
                if (pg != 255) & (pg >= need_g) {
                    return Some(DpWin {
                        ef: win.ef,
                        es: es0,
                        f: win.f,
                        s: win.s - w,
                        g: pg,
                    });
                }
            }
            es0 += 1;
        }
    }
    None
}

/// Applies post-DP split item, long-option chunk expansion, and greedy fill of
/// remaining `(file, sname)` space into `(alloc_f, alloc_s)`.
const fn finish_alloc(
    options: &[OptionEntry],
    skip: usize,
    win: DpWin,
    f_cap: usize,
    s_cap: usize,
    alloc_f: &mut [u8; 256],
    alloc_s: &mut [u8; 256],
) {
    let mut rem_f = f_cap - win.f;
    let mut rem_s = s_cap - win.s;
    if skip < options.len()
        && let Some((bf, bs)) =
            split_item_alloc(options[skip].len, rem_f, rem_s, win.ef == 1, win.es == 1)
    {
        alloc_f[skip] = bf as u8;
        alloc_s[skip] = bs as u8;
        rem_f -= bf;
        rem_s -= bs;
    }
    expand_long(options, &mut rem_f, &mut rem_s, alloc_f, alloc_s);
    greedy_fill(options, rem_f, rem_s, alloc_f, alloc_s);
}

/// Expands at most one already-placed >255-octet option in `file` and `sname`
/// to absorb remaining space with zero header waste.
const fn expand_long(
    options: &[OptionEntry],
    rem_f: &mut usize,
    rem_s: &mut usize,
    alloc_f: &mut [u8; 256],
    alloc_s: &mut [u8; 256],
) {
    let mut i = 0;
    while i < options.len() {
        if options[i].len > 255 {
            if (*rem_f > 0) & (alloc_f[i] >= 2) {
                alloc_f[i] += *rem_f as u8;
                *rem_f = 0;
            }
            if (*rem_s > 0) & (alloc_s[i] >= 2) {
                alloc_s[i] += *rem_s as u8;
                *rem_s = 0;
            }
        }
        i += 1;
    }
}

/// Greedily fills remaining `(rem_f, rem_s)` with remaining payload of options
/// (other than option 52) into any area they have not yet used.
const fn greedy_fill(
    options: &[OptionEntry],
    mut rem_f: usize,
    mut rem_s: usize,
    alloc_f: &mut [u8; 256],
    alloc_s: &mut [u8; 256],
) {
    let mut i = 0;
    while i < options.len() {
        if options[i].code != 52 {
            let af = alloc_f[i] as usize;
            let as_ = alloc_s[i] as usize;
            let used = area_cap(af) + area_cap(as_);
            let mut rem_l = options[i].len.saturating_sub(used);
            let mut moved_empty = (options[i].len == 0) & ((af >= 2) | (as_ >= 2));
            let want_file = (af == 0)
                & (rem_f >= 2)
                & (((rem_l > 0) & (rem_f >= 3)) | ((options[i].len == 0) & !moved_empty));
            if want_file {
                if rem_l <= rem_f - 2 {
                    alloc_f[i] = (rem_l + 2) as u8;
                    rem_f -= rem_l + 2;
                    rem_l = 0;
                    if options[i].len == 0 {
                        moved_empty = true;
                    }
                } else {
                    alloc_f[i] = rem_f as u8;
                    rem_l -= rem_f - 2;
                    rem_f = 0;
                }
            }
            let want_sname = (as_ == 0)
                & (rem_s >= 2)
                & (((rem_l > 0) & (rem_s >= 3)) | ((options[i].len == 0) & !moved_empty));
            if want_sname {
                if rem_l <= rem_s - 2 {
                    alloc_s[i] = (rem_l + 2) as u8;
                    rem_s -= rem_l + 2;
                } else {
                    alloc_s[i] = rem_s as u8;
                    rem_s = 0;
                }
            }
        }
        i += 1;
    }
}

/// Tries to find an exact `(file, sname)` allocation with optional skipped
/// split item `skip` (`options.len()` means none).
#[allow(clippy::large_stack_arrays)]
fn try_pack_with_skip(
    options: &[OptionEntry],
    skip: usize,
    f_cap: usize,
    s_cap: usize,
    need: usize,
    alloc_f: &mut [u8; 256],
    alloc_s: &mut [u8; 256],
) -> bool {
    let mut dp = [255u8; 32_768];
    let mut next = [255u8; 32_768];
    let n = options.len();
    dp_prefix(options, skip, n, f_cap, s_cap, &mut dp, &mut next);
    let split_len = if skip < n {
        Some(options[skip].len)
    } else {
        None
    };
    let Some(mut cur) = find_win(&dp, f_cap, s_cap, need, split_len) else {
        return false;
    };
    let win = cur;
    alloc_f.fill(0);
    alloc_s.fill(0);
    let mut i = n;
    while i > 0 {
        i -= 1;
        if (i == skip) | (options[i].code == 52) {
            continue;
        }
        dp_prefix(options, skip, i, f_cap, s_cap, &mut dp, &mut next);
        let stay = dp[dp_idx(cur.ef, cur.es, cur.f, cur.s)];
        if (stay != 255) & (stay >= cur.g) {
            continue;
        }
        let w = chunk_rem(options[i].len) + 2;
        if let Some(prev) = find_prev(&dp, cur, options[i].len, true) {
            alloc_f[i] = w as u8;
            cur = prev;
        } else if let Some(prev) = find_prev(&dp, cur, options[i].len, false) {
            alloc_s[i] = w as u8;
            cur = prev;
        }
    }
    finish_alloc(options, skip, win, f_cap, s_cap, alloc_f, alloc_s);
    true
}

/// Finds an exact `(file, sname)` allocation achieving savings >= `need`.
fn pack_overload(
    options: &[OptionEntry],
    f_cap: usize,
    s_cap: usize,
    need: usize,
    alloc_f: &mut [u8; 256],
    alloc_s: &mut [u8; 256],
) -> bool {
    let n = options.len();
    if try_pack_with_skip(options, n, f_cap, s_cap, need, alloc_f, alloc_s) {
        return true;
    }
    if (f_cap < 2) | (s_cap < 2) {
        return false;
    }
    let mut k = 0;
    while k < n {
        let can_split = (options[k].code != 52) & (chunk_rem(options[k].len) <= f_cap + s_cap - 4);
        if can_split && try_pack_with_skip(options, k, f_cap, s_cap, need, alloc_f, alloc_s) {
            return true;
        }
        k += 1;
    }
    false
}

/// Emits one option across `options`, `file` and `sname` according to `(fi, si)`.
fn emit_one_allocated(
    e: OptionEntry,
    values: &[u8],
    fi: usize,
    si: usize,
    cursors: &mut [usize; 3],
    limit: usize,
    out: &mut [u8],
) -> Result<(), EncodeError> {
    let val = &values[e.start..e.start + e.len];
    let file_cap = area_cap(fi);
    let sname_cap = area_cap(si);
    let df = if e.len < file_cap { e.len } else { file_cap };
    let ds = if e.len - df < sname_cap {
        e.len - df
    } else {
        sname_cap
    };
    let opt_len = e.len - df - ds;
    if (opt_len > 0) | ((e.len == 0) & (fi < 2) & (si < 2)) {
        let need = min_tlv_cost(opt_len);
        if need > limit - 1 - cursors[0] {
            return Err(EncodeError::NoRoom);
        }
        cursors[0] = write_chunks(out, cursors[0], e.code, &val[..opt_len]);
    }
    if fi >= 2 {
        if df + 2 > OPTIONS_AT - 1 - cursors[1] {
            return Err(EncodeError::NoRoom);
        }
        cursors[1] = write_tlv(out, cursors[1], e.code, &val[opt_len..opt_len + df]);
    }
    if si >= 2 {
        if ds + 2 > FILE_AT - 1 - cursors[2] {
            return Err(EncodeError::NoRoom);
        }
        cursors[2] = write_tlv(out, cursors[2], e.code, &val[opt_len + df..e.len]);
    }
    Ok(())
}

/// Emits options according to `(alloc_f, alloc_s)` into `options`, `file` and
/// `sname` in RFC 3396 §5 interpretation order (`options`, then `file`, then
/// `sname`).
fn emit_allocated(
    fixed: &Fixed,
    options: &[OptionEntry],
    values: &[u8],
    alloc_f: &[u8; 256],
    alloc_s: &[u8; 256],
    out: &mut [u8],
) -> Result<usize, EncodeError> {
    let limit = if out.len() > MAX_MESSAGE {
        MAX_MESSAGE
    } else {
        out.len()
    };
    let mut cursors = [MIN_MESSAGE, FILE_AT, SNAME_AT];
    let ov = fixed.overload;
    if ov.file() | ov.sname() {
        let b = [overload_octet(ov)];
        cursors[0] = write_tlv(out, cursors[0], 52, &b);
    }
    let mut i = 0;
    while i < options.len() {
        let e = options[i];
        if e.code != 52 {
            emit_one_allocated(
                e,
                values,
                alloc_f[i] as usize,
                alloc_s[i] as usize,
                &mut cursors,
                limit,
                out,
            )?;
        }
        i += 1;
    }
    out[cursors[0]] = 255;
    if ov.file() {
        out[cursors[1]] = 255;
        out[cursors[1] + 1..OPTIONS_AT].fill(0);
    }
    if ov.sname() {
        out[cursors[2]] = 255;
        out[cursors[2] + 1..FILE_AT].fill(0);
    }
    Ok(cursors[0] + 1)
}

/// Emits every option into the options field in order, terminating all active
/// areas with 'end' and zero-padding overloaded 'file'/'sname'.
fn emit_direct(ov: Overload, options: &[OptionEntry], values: &[u8], out: &mut [u8]) -> usize {
    let mut pos = MIN_MESSAGE;
    let mut i = 0;
    while i < options.len() {
        let e = options[i];
        pos = write_chunks(out, pos, e.code, &values[e.start..e.start + e.len]);
        i += 1;
    }
    out[pos] = 255;
    if ov.file() {
        out[FILE_AT] = 255;
        out[FILE_AT + 1..OPTIONS_AT].fill(0);
    }
    if ov.sname() {
        out[SNAME_AT] = 255;
        out[SNAME_AT + 1..FILE_AT].fill(0);
    }
    pos + 1
}

/// Encodes a complete, RFC-conforming DHCP message into `out`, padded with
/// zero pad octets after 'end' up to at least `min_len` (`PadsAfterEnd`).
///
/// Every option is validated against RFC 2131 and RFC 2132. When the options
/// fit in the options field, they are emitted in the given order without
/// unnecessary splitting (`Whole`, `SplitsOnlyForced`); when they overflow the
/// options field and `fixed.overload` permits 'file'/'sname', an exact packing
/// places chunks in `options`, then 'file', then 'sname' (RFC 3396 §§5-6).
///
/// # Errors
///
/// Returns [`EncodeError`] if the message cannot conform or does not fit
/// within `out`.
pub fn encode_message_padded(
    fixed: &Fixed,
    sname: &[u8],
    file: &[u8],
    options: &[OptionEntry],
    values: &[u8],
    min_len: usize,
    out: &mut [u8],
) -> Result<usize, EncodeError> {
    write_fixed(fixed, sname, file, out)?;
    let total_cost = validate_options(fixed, options, values)?;
    let limit = if out.len() > MAX_MESSAGE {
        MAX_MESSAGE
    } else {
        out.len()
    };
    if (limit <= MIN_MESSAGE) | (min_len > limit) {
        return Err(EncodeError::NoRoom);
    }
    let opt_cap = limit - MIN_MESSAGE - 1;
    let len = if total_cost <= opt_cap {
        emit_direct(fixed.overload, options, values, out)
    } else {
        // RFC 2131 section 4.1: with options in 'sname' or 'file', option 52
        // (three octets) "MUST appear in the 'options' field", and 'end'
        // after it.
        if opt_cap < 3 {
            return Err(EncodeError::NoRoom);
        }
        let f_cap = if fixed.overload.file() { 127 } else { 0 };
        let s_cap = if fixed.overload.sname() { 63 } else { 0 };
        let need = total_cost - opt_cap;
        if need > f_cap + s_cap {
            return Err(EncodeError::NoRoom);
        }
        let mut alloc_f = [0u8; 256];
        let mut alloc_s = [0u8; 256];
        if !pack_overload(options, f_cap, s_cap, need, &mut alloc_f, &mut alloc_s) {
            return Err(EncodeError::NoRoom);
        }
        emit_allocated(fixed, options, values, &alloc_f, &alloc_s, out)?
    };
    if min_len > len {
        out[len..min_len].fill(0);
        Ok(min_len)
    } else {
        Ok(len)
    }
}

/// Encodes a complete, RFC-conforming DHCP message into `out` with no extra
/// trailing padding (`min_len = 0`).
///
/// # Errors
///
/// Returns [`EncodeError`] if the message cannot conform or does not fit
/// within `out`.
pub fn encode_message(
    fixed: &Fixed,
    sname: &[u8],
    file: &[u8],
    options: &[OptionEntry],
    values: &[u8],
    out: &mut [u8],
) -> Result<usize, EncodeError> {
    encode_message_padded(fixed, sname, file, options, values, 0, out)
}

/// Finds the first index `>= from` in `options` whose code equals `code`, or
/// `options.len()` if absent.
const fn find_option(options: &[OptionEntry], from: usize, code: u8) -> usize {
    let mut i = from;
    while i < options.len() {
        if options[i].code == code {
            return i;
        }
        i += 1;
    }
    options.len()
}

/// Moves `options[idx]` into position `dst` (shifting `dst..idx` right by one).
const fn move_option_to(options: &mut [OptionEntry], dst: usize, idx: usize) {
    let mut j = idx;
    while j > dst {
        options.swap(j - 1, j);
        j -= 1;
    }
}

/// Reorders `options` in place for a DHCP server reply.
///
/// Places requested options first in the client's Parameter Request List
/// (`prl`) order (RFC 2132 §9.8), while ensuring subnet mask (option 1) always
/// precedes router (option 3) when both are present (RFC 2132 §3.3).
pub const fn order_reply_options(prl: &[u8], options: &mut [OptionEntry]) {
    let mut seen = [false; 256];
    let mut prl_has_1 = false;
    let mut prl_has_3 = false;
    let mut k = 0;
    while k < prl.len() {
        if prl[k] == 1 {
            prl_has_1 = true;
        }
        if prl[k] == 3 {
            prl_has_3 = true;
        }
        k += 1;
    }
    let mut dst = 0;
    let mut i = 0;
    while i < prl.len() {
        let code = prl[i];
        if !seen[code as usize] {
            seen[code as usize] = true;
            if (code == 3) & prl_has_1 & !seen[1] {
                seen[1] = true;
                let idx1 = find_option(options, dst, 1);
                if idx1 < options.len() {
                    move_option_to(options, dst, idx1);
                    dst += 1;
                }
            }
            if !((code == 1) & prl_has_3 & seen[3]) {
                let idx = find_option(options, dst, code);
                if idx < options.len() {
                    move_option_to(options, dst, idx);
                    dst += 1;
                }
            }
        }
        i += 1;
    }
    let idx1 = find_option(options, 0, 1);
    let idx3 = find_option(options, 0, 3);
    if (idx1 < options.len()) & (idx3 < options.len()) & (idx3 < idx1) {
        move_option_to(options, idx3, idx1);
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

    fn base_fixed(op: u8, overload: Overload) -> Fixed {
        let mut chaddr = [0u8; 16];
        chaddr[..6].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
        Fixed {
            header: Header {
                op,
                htype: 1,
                hlen: 6,
                hops: 0,
                xid: 0x1234_5678,
                secs: 5,
                flags: 0x8000,
                ciaddr: 0,
                yiaddr: 0xc000_020a,
                siaddr: 0xc000_0201,
                giaddr: 0,
            },
            chaddr,
            overload,
        }
    }

    #[test]
    fn encode_message_round_trips_with_decode_and_dhcproto() {
        let fixed = base_fixed(1, Overload::None);
        let values: Vec<u8> = vec![
            1, // opt 53: Discover
            1, 2, 0, 0, 0, 0, 1, // opt 61: client id
            1, 3, 6, // opt 55: prl
            2, 64, // opt 57: 576
        ];
        let entries = [
            OptionEntry {
                code: 53,
                start: 0,
                len: 1,
            },
            OptionEntry {
                code: 61,
                start: 1,
                len: 7,
            },
            OptionEntry {
                code: 55,
                start: 8,
                len: 3,
            },
            OptionEntry {
                code: 57,
                start: 11,
                len: 2,
            },
        ];
        let mut out = vec![0xaa; 320];
        let len = encode_message_padded(&fixed, b"srv", b"/boot", &entries, &values, 300, &mut out)
            .expect("valid discover encodes");
        assert_eq!(len, 300);
        // PadsAfterEnd: everything after 'end' up to 300 is zero.
        let end_at = out[MIN_MESSAGE..len]
            .iter()
            .position(|&b| b == 255)
            .expect("end option present");
        assert!(out[MIN_MESSAGE + end_at + 1..len].iter().all(|&b| b == 0));

        let read = decode(&out[..len]).expect("our decoder accepts it");
        assert_eq!(read.header, fixed.header);
        assert_eq!(read.kind, MessageType::Discover);
        assert_eq!(read.overload, Overload::None);
        assert_eq!(sname(&out[..len]), b"srv");
        assert_eq!(file(&out[..len]), b"/boot");
        assert_eq!(chaddr(&out[..len]), &fixed.chaddr);

        let theirs =
            v4::Message::decode(&mut Decoder::new(&out[..len])).expect("dhcproto accepts it");
        assert_eq!(theirs.xid(), fixed.header.xid);
        assert_eq!(theirs.opts().msg_type(), Some(v4::MessageType::Discover));
    }

    #[test]
    fn encapsulated_vendor_options_and_defined_codes() {
        // RFC 2132 section 8.4.
        assert!(encapsulated(&[]));
        assert!(encapsulated(&[1, 1, 7, 255]));
        assert!(encapsulated(&[0, 1, 0]));
        assert!(!encapsulated(&[1]));
        assert!(!encapsulated(&[1, 2, 3]));
        assert!(!encapsulated(&[99, 130, 83, 99, 1, 1, 7]));
        // Three octets of the cookie are not the cookie: option 99 of 130
        // octets, the first 83, the second 0.
        let mut not_cookie = [0u8; 132];
        not_cookie[0] = 99;
        not_cookie[1] = 130;
        not_cookie[2] = 83;
        assert!(encapsulated(&not_cookie));
        assert!(!encapsulated(&not_cookie[..3]));
        // RFC 2132 sections 2 to 9.
        assert!(option_defined(43));
        assert!(option_defined(76));
        assert!(option_defined(200));
        assert!(!option_defined(0));
        assert!(!option_defined(62));
        assert!(!option_defined(100));
        assert!(!option_defined(255));
    }

    #[test]
    fn option_kind_validation_and_text_nul_free() {
        assert!(option_length_ok(1, 4));
        assert!(!option_length_ok(1, 3));
        assert!(option_valid(1, &[255, 255, 255, 0]));
        assert!(!option_valid(1, &[255, 0, 255, 0]));
        assert!(!option_valid(1, &[0, 0, 0, 0]));
        assert!(option_valid(22, &[2, 64]));
        assert!(!option_valid(22, &[2, 63]));
        assert!(option_valid(25, &[0, 68, 5, 220]));
        assert!(!option_valid(25, &[5, 220, 0, 68]));
        assert!(option_valid(33, &[10, 0, 0, 1, 10, 0, 0, 254]));
        assert!(!option_valid(33, &[0, 0, 0, 0, 10, 0, 0, 254]));
        assert!(option_valid(46, &[8]));
        assert!(!option_valid(46, &[3]));
        assert!(option_valid(53, &[1]));
        assert!(!option_valid(53, &[9]));
        assert!(option_valid(55, &[1, 3, 6]));
        assert!(!option_valid(55, &[1, 0, 6]));
        assert!(option_valid(14, b"ok"));
        assert!(option_valid(14, b"ok\0"));
        assert!(!option_valid(14, b"\0\0"));
        assert!(!option_valid(14, b"a\0b"));
        assert!(option_valid(12, b"host-1.local"));
        assert!(!option_valid(12, b"bad_host"));
        assert!(option_valid(68, &[]));
        assert!(option_valid(128, &[]));
        assert!(option_valid(99, &[1, 2, 3]));

        let good_vals = b"hello";
        let good = [OptionEntry {
            code: 56,
            start: 0,
            len: 5,
        }];
        assert!(text_nul_free(&good, good_vals));
        let bad_vals = b"hello\0";
        let bad = [OptionEntry {
            code: 56,
            start: 0,
            len: 6,
        }];
        assert!(!text_nul_free(&bad, bad_vals));
    }

    #[test]
    fn encode_rejects_bad_inputs() {
        let mut out = vec![0u8; 512];
        let mut bad_op = base_fixed(3, Overload::None);
        assert_eq!(
            encode_message(&bad_op, &[], &[], &[], &[], &mut out),
            Err(EncodeError::BadOp)
        );
        bad_op.header.op = 1;
        bad_op.header.hlen = 17;
        assert_eq!(
            encode_message(&bad_op, &[], &[], &[], &[], &mut out),
            Err(EncodeError::BadHlen)
        );
        let good = base_fixed(1, Overload::None);
        let disc = [OptionEntry {
            code: 53,
            start: 0,
            len: 1,
        }];
        assert_eq!(
            encode_message(&good, b"a\0b", &[], &disc, &[1], &mut out),
            Err(EncodeError::BadText)
        );
        assert_eq!(
            encode_message(&good, &[b'a'; 64], &[], &disc, &[1], &mut out),
            Err(EncodeError::BadText)
        );
        assert_eq!(
            encode_message(&good, &[], &[b'f'; 128], &disc, &[1], &mut out),
            Err(EncodeError::BadText)
        );
        // opMismatch: BOOTREQUEST with DHCPOFFER (2).
        assert_eq!(
            encode_message(&good, &[], &[], &disc, &[2], &mut out),
            Err(EncodeError::BadMessageType)
        );
        // Illegal broadcast address 10.0.0.1 under mask 255.255.255.0.
        let vals = [1, 255, 255, 255, 0, 10, 0, 0, 1];
        let opts = [
            OptionEntry {
                code: 53,
                start: 0,
                len: 1,
            },
            OptionEntry {
                code: 1,
                start: 1,
                len: 4,
            },
            OptionEntry {
                code: 28,
                start: 5,
                len: 4,
            },
        ];
        assert_eq!(
            encode_message(&good, &[], &[], &opts, &vals, &mut out),
            Err(EncodeError::BadValue)
        );
    }

    #[test]
    fn overload_exact_packing_handles_tight_65507_byte_subset_sum() {
        // Exact 65507-byte packet where naive greedy overflows by 4 bytes,
        // while exact packing puts 125B in 'file', 61B in 'sname', and the
        // 64752B option + 52 + 53 in 'options'.
        let fixed = base_fixed(1, Overload::Both);
        let mut values = Vec::new();
        let mut entries = Vec::new();
        let mut push_entry = |code: u8, data: &[u8]| {
            let start = values.len();
            values.extend_from_slice(data);
            entries.push(OptionEntry {
                code,
                start,
                len: data.len(),
            });
        };
        push_entry(52, &[3]);
        push_entry(53, &[1]);
        push_entry(128, &[0x11; 125]);
        push_entry(129, &[0x22; 61]);
        let big = vec![0x33u8; 64_752];
        push_entry(130, &big);

        let mut out = vec![0xee; MAX_MESSAGE];
        let len = encode_message(&fixed, &[], &[], &entries, &values, &mut out)
            .expect("tight 65507-byte overloaded message must pack");
        assert_eq!(len, MAX_MESSAGE);

        let decoded = decode(&out[..len]).expect("encoded tight message decodes");
        assert_eq!(decoded.overload, Overload::Both);
        assert_eq!(decoded.kind, MessageType::Discover);
        let mut scratch = vec![0u8; MAX_MESSAGE];
        for (code, expected_len, fill) in
            [(128u8, 125, 0x11u8), (129, 61, 0x22), (130, 64_752, 0x33)]
        {
            assert_eq!(
                option(&out[..len], decoded.overload, code, &mut scratch),
                Value::Held(expected_len)
            );
            assert!(scratch[..expected_len].iter().all(|&b| b == fill));
        }
    }

    #[test]
    fn overload_exact_packing_handles_single_split_across_file_and_sname() {
        // One 186-byte option split across file (125) and sname (61) when
        // options holds a 64752-byte option + 52 + 53 (= 65266 bytes exact).
        let fixed = base_fixed(1, Overload::Both);
        let mut values = Vec::new();
        let mut entries = Vec::new();
        let mut push_entry = |code: u8, data: &[u8]| {
            let start = values.len();
            values.extend_from_slice(data);
            entries.push(OptionEntry {
                code,
                start,
                len: data.len(),
            });
        };
        push_entry(52, &[3]);
        push_entry(53, &[1]);
        let split_data: Vec<u8> = (0u8..186).collect();
        push_entry(128, &split_data);
        let big = vec![0x44u8; 64_750];
        push_entry(130, &big);

        let mut out = vec![0xee; MAX_MESSAGE];
        let len = encode_message(&fixed, &[], &[], &entries, &values, &mut out)
            .expect("tight split-across-file-and-sname message must pack");
        assert!(len <= MAX_MESSAGE);
        let decoded = decode(&out[..len]).expect("decodes");
        let mut scratch = vec![0u8; MAX_MESSAGE];
        assert_eq!(
            option(&out[..len], decoded.overload, 128, &mut scratch),
            Value::Held(186)
        );
        assert_eq!(&scratch[..186], &split_data[..]);
    }

    #[test]
    fn encode_message_spills_single_large_option_into_both_file_and_sname() {
        let fixed = base_fixed(1, Overload::Both);
        let mut values = Vec::new();
        let mut entries = Vec::new();
        let mut push_entry = |code: u8, data: &[u8]| {
            let start = values.len();
            values.extend_from_slice(data);
            entries.push(OptionEntry {
                code,
                start,
                len: data.len(),
            });
        };
        push_entry(52, &[3]);
        push_entry(53, &[1]);
        let big = vec![0x55u8; 64_830];
        push_entry(128, &big);

        let mut out = vec![0xee; MAX_MESSAGE];
        let len = encode_message(&fixed, &[], &[], &entries, &values, &mut out)
            .expect("single >64KB option must spill into both file and sname");
        assert!(len <= MAX_MESSAGE);
        let decoded = decode(&out[..len]).expect("decodes");
        let mut scratch = vec![0u8; MAX_MESSAGE];
        assert_eq!(
            option(&out[..len], decoded.overload, 128, &mut scratch),
            Value::Held(64_830)
        );
        assert_eq!(&scratch[..64_830], &big[..]);
    }

    #[test]
    fn order_reply_options_enforces_subnet_mask_before_router_and_prl_order() {
        let mut opts = [
            OptionEntry {
                code: 6,
                start: 0,
                len: 4,
            },
            OptionEntry {
                code: 3,
                start: 4,
                len: 4,
            },
            OptionEntry {
                code: 53,
                start: 8,
                len: 1,
            },
            OptionEntry {
                code: 1,
                start: 9,
                len: 4,
            },
            OptionEntry {
                code: 15,
                start: 13,
                len: 4,
            },
        ];
        // Client requested [15, 3, 6, 1]: option 1 MUST move before option 3.
        order_reply_options(&[15, 3, 6, 1, 3], &mut opts);
        let codes: Vec<u8> = opts.iter().map(|e| e.code).collect();
        assert_eq!(codes, vec![15, 1, 3, 6, 53]);
    }

    #[test]
    fn writer_spills_into_file_and_sname_and_pads_end() {
        let fixed = base_fixed(1, Overload::Both);
        let mut out = vec![0xaa; 260];
        let mut w = Writer::start(&fixed, &[], &[], &mut out).expect("start");
        w.option(53, &[1], &mut out).expect("opt 53");
        let big: Vec<u8> = (0u8..120).collect();
        w.option(224, &big, &mut out)
            .expect("spills into file/sname");
        let len = w.finish(260, &mut out).expect("finish");
        assert_eq!(len, 260);
        let decoded = decode(&out[..len]).expect("decodes");
        assert_eq!(decoded.overload, Overload::Both);
        let mut scratch = vec![0u8; 260];
        assert_eq!(
            option(&out[..len], decoded.overload, 224, &mut scratch),
            Value::Held(120)
        );
        assert_eq!(&scratch[..120], &big[..]);
    }
}
