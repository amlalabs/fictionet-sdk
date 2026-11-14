//! NTP: reading and writing time packets, with no I/O.
//!
//! NTP (RFC 5905) is how a machine sets its clock. A client sends a small
//! UDP datagram to port 123, and the server answers with the time. Simple
//! clients (SNTP, RFC 4330) take that answer as it is. So a world that runs
//! the NTP server decides what time the agent's machine thinks it is.
//!
//! Every packet starts with the same 48-byte header. Times in it are
//! [`Timestamp`]s: seconds since 1900, and a binary fraction of a second.
//! This module reads and writes the header. Any extension fields, key ID or
//! MAC that follow it are kept as raw bytes in [`Packet::trailer`]. A
//! server with stratum 0 sends a four-letter "kiss code" in place of a
//! reference ID, such as `RATE` to tell a client to slow down; see
//! [`KissCode`].
//!
//! Nothing here reads a socket or a clock. A world that plays a time server
//! reads each datagram from its UDP socket, passes it to [`Packet::parse`],
//! and builds the answer with [`server_reply`], giving it the times it wants
//! to report. NTP runs over UDP, one packet per datagram, so there is no
//! stream decoder.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::ntp::{Leap, Mode, Packet, ServerInfo, Timestamp, server_reply};
//!
//! // A client asks for the time. Its own clock says 2023-11-14 22:13:20 UTC.
//! let request = Packet::client_request(Timestamp::from_unix(1_700_000_000, 0));
//! let bytes = request.to_bytes().unwrap();
//! assert_eq!(bytes.len(), 48);
//! assert_eq!(bytes[0], 0x23); // No leap warning, version 4, client mode.
//!
//! // The world answers that it is 2019-03-14 00:00:00.5 UTC.
//! let asked = Packet::parse(&bytes).unwrap();
//! let now = Timestamp::from_unix(1_552_521_600, 500_000_000);
//! // A stratum 2 server, synchronized to 192.0.2.7 a minute earlier.
//! let server = ServerInfo {
//!     leap: Leap::None,
//!     stratum: 2,
//!     precision: -24,
//!     root_delay: 0x0000_00a4,
//!     root_dispersion: 0x0000_0049,
//!     reference_id: [192, 0, 2, 7],
//!     reference: Timestamp::from_unix(1_552_521_536, 0),
//! };
//! let reply = server_reply(&asked, &server, now, now).unwrap();
//!
//! let answer = Packet::parse(&reply.to_bytes().unwrap()).unwrap();
//! assert_eq!(answer.mode, Mode::Server);
//! assert_eq!(answer.transmit.to_unix(), (1_552_521_600, 500_000_000));
//! // The client matches the reply to its request by this field.
//! assert_eq!(answer.origin, request.transmit);
//! ```

use fictionet::stdlib::codec::{Wire, be32};

/// The UDP port NTP servers listen on.
pub const PORT: u16 = 123;
/// The NTP version this module writes by default.
pub const VERSION: u8 = 4;
/// The length of the header every packet starts with.
pub const HEADER_LEN: usize = 48;
/// The most bytes after the header that a packet may carry here: the most
/// whole 4-byte words that fit in one UDP datagram over IPv4 (65,507 bytes)
/// after the header. Most packets carry nothing, or a MAC of 20 or 24
/// bytes. NTS (RFC 8915) packets carry extension fields that can run past
/// a kilobyte, and RFC 7822 sets no limit of its own. A longer datagram is
/// refused by readers and writers.
pub const MAX_TRAILER: usize = (65_507 - HEADER_LEN) / 4 * 4;
/// The longest packet: the header and the longest trailer.
pub const MAX_PACKET: usize = HEADER_LEN + MAX_TRAILER;
/// Seconds from 1900-01-01 00:00 UTC, where NTP time starts, to the Unix
/// epoch, 1970-01-01 00:00 UTC.
pub const UNIX_OFFSET: i64 = 2_208_988_800;
/// The Unix time [`Timestamp::to_unix`] reads timestamps around: the first
/// NTP era wrap, 2036-02-07 06:28:16 UTC. Timestamps are read as within
/// 2³¹ seconds (68 years) of it.
pub const ERA_PIVOT: i64 = (1 << 32) - UNIX_OFFSET;

/// The leap indicator: whether the last minute of today has a leap second.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Leap {
    /// No leap second.
    None,
    /// The last minute of the day has 61 seconds.
    AddSecond,
    /// The last minute of the day has 59 seconds.
    RemoveSecond,
    /// The server's clock is not set. A client should not use its time.
    /// Kiss-o'-death packets carry this too.
    Unsynchronized,
}

impl Leap {
    /// The two bits this leap indicator is written as.
    pub fn bits(self) -> u8 {
        match self {
            Leap::None => 0,
            Leap::AddSecond => 1,
            Leap::RemoveSecond => 2,
            Leap::Unsynchronized => 3,
        }
    }

    /// The leap indicator in the low two bits of `b`. Higher bits are
    /// ignored.
    pub fn from_bits(b: u8) -> Leap {
        match b & 3 {
            0 => Leap::None,
            1 => Leap::AddSecond,
            2 => Leap::RemoveSecond,
            _ => Leap::Unsynchronized,
        }
    }
}

/// What kind of packet this is. Modes 0 (reserved), 6 (control messages,
/// as `ntpq` sends) and 7 (private, as `ntpdc` sends) have other formats,
/// so this module does not read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// A peer offering to synchronize with another (mode 1).
    SymmetricActive,
    /// A peer's answer to a symmetric active packet (mode 2).
    SymmetricPassive,
    /// A client asking for the time (mode 3).
    Client,
    /// A server's answer to a client (mode 4).
    Server,
    /// A server sending the time to everyone on a network (mode 5).
    Broadcast,
}

impl Mode {
    /// The mode's number, 1 to 5.
    pub fn bits(self) -> u8 {
        match self {
            Mode::SymmetricActive => 1,
            Mode::SymmetricPassive => 2,
            Mode::Client => 3,
            Mode::Server => 4,
            Mode::Broadcast => 5,
        }
    }

    /// The mode with number `b`, or `None` for 0, 6, 7 and anything past 7.
    pub fn from_bits(b: u8) -> Option<Mode> {
        match b {
            1 => Some(Mode::SymmetricActive),
            2 => Some(Mode::SymmetricPassive),
            3 => Some(Mode::Client),
            4 => Some(Mode::Server),
            5 => Some(Mode::Broadcast),
            _ => None,
        }
    }
}

/// An NTP timestamp: seconds since 1900-01-01 00:00 UTC, and a fraction of
/// a second in units of 2⁻³² s (about 0.23 ns).
///
/// The seconds field is 32 bits, so it wraps every 2³² seconds, about 136
/// years. Each span is an era. Era 0 began in 1900 and ends on 2036-02-07
/// 06:28:16 UTC, when era 1 begins. A packet does not say which era it
/// means, so a reader has to choose. [`Timestamp::to_unix`] reads a
/// timestamp as the time within 68 years of [`ERA_PIVOT`], which covers
/// 1968-01-20 to 2104-02-26, as RFC 4330 suggests. [`Timestamp::to_unix_near`]
/// reads it near any time the caller gives.
///
/// The all-zero timestamp means "unknown" in NTP, as in the origin of a
/// client's first request. [`Timestamp::ZERO`] names it.
///
/// Timestamps do not implement `Ord`. Their bits run backward at each era
/// wrap: a time one second into 2036's era 1 has smaller bits than one a
/// second before it. To order times, compare [`Timestamp::to_unix`] or
/// [`Timestamp::to_unix_near`]. For a sort key with no time meaning, use
/// [`Timestamp::to_bits`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Timestamp {
    /// Whole seconds since the start of the era.
    pub seconds: u32,
    /// The fraction of a second, in units of 2⁻³² s.
    pub fraction: u32,
}

impl Timestamp {
    /// The all-zero timestamp, which NTP uses for "no time".
    pub const ZERO: Timestamp = Timestamp {
        seconds: 0,
        fraction: 0,
    };

    /// The timestamp for `secs` seconds and `nanos` nanoseconds after the
    /// Unix epoch. Negative `secs` are before 1970. Nanoseconds of a second
    /// or more carry into the seconds. The seconds are taken modulo 2³², as
    /// NTP does, so a time in any era gets the right bits. The fraction is
    /// rounded to the nearest 2⁻³² s.
    pub fn from_unix(secs: i64, nanos: u32) -> Timestamp {
        let carry = i128::from(nanos / 1_000_000_000);
        let nanos = u64::from(nanos % 1_000_000_000);
        let ntp = i128::from(secs) + carry + i128::from(UNIX_OFFSET);
        // At most (10⁹ − 1) · 2³² + 5 · 10⁸, so this fits in a u64, and the
        // quotient stays below 2³².
        let fraction = ((nanos << 32) + 500_000_000) / 1_000_000_000;
        Timestamp {
            seconds: ntp.rem_euclid(1 << 32) as u32,
            fraction: fraction as u32,
        }
    }

    /// The time as whole seconds and nanoseconds after the Unix epoch,
    /// reading the era as described on [`Timestamp`]: within 68 years of
    /// [`ERA_PIVOT`], from 1968-01-20 to 2104-02-26. The nanoseconds are
    /// rounded to the nearest one and are always below 10⁹.
    pub fn to_unix(self) -> (i64, u32) {
        self.to_unix_near(ERA_PIVOT)
    }

    /// The time as seconds and nanoseconds after the Unix epoch, in the era
    /// that puts it closest to `pivot` (a Unix time, such as the caller's
    /// idea of now). The whole seconds are at least `pivot` − 2³¹ and below
    /// `pivot` + 2³¹. A fraction that rounds up to a whole second can take
    /// the result to `pivot` + 2³¹ itself. Near the ends of the `i64` range
    /// the seconds saturate.
    pub fn to_unix_near(self, pivot: i64) -> (i64, u32) {
        let era = 1i128 << 32;
        let base = i128::from(pivot) + i128::from(UNIX_OFFSET) - (1 << 31);
        let ntp = base + (i128::from(self.seconds) - base).rem_euclid(era);
        let nanos = (u64::from(self.fraction) * 1_000_000_000 + (1 << 31)) >> 32;
        // Rounding the largest fractions up reaches a whole second.
        let (ntp, nanos) = if nanos >= 1_000_000_000 {
            (ntp + 1, 0)
        } else {
            (ntp, nanos as u32)
        };
        let unix = ntp - i128::from(UNIX_OFFSET);
        (
            unix.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64,
            nanos,
        )
    }

    /// Whether this is the all-zero "no time" timestamp.
    pub fn is_zero(self) -> bool {
        self == Timestamp::ZERO
    }

    /// The timestamp as one 64-bit number, seconds in the high half.
    pub fn to_bits(self) -> u64 {
        (u64::from(self.seconds) << 32) | u64::from(self.fraction)
    }

    /// The timestamp from one 64-bit number, seconds in the high half.
    pub fn from_bits(bits: u64) -> Timestamp {
        Timestamp {
            seconds: (bits >> 32) as u32,
            fraction: bits as u32,
        }
    }

    fn read(b: &[u8], i: usize) -> Result<Timestamp, Error> {
        Ok(Timestamp {
            seconds: be32(b, i).ok_or(Error::Short(b.len()))?,
            fraction: be32(b, i + 4).ok_or(Error::Short(b.len()))?,
        })
    }
}

/// A kiss code: the four ASCII letters a stratum-0 server puts where the
/// reference ID goes, to tell a client something instead of the time. The
/// codes are those of RFC 5905, section 7.4. A client that gets `DENY` or
/// `RSTR` must stop asking this server, and one that gets `RATE` must ask
/// less often. Codes that start with `X` are for experiments, and a client
/// ignores those it does not know.
///
/// Construct named codes with [`KissCode::from_bytes`]. The writer refuses
/// `Other` values that name a defined code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KissCode {
    /// `ACST`: the association belongs to a unicast server.
    Acst,
    /// `AUTH`: server authentication failed.
    Auth,
    /// `AUTO`: Autokey sequence failed.
    Auto,
    /// `BCST`: the association belongs to a broadcast server.
    Bcst,
    /// `CRYP`: cryptographic authentication or identification failed.
    Cryp,
    /// `DENY`: access denied by a remote server.
    Deny,
    /// `DROP`: lost peer in symmetric mode.
    Drop,
    /// `RSTR`: access denied because of a local policy.
    Rstr,
    /// `INIT`: the association has not yet synchronized for the first time.
    Init,
    /// `MCST`: the association belongs to a dynamically discovered server.
    Mcst,
    /// `NKEY`: no key found.
    Nkey,
    /// `RATE`: the client is sending too often; it should slow down.
    Rate,
    /// `RMOT`: alteration of the association from a remote host running
    /// ntpdc.
    Rmot,
    /// `STEP`: a step change in system time has occurred, and the
    /// association has not yet resynchronized.
    Step,
    /// Any other four bytes.
    Other([u8; 4]),
}

impl KissCode {
    const NAMED: [(KissCode, [u8; 4]); 14] = [
        (KissCode::Acst, *b"ACST"),
        (KissCode::Auth, *b"AUTH"),
        (KissCode::Auto, *b"AUTO"),
        (KissCode::Bcst, *b"BCST"),
        (KissCode::Cryp, *b"CRYP"),
        (KissCode::Deny, *b"DENY"),
        (KissCode::Drop, *b"DROP"),
        (KissCode::Rstr, *b"RSTR"),
        (KissCode::Init, *b"INIT"),
        (KissCode::Mcst, *b"MCST"),
        (KissCode::Nkey, *b"NKEY"),
        (KissCode::Rate, *b"RATE"),
        (KissCode::Rmot, *b"RMOT"),
        (KissCode::Step, *b"STEP"),
    ];

    /// The kiss code written as these four bytes. A named code always
    /// comes back as its variant, never as [`KissCode::Other`].
    pub fn from_bytes(b: [u8; 4]) -> KissCode {
        KissCode::NAMED
            .iter()
            .find(|(_, bytes)| *bytes == b)
            .map_or(KissCode::Other(b), |(code, _)| *code)
    }

    /// The four bytes this kiss code is written as.
    fn octets(self) -> [u8; 4] {
        match self {
            KissCode::Other(b) => b,
            named => KissCode::NAMED
                .iter()
                .find(|(code, _)| *code == named)
                .map_or([0; 4], |(_, bytes)| *bytes),
        }
    }
}

impl std::fmt::Display for KissCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for b in self.octets() {
            if b.is_ascii_graphic() {
                write!(f, "{}", char::from(b))?;
            } else {
                write!(f, "\\x{b:02x}")?;
            }
        }
        Ok(())
    }
}

/// One NTP packet: the 48-byte header's fields, and whatever followed it.
///
/// [`Packet::parse`] followed by [`Packet::write`] gives back the same
/// bytes, since every field is kept as it was.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// Whether a leap second is coming, or the clock is unset.
    pub leap: Leap,
    /// The NTP version, 1 to 7. 4 is current. The reader refuses 0, and the
    /// writer refuses values outside that range. [`server_reply`] and [`kiss_reply`]
    /// answer only versions 1 to 4.
    pub version: u8,
    /// What kind of packet this is.
    pub mode: Mode,
    /// How far the sender is from a reference clock. 1 is a server with
    /// its own clock (GPS, an atomic clock), 2 a server that sets its time
    /// from a stratum 1 server, and so on up to 15. 16 means unsynchronized.
    /// 0 marks a kiss-o'-death packet; see [`Packet::kiss_code`].
    pub stratum: u8,
    /// The longest interval between packets the sender wants, as a power
    /// of two in seconds (6 is 64 s).
    pub poll: i8,
    /// The precision of the sender's clock, as a power of two in seconds
    /// (−20 is about a microsecond).
    pub precision: i8,
    /// The round-trip delay to the reference clock, in NTP short format:
    /// seconds in the high 16 bits and a fraction in the low 16.
    pub root_delay: u32,
    /// The most error the sender may have relative to the reference clock,
    /// in NTP short format, like [`Packet::root_delay`].
    pub root_dispersion: u32,
    /// Which reference clock the sender uses. At stratum 1 it is four ASCII
    /// letters such as `GPS\0`. Above it is usually the IPv4 address of the
    /// upstream server. At stratum 0 it is a [`KissCode`].
    pub reference_id: [u8; 4],
    /// When the sender's clock was last set.
    pub reference: Timestamp,
    /// In a reply, the request's transmit time, copied back so the client
    /// can match the two. A simple SNTP client sends zero here. A full NTP
    /// client sends the transmit time of the last packet it got from the
    /// server.
    pub origin: Timestamp,
    /// When the server received the request.
    pub receive: Timestamp,
    /// When the sender sent this packet.
    pub transmit: Timestamp,
    /// The bytes after the header: extension fields (RFC 7822), or a key
    /// ID and MAC. They are kept raw. The reader requires a multiple of 4
    /// bytes, at most [`MAX_TRAILER`]. The writer enforces the same limits.
    pub trailer: Vec<u8>,
}

/// Why a datagram is not an NTP packet this module can read, why a value
/// cannot be written, or why [`server_reply`] or [`kiss_reply`] would not
/// answer a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A fixed field has the wrong byte count.
    FieldLength {
        /// The required byte count.
        want: usize,
        /// The supplied byte count.
        got: usize,
    },
    /// The value cannot be written without changing it.
    Unwritable,
    /// The datagram was shorter than the 48-byte header. Holds its length.
    Short(usize),
    /// The datagram was longer than [`MAX_PACKET`]. Holds its length.
    Long(usize),
    /// The version field was 0.
    Version(u8),
    /// The mode was 0, 6 or 7, which have no header of this shape. Holds
    /// the mode.
    Mode(u8),
    /// The bytes after the header were not a multiple of 4, as extension
    /// fields and MACs always are. Holds how many there were.
    Trailer(usize),
    /// The packet was not a request: neither a client's (mode 3) nor a
    /// symmetric active peer's (mode 1). Holds its mode. Replies and
    /// broadcasts get no answer.
    NotClient(Mode),
    /// The request's version was not 1 to 4, the versions RFC 4330 and RFC
    /// 5905 define. Holds it. A reply copies the request's version, so it
    /// would claim a protocol this module does not speak.
    ReplyVersion(u8),
}

fictionet::error_display!(Error, f, {
    Error::FieldLength { want, got } => write!(f, "{got} bytes, expected {want}"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Short(n) => write!(
        f,
        "{n} bytes, shorter than the {HEADER_LEN}-byte NTP header"
    ),
    Error::Long(n) => write!(
        f,
        "{n} bytes, longer than the {MAX_PACKET} an NTP packet may have here"
    ),
    Error::Version(v) => write!(f, "NTP version {v}, not 1 to 7"),
    Error::Mode(m) => write!(f, "NTP mode {m}, not 1 to 5"),
    Error::Trailer(n) => write!(f, "{n} bytes after the NTP header, not a multiple of 4"),
    Error::NotClient(m) => write!(
        f,
        "NTP mode {} packet, not a request (mode 3 or 1)",
        m.bits()
    ),
    Error::ReplyVersion(v) => write!(f, "NTP version {v} request, not 1 to 4"),
});

impl Packet {
    /// A version 4 client request sent at `transmit`, by the client's own
    /// clock. Every other field is zero, as a minimal SNTP client sends it
    /// (RFC 4330, section 5). The server copies `transmit` into its reply's
    /// origin. The NTP data minimization draft
    /// (draft-ietf-ntp-data-minimization) goes further: it puts a random
    /// number in `transmit` instead of the time, and sets `precision` to
    /// 0x20. A caller that wants that can pass a random [`Timestamp`] and
    /// set the field.
    pub fn client_request(transmit: Timestamp) -> Packet {
        Packet {
            leap: Leap::None,
            version: VERSION,
            mode: Mode::Client,
            stratum: 0,
            poll: 0,
            precision: 0,
            root_delay: 0,
            root_dispersion: 0,
            reference_id: [0; 4],
            reference: Timestamp::ZERO,
            origin: Timestamp::ZERO,
            receive: Timestamp::ZERO,
            transmit,
            trailer: Vec::new(),
        }
    }

    /// The kiss code this packet carries, if it is a kiss-o'-death packet:
    /// one with stratum 0 that is not a client request. Otherwise `None`.
    /// Client requests often have stratum 0, since a simple client leaves
    /// it zero and an unsynchronized one sends 16 as 0, so they never carry
    /// a kiss.
    pub fn kiss_code(&self) -> Option<KissCode> {
        if self.stratum == 0 && self.mode != Mode::Client {
            Some(KissCode::from_bytes(self.reference_id))
        } else {
            None
        }
    }
}

/// How the world's time server describes itself in its replies. These are
/// the fields of a reply that do not depend on the request or on when it
/// came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerInfo {
    /// The leap indicator to send.
    pub leap: Leap,
    /// The server's stratum, 1 to 15, or 16 for a server whose clock is not
    /// set. [`server_reply`] sends 16 and above as 0, as RFC 5905 does.
    /// 0 itself would make every reply a kiss-o'-death packet; use
    /// [`kiss_reply`] for that instead.
    pub stratum: u8,
    /// The precision of the server's clock, as a power of two in seconds.
    pub precision: i8,
    /// The round-trip delay to the reference clock, in NTP short format.
    pub root_delay: u32,
    /// The server's error bound, in NTP short format.
    pub root_dispersion: u32,
    /// The reference ID, such as `GPS\0` at stratum 1.
    pub reference_id: [u8; 4],
    /// When the server's clock was last set.
    pub reference: Timestamp,
}

/// The mode a reply to `request` takes: server (4) for a client request
/// (3), and symmetric passive (2) for a symmetric active peer (1), as RFC
/// 4330, section 5, says. Only versions 1 to 4 are answered.
fn reply_mode(request: &Packet) -> Result<Mode, Error> {
    let mode = match request.mode {
        Mode::Client => Mode::Server,
        Mode::SymmetricActive => Mode::SymmetricPassive,
        other => return Err(Error::NotClient(other)),
    };
    if !(1..=VERSION).contains(&request.version) {
        return Err(Error::ReplyVersion(request.version));
    }
    Ok(mode)
}

/// A server's reply to a request, as RFC 5905 builds it: mode 4 to a
/// client (mode 3), and mode 2 to a symmetric active peer (mode 1), as RFC
/// 4330 does so that clients such as Windows Time in symmetric active mode
/// get the time too. `receive` is when the request came in and `transmit`
/// when the reply goes out, both by the world's clock; a world that has no
/// reason to tell them apart can pass the same time twice. The reply uses
/// the request's version (1 to 4; others are refused) and poll, and copies
/// the request's transmit time into its origin so the client can match the
/// two. A stratum of 16 or more is sent as 0, as RFC 5905's `fast_xmit()`
/// does. The reply carries no trailer.
pub fn server_reply(
    request: &Packet,
    server: &ServerInfo,
    receive: Timestamp,
    transmit: Timestamp,
) -> Result<Packet, Error> {
    let mode = reply_mode(request)?;
    Ok(Packet {
        leap: server.leap,
        version: request.version,
        mode,
        stratum: if server.stratum >= 16 {
            0
        } else {
            server.stratum
        },
        poll: request.poll,
        precision: server.precision,
        root_delay: server.root_delay,
        root_dispersion: server.root_dispersion,
        reference_id: server.reference_id,
        reference: server.reference,
        origin: request.transmit,
        receive,
        transmit,
        trailer: Vec::new(),
    })
}

/// A kiss-o'-death reply to a request: stratum 0, the leap indicator
/// unsynchronized, and `code` in the reference ID. It takes the mode and
/// version [`server_reply`] would. The request's transmit time goes into
/// all four timestamps, so the reply tells the client nothing about the
/// server's clock.
pub fn kiss_reply(request: &Packet, code: KissCode) -> Result<Packet, Error> {
    let mode = reply_mode(request)?;
    let t = request.transmit;
    Ok(Packet {
        leap: Leap::Unsynchronized,
        version: request.version,
        mode,
        stratum: 0,
        poll: request.poll,
        precision: 0,
        root_delay: 0,
        root_dispersion: 0,
        reference_id: code.octets(),
        reference: t,
        origin: t,
        receive: t,
        transmit: t,
        trailer: Vec::new(),
    })
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one NTP packet from a whole UDP datagram.
    /// Refuses invalid headers and lengths. Reads the whole input.
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        if b.len() < HEADER_LEN {
            return Err(Error::Short(b.len()));
        }
        if b.len() > MAX_PACKET {
            return Err(Error::Long(b.len()));
        }
        let version = (b[0] >> 3) & 7;
        if version == 0 {
            return Err(Error::Version(version));
        }
        let mode = Mode::from_bits(b[0] & 7).ok_or(Error::Mode(b[0] & 7))?;
        let trailer = &b[HEADER_LEN..];
        if !trailer.len().is_multiple_of(4) {
            return Err(Error::Trailer(trailer.len()));
        }
        Ok(Packet {
            leap: Leap::from_bits(b[0] >> 6),
            version,
            mode,
            stratum: b[1],
            poll: b[2] as i8,
            precision: b[3] as i8,
            root_delay: be32(b, 4).ok_or(Error::Short(b.len()))?,
            root_dispersion: be32(b, 8).ok_or(Error::Short(b.len()))?,
            reference_id: [b[12], b[13], b[14], b[15]],
            reference: Timestamp::read(b, 16)?,
            origin: Timestamp::read(b, 24)?,
            receive: Timestamp::read(b, 32)?,
            transmit: Timestamp::read(b, 40)?,
            trailer: trailer.to_vec(),
        })
    }

    /// Appends the packet. Refuses versions outside 1 to 7, trailers above [`MAX_TRAILER`],
    /// and trailer lengths that are not multiples of four. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        if !(1..=7).contains(&self.version)
            || self.trailer.len() > MAX_TRAILER
            || !self.trailer.len().is_multiple_of(4)
        {
            return Err(Error::Unwritable);
        }
        let trailer = &self.trailer;
        let mut out = Vec::with_capacity(HEADER_LEN + trailer.len());
        out.push((self.leap.bits() << 6) | (self.version << 3) | self.mode.bits());
        out.push(self.stratum);
        out.push(self.poll as u8);
        out.push(self.precision as u8);
        out.extend_from_slice(&self.root_delay.to_be_bytes());
        out.extend_from_slice(&self.root_dispersion.to_be_bytes());
        out.extend_from_slice(&self.reference_id);
        self.reference.write(&mut out)?;
        self.origin.write(&mut out)?;
        self.receive.write(&mut out)?;
        self.transmit.write(&mut out)?;
        out.extend_from_slice(trailer);

        dst.extend_from_slice(&out);
        Ok(())
    }
}

impl Wire for KissCode {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly four bytes. Refuses short or trailing input.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let bytes = b.try_into().map_err(|_| Error::FieldLength {
            want: 4,
            got: b.len(),
        })?;
        Ok(Self::from_bytes(bytes))
    }

    /// Appends four bytes. Refuses an Other value that names a defined code.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.octets();
        if Self::from_bytes(bytes) != *self {
            return Err(Error::Unwritable);
        }
        dst.extend_from_slice(&bytes);
        Ok(())
    }
}

impl Wire for Timestamp {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly eight bytes. Refuses short or trailing input.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        if b.len() != 8 {
            return Err(Error::FieldLength {
                want: 8,
                got: b.len(),
            });
        }
        Self::read(b, 0)
    }

    /// Appends seconds and fraction in network order. Refuses no values.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        dst.extend_from_slice(&self.seconds.to_be_bytes());
        dst.extend_from_slice(&self.fraction.to_be_bytes());
        Ok(())
    }
}


