//! Mitsubishi MELSEC communication protocol (MC protocol) and SLMP: the
//! 3E frame in binary, with no I/O.
//!
//! MELSEC Q, L and iQ-R controllers and their Ethernet modules take
//! commands in frames over TCP or UDP. A 3E request starts with the
//! subheader `50 00`, routes to a station by network, PC, module I/O and
//! station numbers, gives a length, a monitoring timer, a command and a
//! subcommand, then the command's data. A response starts `D0 00`, repeats
//! the route, and gives a length, an end code and data; a failed command's
//! data is the station and command it failed at. Numbers are
//! little-endian. The port is whichever the owner opens for SLMP; 5007 is
//! the engineering port that common tools also reach.
//!
//! The commands typed are the ones tools and scanners send: batch read
//! and write of word and bit devices in word and bit units with the
//! three-byte device numbers of Q/L-compatible subcommands (0401, 1401,
//! subcommands 0000 and 0001), read CPU model name (0101), and remote RUN
//! and STOP (1001, 1002). Any other command is [`Command::Other`].
//!
//! Every reader checks lengths and ranges. A request that breaks the
//! protocol becomes the [`EndCode`] a station answers with: a request
//! whose length field does not match its data, a command or subcommand
//! that does not exist, a device code outside the table, bit access to a
//! word device, or a number of points out of range.
//!
//! This follows the frame and command layouts of Mitsubishi's MELSEC
//! Communication Protocol Reference Manual (SH-080008) as the device
//! research notes and pymcprotocol give them; the manual itself was not
//! at hand, so the end codes are those the notes confirm.

use fictionet::stdlib::codec::{Wire, le16};

/// The engineering port of Q and iQ-R CPUs, which MC protocol tools reach.
pub const PORT: u16 = 5007;
/// The request subheader.
pub const REQUEST: [u8; 2] = [0x50, 0x00];
/// The response subheader.
pub const RESPONSE: [u8; 2] = [0xd0, 0x00];
/// Bytes before a request's or response's length field ends.
pub const HEADER_LEN: usize = 9;
/// The most bytes a length field may count: the protocol's 8192-byte
/// request data limit.
pub const MAX_LENGTH: usize = 8192;
/// The most words one batch read or write moves.
pub const MAX_WORD_POINTS: u16 = 960;
/// The most bits one batch read or write in bit units moves.
pub const MAX_BIT_POINTS: u16 = 7168;

/// Where a frame goes: the station's route.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Route {
    /// The network number, 0 for the station the client is on.
    pub network: u8,
    /// The PC number, 0xFF for the station itself.
    pub pc: u8,
    /// The request destination module I/O number, 0x03FF for the CPU.
    pub module: u16,
    /// The request destination module station number.
    pub station: u8,
}

impl Default for Route {
    fn default() -> Route {
        Route {
            network: 0,
            pc: 0xff,
            module: 0x03ff,
            station: 0,
        }
    }
}

impl Route {
    fn bytes(self) -> [u8; 5] {
        let [lo, hi] = self.module.to_le_bytes();
        [self.network, self.pc, lo, hi, self.station]
    }

    fn parse(b: &[u8]) -> Route {
        Route {
            network: b[0],
            pc: b[1],
            module: u16::from_le_bytes([b[2], b[3]]),
            station: b[4],
        }
    }
}

/// Why bytes are not a 3E frame, or why a writer refused one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The subheader is not the one expected.
    Subheader([u8; 2]),
    /// A length field past [`MAX_LENGTH`], or too short for what must
    /// follow it.
    Length(u16),
    /// Not exactly one frame.
    Truncated,
    /// A response that does not fit its command.
    BadResponse,
    /// A value a reader would refuse or read as another.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Subheader(s) => write!(f, "subheader {s:02x?} is not a 3E binary frame's"),
    Error::Length(n) => write!(f, "3E length {n} out of range"),
    Error::Truncated => f.write_str("not exactly one 3E frame"),
    Error::BadResponse => f.write_str("not a well-formed 3E response"),
    Error::Unwritable => f.write_str("a value a 3E reader would refuse or read as another"),
});

/// A 3E request: the route, the monitoring timer, and the command's code,
/// subcommand and data, unread.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// Where it goes.
    pub route: Route,
    /// How long the station may take, in units of 250 ms; 0 waits forever.
    pub timer: u16,
    /// The command.
    pub command: u16,
    /// The subcommand.
    pub subcommand: u16,
    /// The command's data.
    pub data: Vec<u8>,
}

/// A 3E response: the route, the end code, and the data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    /// Where it comes from.
    pub route: Route,
    /// How the command went.
    pub end: EndCode,
    /// The command's answer, or for a failed command where it failed.
    pub data: Vec<u8>,
}

/// One frame of either kind, as a stream reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Frame {
    /// A request, subheader `50 00`.
    Request(Request),
    /// A response, subheader `D0 00`.
    Response(Response),
}

impl Frame {
    /// Reads the frame at the start of `b`: `Ok(None)` while only part of
    /// one has come. A request whose length field leaves no room for its
    /// timer, command and subcommand is still a frame: the station answers
    /// it with [`EndCode::LENGTH_MISMATCH`], read by
    /// [`Request::command`].
    pub fn parse_prefix(b: &[u8]) -> Result<Option<(Frame, usize)>, Error> {
        if b.len() >= 2 && b[..2] != REQUEST && b[..2] != RESPONSE {
            return Err(Error::Subheader([b[0], b[1]]));
        }
        let Some(length) = le16(b, 7) else {
            return Ok(None);
        };
        let response = b[..2] == RESPONSE;
        let least = if response { 2 } else { 0 };
        if usize::from(length) > MAX_LENGTH || usize::from(length) < least {
            return Err(Error::Length(length));
        }
        let end = HEADER_LEN + usize::from(length);
        if b.len() < end {
            return Ok(None);
        }
        let route = Route::parse(&b[2..7]);
        let body = &b[HEADER_LEN..end];
        let frame = if response {
            Frame::Response(Response {
                route,
                end: EndCode(u16::from_le_bytes([body[0], body[1]])),
                data: body[2..].to_vec(),
            })
        } else {
            // A body too short for the timer, command and subcommand
            // keeps what it has as data, for the station to refuse.
            match body {
                [t0, t1, c0, c1, s0, s1, data @ ..] => Frame::Request(Request {
                    route,
                    timer: u16::from_le_bytes([*t0, *t1]),
                    command: u16::from_le_bytes([*c0, *c1]),
                    subcommand: u16::from_le_bytes([*s0, *s1]),
                    data: data.to_vec(),
                }),
                short => Frame::Request(Request {
                    route,
                    timer: 0,
                    command: SHORT,
                    subcommand: 0,
                    data: short.to_vec(),
                }),
            }
        };
        Ok(Some((frame, end)))
    }

    fn body_len(&self) -> usize {
        match self {
            Frame::Request(r) => 6 + r.data.len(),
            Frame::Response(r) => 2 + r.data.len(),
        }
    }

    pub(crate) fn encode(&self, mut append: impl FnMut(&[u8])) -> Result<(), Error> {
        let length = self.body_len();
        if length > MAX_LENGTH {
            return Err(Error::Unwritable);
        }
        match self {
            Frame::Request(r) => {
                if r.command == SHORT {
                    return Err(Error::Unwritable);
                }
                append(&REQUEST);
                append(&r.route.bytes());
                append(&(length as u16).to_le_bytes());
                append(&r.timer.to_le_bytes());
                append(&r.command.to_le_bytes());
                append(&r.subcommand.to_le_bytes());
                append(&r.data);
            }
            Frame::Response(r) => {
                append(&RESPONSE);
                append(&r.route.bytes());
                append(&(length as u16).to_le_bytes());
                append(&r.end.0.to_le_bytes());
                append(&r.data);
            }
        }
        Ok(())
    }

    /// The bytes the frame takes.
    pub fn len(&self) -> usize {
        HEADER_LEN + self.body_len()
    }

    /// Never: a frame has its header.
    pub fn is_empty(&self) -> bool {
        false
    }
}

/// The command number a request too short for its command carries: no
/// command has it, and no writer writes it.
const SHORT: u16 = 0xffff;

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    fn parse(b: &[u8]) -> Result<Frame, Error> {
        match Frame::parse_prefix(b)? {
            Some((frame, used)) if used == b.len() => Ok(frame),
            _ => Err(Error::Truncated),
        }
    }

    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.body_len() > MAX_LENGTH {
            return Err(Error::Unwritable);
        }
        out.reserve(self.len());
        self.encode(|bytes| out.extend_from_slice(bytes))
    }
}

fictionet::prefixed! {
    /// Reads 3E frames without holding input bytes.
    Frame => (Frame, Error, ());
    name = "MELSEC 3E";
    default {}
    capacity(_limit) { HEADER_LEN + MAX_LENGTH }

    /// Reads one frame.
    #[inline]
    fn parse_prefix(
        input: &[u8],
        _limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        Frame::parse_prefix(input)
    }
}

impl fictionet::stdlib::layer::BoundedWire for Frame {
    fn write_bounded(
        &self,
        out: &mut fictionet::stdlib::layer::BoundedWriter<'_>,
    ) -> Result<(), Error> {
        self.encode(|bytes| out.extend_from_slice(bytes))
    }

    fn write_bound(&self) -> Result<usize, Error> {
        if self.body_len() > MAX_LENGTH {
            return Err(Error::Unwritable);
        }
        Ok(self.len())
    }
}

impl fictionet::stdlib::layer::BoundedDecode for fictionet::stdlib::codec::Frames<Frame> {
    /// A frame's data, the most a reader copies out.
    fn allocation_bound(&self) -> usize {
        MAX_LENGTH
    }
}

/// A response's end code: 0 for normal completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EndCode(pub u16);

impl EndCode {
    /// Normal completion.
    pub const NORMAL: EndCode = EndCode(0x0000);
    /// A number of points out of range.
    pub const POINTS: EndCode = EndCode(0xc051);
    /// A read or write past the device's last address.
    pub const ADDRESS: EndCode = EndCode(0xc056);
    /// The command or subcommand does not exist.
    pub const COMMAND: EndCode = EndCode(0xc059);
    /// The request asks for something the station cannot do, such as
    /// bit access to a word device, or names a device it does not have.
    pub const REQUEST: EndCode = EndCode(0xc05c);
    /// The request's length does not match its data.
    pub const LENGTH_MISMATCH: EndCode = EndCode(0xc061);
    /// The remote password does not match.
    pub const PASSWORD: EndCode = EndCode(0xc200);
    /// The port is locked by a remote password.
    pub const LOCKED: EndCode = EndCode(0xc201);
}

/// A device: what its code names and whether it holds bits or words.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Device {
    /// Special relays, SM.
    SpecialRelay,
    /// Special registers, SD.
    SpecialRegister,
    /// Inputs, X (hexadecimal numbers).
    Input,
    /// Outputs, Y (hexadecimal numbers).
    Output,
    /// Internal relays, M.
    InternalRelay,
    /// Latch relays, L.
    LatchRelay,
    /// Annunciators, F.
    Annunciator,
    /// Edge relays, V.
    EdgeRelay,
    /// Link relays, B (hexadecimal numbers).
    LinkRelay,
    /// Data registers, D.
    DataRegister,
    /// Link registers, W (hexadecimal numbers).
    LinkRegister,
    /// Timer contacts, TS.
    TimerContact,
    /// Timer coils, TC.
    TimerCoil,
    /// Timer current values, TN.
    TimerValue,
    /// Retentive timer contacts, STS.
    RetentiveContact,
    /// Retentive timer coils, STC.
    RetentiveCoil,
    /// Retentive timer current values, STN.
    RetentiveValue,
    /// Counter contacts, CS.
    CounterContact,
    /// Counter coils, CC.
    CounterCoil,
    /// Counter current values, CN.
    CounterValue,
    /// Link special relays, SB (hexadecimal numbers).
    LinkSpecialRelay,
    /// Link special registers, SW (hexadecimal numbers).
    LinkSpecialRegister,
    /// Direct inputs, DX (hexadecimal numbers).
    DirectInput,
    /// Direct outputs, DY (hexadecimal numbers).
    DirectOutput,
    /// Index registers, Z.
    IndexRegister,
    /// File registers, R.
    FileRegister,
    /// File registers by serial number, ZR.
    FileRegisterSerial,
}

impl Device {
    const TABLE: [(Device, u8, bool); 27] = [
        (Device::SpecialRelay, 0x91, true),
        (Device::SpecialRegister, 0xa9, false),
        (Device::Input, 0x9c, true),
        (Device::Output, 0x9d, true),
        (Device::InternalRelay, 0x90, true),
        (Device::LatchRelay, 0x92, true),
        (Device::Annunciator, 0x93, true),
        (Device::EdgeRelay, 0x94, true),
        (Device::LinkRelay, 0xa0, true),
        (Device::DataRegister, 0xa8, false),
        (Device::LinkRegister, 0xb4, false),
        (Device::TimerContact, 0xc1, true),
        (Device::TimerCoil, 0xc0, true),
        (Device::TimerValue, 0xc2, false),
        (Device::RetentiveContact, 0xc7, true),
        (Device::RetentiveCoil, 0xc6, true),
        (Device::RetentiveValue, 0xc8, false),
        (Device::CounterContact, 0xc4, true),
        (Device::CounterCoil, 0xc3, true),
        (Device::CounterValue, 0xc5, false),
        (Device::LinkSpecialRelay, 0xa1, true),
        (Device::LinkSpecialRegister, 0xb5, false),
        (Device::DirectInput, 0xa2, true),
        (Device::DirectOutput, 0xa3, true),
        (Device::IndexRegister, 0xcc, false),
        (Device::FileRegister, 0xaf, false),
        (Device::FileRegisterSerial, 0xb0, false),
    ];

    /// The device with binary device code `code`, if the table has it.
    pub fn from_code(code: u8) -> Option<Device> {
        Device::TABLE
            .iter()
            .find(|(_, c, _)| *c == code)
            .map(|(d, _, _)| *d)
    }

    /// The device's binary code.
    pub fn code(self) -> u8 {
        Device::TABLE
            .iter()
            .find(|(d, _, _)| *d == self)
            .map_or(0, |(_, c, _)| *c)
    }

    /// Whether the device holds bits (a bit device) rather than words.
    pub fn is_bit(self) -> bool {
        Device::TABLE
            .iter()
            .find(|(d, _, _)| *d == self)
            .is_some_and(|(_, _, bit)| *bit)
    }
}

/// How a batch read or write counts its points.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Unit {
    /// Subcommand 0000: in words, sixteen bits of a bit device a word.
    Word,
    /// Subcommand 0001: in bits, of a bit device only.
    Bit,
}

/// The mode remote RUN clears devices in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Clear {
    /// 0: clear nothing.
    None,
    /// 1: clear all but the latch range.
    ExceptLatch,
    /// 2: clear everything.
    All,
}

/// A command a station reads from a request.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // each variant's doc names its fields
pub enum Command {
    /// 0401: read `points` of `device` from `head`, in `unit`.
    BatchRead {
        unit: Unit,
        device: Device,
        head: u32,
        points: u16,
    },
    /// 1401: write `values` to `device` from `head`, in `unit`: words, or
    /// bits one a value.
    BatchWrite {
        unit: Unit,
        device: Device,
        head: u32,
        values: Values,
    },
    /// 0101: read the CPU's model name and code.
    ReadCpuModel,
    /// 1001: run, clearing per `clear`, forcibly when `force`.
    RemoteRun { force: bool, clear: Clear },
    /// 1002: stop.
    RemoteStop,
    /// Any other command, with its data unread.
    Other {
        command: u16,
        subcommand: u16,
        data: Vec<u8>,
    },
}

/// What a batch write carries: words in word units, bits in bit units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Values {
    /// Words, for [`Unit::Word`].
    Words(Vec<u16>),
    /// Bits, for [`Unit::Bit`].
    Bits(Vec<bool>),
}

impl Values {
    fn points(&self) -> usize {
        match self {
            Values::Words(w) => w.len(),
            Values::Bits(b) => b.len(),
        }
    }
}

const READ: u16 = 0x0401;
const WRITE: u16 = 0x1401;
const CPU_MODEL: u16 = 0x0101;
const RUN: u16 = 0x1001;
const STOP: u16 = 0x1002;

impl Command {
    /// Reads the command a request carries, or the end code the station
    /// answers it with.
    pub fn parse(request: &Request) -> Result<Command, EndCode> {
        let data = &request.data[..];
        let (command, subcommand) = (request.command, request.subcommand);
        if command == SHORT {
            return Err(EndCode::LENGTH_MISMATCH);
        }
        Ok(match command {
            READ | WRITE => {
                let unit = match subcommand {
                    0x0000 => Unit::Word,
                    0x0001 => Unit::Bit,
                    _ => return Err(EndCode::COMMAND),
                };
                let [h0, h1, h2, code, p0, p1, rest @ ..] = data else {
                    return Err(EndCode::LENGTH_MISMATCH);
                };
                let device = Device::from_code(*code).ok_or(EndCode::REQUEST)?;
                if unit == Unit::Bit && !device.is_bit() {
                    return Err(EndCode::REQUEST);
                }
                let head = u32::from_le_bytes([*h0, *h1, *h2, 0]);
                let points = u16::from_le_bytes([*p0, *p1]);
                let max = match unit {
                    Unit::Word => MAX_WORD_POINTS,
                    Unit::Bit => MAX_BIT_POINTS,
                };
                if points == 0 || points > max {
                    return Err(EndCode::POINTS);
                }
                if command == READ {
                    if !rest.is_empty() {
                        return Err(EndCode::LENGTH_MISMATCH);
                    }
                    Command::BatchRead {
                        unit,
                        device,
                        head,
                        points,
                    }
                } else {
                    let n = usize::from(points);
                    let values = match unit {
                        Unit::Word => {
                            if rest.len() != 2 * n {
                                return Err(EndCode::LENGTH_MISMATCH);
                            }
                            Values::Words(
                                rest.chunks_exact(2)
                                    .map(|c| u16::from_le_bytes([c[0], c[1]]))
                                    .collect(),
                            )
                        }
                        Unit::Bit => {
                            if rest.len() != n.div_ceil(2) {
                                return Err(EndCode::LENGTH_MISMATCH);
                            }
                            let mut bits = Vec::with_capacity(n);
                            for i in 0..n {
                                let shift = if i % 2 == 0 { 4 } else { 0 };
                                let nibble = (rest[i / 2] >> shift) & 0xf;
                                bits.push(match nibble {
                                    0 => false,
                                    1 => true,
                                    _ => return Err(EndCode::REQUEST),
                                });
                            }
                            // An odd count's last nibble is padding, 0.
                            if n % 2 == 1 && rest[n / 2] & 0x0f != 0 {
                                return Err(EndCode::REQUEST);
                            }
                            Values::Bits(bits)
                        }
                    };
                    Command::BatchWrite {
                        unit,
                        device,
                        head,
                        values,
                    }
                }
            }
            CPU_MODEL => {
                if subcommand != 0 {
                    return Err(EndCode::COMMAND);
                }
                if !data.is_empty() {
                    return Err(EndCode::LENGTH_MISMATCH);
                }
                Command::ReadCpuModel
            }
            RUN => {
                if subcommand != 0 {
                    return Err(EndCode::COMMAND);
                }
                let [m0, m1, clear, 0] = data else {
                    return Err(if data.len() == 4 {
                        EndCode::REQUEST
                    } else {
                        EndCode::LENGTH_MISMATCH
                    });
                };
                let force = match u16::from_le_bytes([*m0, *m1]) {
                    1 => false,
                    3 => true,
                    _ => return Err(EndCode::REQUEST),
                };
                let clear = match clear {
                    0 => Clear::None,
                    1 => Clear::ExceptLatch,
                    2 => Clear::All,
                    _ => return Err(EndCode::REQUEST),
                };
                Command::RemoteRun { force, clear }
            }
            STOP => {
                if subcommand != 0 {
                    return Err(EndCode::COMMAND);
                }
                match data {
                    [1, 0] => Command::RemoteStop,
                    [_, _] => return Err(EndCode::REQUEST),
                    _ => return Err(EndCode::LENGTH_MISMATCH),
                }
            }
            _ => Command::Other {
                command,
                subcommand,
                data: data.to_vec(),
            },
        })
    }

    /// The request that carries this command, to `route`, for a world that
    /// plays a client. A command [`Command::parse`] would refuse or read
    /// as another is [`Error::Unwritable`].
    pub fn to_request(&self, route: Route, timer: u16) -> Result<Request, Error> {
        let (command, subcommand, data) = match self {
            Command::BatchRead {
                unit,
                device,
                head,
                points,
            } => (READ, sub(*unit), head_data(*device, *head, *points)?),
            Command::BatchWrite {
                unit,
                device,
                head,
                values,
            } => {
                let points = u16::try_from(values.points()).map_err(|_| Error::Unwritable)?;
                let mut data = head_data(*device, *head, points)?;
                match (unit, values) {
                    (Unit::Word, Values::Words(words)) => {
                        for w in words {
                            data.extend_from_slice(&w.to_le_bytes());
                        }
                    }
                    (Unit::Bit, Values::Bits(bits)) => {
                        for pair in bits.chunks(2) {
                            let high = u8::from(pair[0]) << 4;
                            let low = pair.get(1).map_or(0, |b| u8::from(*b));
                            data.push(high | low);
                        }
                    }
                    _ => return Err(Error::Unwritable),
                }
                (WRITE, sub(*unit), data)
            }
            Command::ReadCpuModel => (CPU_MODEL, 0, Vec::new()),
            Command::RemoteRun { force, clear } => (
                RUN,
                0,
                vec![
                    if *force { 3 } else { 1 },
                    0,
                    match clear {
                        Clear::None => 0,
                        Clear::ExceptLatch => 1,
                        Clear::All => 2,
                    },
                    0,
                ],
            ),
            Command::RemoteStop => (STOP, 0, vec![1, 0]),
            Command::Other {
                command,
                subcommand,
                data,
            } => {
                if matches!(*command, READ | WRITE | CPU_MODEL | RUN | STOP | SHORT) {
                    return Err(Error::Unwritable);
                }
                (*command, *subcommand, data.clone())
            }
        };
        let request = Request {
            route,
            timer,
            command,
            subcommand,
            data,
        };
        if 6 + request.data.len() > MAX_LENGTH {
            return Err(Error::Unwritable);
        }
        match Command::parse(&request) {
            Ok(back) if back == *self => Ok(request),
            _ => Err(Error::Unwritable),
        }
    }
}

fn sub(unit: Unit) -> u16 {
    match unit {
        Unit::Word => 0,
        Unit::Bit => 1,
    }
}

fn head_data(device: Device, head: u32, points: u16) -> Result<Vec<u8>, Error> {
    if head > 0x00ff_ffff {
        return Err(Error::Unwritable);
    }
    let [h0, h1, h2, _] = head.to_le_bytes();
    let [p0, p1] = points.to_le_bytes();
    Ok(vec![h0, h1, h2, device.code(), p0, p1])
}

/// What read CPU model name answers: the model, sixteen bytes padded with
/// spaces, and its model code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CpuModel {
    /// The model name, padded with spaces.
    pub name: [u8; 16],
    /// The model code, such as 0x4801 for an R08CPU.
    pub code: u16,
}

impl CpuModel {
    /// `name` padded with spaces; a name past 16 bytes is
    /// [`Error::Unwritable`].
    pub fn new(name: &[u8], code: u16) -> Result<CpuModel, Error> {
        let mut padded = [b' '; 16];
        padded
            .get_mut(..name.len())
            .ok_or(Error::Unwritable)?
            .copy_from_slice(name);
        Ok(CpuModel { name: padded, code })
    }

    /// The response data.
    pub fn to_data(&self) -> Vec<u8> {
        let mut data = Vec::with_capacity(18);
        data.extend_from_slice(&self.name);
        data.extend_from_slice(&self.code.to_le_bytes());
        data
    }

    /// Reads the response data.
    pub fn parse(data: &[u8]) -> Result<CpuModel, Error> {
        let (name, code) = data.split_first_chunk::<16>().ok_or(Error::BadResponse)?;
        let [c0, c1] = *code else {
            return Err(Error::BadResponse);
        };
        Ok(CpuModel {
            name: *name,
            code: u16::from_le_bytes([c0, c1]),
        })
    }
}

/// The data of a batch read's response: words little-endian, or bits two
/// a byte, the first in the high nibble.
pub fn read_data(values: &Values) -> Vec<u8> {
    match values {
        Values::Words(words) => {
            let mut data = Vec::with_capacity(2 * words.len());
            for w in words {
                data.extend_from_slice(&w.to_le_bytes());
            }
            data
        }
        Values::Bits(bits) => {
            let mut data = Vec::with_capacity(bits.len().div_ceil(2));
            for pair in bits.chunks(2) {
                data.push(u8::from(pair[0]) << 4 | pair.get(1).map_or(0, |b| u8::from(*b)));
            }
            data
        }
    }
}

/// The data a failed command answers with: where it failed, its route
/// and its command and subcommand.
pub fn error_data(request: &Request) -> Vec<u8> {
    let mut data = Vec::with_capacity(9);
    data.extend_from_slice(&request.route.bytes());
    data.extend_from_slice(&request.command.to_le_bytes());
    data.extend_from_slice(&request.subcommand.to_le_bytes());
    data
}

#[cfg(kani)]
#[path = "../../../verification/ot/kani/slmp.rs"]
mod proofs;
