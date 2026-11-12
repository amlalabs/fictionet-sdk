//! Omron FINS: frames, commands and responses over UDP and TCP, with no
//! I/O.
//!
//! FINS is how Omron CS, CJ, CP and NJ controllers are read and controlled
//! over Ethernet, on UDP and TCP port 9600. Every message is a frame: a
//! ten-byte header that names the source and destination node, a two-byte
//! command code, and the command's text. A response repeats the command
//! code and adds a two-byte end code. Over UDP one datagram carries one
//! frame. Over TCP each frame rides in a FINS/TCP message ([`tcp`]), and a
//! connection starts with the client asking for a FINS node address.
//!
//! This module follows Omron's Communications Commands Reference Manual
//! (W342-E1-15) for the frame, the commands it types and their end codes.
//! The commands typed are the ones scanners and tools send: MEMORY AREA
//! READ and WRITE (0101, 0102), RUN and STOP (0401, 0402), CPU UNIT DATA
//! READ (0501), CPU UNIT STATUS READ (0601) and CLOCK READ (0701). Any
//! other command is [`Command::Other`], with its text unread.
//!
//! Every reader checks lengths and ranges. A command that breaks the
//! manual becomes the [`EndCode`] a controller answers it with, so a
//! world can send it back as a real controller would. Writers refuse what
//! a reader would refuse or read as something else.
//!
//! The server layer is
//! [`services::ot::fins`](fictionet::stdlib::services::ot::fins).

use fictionet::stdlib::codec::{Wire, be16};

/// The UDP and TCP port FINS listens on.
pub const PORT: u16 = 9600;
/// The FINS header's length.
pub const HEADER_LEN: usize = 10;
/// The most text a command carries after its command code (W342 3-2-1).
pub const MAX_COMMAND_TEXT: usize = 2000;
/// The most text a response carries after its end code.
pub const MAX_RESPONSE_TEXT: usize = 1998;
/// The longest frame: a header, a command code and the most text.
pub const MAX_FRAME: usize = HEADER_LEN + 2 + MAX_COMMAND_TEXT;

/// Why bytes are not a FINS frame or a response this module reads, or why
/// a writer refused a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer bytes than a header and a command code.
    Truncated,
    /// More bytes than a frame may hold.
    TooLong,
    /// An ICF with its reserved bits 1 to 5 set, or without bit 7, which
    /// the manual says is always set.
    Icf(u8),
    /// A response whose text does not match its command: the wrong length
    /// for what it answers, or a value out of range.
    BadResponse,
    /// A command code this module types given to an `Other` command or
    /// response, or a value a typed command cannot carry.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Truncated => f.write_str("fewer bytes than a FINS header and command code"),
    Error::TooLong => f.write_str("more than a FINS frame holds"),
    Error::Icf(icf) => write!(f, "ICF {icf:#04x} has reserved bits set or lacks bit 7"),
    Error::BadResponse => f.write_str("not a well-formed FINS response"),
    Error::Unwritable => f.write_str("a value a FINS reader would refuse or read as another"),
});

/// Where a frame comes from or goes: network, node and unit (W342 3-3-3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Address {
    /// The network: 0 for the local one, 1 to 0x7F for another.
    pub network: u8,
    /// The node: 0 for the controller itself, 1 to 0xFE on Ethernet, 0xFF
    /// to broadcast.
    pub node: u8,
    /// The unit: 0 for the CPU unit, 0x10 to 0x1F for a CPU bus unit,
    /// 0xFE for the unit on the network.
    pub unit: u8,
}

/// A FINS header (W342 3-3-3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Header {
    /// ICF bit 7: bridges are used. Senders set it.
    pub bridges: bool,
    /// ICF bit 6: the frame is a response.
    pub response: bool,
    /// ICF bit 0: the command wants no response.
    pub no_reply: bool,
    /// RSV, which senders set to 0 and the system may use; kept as read.
    pub reserved: u8,
    /// The gateway count, which senders set to 2 or 7 and each bridge
    /// counts down. For the system's use only; nothing checks it.
    pub gateways: u8,
    /// Where the frame goes.
    pub destination: Address,
    /// Where it comes from.
    pub source: Address,
    /// The service id, which a response repeats.
    pub service: u8,
}

impl Header {
    /// The header of a command from `source` to `destination`, wanting a
    /// response, with the gateway count of 2 the manual gives.
    pub fn command(destination: Address, source: Address, service: u8) -> Header {
        Header {
            bridges: true,
            response: false,
            no_reply: false,
            reserved: 0,
            gateways: 2,
            destination,
            source,
            service,
        }
    }

    /// The header of the response to a command with this header: the
    /// addresses swapped, the same service id.
    pub fn reply(&self) -> Header {
        Header {
            bridges: true,
            response: true,
            no_reply: false,
            reserved: 0,
            gateways: self.gateways,
            destination: self.source,
            source: self.destination,
            service: self.service,
        }
    }

    fn icf(&self) -> u8 {
        u8::from(self.bridges) << 7 | u8::from(self.response) << 6 | u8::from(self.no_reply)
    }

    fn parse(b: &[u8; HEADER_LEN]) -> Result<Header, Error> {
        let icf = b[0];
        if icf & 0x3e != 0 || icf & 0x80 == 0 {
            return Err(Error::Icf(icf));
        }
        Ok(Header {
            bridges: true,
            response: icf & 0x40 != 0,
            no_reply: icf & 0x01 != 0,
            reserved: b[1],
            gateways: b[2],
            destination: Address {
                network: b[3],
                node: b[4],
                unit: b[5],
            },
            source: Address {
                network: b[6],
                node: b[7],
                unit: b[8],
            },
            service: b[9],
        })
    }

    fn bytes(&self) -> [u8; HEADER_LEN] {
        [
            self.icf(),
            self.reserved,
            self.gateways,
            self.destination.network,
            self.destination.node,
            self.destination.unit,
            self.source.network,
            self.source.node,
            self.source.unit,
            self.service,
        ]
    }
}

/// A command code: its main and sub request codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CommandCode(pub u8, pub u8);

impl CommandCode {
    /// MEMORY AREA READ.
    pub const MEMORY_AREA_READ: CommandCode = CommandCode(0x01, 0x01);
    /// MEMORY AREA WRITE.
    pub const MEMORY_AREA_WRITE: CommandCode = CommandCode(0x01, 0x02);
    /// RUN.
    pub const RUN: CommandCode = CommandCode(0x04, 0x01);
    /// STOP.
    pub const STOP: CommandCode = CommandCode(0x04, 0x02);
    /// CPU UNIT DATA READ, which scanners call controller data read.
    pub const CONTROLLER_DATA_READ: CommandCode = CommandCode(0x05, 0x01);
    /// CPU UNIT STATUS READ.
    pub const CONTROLLER_STATUS_READ: CommandCode = CommandCode(0x06, 0x01);
    /// CLOCK READ.
    pub const CLOCK_READ: CommandCode = CommandCode(0x07, 0x01);

    /// Whether this module types the command: one of the codes above.
    /// The response to any other carries [`Response::Other`].
    pub fn is_typed(self) -> bool {
        matches!(
            self,
            CommandCode::MEMORY_AREA_READ
                | CommandCode::MEMORY_AREA_WRITE
                | CommandCode::RUN
                | CommandCode::STOP
                | CommandCode::CONTROLLER_DATA_READ
                | CommandCode::CONTROLLER_STATUS_READ
                | CommandCode::CLOCK_READ
        )
    }
}

/// One FINS frame: a header, a command code, and the text after it. A
/// response's text starts with its end code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The header.
    pub header: Header,
    /// The command code.
    pub code: CommandCode,
    /// The command's text, or the response's end code and text.
    pub text: Vec<u8>,
}

impl Frame {
    /// A frame that answers this one with `text` (the end code first).
    pub fn reply(&self, text: Vec<u8>) -> Frame {
        Frame {
            header: self.header.reply(),
            code: self.code,
            text,
        }
    }

    /// The bytes `write` appends.
    pub fn len(&self) -> usize {
        HEADER_LEN + 2 + self.text.len()
    }

    /// Never: a frame always has its header and command code.
    pub fn is_empty(&self) -> bool {
        false
    }

    pub(crate) fn encode(&self, mut append: impl FnMut(&[u8])) -> Result<(), Error> {
        if self.len() > MAX_FRAME {
            return Err(Error::TooLong);
        }
        // A reader refuses an ICF without bit 7.
        if !self.header.bridges {
            return Err(Error::Icf(self.header.icf()));
        }
        append(&self.header.bytes());
        append(&[self.code.0, self.code.1]);
        append(&self.text);
        Ok(())
    }
}

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one whole frame: a FINS datagram, or the frame a FINS/TCP
    /// message carries.
    fn parse(b: &[u8]) -> Result<Frame, Error> {
        let Some((header, rest)) = b.split_first_chunk::<HEADER_LEN>() else {
            return Err(Error::Truncated);
        };
        let header = Header::parse(header)?;
        let [main, sub, text @ ..] = rest else {
            return Err(Error::Truncated);
        };
        if b.len() > MAX_FRAME {
            return Err(Error::TooLong);
        }
        Ok(Frame {
            header,
            code: CommandCode(*main, *sub),
            text: text.to_vec(),
        })
    }

    /// Appends the frame. A frame longer than [`MAX_FRAME`] is
    /// [`Error::TooLong`] and one without ICF bit 7 [`Error::Icf`]; either
    /// leaves `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.len() > MAX_FRAME {
            return Err(Error::TooLong);
        }
        if !self.header.bridges {
            return Err(Error::Icf(self.header.icf()));
        }
        out.reserve(self.len());
        self.encode(|bytes| out.extend_from_slice(bytes))
    }
}

/// A response's end code: its main code in the high byte and its sub-code
/// in the low (W342 5-1-3). Bit 15 says a network relay failed, bit 7 a
/// fatal and bit 6 a non-fatal CPU unit error; with those set the main and
/// sub-codes still say how the command went.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EndCode(pub u16);

impl EndCode {
    /// Normal completion.
    pub const NORMAL: EndCode = EndCode(0x0000);
    /// The command code is not one the unit supports.
    pub const UNDEFINED_COMMAND: EndCode = EndCode(0x0401);
    /// The command is longer than it may be.
    pub const COMMAND_TOO_LONG: EndCode = EndCode(0x1001);
    /// The command is shorter than it must be.
    pub const COMMAND_TOO_SHORT: EndCode = EndCode(0x1002);
    /// The number of elements does not match the data written.
    pub const ELEMENTS_DATA_MISMATCH: EndCode = EndCode(0x1003);
    /// The command's format is wrong.
    pub const COMMAND_FORMAT: EndCode = EndCode(0x1004);
    /// The memory area does not exist.
    pub const AREA_MISSING: EndCode = EndCode(0x1101);
    /// The start address is out of the area.
    pub const ADDRESS_RANGE: EndCode = EndCode(0x1103);
    /// The end address is out of the area.
    pub const ADDRESS_RANGE_EXCEEDED: EndCode = EndCode(0x1104);
    /// The program number is not FFFF.
    pub const PROGRAM_MISSING: EndCode = EndCode(0x1106);
    /// The response would be longer than a frame may carry.
    pub const RESPONSE_TOO_LONG: EndCode = EndCode(0x110b);
    /// A parameter is wrong.
    pub const PARAMETER: EndCode = EndCode(0x110c);
    /// The area is read-only.
    pub const READ_ONLY: EndCode = EndCode(0x2101);
    /// The data cannot be changed.
    pub const CANNOT_CHANGE: EndCode = EndCode(0x2108);
    /// Not possible while the program runs: the mode is wrong.
    pub const WRONG_MODE_RUNNING: EndCode = EndCode(0x2201);
    /// There is no clock.
    pub const CLOCK_MISSING: EndCode = EndCode(0x2303);

    /// Whether the command completed: the main and sub-codes are 0,
    /// whatever the error flags say.
    pub fn is_normal(self) -> bool {
        self.0 & 0x7f3f == 0
    }
}

/// A memory area code (W342 5-2-2, CS/CJ mode). A few codes name two
/// areas told apart by address, as the manual's table does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Area {
    /// CIO area bits (0x30).
    CioBit,
    /// Work area bits (0x31).
    WorkBit,
    /// Holding area bits (0x32).
    HoldingBit,
    /// Auxiliary area bits (0x33).
    AuxiliaryBit,
    /// CIO, work and holding area bits with forced status (0x70 to 0x72).
    ForcedBit(u8),
    /// CIO area words (0xB0).
    CioWord,
    /// Work area words (0xB1).
    WorkWord,
    /// Holding area words (0xB2).
    HoldingWord,
    /// Auxiliary area words (0xB3).
    AuxiliaryWord,
    /// CIO, work and holding area words with forced status (0xF0 to
    /// 0xF2), four bytes each.
    ForcedWord(u8),
    /// Timer and counter completion flags (0x09).
    TimerCounterFlag,
    /// Timer and counter completion flags with forced status (0x49).
    TimerCounterFlagForced,
    /// Timer and counter present values (0x89).
    TimerCounterValue,
    /// DM area bits (0x02).
    DmBit,
    /// DM area words (0x82).
    DmWord,
    /// EM bank bits: banks 0 to 0xF (0x20 to 0x2F) and 0x10 to 0x18
    /// (0xE0 to 0xE8).
    EmBit(u8),
    /// EM bank words: banks 0 to 0xF (0xA0 to 0xAF) and 0x10 to 0x18
    /// (0x60 to 0x68).
    EmWord(u8),
    /// EM banks 0 to 0xF by the codes only CJ2 units take (0x50 to 0x5F).
    EmWordCj2(u8),
    /// The current EM bank's bits (0x0A).
    EmCurrentBit,
    /// The current EM bank's words (0x98).
    EmCurrentWord,
    /// The current EM bank number, or the data registers (0xBC).
    BankOrDataRegister,
    /// Task flag bits (0x06).
    TaskBit,
    /// Task flag status (0x46).
    TaskStatus,
    /// Index registers (0xDC), four bytes each.
    IndexRegister,
    /// Clock pulses and condition flags (0x07).
    PulsesAndFlags,
}

impl Area {
    /// The area for memory area code `code`, if the manual lists it.
    pub fn from_code(code: u8) -> Option<Area> {
        Some(match code {
            0x30 => Area::CioBit,
            0x31 => Area::WorkBit,
            0x32 => Area::HoldingBit,
            0x33 => Area::AuxiliaryBit,
            0x70..=0x72 => Area::ForcedBit(code - 0x70),
            0xb0 => Area::CioWord,
            0xb1 => Area::WorkWord,
            0xb2 => Area::HoldingWord,
            0xb3 => Area::AuxiliaryWord,
            0xf0..=0xf2 => Area::ForcedWord(code - 0xf0),
            0x09 => Area::TimerCounterFlag,
            0x49 => Area::TimerCounterFlagForced,
            0x89 => Area::TimerCounterValue,
            0x02 => Area::DmBit,
            0x82 => Area::DmWord,
            0x20..=0x2f => Area::EmBit(code - 0x20),
            0xe0..=0xe8 => Area::EmBit(code - 0xe0 + 0x10),
            0xa0..=0xaf => Area::EmWord(code - 0xa0),
            0x60..=0x68 => Area::EmWord(code - 0x60 + 0x10),
            0x50..=0x5f => Area::EmWordCj2(code - 0x50),
            0x0a => Area::EmCurrentBit,
            0x98 => Area::EmCurrentWord,
            0xbc => Area::BankOrDataRegister,
            0x06 => Area::TaskBit,
            0x46 => Area::TaskStatus,
            0xdc => Area::IndexRegister,
            0x07 => Area::PulsesAndFlags,
            _ => return None,
        })
    }

    /// The area's memory area code, or `None` for a bank or index out of
    /// range.
    pub fn code(self) -> Option<u8> {
        Some(match self {
            Area::CioBit => 0x30,
            Area::WorkBit => 0x31,
            Area::HoldingBit => 0x32,
            Area::AuxiliaryBit => 0x33,
            Area::ForcedBit(i @ 0..=2) => 0x70 + i,
            Area::CioWord => 0xb0,
            Area::WorkWord => 0xb1,
            Area::HoldingWord => 0xb2,
            Area::AuxiliaryWord => 0xb3,
            Area::ForcedWord(i @ 0..=2) => 0xf0 + i,
            Area::TimerCounterFlag => 0x09,
            Area::TimerCounterFlagForced => 0x49,
            Area::TimerCounterValue => 0x89,
            Area::DmBit => 0x02,
            Area::DmWord => 0x82,
            Area::EmBit(bank @ 0..=0x0f) => 0x20 + bank,
            Area::EmBit(bank @ 0x10..=0x18) => 0xe0 + bank - 0x10,
            Area::EmWord(bank @ 0..=0x0f) => 0xa0 + bank,
            Area::EmWord(bank @ 0x10..=0x18) => 0x60 + bank - 0x10,
            Area::EmWordCj2(bank @ 0..=0x0f) => 0x50 + bank,
            Area::EmCurrentBit => 0x0a,
            Area::EmCurrentWord => 0x98,
            Area::BankOrDataRegister => 0xbc,
            Area::TaskBit => 0x06,
            Area::TaskStatus => 0x46,
            Area::IndexRegister => 0xdc,
            Area::PulsesAndFlags => 0x07,
            _ => return None,
        })
    }

    /// The bytes each element takes: 1 for a bit, 2 for a word, 4 for a
    /// word with forced status or an index register.
    pub fn element_size(self) -> usize {
        match self {
            Area::CioBit
            | Area::WorkBit
            | Area::HoldingBit
            | Area::AuxiliaryBit
            | Area::ForcedBit(_)
            | Area::TimerCounterFlag
            | Area::TimerCounterFlagForced
            | Area::DmBit
            | Area::EmBit(_)
            | Area::EmCurrentBit
            | Area::TaskBit
            | Area::TaskStatus
            | Area::PulsesAndFlags => 1,
            Area::ForcedWord(_) | Area::IndexRegister => 4,
            _ => 2,
        }
    }

    /// Whether the area is addressed by bit: its address names a bit 0 to
    /// 15 of a word.
    pub fn is_bit(self) -> bool {
        self.element_size() == 1
    }
}

/// An address in a memory area: a word, and a bit of it for a bit area
/// (always 0 for a word area).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct MemoryAddress {
    /// The word.
    pub word: u16,
    /// The bit, 0 to 15 in a bit area.
    pub bit: u8,
}

/// The mode RUN changes to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunMode {
    /// MONITOR (2): the program runs and memory may be changed.
    Monitor,
    /// RUN (4).
    Run,
}

/// Which part of the controller's data CPU UNIT DATA READ asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DataPart {
    /// 00: the model, version, system bytes and area data.
    Identity,
    /// 01: the CPU bus units, remote I/O and rack count.
    Configuration,
}

/// A command a controller reads, from a frame's command code and text.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(missing_docs)] // each variant's doc names its fields
pub enum Command {
    /// 0101: read `count` elements of `area` from `address`.
    MemoryAreaRead {
        area: Area,
        address: MemoryAddress,
        count: u16,
    },
    /// 0102: write `data`, `count` elements of `area`, from `address`.
    MemoryAreaWrite {
        area: Area,
        address: MemoryAddress,
        count: u16,
        data: Vec<u8>,
    },
    /// 0401: run, in `mode` (MONITOR when the command leaves it out).
    Run { mode: Option<RunMode> },
    /// 0402: stop, into PROGRAM mode.
    Stop,
    /// 0501: read the controller's data, all of it when `part` is `None`.
    ControllerDataRead { part: Option<DataPart> },
    /// 0601: read the controller's status.
    ControllerStatusRead,
    /// 0701: read the clock.
    ClockRead,
    /// Any other command, with its text unread.
    Other { code: CommandCode, text: Vec<u8> },
}

impl Command {
    /// Reads the command with `code` and `text`. A command that breaks the
    /// manual is the end code a controller answers with: text too short
    /// or long for the command, a memory area the manual does not list, a
    /// bit past 15 or a word area's address with a bit, a write whose data
    /// is not its elements, a read whose answer would not fit, a program
    /// number other than FFFF, or a mode or data part that does not exist.
    pub fn parse(code: CommandCode, text: &[u8]) -> Result<Command, EndCode> {
        if text.len() > MAX_COMMAND_TEXT {
            return Err(EndCode::COMMAND_TOO_LONG);
        }
        let exact = |n: usize| match text.len().cmp(&n) {
            core::cmp::Ordering::Less => Err(EndCode::COMMAND_TOO_SHORT),
            core::cmp::Ordering::Greater => Err(EndCode::COMMAND_TOO_LONG),
            core::cmp::Ordering::Equal => Ok(()),
        };
        Ok(match code {
            CommandCode::MEMORY_AREA_READ => {
                exact(6)?;
                let (area, address, count) = memory(text)?;
                if usize::from(count) * area.element_size() > MAX_RESPONSE_TEXT {
                    return Err(EndCode::RESPONSE_TOO_LONG);
                }
                Command::MemoryAreaRead {
                    area,
                    address,
                    count,
                }
            }
            CommandCode::MEMORY_AREA_WRITE => {
                if text.len() < 6 {
                    return Err(EndCode::COMMAND_TOO_SHORT);
                }
                let (area, address, count) = memory(text)?;
                let data = &text[6..];
                if data.len() != usize::from(count) * area.element_size() {
                    return Err(EndCode::ELEMENTS_DATA_MISMATCH);
                }
                Command::MemoryAreaWrite {
                    area,
                    address,
                    count,
                    data: data.to_vec(),
                }
            }
            CommandCode::RUN => {
                let mode = match text {
                    [] => None,
                    [_] => return Err(EndCode::COMMAND_TOO_SHORT),
                    [0xff, 0xff] => None,
                    [0xff, 0xff, 0x02] => Some(RunMode::Monitor),
                    [0xff, 0xff, 0x04] => Some(RunMode::Run),
                    [0xff, 0xff, _] => return Err(EndCode::PARAMETER),
                    [_, _] | [_, _, _] => return Err(EndCode::PROGRAM_MISSING),
                    _ => return Err(EndCode::COMMAND_TOO_LONG),
                };
                Command::Run { mode }
            }
            CommandCode::STOP => {
                match text {
                    [] | [0xff, 0xff] => {}
                    [_] => return Err(EndCode::COMMAND_TOO_SHORT),
                    [_, _] => return Err(EndCode::PROGRAM_MISSING),
                    _ => return Err(EndCode::COMMAND_TOO_LONG),
                }
                Command::Stop
            }
            CommandCode::CONTROLLER_DATA_READ => Command::ControllerDataRead {
                part: match text {
                    [] => None,
                    [0x00] => Some(DataPart::Identity),
                    [0x01] => Some(DataPart::Configuration),
                    [_] => return Err(EndCode::PARAMETER),
                    _ => return Err(EndCode::COMMAND_TOO_LONG),
                },
            },
            CommandCode::CONTROLLER_STATUS_READ => {
                exact(0)?;
                Command::ControllerStatusRead
            }
            CommandCode::CLOCK_READ => {
                exact(0)?;
                Command::ClockRead
            }
            code => Command::Other {
                code,
                text: text.to_vec(),
            },
        })
    }

    /// The command's code.
    pub fn code(&self) -> CommandCode {
        match self {
            Command::MemoryAreaRead { .. } => CommandCode::MEMORY_AREA_READ,
            Command::MemoryAreaWrite { .. } => CommandCode::MEMORY_AREA_WRITE,
            Command::Run { .. } => CommandCode::RUN,
            Command::Stop => CommandCode::STOP,
            Command::ControllerDataRead { .. } => CommandCode::CONTROLLER_DATA_READ,
            Command::ControllerStatusRead => CommandCode::CONTROLLER_STATUS_READ,
            Command::ClockRead => CommandCode::CLOCK_READ,
            Command::Other { code, .. } => *code,
        }
    }

    /// The command's text, for a world that plays a client. A command
    /// [`Command::parse`] would refuse or read as another is
    /// [`Error::Unwritable`].
    pub fn to_text(&self) -> Result<Vec<u8>, Error> {
        let text = match self {
            Command::MemoryAreaRead {
                area,
                address,
                count,
            } => memory_text(*area, *address, *count)?,
            Command::MemoryAreaWrite {
                area,
                address,
                count,
                data,
            } => {
                let mut text = memory_text(*area, *address, *count)?;
                text.extend_from_slice(data);
                text
            }
            Command::Run { mode: None } => Vec::new(),
            Command::Run { mode: Some(mode) } => vec![
                0xff,
                0xff,
                match mode {
                    RunMode::Monitor => 0x02,
                    RunMode::Run => 0x04,
                },
            ],
            Command::Stop | Command::ControllerStatusRead | Command::ClockRead => Vec::new(),
            Command::ControllerDataRead { part } => match part {
                None => Vec::new(),
                Some(DataPart::Identity) => vec![0x00],
                Some(DataPart::Configuration) => vec![0x01],
            },
            Command::Other { code, text } => {
                if code.is_typed() {
                    return Err(Error::Unwritable);
                }
                text.clone()
            }
        };
        match Command::parse(self.code(), &text) {
            Ok(back) if back == *self => Ok(text),
            _ => Err(Error::Unwritable),
        }
    }
}

/// The area, address and count at the start of a memory command's text,
/// which has at least six bytes.
fn memory(text: &[u8]) -> Result<(Area, MemoryAddress, u16), EndCode> {
    let area = Area::from_code(text[0]).ok_or(EndCode::AREA_MISSING)?;
    let address = MemoryAddress {
        word: be16(text, 1).ok_or(EndCode::COMMAND_TOO_SHORT)?,
        bit: text[3],
    };
    let bits = if area.is_bit() { 15 } else { 0 };
    if address.bit > bits {
        return Err(EndCode::ADDRESS_RANGE);
    }
    let count = be16(text, 4).ok_or(EndCode::COMMAND_TOO_SHORT)?;
    Ok((area, address, count))
}

fn memory_text(area: Area, address: MemoryAddress, count: u16) -> Result<Vec<u8>, Error> {
    let code = area.code().ok_or(Error::Unwritable)?;
    let mut text = Vec::with_capacity(6);
    text.push(code);
    text.extend_from_slice(&address.word.to_be_bytes());
    text.push(address.bit);
    text.extend_from_slice(&count.to_be_bytes());
    Ok(text)
}

/// Twenty bytes of ASCII text, as CPU UNIT DATA READ carries a model or a
/// version.
pub type Text20 = [u8; 20];

/// The area data of CPU UNIT DATA READ (W342 5-3-15).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct AreaData {
    /// The usable program area, in K words.
    pub program_area: u16,
    /// The area bit commands reach, in K bytes (always 23).
    pub iom: u8,
    /// The DM area's words (always 32,768).
    pub dm_words: u16,
    /// The most timers and counters, in units of 1,024 (always 8).
    pub timer_counter: u8,
    /// The EM banks without file memory.
    pub em_banks: u8,
    /// Two bytes the manual leaves unused, which scanners print as the
    /// number of steps or transitions.
    pub unused: u16,
    /// The memory card: 0 for none, 4 for flash.
    pub memory_card: u8,
    /// The memory card's size in K bytes, 0 without one.
    pub memory_card_size: u16,
}

/// What CPU UNIT DATA READ with data 00 reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ControllerIdentity {
    /// The CPU unit's model, padded with spaces.
    pub model: Text20,
    /// The CPU unit's internal system version, padded with NULs.
    pub version: Text20,
    /// The bytes for system use: the DIP switches, the largest EM bank,
    /// then reserved bytes.
    pub system: [u8; 40],
    /// The area data.
    pub area: AreaData,
}

impl ControllerIdentity {
    /// The identity of `model` at `version`, padded as the manual says:
    /// the model with spaces, the version with NULs. Text longer than 20
    /// bytes is [`Error::Unwritable`].
    pub fn new(model: &[u8], version: &[u8], area: AreaData) -> Result<ControllerIdentity, Error> {
        Ok(ControllerIdentity {
            model: padded(model, b' ')?,
            version: padded(version, 0)?,
            system: [0; 40],
            area,
        })
    }
}

fn padded(text: &[u8], pad: u8) -> Result<Text20, Error> {
    let mut out = [pad; 20];
    out.get_mut(..text.len())
        .ok_or(Error::Unwritable)?
        .copy_from_slice(text);
    Ok(out)
}

/// What CPU UNIT DATA READ with data 01 reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ControllerConfiguration {
    /// The CPU bus units 0 to 15: bit 15 says one is present, bits 0 to
    /// 14 give its model id.
    pub bus_units: [u16; 16],
    /// The 32 bytes after them, reserved for the system.
    pub reserved: [u8; 32],
    /// The SYSMAC BUS masters mounted, 0 to 2.
    pub bus_masters: u8,
    /// The racks connected to the CPU unit, 1 to 8, in the low four bits.
    pub racks: u8,
}

/// The data CPU UNIT DATA READ answers with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ControllerData {
    /// The answer to data 00.
    Identity(ControllerIdentity),
    /// The answer to data 01.
    Configuration(ControllerConfiguration),
    /// The answer with no data: both.
    Both(ControllerIdentity, ControllerConfiguration),
}

const IDENTITY_LEN: usize = 92;
const CONFIGURATION_LEN: usize = 67;

impl ControllerData {
    fn write(&self, out: &mut Vec<u8>) {
        let identity = |out: &mut Vec<u8>, id: &ControllerIdentity| {
            out.extend_from_slice(&id.model);
            out.extend_from_slice(&id.version);
            out.extend_from_slice(&id.system);
            let a = &id.area;
            out.extend_from_slice(&a.program_area.to_be_bytes());
            out.push(a.iom);
            out.extend_from_slice(&a.dm_words.to_be_bytes());
            out.push(a.timer_counter);
            out.push(a.em_banks);
            out.extend_from_slice(&a.unused.to_be_bytes());
            out.push(a.memory_card);
            out.extend_from_slice(&a.memory_card_size.to_be_bytes());
        };
        let configuration = |out: &mut Vec<u8>, c: &ControllerConfiguration| {
            for unit in c.bus_units {
                out.extend_from_slice(&unit.to_be_bytes());
            }
            out.extend_from_slice(&c.reserved);
            out.extend_from_slice(&[0, c.bus_masters, c.racks]);
        };
        match self {
            ControllerData::Identity(id) => identity(out, id),
            ControllerData::Configuration(c) => configuration(out, c),
            ControllerData::Both(id, c) => {
                identity(out, id);
                configuration(out, c);
            }
        }
    }

    fn parse(text: &[u8]) -> Result<ControllerData, Error> {
        let identity = |b: &[u8]| -> ControllerIdentity {
            let mut model = [0; 20];
            model.copy_from_slice(&b[..20]);
            let mut version = [0; 20];
            version.copy_from_slice(&b[20..40]);
            let mut system = [0; 40];
            system.copy_from_slice(&b[40..80]);
            let a = &b[80..92];
            ControllerIdentity {
                model,
                version,
                system,
                area: AreaData {
                    program_area: u16::from_be_bytes([a[0], a[1]]),
                    iom: a[2],
                    dm_words: u16::from_be_bytes([a[3], a[4]]),
                    timer_counter: a[5],
                    em_banks: a[6],
                    unused: u16::from_be_bytes([a[7], a[8]]),
                    memory_card: a[9],
                    memory_card_size: u16::from_be_bytes([a[10], a[11]]),
                },
            }
        };
        let configuration = |b: &[u8]| -> Result<ControllerConfiguration, Error> {
            let mut bus_units = [0; 16];
            for (i, unit) in bus_units.iter_mut().enumerate() {
                *unit = u16::from_be_bytes([b[2 * i], b[2 * i + 1]]);
            }
            let mut reserved = [0; 32];
            reserved.copy_from_slice(&b[32..64]);
            // The remote I/O data's first byte is always 0.
            if b[64] != 0 {
                return Err(Error::BadResponse);
            }
            Ok(ControllerConfiguration {
                bus_units,
                reserved,
                bus_masters: b[65],
                racks: b[66],
            })
        };
        Ok(match text.len() {
            IDENTITY_LEN => ControllerData::Identity(identity(text)),
            CONFIGURATION_LEN => ControllerData::Configuration(configuration(text)?),
            n if n == IDENTITY_LEN + CONFIGURATION_LEN => ControllerData::Both(
                identity(&text[..IDENTITY_LEN]),
                configuration(&text[IDENTITY_LEN..])?,
            ),
            _ => return Err(Error::BadResponse),
        })
    }
}

/// The CPU unit's operating mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// PROGRAM (0): stopped.
    Program,
    /// MONITOR (2).
    Monitor,
    /// RUN (4).
    Run,
}

impl Mode {
    fn code(self) -> u8 {
        match self {
            Mode::Program => 0,
            Mode::Monitor => 2,
            Mode::Run => 4,
        }
    }

    fn from_code(code: u8) -> Option<Mode> {
        match code {
            0 => Some(Mode::Program),
            2 => Some(Mode::Monitor),
            4 => Some(Mode::Run),
            _ => None,
        }
    }
}

/// What CPU UNIT STATUS READ answers (W342 5-3-17).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ControllerStatus {
    /// The user program is running.
    pub running: bool,
    /// The built-in flash memory is being written.
    pub flash_writing: bool,
    /// A battery is fitted.
    pub battery: bool,
    /// The CPU waits for a signal from a device.
    pub standby: bool,
    /// The operating mode.
    pub mode: Mode,
    /// The fatal error flags.
    pub fatal: u16,
    /// The non-fatal error flags.
    pub non_fatal: u16,
    /// Which of messages 0 to 7 MSG has set.
    pub messages: u8,
    /// The most serious error's code, 0 for none.
    pub error_code: u16,
    /// The FAL or FALS message, sixteen spaces without one.
    pub error_message: [u8; 16],
}

const STATUS_LEN: usize = 26;

impl ControllerStatus {
    /// A controller in `mode` with no errors and no messages.
    pub fn new(mode: Mode) -> ControllerStatus {
        ControllerStatus {
            running: mode != Mode::Program,
            flash_writing: false,
            battery: true,
            standby: false,
            mode,
            fatal: 0,
            non_fatal: 0,
            messages: 0,
            error_code: 0,
            error_message: [b' '; 16],
        }
    }

    fn write(&self, out: &mut Vec<u8>) {
        let status = u8::from(self.running)
            | u8::from(self.flash_writing) << 1
            | u8::from(self.battery) << 2
            | u8::from(self.standby) << 7;
        out.extend_from_slice(&[status, self.mode.code()]);
        out.extend_from_slice(&self.fatal.to_be_bytes());
        out.extend_from_slice(&self.non_fatal.to_be_bytes());
        out.extend_from_slice(&[0, self.messages]);
        out.extend_from_slice(&self.error_code.to_be_bytes());
        out.extend_from_slice(&self.error_message);
    }

    fn parse(t: &[u8]) -> Result<ControllerStatus, Error> {
        if t.len() != STATUS_LEN {
            return Err(Error::BadResponse);
        }
        // Bits 3 to 6 of the status are undefined, and the messages' first
        // byte is always 0.
        if t[0] & 0x78 != 0 || t[6] != 0 {
            return Err(Error::BadResponse);
        }
        let mut error_message = [0; 16];
        error_message.copy_from_slice(&t[10..26]);
        Ok(ControllerStatus {
            running: t[0] & 0x01 != 0,
            flash_writing: t[0] & 0x02 != 0,
            battery: t[0] & 0x04 != 0,
            standby: t[0] & 0x80 != 0,
            mode: Mode::from_code(t[1]).ok_or(Error::BadResponse)?,
            fatal: u16::from_be_bytes([t[2], t[3]]),
            non_fatal: u16::from_be_bytes([t[4], t[5]]),
            messages: t[7],
            error_code: u16::from_be_bytes([t[8], t[9]]),
            error_message,
        })
    }
}

/// What CLOCK READ answers: the date and time, in binary here and in BCD
/// on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Clock {
    /// The year's last two digits, 0 to 99.
    pub year: u8,
    /// 1 to 12.
    pub month: u8,
    /// 1 to 31.
    pub day: u8,
    /// 0 to 23.
    pub hour: u8,
    /// 0 to 59.
    pub minute: u8,
    /// 0 to 59.
    pub second: u8,
    /// 0 for Sunday to 6 for Saturday.
    pub weekday: u8,
}

impl Clock {
    fn fields(&self) -> [(u8, core::ops::RangeInclusive<u8>); 6] {
        [
            (self.year, 0..=99),
            (self.month, 1..=12),
            (self.day, 1..=31),
            (self.hour, 0..=23),
            (self.minute, 0..=59),
            (self.second, 0..=59),
        ]
    }

    /// Whether every field is in its range.
    pub fn is_valid(&self) -> bool {
        self.fields().iter().all(|(v, r)| r.contains(v)) && self.weekday <= 6
    }

    fn write(&self, out: &mut Vec<u8>) {
        for (value, _) in self.fields() {
            out.push(((value / 10) << 4) | (value % 10));
        }
        out.push(self.weekday);
    }

    fn parse(t: &[u8]) -> Result<Clock, Error> {
        let [year, month, day, hour, minute, second, weekday] = *t else {
            return Err(Error::BadResponse);
        };
        let bcd = |b: u8| {
            if b >> 4 > 9 || b & 0xf > 9 {
                Err(Error::BadResponse)
            } else {
                Ok((b >> 4) * 10 + (b & 0xf))
            }
        };
        let clock = Clock {
            year: bcd(year)?,
            month: bcd(month)?,
            day: bcd(day)?,
            hour: bcd(hour)?,
            minute: bcd(minute)?,
            second: bcd(second)?,
            weekday,
        };
        if !clock.is_valid() {
            return Err(Error::BadResponse);
        }
        Ok(clock)
    }
}

/// A response's text after its end code, read by the command it answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Response {
    /// No text: a write, RUN, STOP, or any command that failed.
    Done,
    /// MEMORY AREA READ: the elements read, as the area lays them out.
    Memory(Vec<u8>),
    /// CPU UNIT DATA READ.
    ControllerData(ControllerData),
    /// CPU UNIT STATUS READ.
    ControllerStatus(ControllerStatus),
    /// CLOCK READ.
    Clock(Clock),
    /// The text of any other command's response, unread.
    Other(Vec<u8>),
}

impl Response {
    /// Reads the response text (end code first) to a command with `code`.
    /// A command that failed carries no text past its end code; a typed
    /// command's text must be what it answers with.
    pub fn parse(code: CommandCode, text: &[u8]) -> Result<(EndCode, Response), Error> {
        let [high, low, rest @ ..] = text else {
            return Err(Error::BadResponse);
        };
        if rest.len() > MAX_RESPONSE_TEXT {
            return Err(Error::BadResponse);
        }
        let end = EndCode(u16::from_be_bytes([*high, *low]));
        if !code.is_typed() {
            return Ok((end, Response::Other(rest.to_vec())));
        }
        if !end.is_normal() || rest.is_empty() {
            return match rest {
                [] => Ok((end, Response::Done)),
                _ => Err(Error::BadResponse),
            };
        }
        let response = match code {
            CommandCode::MEMORY_AREA_READ => Response::Memory(rest.to_vec()),
            CommandCode::CONTROLLER_DATA_READ => {
                Response::ControllerData(ControllerData::parse(rest)?)
            }
            CommandCode::CONTROLLER_STATUS_READ => {
                Response::ControllerStatus(ControllerStatus::parse(rest)?)
            }
            CommandCode::CLOCK_READ => Response::Clock(Clock::parse(rest)?),
            _ => return Err(Error::BadResponse),
        };
        Ok((end, response))
    }

    /// The response text, end code first, to a command with `code`. A
    /// response [`Response::parse`] would refuse or read as another is
    /// [`Error::Unwritable`]: text with an end code that is not normal,
    /// text a command does not answer with, a clock out of range, or
    /// memory longer than a response carries. The text is allocated once,
    /// at its length.
    pub fn to_text(&self, code: CommandCode, end: EndCode) -> Result<Vec<u8>, Error> {
        let length = 2 + match self {
            Response::Done => 0,
            Response::Memory(data) | Response::Other(data) => data.len(),
            Response::ControllerData(ControllerData::Identity(_)) => IDENTITY_LEN,
            Response::ControllerData(ControllerData::Configuration(_)) => CONFIGURATION_LEN,
            Response::ControllerData(ControllerData::Both(..)) => IDENTITY_LEN + CONFIGURATION_LEN,
            Response::ControllerStatus(_) => STATUS_LEN,
            Response::Clock(_) => 7,
        };
        if length - 2 > MAX_RESPONSE_TEXT {
            return Err(Error::Unwritable);
        }
        let fits = match self {
            Response::Done => code.is_typed(),
            Response::Other(_) => !code.is_typed(),
            _ if !end.is_normal() => false,
            Response::Memory(data) => code == CommandCode::MEMORY_AREA_READ && !data.is_empty(),
            Response::ControllerData(_) => code == CommandCode::CONTROLLER_DATA_READ,
            Response::ControllerStatus(_) => code == CommandCode::CONTROLLER_STATUS_READ,
            Response::Clock(clock) => code == CommandCode::CLOCK_READ && clock.is_valid(),
        };
        if !fits {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::with_capacity(length);
        out.extend_from_slice(&end.0.to_be_bytes());
        match self {
            Response::Done => {}
            Response::Memory(data) | Response::Other(data) => out.extend_from_slice(data),
            Response::ControllerData(data) => data.write(&mut out),
            Response::ControllerStatus(status) => status.write(&mut out),
            Response::Clock(clock) => clock.write(&mut out),
        }
        Ok(out)
    }
}

pub mod tcp {
    //! FINS/TCP: the messages that carry FINS frames over a TCP
    //! connection, and the node address exchange that opens one.
    //!
    //! Each message has a sixteen-byte header: `FINS` in ASCII, the
    //! length of what follows the length field, a command and an error
    //! code, all four bytes and big-endian. A client opens with command 0,
    //! naming the FINS node address it wants (0 for one the server
    //! picks); the server answers with command 1, the client's node and
    //! its own. Frames then travel as command 2. When the server refuses,
    //! it sends command 3 with an [`ErrorCode`] and closes the connection.
    //!
    //! Omron documents this in the Ethernet units' operation manuals
    //! (W421, W465), which were not at hand when this was written: the
    //! layout and codes follow nmap's omron-info script, the device
    //! research notes and what Omron's Ethernet manuals are known to say.
    //! The differential tests hold the opening and frames to nmap.

    use fictionet::stdlib::codec::{Wire, be32};

    /// The magic that starts every message.
    pub const MAGIC: [u8; 4] = *b"FINS";
    /// The header: magic, length, command and error code.
    pub const HEADER_LEN: usize = 16;
    /// The longest body: a FINS frame of the longest a command may be.
    pub const MAX_BODY: usize = super::MAX_FRAME;
    /// The longest message.
    pub const MAX_MESSAGE: usize = HEADER_LEN + MAX_BODY;

    /// An error code of a FINS/TCP header.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct ErrorCode(pub u32);

    impl ErrorCode {
        /// No error.
        pub const NORMAL: ErrorCode = ErrorCode(0x00);
        /// The header does not start with `FINS`.
        pub const NOT_FINS: ErrorCode = ErrorCode(0x01);
        /// The length is too long.
        pub const TOO_LONG: ErrorCode = ErrorCode(0x02);
        /// The command is not supported.
        pub const UNSUPPORTED: ErrorCode = ErrorCode(0x03);
        /// Every connection is in use.
        pub const ALL_CONNECTIONS_IN_USE: ErrorCode = ErrorCode(0x20);
        /// The node asked for is connected already.
        pub const NODE_CONNECTED: ErrorCode = ErrorCode(0x21);
        /// A protected node, from an address not allowed it.
        pub const PROTECTED_NODE: ErrorCode = ErrorCode(0x22);
        /// The client's node address is out of range.
        pub const CLIENT_NODE_RANGE: ErrorCode = ErrorCode(0x23);
        /// The client asked for the server's node address.
        pub const SAME_NODE: ErrorCode = ErrorCode(0x24);
        /// Every node address the server gives out is taken.
        pub const NO_NODE_LEFT: ErrorCode = ErrorCode(0x25);
    }

    /// What a FINS/TCP message carries.
    #[derive(Clone, Debug, PartialEq, Eq)]
    #[allow(missing_docs)] // each variant's doc names its fields
    pub enum Body {
        /// Command 0, client to server: the node address the client wants,
        /// 0 for one the server picks.
        NodeRequest { client: u32 },
        /// Command 1, server to client: the client's node and the
        /// server's.
        NodeResponse { client: u32, server: u32 },
        /// Command 2: a FINS frame's bytes.
        Frame(Vec<u8>),
        /// Command 3: the server refused; the header's error code says
        /// why.
        ErrorNotification,
        /// Command 6, connection confirmation, with whatever it carries.
        Confirmation(Vec<u8>),
        /// Any other command, with its body unread.
        Other { command: u32, body: Vec<u8> },
    }

    impl Body {
        /// The body's command number.
        pub fn command(&self) -> u32 {
            match self {
                Body::NodeRequest { .. } => 0,
                Body::NodeResponse { .. } => 1,
                Body::Frame(_) => 2,
                Body::ErrorNotification => 3,
                Body::Confirmation(_) => 6,
                Body::Other { command, .. } => *command,
            }
        }

        fn len(&self) -> usize {
            match self {
                Body::NodeRequest { .. } => 4,
                Body::NodeResponse { .. } => 8,
                Body::ErrorNotification => 0,
                Body::Frame(b) | Body::Confirmation(b) | Body::Other { body: b, .. } => b.len(),
            }
        }
    }

    /// One FINS/TCP message.
    #[derive(fictionet_buf::Audit, Clone, Debug, PartialEq, Eq)]
    pub struct Message {
        /// The header's error code.
        #[audit(skip)]
        pub error: ErrorCode,
        /// The command and what it carries.
        #[audit(skip)]
        pub body: Body,
    }

    /// Why bytes are not a FINS/TCP message, or why a writer refused one.
    /// A server answers the first two with [`ErrorCode::NOT_FINS`] and
    /// [`ErrorCode::TOO_LONG`] and closes the connection.
    #[derive(fictionet_buf::Audit, Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Error {
        /// The message does not start with `FINS`.
        Magic,
        /// A length past [`MAX_BODY`] plus the command and error code, or
        /// below them.
        Length(u32),
        /// A body that does not fit its command: a node request that is
        /// not four bytes, a node response not eight, or an error
        /// notification with a body.
        Body(u32),
        /// The input ended before a whole message, or bytes follow one.
        Truncated,
        /// A typed command given to [`Body::Other`].
        Unwritable,
    }

    fictionet::error_display!(Error, f, {
        Error::Magic => f.write_str("a FINS/TCP message that does not start with FINS"),
        Error::Length(n) => write!(f, "FINS/TCP length {n} out of range"),
        Error::Body(c) => write!(f, "a FINS/TCP body that does not fit command {c}"),
        Error::Truncated => f.write_str("not exactly one FINS/TCP message"),
        Error::Unwritable => f.write_str("a typed FINS/TCP command given as another"),
    });

    impl Message {
        /// Reads the message at the start of `b`: `Ok(None)` while only
        /// part of one has come, else the message and the bytes it took.
        /// A wrong magic is known from the first byte that differs.
        pub fn parse_prefix(b: &[u8]) -> Result<Option<(Message, usize)>, Error> {
            let seen = b.len().min(4);
            if b[..seen] != MAGIC[..seen] {
                return Err(Error::Magic);
            }
            let Some(length) = be32(b, 4) else {
                return Ok(None);
            };
            if length < 8 || length as usize > MAX_BODY + 8 {
                return Err(Error::Length(length));
            }
            let end = 8 + length as usize;
            if b.len() < end {
                return Ok(None);
            }
            let command = be32(b, 8).ok_or(Error::Truncated)?;
            let error = ErrorCode(be32(b, 12).ok_or(Error::Truncated)?);
            let body = &b[HEADER_LEN..end];
            let body = match command {
                0 => Body::NodeRequest {
                    client: word(body, command)?,
                },
                1 => {
                    if body.len() != 8 {
                        return Err(Error::Body(command));
                    }
                    Body::NodeResponse {
                        client: word(&body[..4], command)?,
                        server: word(&body[4..], command)?,
                    }
                }
                2 => Body::Frame(body.to_vec()),
                3 if body.is_empty() => Body::ErrorNotification,
                3 => return Err(Error::Body(command)),
                6 => Body::Confirmation(body.to_vec()),
                command => Body::Other {
                    command,
                    body: body.to_vec(),
                },
            };
            Ok(Some((Message { error, body }, end)))
        }

        fn encode(&self, mut append: impl FnMut(&[u8])) -> Result<(), Error> {
            if self.body.len() > MAX_BODY {
                return Err(Error::Length(self.body.len() as u32 + 8));
            }
            if let Body::Other { command, .. } = self.body
                && matches!(command, 0..=3 | 6)
            {
                return Err(Error::Unwritable);
            }
            append(&MAGIC);
            append(&(8 + self.body.len() as u32).to_be_bytes());
            append(&self.body.command().to_be_bytes());
            append(&self.error.0.to_be_bytes());
            match &self.body {
                Body::NodeRequest { client } => append(&client.to_be_bytes()),
                Body::NodeResponse { client, server } => {
                    append(&client.to_be_bytes());
                    append(&server.to_be_bytes());
                }
                Body::ErrorNotification => {}
                Body::Frame(b) | Body::Confirmation(b) | Body::Other { body: b, .. } => append(b),
            }
            Ok(())
        }

        /// The bytes the message takes.
        pub fn len(&self) -> usize {
            HEADER_LEN + self.body.len()
        }

        /// Never: a message has its header.
        pub fn is_empty(&self) -> bool {
            false
        }
    }

    fn word(b: &[u8], command: u32) -> Result<u32, Error> {
        match *b {
            [a, b, c, d] => Ok(u32::from_be_bytes([a, b, c, d])),
            _ => Err(Error::Body(command)),
        }
    }

    impl Wire for Message {
        type ParseError = Error;
        type WriteError = Error;

        fn parse(b: &[u8]) -> Result<Message, Error> {
            match Message::parse_prefix(b)? {
                Some((message, used)) if used == b.len() => Ok(message),
                _ => Err(Error::Truncated),
            }
        }

        fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
            if self.body.len() > MAX_BODY {
                return Err(Error::Length(self.body.len() as u32 + 8));
            }
            out.reserve(self.len());
            self.encode(|bytes| out.extend_from_slice(bytes))
        }
    }

    fictionet::prefixed! {
        /// Reads FINS/TCP messages without holding input bytes, with a
        /// buffer of at most [`MAX_MESSAGE`].
        Message => (Message, Error, ());
        name = "FINS/TCP";
        default {}
        capacity(_limit) { MAX_MESSAGE }

        /// Reads one message. A wrong magic or length is an error at once.
        #[inline]
        fn parse_prefix(
            input: &[u8],
            _limit: &Self::Limit,
        ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
            Message::parse_prefix(input)
        }
    }

    impl fictionet::stdlib::layer::BoundedWire for Message {
        fn write_bounded(
            &self,
            out: &mut fictionet::stdlib::layer::BoundedWriter<'_>,
        ) -> Result<(), Error> {
            self.encode(|bytes| out.extend_from_slice(bytes))
        }

        fn write_bound(&self) -> Result<usize, Error> {
            if self.body.len() > MAX_BODY {
                return Err(Error::Length(self.body.len() as u32 + 8));
            }
            Ok(self.len())
        }
    }

    impl fictionet::stdlib::layer::BoundedDecode for fictionet::stdlib::codec::Frames<Message> {
        /// A message's body, the most a reader copies out.
        fn allocation_bound(&self) -> usize {
            MAX_BODY
        }
    }
}

#[cfg(kani)]
#[path = "../../../verification/ot/kani/fins.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::tcp::{Body, ErrorCode, Message};
    use super::*;
    use fictionet::Entropy;
    use fictionet::stdlib::test_support::rounds;

    /// nmap's omron-info request over UDP: CPU UNIT DATA READ, data 00.
    const NMAP_UDP: [u8; 13] = [0x80, 0, 2, 0, 0, 0, 0, 0x63, 0, 0xef, 0x05, 0x01, 0];

    #[test]
    fn nmaps_request_reads_as_controller_data_read() {
        let frame = Frame::parse(&NMAP_UDP).unwrap();
        assert!(!frame.header.response && !frame.header.no_reply);
        assert_eq!(frame.header.source.node, 0x63);
        assert_eq!(frame.header.service, 0xef);
        assert_eq!(
            Command::parse(frame.code, &frame.text),
            Ok(Command::ControllerDataRead {
                part: Some(DataPart::Identity)
            })
        );
        let reply = frame.reply(vec![0, 0]);
        assert_eq!(reply.header.destination, frame.header.source);
        assert_eq!(reply.header.source, frame.header.destination);
        assert!(reply.header.response);
    }

    #[test]
    fn the_manuals_read_example() {
        // W342 3-4-1: read ten words from D00010.
        let text = [0x82, 0x00, 0x0a, 0x00, 0x00, 0x0a];
        assert_eq!(
            Command::parse(CommandCode::MEMORY_AREA_READ, &text),
            Ok(Command::MemoryAreaRead {
                area: Area::DmWord,
                address: MemoryAddress { word: 10, bit: 0 },
                count: 10
            })
        );
    }

    #[test]
    fn malformed_commands_get_the_manuals_end_codes() {
        use CommandCode as C;
        let cases: [(CommandCode, &[u8], EndCode); 14] = [
            (
                C::MEMORY_AREA_READ,
                &[0x82, 0, 0, 0, 0],
                EndCode::COMMAND_TOO_SHORT,
            ),
            (
                C::MEMORY_AREA_READ,
                &[0x82, 0, 0, 0, 0, 1, 0],
                EndCode::COMMAND_TOO_LONG,
            ),
            (
                C::MEMORY_AREA_READ,
                &[0x01, 0, 0, 0, 0, 1],
                EndCode::AREA_MISSING,
            ),
            (
                C::MEMORY_AREA_READ,
                &[0x82, 0, 0, 1, 0, 1],
                EndCode::ADDRESS_RANGE,
            ),
            (
                C::MEMORY_AREA_READ,
                &[0x30, 0, 0, 16, 0, 1],
                EndCode::ADDRESS_RANGE,
            ),
            // 1000 words is 2000 bytes, past what a response carries.
            (
                C::MEMORY_AREA_READ,
                &[0x82, 0, 0, 0, 0x03, 0xe8],
                EndCode::RESPONSE_TOO_LONG,
            ),
            (
                C::MEMORY_AREA_WRITE,
                &[0x82, 0, 0, 0, 0, 2, 1, 2, 3],
                EndCode::ELEMENTS_DATA_MISMATCH,
            ),
            (C::RUN, &[0xff], EndCode::COMMAND_TOO_SHORT),
            (C::RUN, &[0x00, 0x01, 0x04], EndCode::PROGRAM_MISSING),
            (C::RUN, &[0xff, 0xff, 0x03], EndCode::PARAMETER),
            (C::STOP, &[0xff, 0xff, 0], EndCode::COMMAND_TOO_LONG),
            (C::CONTROLLER_DATA_READ, &[2], EndCode::PARAMETER),
            (C::CONTROLLER_STATUS_READ, &[0], EndCode::COMMAND_TOO_LONG),
            (C::CLOCK_READ, &[0], EndCode::COMMAND_TOO_LONG),
        ];
        for (code, text, end) in cases {
            assert_eq!(Command::parse(code, text), Err(end), "{code:?} {text:02x?}");
        }
        // The manual's short forms of RUN and STOP.
        assert_eq!(Command::parse(C::RUN, &[]), Ok(Command::Run { mode: None }));
        assert_eq!(
            Command::parse(C::RUN, &[0xff, 0xff]),
            Ok(Command::Run { mode: None })
        );
        assert_eq!(Command::parse(C::STOP, &[0xff, 0xff]), Ok(Command::Stop));
    }

    #[test]
    fn every_memory_area_code_reads_back() {
        for code in 0..=255u8 {
            if let Some(area) = Area::from_code(code) {
                assert_eq!(area.code(), Some(code));
                let size = area.element_size();
                assert!([1, 2, 4].contains(&size));
                let read = Command::MemoryAreaRead {
                    area,
                    address: MemoryAddress {
                        word: 7,
                        bit: if area.is_bit() { 15 } else { 0 },
                    },
                    count: 3,
                };
                assert_eq!(
                    Command::parse(read.code(), &read.to_text().unwrap()),
                    Ok(read)
                );
            }
        }
        assert_eq!(Area::EmWord(0x19).code(), None);
        assert_eq!(Area::ForcedBit(3).code(), None);
    }

    #[test]
    fn writers_refuse_what_readers_refuse() {
        let other = Command::Other {
            code: CommandCode::CLOCK_READ,
            text: vec![],
        };
        assert_eq!(other.to_text(), Err(Error::Unwritable));
        let long = Command::MemoryAreaWrite {
            area: Area::DmWord,
            address: MemoryAddress::default(),
            count: 2,
            data: vec![0; 3],
        };
        assert_eq!(long.to_text(), Err(Error::Unwritable));
        let bad_clock = Response::Clock(Clock {
            year: 26,
            month: 13,
            day: 1,
            hour: 0,
            minute: 0,
            second: 0,
            weekday: 0,
        });
        assert_eq!(
            bad_clock.to_text(CommandCode::CLOCK_READ, EndCode::NORMAL),
            Err(Error::Unwritable)
        );
        assert_eq!(
            Response::Memory(vec![1, 2])
                .to_text(CommandCode::MEMORY_AREA_READ, EndCode::AREA_MISSING),
            Err(Error::Unwritable)
        );
        assert_eq!(
            Response::Done.to_text(CommandCode(0x21, 0x02), EndCode::NORMAL),
            Err(Error::Unwritable)
        );
    }

    #[test]
    fn typed_responses_write_and_read_back() {
        let identity = ControllerIdentity::new(
            b"CJ2M-CPU32",
            b"02.01",
            AreaData {
                program_area: 20,
                iom: 23,
                dm_words: 32768,
                timer_counter: 8,
                em_banks: 1,
                unused: 0,
                memory_card: 0,
                memory_card_size: 0,
            },
        )
        .unwrap();
        // The model pads with spaces and the version with NULs.
        assert_eq!(&identity.model[10..], &[b' '; 10]);
        assert_eq!(&identity.version[5..], &[0; 15]);
        let configuration = ControllerConfiguration {
            bus_units: [0x8001; 16],
            reserved: [0; 32],
            bus_masters: 1,
            racks: 2,
        };
        let clock = Clock {
            year: 26,
            month: 11,
            day: 12,
            hour: 23,
            minute: 59,
            second: 7,
            weekday: 4,
        };
        let cases = [
            (
                CommandCode::CONTROLLER_DATA_READ,
                Response::ControllerData(ControllerData::Identity(identity)),
            ),
            (
                CommandCode::CONTROLLER_DATA_READ,
                Response::ControllerData(ControllerData::Configuration(configuration)),
            ),
            (
                CommandCode::CONTROLLER_DATA_READ,
                Response::ControllerData(ControllerData::Both(identity, configuration)),
            ),
            (
                CommandCode::CONTROLLER_STATUS_READ,
                Response::ControllerStatus(ControllerStatus::new(Mode::Monitor)),
            ),
            (CommandCode::CLOCK_READ, Response::Clock(clock)),
            (
                CommandCode::MEMORY_AREA_READ,
                Response::Memory(vec![1, 2, 3, 4]),
            ),
            (CommandCode::RUN, Response::Done),
            (CommandCode(0x21, 0x02), Response::Other(vec![9, 9])),
        ];
        for (code, response) in cases {
            let text = response.to_text(code, EndCode::NORMAL).unwrap();
            assert_eq!(text.capacity(), text.len());
            assert_eq!(
                Response::parse(code, &text),
                Ok((EndCode::NORMAL, response))
            );
        }
        // A failed command carries its end code alone.
        let text = Response::Done
            .to_text(CommandCode::MEMORY_AREA_READ, EndCode::AREA_MISSING)
            .unwrap();
        assert_eq!(text, [0x11, 0x01]);
        // CPU error flags leave a completion normal.
        assert!(EndCode(0x0040).is_normal() && EndCode(0x8080).is_normal());
        assert!(!EndCode::WRONG_MODE_RUNNING.is_normal());
    }

    /// Whatever a response reader reads, its writer writes back the same
    /// bytes, over random texts to every typed command.
    #[test]
    fn responses_that_read_write_back_the_same() {
        let entropy = fictionet::SeededEntropy::new(fictionet::Seed::from_u64(9600));
        let codes = [
            CommandCode::MEMORY_AREA_READ,
            CommandCode::RUN,
            CommandCode::CONTROLLER_DATA_READ,
            CommandCode::CONTROLLER_STATUS_READ,
            CommandCode::CLOCK_READ,
        ];
        let mut read = 0;
        for _ in 0..rounds(50_000) {
            let code = codes[entropy.random_below(5) as usize];
            let n = [0, 2, 3, 9, 28, 94, 69, 161][entropy.random_below(8) as usize];
            let mut text = vec![0; n];
            for b in &mut text {
                *b = match entropy.random_below(3) {
                    0 => entropy.random_below(256) as u8,
                    _ => entropy.random_below(10) as u8,
                };
            }
            if let Ok((end, response)) = Response::parse(code, &text) {
                read += 1;
                assert_eq!(response.to_text(code, end).unwrap(), text);
            }
        }
        assert!(read > 0);
    }

    #[test]
    fn tcp_messages_and_nmaps_opening() {
        // nmap's node address request: client node 0, for one the server
        // picks.
        let request = [
            b'F', b'I', b'N', b'S', 0, 0, 0, 0x0c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert_eq!(
            Message::parse(&request),
            Ok(Message {
                error: ErrorCode::NORMAL,
                body: Body::NodeRequest { client: 0 }
            })
        );
        for cut in 0..request.len() {
            assert_eq!(Message::parse_prefix(&request[..cut]), Ok(None));
        }
        assert_eq!(Message::parse_prefix(b"FINT"), Err(tcp::Error::Magic));
        assert_eq!(Message::parse_prefix(b"X"), Err(tcp::Error::Magic));
        assert!(matches!(
            Message::parse_prefix(&[b'F', b'I', b'N', b'S', 0, 0, 0, 4]),
            Err(tcp::Error::Length(4))
        ));
        assert!(matches!(
            Message::parse_prefix(&[b'F', b'I', b'N', b'S', 0, 0, 0x10, 0]),
            Err(tcp::Error::Length(_))
        ));
        let bodies = [
            Body::NodeRequest { client: 3 },
            Body::NodeResponse {
                client: 239,
                server: 1,
            },
            Body::Frame(NMAP_UDP.to_vec()),
            Body::ErrorNotification,
            Body::Confirmation(vec![1]),
            Body::Other {
                command: 9,
                body: vec![1, 2],
            },
        ];
        for body in bodies {
            let message = Message {
                error: ErrorCode::NORMAL,
                body,
            };
            let bytes = message.to_bytes().unwrap();
            assert_eq!(bytes.len(), message.len());
            assert_eq!(Message::parse(&bytes), Ok(message));
        }
        let unwritable = Message {
            error: ErrorCode::NORMAL,
            body: Body::Other {
                command: 2,
                body: vec![],
            },
        };
        assert_eq!(unwritable.to_bytes(), Err(tcp::Error::Unwritable));
    }
}
