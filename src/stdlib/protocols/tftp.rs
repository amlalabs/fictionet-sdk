//! TFTP: reading and writing packets, negotiating options, and serving one
//! read transfer, with no I/O.
//!
//! `Packet` implements `Wire`, and `ReadTransfer` is a caller-driven state
//! machine for one read. `NetasciiBytes` decodes text payloads. There is no
//! write-transfer state machine, client session, server layer, live UDP transport,
//! or retry scheduler.
//!
//! TFTP (the Trivial File Transfer Protocol) moves files over UDP with
//! almost no machinery. Network boot uses it to fetch kernels and boot
//! images, and switches, routers and phones use it to load firmware and
//! configuration. A client sends a read request (RRQ) or write request
//! (WRQ) to port 69. The file then moves in numbered DATA blocks, each
//! answered by an ACK, until a block shorter than the block size ends it.
//! Either side can stop the transfer with an ERROR packet. This module
//! follows RFC 1350 for the base protocol, RFC 2347 for options and the
//! OACK packet, RFC 2348 for the `blksize` option, and RFC 2349 for the
//! `timeout` and `tsize` options.
//!
//! Nothing here reads a socket or a clock. A world that plays a TFTP
//! server reads each datagram itself, gives its bytes to
//! [`Packet::parse`], decides which file a request names, and sends back
//! the bytes of [`Packet::write`]. [`negotiate`] answers a request's
//! options, and a [`ReadTransfer`] works out which packet to send next
//! for one read. When to resend a packet, and how many times, is up to
//! the caller: on a timeout it sends [`ReadTransfer::current`] again.
//! Read netascii DATA bodies with [`Stream<NetasciiBytes>`](fictionet::stdlib::codec::Stream)
//! to retain a CR split across packets.
//!
//! Strings, option lists and packets all have limits, given below
//! as constants, and the writers refuse values above those limits.
//! A request may name each option only once (RFC 2347), so the readers
//! and writers both refuse repeated option names.
//!
//! Negotiated settings are immutable. Use [`negotiate`] for a request or
//! [`Negotiated::from_oack`] to validate a custom agreement. A transfer
//! sends the validated options unchanged and uses their block size.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::tftp::{negotiate, Event, Packet, ReadTransfer, MAX_BLOCK_SIZE};
//!
//! // A read request for boot.img, asking for 1024-byte blocks and the size.
//! let rrq = b"\x00\x01boot.img\x00octet\x00blksize\x001024\x00tsize\x000\x00";
//! let Packet::ReadRequest(request) = Packet::parse(rrq).unwrap() else { panic!("not a read request") };
//! assert_eq!(request.filename, "boot.img");
//!
//! let file = vec![0xab; 1500];
//! let agreed = negotiate(&request.options, Some(file.len() as u64), MAX_BLOCK_SIZE);
//! assert_eq!(agreed.block_size(), 1024);
//! let mut transfer = ReadTransfer::negotiated(file, &agreed);
//!
//! // The server answers the options first, with an OACK.
//! let oack = transfer.current().unwrap();
//! assert_eq!(oack.to_bytes().unwrap(), b"\x00\x06blksize\x001024\x00tsize\x001500\x00");
//!
//! // ACK 0 accepts the options, and block 1 follows.
//! let Event::Send(Packet::Data { block: 1, data }) = transfer.receive(&Packet::parse(&[0, 4, 0, 0]).unwrap())
//! else {
//!     panic!("expected block 1")
//! };
//! assert_eq!(data.len(), 1024);
//! // A second ACK 0 is a duplicate. It sends nothing.
//! assert_eq!(transfer.receive(&Packet::Ack { block: 0 }), Event::Duplicate);
//!
//! // Block 2 holds the last 476 bytes, and its ACK ends the transfer.
//! let Event::Send(Packet::Data { block: 2, data }) = transfer.receive(&Packet::Ack { block: 1 }) else {
//!     panic!("expected block 2")
//! };
//! assert_eq!(data.len(), 476);
//! assert_eq!(transfer.receive(&Packet::Ack { block: 2 }), Event::Complete);
//! assert!(transfer.is_complete());
//! assert_eq!(transfer.current(), None);
//! ```

use fictionet::stdlib::codec::{Decode, Step, Wire, be16};

/// The UDP port TFTP servers listen on for requests. The transfer itself
/// runs from a port of the server's choosing.
pub const PORT: u16 = 69;
/// The block size when no `blksize` option is agreed (RFC 1350).
pub const DEFAULT_BLOCK_SIZE: u16 = 512;
/// The smallest block size the `blksize` option allows (RFC 2348).
pub const MIN_BLOCK_SIZE: u16 = 8;
/// The largest block size the `blksize` option allows (RFC 2348).
pub const MAX_BLOCK_SIZE: u16 = 65464;
/// The smallest `timeout` option, in seconds (RFC 2349).
pub const MIN_TIMEOUT: u8 = 1;
/// The largest `timeout` option, in seconds (RFC 2349).
pub const MAX_TIMEOUT: u8 = 255;
/// The longest packet: a DATA header and the largest block.
pub const MAX_PACKET: usize = 4 + MAX_BLOCK_SIZE as usize;
/// The longest read or write request, options included (RFC 2347).
pub const MAX_REQUEST: usize = 512;
/// The longest string (a filename, mode, option name, option value or
/// error message), in bytes, not counting its closing NUL.
pub const MAX_STRING: usize = 512;
/// The most options a request or OACK may carry. Each option takes at
/// least two bytes, so a request within [`MAX_REQUEST`] bytes never
/// reaches this limit: RFC 2347 bounds requests only by their size, and
/// the limit binds only OACKs.
pub const MAX_OPTIONS: usize = MAX_REQUEST / 2;
/// The longest decimal number an option value may hold: `u64::MAX` has
/// 20 digits.
pub const MAX_DIGITS: usize = 20;

/// Opcodes, the first two bytes of every packet.
pub mod opcode {
    /// Read request.
    pub const RRQ: u16 = 1;
    /// Write request.
    pub const WRQ: u16 = 2;
    /// A block of file data.
    pub const DATA: u16 = 3;
    /// An acknowledgment of one block.
    pub const ACK: u16 = 4;
    /// An error, which ends the transfer.
    pub const ERROR: u16 = 5;
    /// An option acknowledgment (RFC 2347).
    pub const OACK: u16 = 6;
}

/// Option names this module negotiates. Names are matched without regard
/// to case.
pub mod option {
    /// The block size in bytes (RFC 2348).
    pub const BLKSIZE: &str = "blksize";
    /// The retransmission timeout in seconds (RFC 2349).
    pub const TIMEOUT: &str = "timeout";
    /// The transfer size in bytes (RFC 2349).
    pub const TSIZE: &str = "tsize";
}

/// How the file's bytes are carried. Modes are matched without regard to
/// case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Text with CR LF line endings and CR written as CR NUL. See
    /// [`NetasciiByte`] and [`NetasciiBytes`].
    NetAscii,
    /// Bytes as they are.
    Octet,
    /// Mail to a user, which RFC 1350 calls obsolete. It is read and
    /// written, but its meaning is left to the world. RFC 1350 allows it
    /// only in a write request, so a world answers a read request in
    /// mail mode with an ERROR packet ([`ErrorCode::IllegalOperation`]).
    Mail,
}

impl Mode {
    /// The mode's name as written in a request.
    pub fn name(self) -> &'static str {
        match self {
            Mode::NetAscii => "netascii",
            Mode::Octet => "octet",
            Mode::Mail => "mail",
        }
    }

    /// The mode a request names, in any case, or `None` for an unknown
    /// one.
    pub fn from_name(name: &str) -> Option<Mode> {
        [Mode::NetAscii, Mode::Octet, Mode::Mail]
            .into_iter()
            .find(|m| m.name().eq_ignore_ascii_case(name))
    }
}

/// One option: a name and its value, both strings, as RFC 2347 carries
/// them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TftpOption {
    /// The option's name, such as `blksize`. Kept in the case it came in.
    pub name: String,
    /// The option's value, such as `1024`.
    pub value: String,
}

impl TftpOption {
    /// An option from a name and a value.
    pub fn new(name: &str, value: &str) -> TftpOption {
        TftpOption {
            name: name.to_string(),
            value: value.to_string(),
        }
    }
}

/// The body of a read or write request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The file the client asks for, as the client wrote it. The world
    /// decides what it means.
    pub filename: String,
    /// How the file's bytes are carried.
    pub mode: Mode,
    /// The options the client asks for, in order (RFC 2347).
    pub options: Vec<TftpOption>,
}

fictionet::open_enum! {
    /// The error codes of an ERROR packet. Two codes are equal when their
    /// numbers are, so `Other(1)` equals `FileNotFound`.
    #[derive(Clone, Copy, Debug)]
    pub enum ErrorCode: u16 {
        /// Not defined; the message says what went wrong.
        NotDefined = 0,
        /// File not found.
        FileNotFound = 1,
        /// Access violation.
        AccessViolation = 2,
        /// Disk full or allocation exceeded.
        DiskFull = 3,
        /// Illegal TFTP operation.
        IllegalOperation = 4,
        /// Unknown transfer ID: a packet came from the wrong port.
        UnknownTransferId = 5,
        /// File already exists.
        FileExists = 6,
        /// No such user.
        NoSuchUser = 7,
        /// The options could not be agreed (RFC 2347).
        OptionNegotiation = 8,
        ;
        /// Any other code. [`ErrorCode::from_code`] gives it only for codes
        /// above 8.
        Other,
    }
    [
        /// The code's number.
    ] [
        /// The code a number stands for. Every number has one, and
        /// `from_code(c).code() == c`.
    ]
}

impl PartialEq for ErrorCode {
    fn eq(&self, other: &ErrorCode) -> bool {
        self.code() == other.code()
    }
}

impl Eq for ErrorCode {}

impl ErrorCode {
    /// The message RFC 1350 and RFC 2347 give for the code, for an ERROR
    /// packet that has nothing more specific to say.
    pub fn message(self) -> &'static str {
        match self {
            ErrorCode::NotDefined | ErrorCode::Other(_) => "Not defined",
            ErrorCode::FileNotFound => "File not found",
            ErrorCode::AccessViolation => "Access violation",
            ErrorCode::DiskFull => "Disk full or allocation exceeded",
            ErrorCode::IllegalOperation => "Illegal TFTP operation",
            ErrorCode::UnknownTransferId => "Unknown transfer ID",
            ErrorCode::FileExists => "File already exists",
            ErrorCode::NoSuchUser => "No such user",
            ErrorCode::OptionNegotiation => "Option negotiation failed",
        }
    }
}

/// One TFTP packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Packet {
    /// RRQ: the client wants to read a file.
    ReadRequest(Request),
    /// WRQ: the client wants to write a file.
    WriteRequest(Request),
    /// DATA: one block of the file. A block shorter than the agreed block
    /// size is the last one.
    Data {
        /// The block number, starting at 1 and wrapping after 65535.
        block: u16,
        /// The block's bytes, at most [`MAX_BLOCK_SIZE`].
        data: Vec<u8>,
    },
    /// ACK: the block with this number arrived. ACK 0 accepts an OACK.
    Ack {
        /// The block number acknowledged.
        block: u16,
    },
    /// ERROR: the transfer is over.
    Error {
        /// What went wrong.
        code: ErrorCode,
        /// A message for a person to read.
        message: String,
    },
    /// OACK: the options the server accepted, with their agreed values
    /// (RFC 2347).
    OptionAck {
        /// The accepted options, in order.
        options: Vec<TftpOption>,
    },
}

/// Why a packet or option agreement is invalid. A server answers most
/// of these with an ERROR packet with [`ErrorCode::IllegalOperation`],
/// or drops the datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The packet ends before its fixed fields do.
    Short,
    /// The packet is longer than [`MAX_PACKET`]. It holds the length.
    TooLong(usize),
    /// A read or write request is longer than [`MAX_REQUEST`]. It holds
    /// the length.
    RequestTooLong(usize),
    /// The opcode is not one of the six. It holds the opcode.
    UnknownOpcode(u16),
    /// A string has no closing NUL.
    Unterminated,
    /// A string is longer than [`MAX_STRING`].
    StringTooLong,
    /// A string is not valid UTF-8.
    NotUtf8,
    /// A request names a mode other than netascii, octet or mail.
    UnknownMode,
    /// A request or OACK carries more than [`MAX_OPTIONS`] options.
    TooManyOptions,
    /// An option name has no value after it.
    MissingValue,
    /// A request or OACK names the same option twice, in any case.
    DuplicateOption,
    /// A custom agreement has a nonnumeric or out-of-range `blksize`,
    /// `timeout` or `tsize` value.
    InvalidOptionValue,
    /// An ACK or ERROR packet has bytes after its last field.
    TrailingBytes,
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Short => write!(f, "packet ends before its fixed fields"),
    Error::TooLong(n) => write!(f, "packet of {n} bytes, longer than {MAX_PACKET}"),
    Error::RequestTooLong(n) => {
        write!(f, "request of {n} bytes, longer than {MAX_REQUEST}")
    }
    Error::UnknownOpcode(op) => write!(f, "unknown opcode {op}"),
    Error::Unterminated => write!(f, "string with no closing NUL"),
    Error::StringTooLong => write!(f, "string longer than {MAX_STRING} bytes"),
    Error::NotUtf8 => write!(f, "string is not UTF-8"),
    Error::UnknownMode => write!(f, "mode is not netascii, octet or mail"),
    Error::TooManyOptions => write!(f, "more than {MAX_OPTIONS} options"),
    Error::MissingValue => write!(f, "option name with no value"),
    Error::DuplicateOption => write!(f, "option named twice"),
    Error::InvalidOptionValue => write!(f, "option value is not a number in range"),
    Error::TrailingBytes => write!(f, "bytes after the packet's last field"),
});

impl Packet {
    /// An ERROR packet with the code's standard message.
    pub fn error(code: ErrorCode) -> Packet {
        Packet::Error {
            code,
            message: code.message().to_string(),
        }
    }

    /// The packet's opcode.
    pub fn opcode(&self) -> u16 {
        match self {
            Packet::ReadRequest(_) => opcode::RRQ,
            Packet::WriteRequest(_) => opcode::WRQ,
            Packet::Data { .. } => opcode::DATA,
            Packet::Ack { .. } => opcode::ACK,
            Packet::Error { .. } => opcode::ERROR,
            Packet::OptionAck { .. } => opcode::OACK,
        }
    }
}

/// Reads an option value as a decimal number: digits only, no sign or
/// spaces, at most [`MAX_DIGITS`] of them, and no larger than `u64::MAX`.
pub fn parse_number(s: &str) -> Option<u64> {
    if s.is_empty() || s.len() > MAX_DIGITS {
        return None;
    }
    s.bytes().try_fold(0u64, |n, c| {
        if c.is_ascii_digit() {
            n.checked_mul(10)?.checked_add(u64::from(c - b'0'))
        } else {
            None
        }
    })
}

/// Validated options for one transfer, made by [`negotiate`] or
/// [`Negotiated::from_oack`]. The settings and OACK cannot be changed separately.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Negotiated {
    block_size: u16,
    timeout: Option<u8>,
    transfer_size: Option<u64>,
    oack: Vec<TftpOption>,
}

impl Negotiated {
    /// Validates a custom OACK and derives its settings once.
    ///
    /// Keeps the options in their original order, case and spelling. An
    /// empty list means no OACK and the default settings. Unknown options
    /// are kept but do not affect the settings this module understands.
    /// The caller checks that the options answer the client's request and
    /// that any custom options are supported by its transfer logic.
    ///
    /// Returns [`Error::Unwritable`] for repeated names, embedded NULs or
    /// options exceeding the packet, string or option-count limits.
    /// Returns [`Error::InvalidOptionValue`] unless known values are decimal
    /// numbers accepted by [`parse_number`]: `blksize` in [`MIN_BLOCK_SIZE`]
    /// through [`MAX_BLOCK_SIZE`], `timeout` in [`MIN_TIMEOUT`] through
    /// [`MAX_TIMEOUT`], and `tsize` in `0..=u64::MAX`.
    pub fn from_oack(oack: Vec<TftpOption>) -> Result<Negotiated, Error> {
        // Check Packet::write's OACK limits so the agreement can always be sent.
        put_options(&mut opcode::OACK.to_be_bytes().to_vec(), &oack, MAX_PACKET)?;
        let mut n = Negotiated {
            block_size: DEFAULT_BLOCK_SIZE,
            timeout: None,
            transfer_size: None,
            oack,
        };
        for o in &n.oack {
            if o.name.eq_ignore_ascii_case(option::BLKSIZE) {
                n.block_size = parse_number(&o.value)
                    .and_then(|v| u16::try_from(v).ok())
                    .filter(|v| (MIN_BLOCK_SIZE..=MAX_BLOCK_SIZE).contains(v))
                    .ok_or(Error::InvalidOptionValue)?;
            } else if o.name.eq_ignore_ascii_case(option::TIMEOUT) {
                n.timeout = Some(
                    parse_number(&o.value)
                        .and_then(|v| u8::try_from(v).ok())
                        .filter(|v| *v >= MIN_TIMEOUT)
                        .ok_or(Error::InvalidOptionValue)?,
                );
            } else if o.name.eq_ignore_ascii_case(option::TSIZE) {
                n.transfer_size = Some(parse_number(&o.value).ok_or(Error::InvalidOptionValue)?);
            }
        }
        Ok(n)
    }

    /// The block size: [`DEFAULT_BLOCK_SIZE`] unless a `blksize` option
    /// was accepted.
    pub fn block_size(&self) -> u16 {
        self.block_size
    }

    /// The agreed timeout in seconds, if any.
    /// The caller uses it to time its resends.
    pub fn timeout(&self) -> Option<u8> {
        self.timeout
    }

    /// The agreed transfer size, if any.
    pub fn transfer_size(&self) -> Option<u64> {
        self.transfer_size
    }

    /// The options to send back in an OACK, in their agreed order.
    /// Empty when none were accepted; the server then sends no OACK.
    pub fn oack(&self) -> &[TftpOption] {
        &self.oack
    }
}

/// Answers a request's options as a server, following RFC 2347 to 2349.
///
/// - `blksize` is accepted if it is a number from [`MIN_BLOCK_SIZE`] to
///   [`MAX_BLOCK_SIZE`], and lowered to `max_block_size` (itself clamped
///   to that range) if it asks for more.
/// - `timeout` is accepted if it is a number from [`MIN_TIMEOUT`] to
///   [`MAX_TIMEOUT`], and echoed.
/// - `tsize` is answered with `size` when that is given (the file's size,
///   for a read), and otherwise echoed (the client's size, for a write).
///
/// Unknown options, values that are not numbers, values out of range and
/// repeats of an option already seen (whether or not the first was
/// accepted) are left out, as RFC 2347 lets a server do. Option names in
/// the OACK are written in lower case.
///
/// For a read whose size the server does not know, leave `tsize` out of
/// `options`: echoing the client's `0` would claim an empty file.
pub fn negotiate(options: &[TftpOption], size: Option<u64>, max_block_size: u16) -> Negotiated {
    let max = max_block_size.clamp(MIN_BLOCK_SIZE, MAX_BLOCK_SIZE);
    let mut n = Negotiated {
        block_size: DEFAULT_BLOCK_SIZE,
        timeout: None,
        transfer_size: None,
        oack: Vec::new(),
    };
    let (mut blksize, mut timeout, mut tsize) = (false, false, false);
    for o in options.iter().take(MAX_OPTIONS) {
        let value = parse_number(&o.value);
        if o.name.eq_ignore_ascii_case(option::BLKSIZE) {
            if std::mem::replace(&mut blksize, true) {
                continue;
            }
            if let Some(v) = value
                && (u64::from(MIN_BLOCK_SIZE)..=u64::from(MAX_BLOCK_SIZE)).contains(&v)
            {
                // Both are at most MAX_BLOCK_SIZE, which fits in a u16.
                n.block_size = u16::try_from(v.min(u64::from(max))).unwrap_or(max);
                n.oack
                    .push(TftpOption::new(option::BLKSIZE, &n.block_size.to_string()));
            }
        } else if o.name.eq_ignore_ascii_case(option::TIMEOUT) {
            if std::mem::replace(&mut timeout, true) {
                continue;
            }
            if let Some(t) = value.and_then(|v| u8::try_from(v).ok())
                && t >= MIN_TIMEOUT
            {
                n.timeout = Some(t);
                n.oack
                    .push(TftpOption::new(option::TIMEOUT, &t.to_string()));
            }
        } else if o.name.eq_ignore_ascii_case(option::TSIZE) {
            if std::mem::replace(&mut tsize, true) {
                continue;
            }
            if let Some(v) = value {
                let total = size.unwrap_or(v);
                n.transfer_size = Some(total);
                n.oack
                    .push(TftpOption::new(option::TSIZE, &total.to_string()));
            }
        }
    }
    n
}

/// What a [`ReadTransfer`] makes of a packet from the client.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// The ACK was for the packet in flight. Send this packet next.
    Send(Packet),
    /// An ACK for the packet before the one in flight, or for the last
    /// block again after the transfer finished. Send nothing: answering
    /// duplicates would double every later packet (the "Sorcerer's
    /// Apprentice" bug that RFC 1123 section 4.2.3.1 describes).
    Duplicate,
    /// The ACK for the last block came. The transfer is over.
    Complete,
    /// The client sent an ERROR packet. The transfer is over.
    Aborted(ErrorCode),
    /// A packet that does not belong in this transfer: an ACK for some
    /// other block, a packet that is not an ACK or ERROR, or anything
    /// after the transfer ended. Send nothing. A server may answer a
    /// stray packet with an ERROR packet if it likes.
    Unexpected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Running,
    Complete,
    Aborted,
}

/// The server's side of one read transfer: the file's bytes, the agreed
/// block size, and which packet is in flight.
///
/// The transfer starts with an OACK if options were agreed, and with
/// DATA block 1 if not. Each ACK for the packet in flight moves it on to
/// the next block, until the ACK for the last block, which is shorter
/// than the block size (and empty if the file's size is a multiple of
/// it). Block numbers wrap from 65535 to 0, as most servers do, so files
/// of more than 65535 blocks can be sent.
///
/// For netascii mode, encode each [`NetasciiByte`] first, and use
/// their length as the `tsize`.
#[derive(Clone, Debug)]
pub struct ReadTransfer {
    data: Vec<u8>,
    block_size: u16,
    oack: Option<Vec<TftpOption>>,
    /// The number of the block in flight, counting from 1 without
    /// wrapping. 0 is the OACK.
    in_flight: u64,
    blocks: u64,
    state: State,
}

impl ReadTransfer {
    /// A transfer with no options: it starts with block 1, in blocks of
    /// [`DEFAULT_BLOCK_SIZE`] bytes, the only size a client expects
    /// without an OACK (RFC 1350). Another block size takes an agreed
    /// `blksize` option; use [`ReadTransfer::negotiated`] for that.
    pub fn new(data: Vec<u8>) -> ReadTransfer {
        ReadTransfer::start(data, DEFAULT_BLOCK_SIZE, None)
    }

    /// A transfer with validated options. It starts with an OACK
    /// when there are options to acknowledge, and with block 1 if not.
    ///
    /// Sends [`Negotiated::oack`] unchanged and uses [`Negotiated::block_size`].
    /// Custom agreements are checked when they are made, not here.
    /// Use [`negotiate`] or [`Negotiated::from_oack`] to make the agreement.
    pub fn negotiated(data: Vec<u8>, agreed: &Negotiated) -> ReadTransfer {
        let oack = if agreed.oack.is_empty() {
            None
        } else {
            Some(agreed.oack.clone())
        };
        ReadTransfer::start(data, agreed.block_size, oack)
    }

    fn start(data: Vec<u8>, block_size: u16, oack: Option<Vec<TftpOption>>) -> ReadTransfer {
        // A usize always fits in a u64 on the targets Rust supports.
        let len = u64::try_from(data.len()).unwrap_or(u64::MAX);
        let blocks = (len / u64::from(block_size)).saturating_add(1);
        let in_flight = if oack.is_some() { 0 } else { 1 };
        ReadTransfer {
            data,
            block_size,
            oack,
            in_flight,
            blocks,
            state: State::Running,
        }
    }

    /// The packet in flight: the one to send first, and to send again
    /// when the caller's timer runs out. `None` once the transfer is over.
    pub fn current(&self) -> Option<Packet> {
        if self.state != State::Running {
            return None;
        }
        if self.in_flight == 0 {
            return Some(Packet::OptionAck {
                options: self.oack.clone().unwrap_or_default(),
            });
        }
        let size = usize::from(self.block_size);
        let start = usize::try_from(self.in_flight - 1)
            .ok()
            .and_then(|k| k.checked_mul(size))
            .unwrap_or(usize::MAX);
        let end = start.saturating_add(size).min(self.data.len());
        let data = self.data.get(start..end).unwrap_or(&[]).to_vec();
        Some(Packet::Data {
            block: wire(self.in_flight),
            data,
        })
    }

    /// Takes an ACK from the client and says what to do next.
    pub fn receive_ack(&mut self, block: u16) -> Event {
        match self.state {
            State::Aborted => Event::Unexpected,
            State::Complete if block == wire(self.blocks) => Event::Duplicate,
            State::Complete => Event::Unexpected,
            State::Running if block == wire(self.in_flight) => {
                if self.in_flight >= self.blocks {
                    self.state = State::Complete;
                    Event::Complete
                } else {
                    self.in_flight += 1;
                    self.current().map_or(Event::Unexpected, Event::Send)
                }
            }
            State::Running if self.in_flight > 0 && block == wire(self.in_flight - 1) => {
                Event::Duplicate
            }
            State::Running => Event::Unexpected,
        }
    }

    /// Takes any packet from the client: an ACK moves the transfer on, an
    /// ERROR ends it, and anything else is [`Event::Unexpected`].
    pub fn receive(&mut self, packet: &Packet) -> Event {
        match packet {
            Packet::Ack { block } => self.receive_ack(*block),
            Packet::Error { code, .. } if self.state == State::Running => {
                self.state = State::Aborted;
                Event::Aborted(*code)
            }
            _ => Event::Unexpected,
        }
    }

    /// The block size in use.
    pub fn block_size(&self) -> u16 {
        self.block_size
    }

    /// How many DATA blocks the file takes, counting the short last one.
    pub fn blocks(&self) -> u64 {
        self.blocks
    }

    /// The block in flight, counting from 1 without wrapping. 0 means the
    /// OACK is in flight. After the transfer completes it is the last
    /// block.
    pub fn in_flight(&self) -> u64 {
        self.in_flight
    }

    /// Whether the client acknowledged the last block.
    pub fn is_complete(&self) -> bool {
        self.state == State::Complete
    }

    /// Whether the client ended the transfer with an ERROR packet.
    pub fn is_aborted(&self) -> bool {
        self.state == State::Aborted
    }
}

/// One decoded text byte. LF writes as CR LF and CR writes as CR NUL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NetasciiByte(
    /// The decoded byte. LF and CR each write as a two-byte pair.
    pub u8,
);

impl Wire for NetasciiByte {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one netascii byte. Refuses empty input or more than one character.
    /// A lone CR is kept, as are bytes other than CR LF and CR NUL pairs.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        match b {
            [b'\r', b'\n'] => Ok(Self(b'\n')),
            [b'\r', 0] => Ok(Self(b'\r')),
            [byte] => Ok(Self(*byte)),
            [] => Err(Error::Short),
            _ => Err(Error::TrailingBytes),
        }
    }

    /// Appends one encoded character. Refuses no values.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        match self.0 {
            b'\n' => dst.extend_from_slice(b"\r\n"),
            b'\r' => dst.extend_from_slice(b"\r\0"),
            byte => dst.push(byte),
        }
        Ok(())
    }
}

/// Reads netascii characters across DATA blocks.
/// Use [`Stream<NetasciiBytes>`](fictionet::stdlib::codec::Stream) to retain a split CR pair.
/// Its input buffer holds at most two bytes, and it holds no private bytes.
#[derive(Clone, Copy, Debug, Default)]
pub struct NetasciiBytes;

impl Decode for NetasciiBytes {
    type Item = NetasciiByte;
    type Error = Error;
    const NAME: &'static str = "netascii";

    /// Two bytes suffice for one encoded character.
    fn capacity(&self) -> usize {
        2
    }

    /// No input bytes are held outside the driver.
    fn held(&self) -> usize {
        0
    }

    /// Reads one character. A final lone CR is kept; no byte value is refused.
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error> {
        let Some(&first) = input.first() else {
            return Ok(if eof { Step::End } else { Step::Need });
        };
        if first == b'\r' {
            match input.get(1) {
                Some(b'\n') => return Ok(Step::Item(NetasciiByte(b'\n'), 2)),
                Some(0) => return Ok(Step::Item(NetasciiByte(b'\r'), 2)),
                None if !eof => return Ok(Step::Need),
                _ => {}
            }
        }
        Ok(Step::Item(NetasciiByte(first), 1))
    }
}

/// The wire block number for block `k`, counting from 1 without
/// wrapping.
fn wire(k: u64) -> u16 {
    (k & 0xffff) as u16
}

/// Reads the NUL-terminated string at `*pos` and moves past it.
fn take_str<'a>(b: &'a [u8], pos: &mut usize) -> Result<&'a str, Error> {
    let rest = b.get(*pos..).unwrap_or(&[]);
    let end = rest
        .iter()
        .position(|&c| c == 0)
        .ok_or(Error::Unterminated)?;
    if end > MAX_STRING {
        return Err(Error::StringTooLong);
    }
    let s = std::str::from_utf8(&rest[..end]).map_err(|_| Error::NotUtf8)?;
    *pos += end + 1;
    Ok(s)
}

/// Reads name and value pairs from `pos` to the end of `b`.
fn take_options(b: &[u8], mut pos: usize) -> Result<Vec<TftpOption>, Error> {
    let mut options = Vec::new();
    let mut names = std::collections::HashSet::new();
    while pos < b.len() {
        if options.len() >= MAX_OPTIONS {
            return Err(Error::TooManyOptions);
        }
        let name = take_str(b, &mut pos)?;
        if pos >= b.len() {
            return Err(Error::MissingValue);
        }
        let value = take_str(b, &mut pos)?;
        if !names.insert(name.to_ascii_lowercase()) {
            return Err(Error::DuplicateOption);
        }
        options.push(TftpOption::new(name, value));
    }
    Ok(options)
}

fn put_str(out: &mut Vec<u8>, s: &str) -> Result<(), Error> {
    if s.len() > MAX_STRING || s.contains('\0') {
        return Err(Error::Unwritable);
    }
    out.extend_from_slice(s.as_bytes());
    out.push(0);
    Ok(())
}

fn put_options(out: &mut Vec<u8>, options: &[TftpOption], limit: usize) -> Result<(), Error> {
    if options.len() > MAX_OPTIONS {
        return Err(Error::Unwritable);
    }
    let mut names = std::collections::HashSet::new();
    for option in options {
        if option.name.len() > MAX_STRING || option.value.len() > MAX_STRING {
            return Err(Error::Unwritable);
        }
        if !names.insert(option.name.to_ascii_lowercase()) {
            return Err(Error::Unwritable);
        }
        put_str(out, &option.name)?;
        put_str(out, &option.value)?;
        if out.len() > limit {
            return Err(Error::Unwritable);
        }
    }
    if out.len() > limit {
        return Err(Error::Unwritable);
    }
    Ok(())
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one packet: the whole of a UDP datagram's payload.
    /// Refuses malformed or trailing input.
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong(b.len()));
        }
        if b.len() < 2 {
            return Err(Error::Short);
        }
        let op = be16(b, 0).ok_or(Error::Short)?;
        match op {
            opcode::RRQ | opcode::WRQ => {
                if b.len() > MAX_REQUEST {
                    return Err(Error::RequestTooLong(b.len()));
                }
                let mut pos = 2;
                let filename = take_str(b, &mut pos)?.to_string();
                let mode = Mode::from_name(take_str(b, &mut pos)?).ok_or(Error::UnknownMode)?;
                let options = take_options(b, pos)?;
                let request = Request {
                    filename,
                    mode,
                    options,
                };
                Ok(if op == opcode::RRQ {
                    Packet::ReadRequest(request)
                } else {
                    Packet::WriteRequest(request)
                })
            }
            opcode::DATA => {
                if b.len() < 4 {
                    return Err(Error::Short);
                }
                Ok(Packet::Data {
                    block: be16(b, 2).ok_or(Error::Short)?,
                    data: b[4..].to_vec(),
                })
            }
            opcode::ACK => match b.len() {
                0..4 => Err(Error::Short),
                4 => Ok(Packet::Ack {
                    block: be16(b, 2).ok_or(Error::Short)?,
                }),
                _ => Err(Error::TrailingBytes),
            },
            opcode::ERROR => {
                if b.len() < 4 {
                    return Err(Error::Short);
                }
                let mut pos = 4;
                let message = take_str(b, &mut pos)?.to_string();
                if pos != b.len() {
                    return Err(Error::TrailingBytes);
                }
                Ok(Packet::Error {
                    code: ErrorCode::from_code(be16(b, 2).ok_or(Error::Short)?),
                    message,
                })
            }
            opcode::OACK => Ok(Packet::OptionAck {
                options: take_options(b, 2)?,
            }),
            other => Err(Error::UnknownOpcode(other)),
        }
    }

    /// Appends the complete packet. Refuses NULs or oversized strings, repeated options,
    /// requests above [`MAX_REQUEST`] and DATA above [`MAX_BLOCK_SIZE`].
    /// Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = Vec::new();
        match self {
            Packet::ReadRequest(r) | Packet::WriteRequest(r) => {
                let op = if matches!(self, Packet::ReadRequest(_)) {
                    opcode::RRQ
                } else {
                    opcode::WRQ
                };
                out.extend_from_slice(&op.to_be_bytes());
                let mode = r.mode.name();
                put_str(&mut out, &r.filename)?;
                put_str(&mut out, mode)?;
                put_options(&mut out, &r.options, MAX_REQUEST)?;
            }
            Packet::Data { block, data } => {
                if data.len() > usize::from(MAX_BLOCK_SIZE) {
                    return Err(Error::Unwritable);
                }
                out.reserve(4 + data.len());
                out.extend_from_slice(&opcode::DATA.to_be_bytes());
                out.extend_from_slice(&block.to_be_bytes());
                out.extend_from_slice(data);
            }
            Packet::Ack { block } => {
                out.extend_from_slice(&opcode::ACK.to_be_bytes());
                out.extend_from_slice(&block.to_be_bytes());
            }
            Packet::Error { code, message } => {
                out.extend_from_slice(&opcode::ERROR.to_be_bytes());
                out.extend_from_slice(&code.code().to_be_bytes());
                put_str(&mut out, message)?;
            }
            Packet::OptionAck { options } => {
                out.extend_from_slice(&opcode::OACK.to_be_bytes());
                put_options(&mut out, options, MAX_PACKET)?;
            }
        }
        dst.extend_from_slice(&out);
        Ok(())
    }
}

