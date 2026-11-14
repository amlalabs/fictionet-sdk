//! S7comm: the protocol of Siemens S7-300 and S7-400 PLCs and of the many
//! devices that speak it, on ISO-on-TCP (RFC 1006) port 102, with no I/O.
//!
//! A client (an engineering station, an HMI, a scanner) opens a TCP
//! connection, then an ISO transport connection with a COTP connection
//! request naming the PLC's rack and slot in its called TSAP. It then sends
//! *setup communication*, which settles the largest S7 PDU either side
//! sends and how many jobs each may have outstanding at once (the AmQ).
//! After that it sends jobs: read and write memory, read the system status
//! list (SZL), list, read, upload and download program blocks, and start
//! and stop the CPU. Each job carries a reference the answer repeats.
//!
//! This module has three parts:
//!
//! - **The wire format**, both directions: [`Header`] and [`Message`], the
//!   jobs a client sends ([`Job`] to read, the `*Request` types to write),
//!   the answers ([`Reply`] to read, the server writes them), and the user
//!   data functions ([`Userdata`], [`UserdataRequest`], [`UserdataReply`]).
//!   Every reader checks lengths and ranges and never panics: the agent can
//!   send any bytes it likes. Readers borrow from the message and allocate
//!   nothing.
//! - **Two layers**: [`Transport`] reads TPKT packets from the byte stream
//!   and runs the COTP class 0 connection (connection request and confirm,
//!   TSAPs and TPDU size, segmented data, disconnect), and [`Server`] runs
//!   the S7 connection on top of it and answers from world code through the
//!   [`Plc`] trait. [`stack`] composes them; a world serves port 102 with
//!   [`Host::tcp_stack`](fictionet::stdlib::world::net::Host::tcp_stack).
//! - **A client codec**, [`Client`], that writes requests and reads
//!   replies, enough to drive a server.
//!
//! The server keeps to what the client negotiated. A message longer than
//! the PDU length is a protocol error, and so is a COTP data TPDU longer
//! than the TPDU size. A read whose answer would not fit the PDU is refused
//! with [`ErrorCode::WRONG_FRAMES`]. Jobs past the AmQ wait, unread, until
//! answers go out. A system status list or block list longer than a PDU
//! goes out in fragments the client fetches one at a time. An upload is
//! sent a PDU at a time. A download is pulled by the PLC: after the
//! client's request, the server sends the download jobs and the client
//! answers them with the block.
//!
//! Everything a peer makes the server hold is charged to the connection's
//! [`Budget`] before it is allocated: the input waiting to be read, a
//! message being put back together, each answer and the queue of answers,
//! the rest of a fragmented list, and a block being downloaded. When the
//! budget refuses an answer's storage the server answers
//! [`ErrorCode::OUT_OF_MEMORY`] instead, as a CPU out of memory does, and
//! when it cannot even hold that, it waits for memory before it reads the
//! job, so a refusal changes nothing.
//!
//! What the PLC holds is the world's: the [`Plc`] trait reads and writes
//! memory areas, answers the system status list with typed records, keeps
//! the program blocks and the run state. Only its memory access is
//! required; the rest has defaults that answer as a CPU with no blocks and
//! no identity would. No vendor data is in this module: order numbers,
//! names and serial numbers come from the world.
//!
//! What is left out: S7comm-plus (the protocol of S7-1200 and S7-1500 with
//! symbolic access and integrity checks, protocol id 0x72), which is
//! refused by closing the connection; the item syntaxes other than S7ANY
//! (DBREAD, the NCK and drive syntaxes, symbolic 1200 addressing), whose
//! items are answered "invalid address"; the user data groups other than
//! block functions and CPU functions (programmer commands, cyclic data,
//! security and passwords, time functions, BSEND/BRECV, alarms), answered
//! "not implemented"; and COTP classes other than 0.
//!
//! ```
//! use fictionet::stdlib::protocols::s7comm::{Area, Client, Item, Message, ReadRequest, Setup, SetupRequest};
//!
//! let mut client = Client::new();
//! // Connection request to rack 0, slot 2, as a PG.
//! let cr = client.connect(&[0x01, 0x00], &[0x01, 0x02], 1024);
//! assert_eq!(&cr[..4], &[3, 0, 0, cr.len() as u8]);
//! let (reference, setup) = client.job(&SetupRequest(Setup { amq_calling: 1, amq_called: 1, pdu: 480 }));
//! assert!(!setup.is_empty());
//! // Read ten bytes of DB 1 from byte 0.
//! let item = Item::bytes(Area::DataBlock(1), 0, 10);
//! let (_, read) = client.job(&ReadRequest(&[item]));
//! let message = Message::parse(&read[7..]).unwrap();
//! assert_eq!(message.header.reference, reference + 1);
//! ```

use core::convert::Infallible;

use fictionet::stdlib::codec::{Buffer, Wire};
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, Chain, ChargedBytes, ChargedDeque, Chunk, Env, Layer,
    MessageCommand, MessageEvent, Messages, StreamCommand, StreamEvent, Top, WriteFailure,
};
use fictionet::stdlib::protocols::{cotp, tpkt};
use fictionet_buf::Audit;

/// The TCP port S7 PLCs listen on: ISO-on-TCP.
pub const PORT: u16 = tpkt::PORT;
/// The first byte of every S7comm PDU.
pub const PROTOCOL_ID: u8 = 0x32;
/// The first byte of an S7comm-plus PDU, which this module does not speak.
pub const PLUS_PROTOCOL_ID: u8 = 0x72;
/// The header of a job or user data PDU.
pub const HEADER_LEN: usize = 10;
/// The header of an acknowledgement, with its error class and code.
pub const ACK_HEADER_LEN: usize = 12;
/// The smallest PDU length a connection settles on. Setup communication
/// asking for less is answered with this.
pub const MIN_PDU: u16 = 240;
/// The fixed part of a read or write item in the S7ANY syntax: the
/// specification type, its length, the syntax and ten bytes of address.
pub const ITEM_LEN: usize = 12;
/// The header of each data item in a read answer or write job: return
/// code, transport size and length.
pub const DATA_ITEM_HEADER: usize = 4;
/// The fixed part of a user data request's parameters.
pub const USERDATA_PARAM: usize = 8;
/// The parameters of a user data answer or follow-up: the request's and the
/// data unit reference, the last-unit flag and the error code.
pub const USERDATA_PARAM_FOLLOW: usize = 12;
/// The header of a user data function's data: return code, transport size
/// and length.
pub const USERDATA_DATA_HEADER: usize = 4;

/// The function codes in the first byte of a job's parameters.
pub mod function {
    /// Setup communication: PDU length and AmQ.
    pub const SETUP: u8 = 0xf0;
    /// Read variables.
    pub const READ: u8 = 0x04;
    /// Write variables.
    pub const WRITE: u8 = 0x05;
    /// Request download: the client asks the PLC to pull a block.
    pub const REQUEST_DOWNLOAD: u8 = 0x1a;
    /// Download block: the PLC asks the client for the next part.
    pub const DOWNLOAD_BLOCK: u8 = 0x1b;
    /// Download ended: the PLC tells the client the block is in.
    pub const DOWNLOAD_ENDED: u8 = 0x1c;
    /// Start upload.
    pub const START_UPLOAD: u8 = 0x1d;
    /// Upload the next part of a block.
    pub const UPLOAD: u8 = 0x1e;
    /// End upload.
    pub const END_UPLOAD: u8 = 0x1f;
    /// A program invocation service: start, insert, delete, compress.
    pub const PI_SERVICE: u8 = 0x28;
    /// Stop the CPU.
    pub const PLC_STOP: u8 = 0x29;
}

/// An S7 error: the class in the high byte and the code in the low byte,
/// as an acknowledgement's header and a user data answer's parameters
/// carry it. The constants are the ones this module answers with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ErrorCode(pub u16);

impl ErrorCode {
    /// No error.
    pub const NONE: ErrorCode = ErrorCode(0x0000);
    /// An error occurred while transferring the block.
    pub const TRANSFER_FAILED: ErrorCode = ErrorCode(0x8003);
    /// The service is not implemented on the module, or a frame error.
    pub const NOT_IMPLEMENTED: ErrorCode = ErrorCode(0x8104);
    /// Insufficient memory on the module.
    pub const OUT_OF_MEMORY: ErrorCode = ErrorCode(0x8301);
    /// No further parallel upload is possible.
    pub const NO_PARALLEL_UPLOAD: ErrorCode = ErrorCode(0x8304);
    /// Invalid service sequence, such as an upload never started.
    pub const INVALID_SEQUENCE: ErrorCode = ErrorCode(0x8401);
    /// The service cannot run in the state of the object it addresses.
    pub const OBJECT_STATE: ErrorCode = ErrorCode(0x8402);
    /// Wrong frames: a malformed job, or an answer that would not fit the
    /// PDU.
    pub const WRONG_FRAMES: ErrorCode = ErrorCode(0x8500);
    /// Access to the object refused.
    pub const ACCESS_DENIED: ErrorCode = ErrorCode(0x8703);
    /// Coding error in the parameters.
    pub const PARAMETER_CODING: ErrorCode = ErrorCode(0xd03f);
    /// Coding error in the data.
    pub const DATA_CODING: ErrorCode = ErrorCode(0xd05f);
    /// The function is not permitted in the current mode.
    pub const WRONG_MODE: ErrorCode = ErrorCode(0xd081);
    /// Syntax error in a block name.
    pub const BLOCK_NAME_SYNTAX: ErrorCode = ErrorCode(0xd201);
    /// Syntax error in a function's parameters.
    pub const PARAMETER_SYNTAX: ErrorCode = ErrorCode(0xd202);
    /// A block named is not on the module.
    pub const BLOCK_NOT_FOUND: ErrorCode = ErrorCode(0xd209);
    /// No (further) block is available.
    pub const NO_MORE_BLOCKS: ErrorCode = ErrorCode(0xd20e);
    /// The function is not permitted at the current protection level.
    pub const PROTECTED: ErrorCode = ErrorCode(0xd241);
    /// The system status list asked for is not available.
    pub const SZL_UNAVAILABLE: ErrorCode = ErrorCode(0xd402);

    /// The error class.
    pub fn class(self) -> u8 {
        (self.0 >> 8) as u8
    }

    /// The error code within the class.
    pub fn code(self) -> u8 {
        self.0 as u8
    }

    /// Whether this is an error at all.
    pub fn is_error(self) -> bool {
        self.0 != 0
    }
}

/// The result of one item of a read or write, or of a user data function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReturnCode(pub u8);

impl ReturnCode {
    /// What a write job's data items carry before they are answered.
    pub const RESERVED: ReturnCode = ReturnCode(0x00);
    /// A hardware fault.
    pub const HARDWARE_FAULT: ReturnCode = ReturnCode(0x01);
    /// Access to the object is not allowed.
    pub const ACCESS_DENIED: ReturnCode = ReturnCode(0x03);
    /// The address is invalid or out of range.
    pub const INVALID_ADDRESS: ReturnCode = ReturnCode(0x05);
    /// The data type is not supported.
    pub const TYPE_NOT_SUPPORTED: ReturnCode = ReturnCode(0x06);
    /// The data type or length is inconsistent with the item.
    pub const TYPE_INCONSISTENT: ReturnCode = ReturnCode(0x07);
    /// The object does not exist, such as a data block that is not there.
    pub const OBJECT_MISSING: ReturnCode = ReturnCode(0x0a);
    /// Success.
    pub const SUCCESS: ReturnCode = ReturnCode(0xff);
}

/// What a PDU is: the ROSCTR byte of its header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rosctr {
    /// A job: a request that expects an answer.
    Job,
    /// An acknowledgement without data: the answer to a job that failed.
    Ack,
    /// An acknowledgement with data: the answer to a job.
    AckData,
    /// User data: the extended functions, requests and answers alike.
    Userdata,
}

impl Rosctr {
    /// The byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            Rosctr::Job => 1,
            Rosctr::Ack => 2,
            Rosctr::AckData => 3,
            Rosctr::Userdata => 7,
        }
    }

    /// The kind with this byte, if it is one.
    pub fn from_code(code: u8) -> Option<Rosctr> {
        match code {
            1 => Some(Rosctr::Job),
            2 => Some(Rosctr::Ack),
            3 => Some(Rosctr::AckData),
            7 => Some(Rosctr::Userdata),
            _ => None,
        }
    }

    /// The header's length: acknowledgements carry an error.
    pub fn header_len(self) -> usize {
        match self {
            Rosctr::Ack | Rosctr::AckData => ACK_HEADER_LEN,
            Rosctr::Job | Rosctr::Userdata => HEADER_LEN,
        }
    }
}

/// An S7comm header. The protocol id is always [`PROTOCOL_ID`], and the
/// two reserved bytes after the ROSCTR are written as zero and not kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// What the PDU is.
    pub rosctr: Rosctr,
    /// Chosen by the sender of a job and repeated in its answer.
    pub reference: u16,
    /// The length of the parameters after the header.
    pub param_len: u16,
    /// The length of the data after the parameters.
    pub data_len: u16,
    /// The error class and code of an acknowledgement;
    /// [`ErrorCode::NONE`] for jobs and user data, which carry none.
    pub error: ErrorCode,
}

/// Why bytes are not an S7comm PDU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Malformed {
    /// Fewer bytes than a header.
    Short,
    /// The first byte is not [`PROTOCOL_ID`]: another protocol, such as
    /// S7comm-plus.
    NotS7(u8),
    /// The ROSCTR is not one S7comm uses.
    UnknownRosctr {
        /// The header's reference.
        reference: u16,
        /// The ROSCTR byte.
        code: u8,
    },
    /// The parameter and data lengths do not add up to the bytes there are.
    Lengths {
        /// The header's reference.
        reference: u16,
    },
}

impl Malformed {
    /// The reference of the PDU, when its header could be read that far.
    pub fn reference(self) -> Option<u16> {
        match self {
            Malformed::UnknownRosctr { reference, .. } | Malformed::Lengths { reference } => {
                Some(reference)
            }
            Malformed::Short | Malformed::NotS7(_) => None,
        }
    }
}

fictionet::error_display!(Malformed, f, {
    Malformed::Short => f.write_str("shorter than an S7comm header"),
    Malformed::NotS7(id) => write!(f, "protocol id {id:#04x}, not S7comm"),
    Malformed::UnknownRosctr { code, .. } => write!(f, "ROSCTR {code} is not S7comm's"),
    Malformed::Lengths { .. } => f.write_str("parameter and data lengths do not match the PDU"),
});

/// Two bytes at `at`, big endian.
fn be16(b: &[u8], at: usize) -> Option<u16> {
    match b.get(at..at.checked_add(2)?)? {
        [hi, lo] => Some(u16::from_be_bytes([*hi, *lo])),
        _ => None,
    }
}

/// Four bytes at `at`, big endian.
fn be32(b: &[u8], at: usize) -> Option<u32> {
    match b.get(at..at.checked_add(4)?)? {
        [a, b2, c, d] => Some(u32::from_be_bytes([*a, *b2, *c, *d])),
        _ => None,
    }
}

/// One S7comm PDU: its header, and its parameters and data as they came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message<'a> {
    /// The header.
    pub header: Header,
    /// The parameters.
    pub param: &'a [u8],
    /// The data.
    pub data: &'a [u8],
}

impl<'a> Message<'a> {
    /// Reads the PDU that is all of `b`, as a COTP message carries one.
    pub fn parse(b: &'a [u8]) -> Result<Message<'a>, Malformed> {
        let Some(&id) = b.first() else {
            return Err(Malformed::Short);
        };
        if id != PROTOCOL_ID {
            return Err(Malformed::NotS7(id));
        }
        if b.len() < HEADER_LEN {
            return Err(Malformed::Short);
        }
        let reference = be16(b, 4).ok_or(Malformed::Short)?;
        let code = b.get(1).copied().ok_or(Malformed::Short)?;
        let rosctr = Rosctr::from_code(code).ok_or(Malformed::UnknownRosctr { reference, code })?;
        let header_len = rosctr.header_len();
        let rest = b.get(header_len..).ok_or(Malformed::Short)?;
        let param_len = be16(b, 6).ok_or(Malformed::Short)?;
        let data_len = be16(b, 8).ok_or(Malformed::Short)?;
        let error = match rosctr {
            Rosctr::Ack | Rosctr::AckData => ErrorCode(be16(b, 10).ok_or(Malformed::Short)?),
            Rosctr::Job | Rosctr::Userdata => ErrorCode::NONE,
        };
        let split = usize::from(param_len);
        if split + usize::from(data_len) != rest.len() {
            return Err(Malformed::Lengths { reference });
        }
        let (param, data) = rest.split_at(split);
        Ok(Message {
            header: Header {
                rosctr,
                reference,
                param_len,
                data_len,
                error,
            },
            param,
            data,
        })
    }
}

/// The parameters and data of a PDU to write. Each writer appends exactly
/// as many bytes as it says.
pub trait Body {
    /// The bytes [`write_param`](Self::write_param) appends.
    fn param_len(&self) -> usize;
    /// The bytes [`write_data`](Self::write_data) appends.
    fn data_len(&self) -> usize;
    /// Appends the parameters.
    fn write_param(&self, out: &mut Vec<u8>);
    /// Appends the data.
    fn write_data(&self, out: &mut Vec<u8>);
}

/// A body with nothing in it: an acknowledgement of a failed job.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Empty;

impl Body for Empty {
    fn param_len(&self) -> usize {
        0
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, _: &mut Vec<u8>) {}
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// Why a PDU cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unwritable {
    /// Its parameters or data are longer than a 16-bit length can say.
    TooLong,
}

fictionet::error_display!(Unwritable, f, {
    Unwritable::TooLong => f.write_str("parameters or data longer than 65535 bytes"),
});

/// One PDU to write: the header's fields and a body.
#[derive(Clone, Copy, Debug)]
pub struct Pdu<B> {
    /// What the PDU is.
    pub rosctr: Rosctr,
    /// The reference: a new one for a job, the job's for its answer.
    pub reference: u16,
    /// The error, written only in an acknowledgement's header.
    pub error: ErrorCode,
    /// The parameters and data.
    pub body: B,
}

impl<B: Body> Pdu<B> {
    /// The bytes [`write`](Self::write) appends.
    pub fn encoded_len(&self) -> usize {
        self.rosctr.header_len() + self.body.param_len() + self.body.data_len()
    }

    /// Appends the PDU. Refuses, writing nothing, a body whose parameters
    /// or data do not fit their lengths.
    pub fn write(&self, out: &mut Vec<u8>) -> Result<(), Unwritable> {
        let param = u16::try_from(self.body.param_len()).map_err(|_| Unwritable::TooLong)?;
        let data = u16::try_from(self.body.data_len()).map_err(|_| Unwritable::TooLong)?;
        out.push(PROTOCOL_ID);
        out.push(self.rosctr.code());
        out.extend_from_slice(&[0, 0]);
        out.extend_from_slice(&self.reference.to_be_bytes());
        out.extend_from_slice(&param.to_be_bytes());
        out.extend_from_slice(&data.to_be_bytes());
        if self.rosctr.header_len() == ACK_HEADER_LEN {
            out.extend_from_slice(&self.error.0.to_be_bytes());
        }
        self.body.write_param(out);
        self.body.write_data(out);
        Ok(())
    }

    /// The PDU in a vector of its own.
    pub fn to_bytes(&self) -> Result<Vec<u8>, Unwritable> {
        let mut out = Vec::with_capacity(self.encoded_len());
        self.write(&mut out)?;
        Ok(out)
    }
}

// ---------------------------------------------------------------------------
// Setup communication
// ---------------------------------------------------------------------------

/// Setup communication's parameters, the same in the job and its answer:
/// the most jobs the calling side (the client) and the called side (the
/// PLC) may have outstanding, and the longest PDU either sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Setup {
    /// Jobs the client may have outstanding at the PLC.
    pub amq_calling: u16,
    /// Jobs the PLC may have outstanding at the client.
    pub amq_called: u16,
    /// The longest PDU, header included.
    pub pdu: u16,
}

/// The length of setup communication's parameters.
pub const SETUP_PARAM: usize = 8;

impl Setup {
    fn parse(param: &[u8]) -> Option<Setup> {
        let [function::SETUP, _, a, b, c, d, e, f] = param else {
            return None;
        };
        Some(Setup {
            amq_calling: u16::from_be_bytes([*a, *b]),
            amq_called: u16::from_be_bytes([*c, *d]),
            pdu: u16::from_be_bytes([*e, *f]),
        })
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[function::SETUP, 0]);
        out.extend_from_slice(&self.amq_calling.to_be_bytes());
        out.extend_from_slice(&self.amq_called.to_be_bytes());
        out.extend_from_slice(&self.pdu.to_be_bytes());
    }

    /// What a PLC that allows at most `most` answers to this request: each
    /// value no more than asked and no more than allowed, at least one job
    /// each way, and a PDU of at least [`MIN_PDU`].
    pub fn negotiate(&self, most: Setup) -> Setup {
        Setup {
            amq_calling: self.amq_calling.clamp(1, most.amq_calling.max(1)),
            amq_called: self.amq_called.clamp(1, most.amq_called.max(1)),
            pdu: self.pdu.clamp(MIN_PDU, most.pdu.max(MIN_PDU)),
        }
    }
}

/// Setup communication, as a job and as its answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetupRequest(pub Setup);

impl Body for SetupRequest {
    fn param_len(&self) -> usize {
        SETUP_PARAM
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

// ---------------------------------------------------------------------------
// Items
// ---------------------------------------------------------------------------

/// A memory area of the PLC, as an S7ANY item names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Area {
    /// Peripheral I/O, read and written directly (P).
    Peripheral,
    /// The process image of the inputs (I, E).
    Inputs,
    /// The process image of the outputs (Q, A).
    Outputs,
    /// The flags, or markers (M).
    Flags,
    /// A data block, by number (DB).
    DataBlock(u16),
    /// An instance data block, by number (DI).
    InstanceDataBlock(u16),
    /// The local data of the running block (L).
    Local,
    /// The S7 counters (C, Z). An item's start is the counter's number.
    Counters,
    /// The S7 timers (T). An item's start is the timer's number.
    Timers,
}

impl Area {
    /// The area byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            Area::Peripheral => 0x80,
            Area::Inputs => 0x81,
            Area::Outputs => 0x82,
            Area::Flags => 0x83,
            Area::DataBlock(_) => 0x84,
            Area::InstanceDataBlock(_) => 0x85,
            Area::Local => 0x86,
            Area::Counters => 0x1c,
            Area::Timers => 0x1d,
        }
    }

    /// The data block number field: the block's number, or 0.
    pub fn number(self) -> u16 {
        match self {
            Area::DataBlock(n) | Area::InstanceDataBlock(n) => n,
            _ => 0,
        }
    }

    /// The area with this byte, taking `number` for a data block and
    /// ignoring it otherwise.
    pub fn from_wire(code: u8, number: u16) -> Option<Area> {
        Some(match code {
            0x80 => Area::Peripheral,
            0x81 => Area::Inputs,
            0x82 => Area::Outputs,
            0x83 => Area::Flags,
            0x84 => Area::DataBlock(number),
            0x85 => Area::InstanceDataBlock(number),
            0x86 => Area::Local,
            0x1c => Area::Counters,
            0x1d => Area::Timers,
            _ => return None,
        })
    }

    /// Whether an item's start counts elements (timers and counters)
    /// rather than bits.
    pub fn numbered(self) -> bool {
        matches!(self, Area::Counters | Area::Timers)
    }
}

/// The type of each element an item addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TransportSize {
    /// One bit.
    Bit,
    /// A byte.
    Byte,
    /// A character.
    Char,
    /// A 16-bit word.
    Word,
    /// A 16-bit integer.
    Int,
    /// A 32-bit double word.
    DWord,
    /// A 32-bit integer.
    DInt,
    /// A 32-bit float.
    Real,
    /// A date: days since 1990, 16 bits.
    Date,
    /// Time of day: milliseconds since midnight, 32 bits.
    TimeOfDay,
    /// A duration in milliseconds, 32 bits.
    Time,
    /// An S5 duration, 16 bits.
    S5Time,
    /// Date and time in BCD, 8 bytes.
    DateAndTime,
    /// An S7 counter, 16 bits.
    Counter,
    /// An S7 timer, 16 bits.
    Timer,
    /// An IEC timer, 32 bits.
    IecTimer,
    /// An IEC counter, 16 bits.
    IecCounter,
    /// A high-speed counter, 32 bits.
    HsCounter,
}

impl TransportSize {
    /// The byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            TransportSize::Bit => 0x01,
            TransportSize::Byte => 0x02,
            TransportSize::Char => 0x03,
            TransportSize::Word => 0x04,
            TransportSize::Int => 0x05,
            TransportSize::DWord => 0x06,
            TransportSize::DInt => 0x07,
            TransportSize::Real => 0x08,
            TransportSize::Date => 0x09,
            TransportSize::TimeOfDay => 0x0a,
            TransportSize::Time => 0x0b,
            TransportSize::S5Time => 0x0c,
            TransportSize::DateAndTime => 0x0f,
            TransportSize::Counter => 0x1c,
            TransportSize::Timer => 0x1d,
            TransportSize::IecTimer => 0x1e,
            TransportSize::IecCounter => 0x1f,
            TransportSize::HsCounter => 0x20,
        }
    }

    /// The size with this byte, if it is one.
    pub fn from_code(code: u8) -> Option<TransportSize> {
        Some(match code {
            0x01 => TransportSize::Bit,
            0x02 => TransportSize::Byte,
            0x03 => TransportSize::Char,
            0x04 => TransportSize::Word,
            0x05 => TransportSize::Int,
            0x06 => TransportSize::DWord,
            0x07 => TransportSize::DInt,
            0x08 => TransportSize::Real,
            0x09 => TransportSize::Date,
            0x0a => TransportSize::TimeOfDay,
            0x0b => TransportSize::Time,
            0x0c => TransportSize::S5Time,
            0x0f => TransportSize::DateAndTime,
            0x1c => TransportSize::Counter,
            0x1d => TransportSize::Timer,
            0x1e => TransportSize::IecTimer,
            0x1f => TransportSize::IecCounter,
            0x20 => TransportSize::HsCounter,
            _ => return None,
        })
    }

    /// The bytes one element takes in a data item. A bit takes a byte.
    pub fn element_len(self) -> usize {
        match self {
            TransportSize::Bit | TransportSize::Byte | TransportSize::Char => 1,
            TransportSize::Word
            | TransportSize::Int
            | TransportSize::Date
            | TransportSize::S5Time
            | TransportSize::Counter
            | TransportSize::Timer
            | TransportSize::IecCounter => 2,
            TransportSize::DWord
            | TransportSize::DInt
            | TransportSize::Real
            | TransportSize::TimeOfDay
            | TransportSize::Time
            | TransportSize::IecTimer
            | TransportSize::HsCounter => 4,
            TransportSize::DateAndTime => 8,
        }
    }

    /// The size a data item of this type is sent with.
    pub fn data_size(self) -> DataSize {
        match self {
            TransportSize::Bit => DataSize::Bit,
            TransportSize::Int | TransportSize::DInt => DataSize::Int,
            TransportSize::Real => DataSize::Real,
            TransportSize::Char
            | TransportSize::Counter
            | TransportSize::Timer
            | TransportSize::IecTimer
            | TransportSize::IecCounter
            | TransportSize::HsCounter => DataSize::Octet,
            TransportSize::Byte
            | TransportSize::Word
            | TransportSize::DWord
            | TransportSize::Date
            | TransportSize::TimeOfDay
            | TransportSize::Time
            | TransportSize::S5Time
            | TransportSize::DateAndTime => DataSize::Byte,
        }
    }
}

/// The transport size of a data item, which says how its length counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DataSize {
    /// No data: the item failed.
    Null,
    /// Bits, one to a byte; the length counts them.
    Bit,
    /// Bytes, words or double words; the length is in bits.
    Byte,
    /// Integers; the length is in bits.
    Int,
    /// Double integers; the length is in bits.
    DInt,
    /// Floats; the length is in bytes.
    Real,
    /// An octet string; the length is in bytes.
    Octet,
}

impl DataSize {
    /// The byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            DataSize::Null => 0x00,
            DataSize::Bit => 0x03,
            DataSize::Byte => 0x04,
            DataSize::Int => 0x05,
            DataSize::DInt => 0x06,
            DataSize::Real => 0x07,
            DataSize::Octet => 0x09,
        }
    }

    /// The size with this byte, if it is one.
    pub fn from_code(code: u8) -> Option<DataSize> {
        Some(match code {
            0x00 => DataSize::Null,
            0x03 => DataSize::Bit,
            0x04 => DataSize::Byte,
            0x05 => DataSize::Int,
            0x06 => DataSize::DInt,
            0x07 => DataSize::Real,
            0x09 => DataSize::Octet,
            _ => return None,
        })
    }

    /// Whether the length field counts bits.
    pub fn in_bits(self) -> bool {
        matches!(self, DataSize::Byte | DataSize::Int | DataSize::DInt)
    }

    /// The length field for `bytes` of data, or `None` if it does not fit
    /// sixteen bits. Bits go one to a byte, so a bit's length is its bytes.
    pub fn length_field(self, bytes: usize) -> Option<u16> {
        let field = if self.in_bits() {
            bytes.checked_mul(8)?
        } else {
            bytes
        };
        u16::try_from(field).ok()
    }

    /// The bytes of data a length field of `field` says follow.
    pub fn bytes_of(self, field: u16) -> usize {
        if self.in_bits() {
            usize::from(field).div_ceil(8)
        } else {
            usize::from(field)
        }
    }
}

/// One variable in the S7ANY syntax: `count` elements of `size` from
/// `start` in `area`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Item {
    /// The memory area.
    pub area: Area,
    /// The type of each element.
    pub size: TransportSize,
    /// How many elements.
    pub count: u16,
    /// Where it starts, 24 bits: the byte offset times eight plus the bit,
    /// or a timer's or counter's number.
    pub start: u32,
}

/// The largest start an item can name.
pub const MAX_START: u32 = 0x00ff_ffff;

impl Item {
    /// `count` bytes from byte `offset` of `area`.
    pub fn bytes(area: Area, offset: u32, count: u16) -> Item {
        Item {
            area,
            size: TransportSize::Byte,
            count,
            start: offset << 3,
        }
    }

    /// The bit `bit` of byte `offset` of `area`.
    pub fn bit(area: Area, offset: u32, bit: u8) -> Item {
        Item {
            area,
            size: TransportSize::Bit,
            count: 1,
            start: offset << 3 | u32::from(bit & 7),
        }
    }

    /// The byte offset the item starts at.
    pub fn byte_offset(&self) -> u32 {
        self.start >> 3
    }

    /// The bit within that byte.
    pub fn bit_offset(&self) -> u8 {
        (self.start & 7) as u8
    }

    /// The bytes of data the item's elements take.
    pub fn data_len(&self) -> usize {
        usize::from(self.count) * self.size.element_len()
    }

    /// Whether a PLC can answer it: at least one element, a bit item of one
    /// bit, a start that fits 24 bits, and other items starting on a byte
    /// (timers and counters count elements, so they always do). What else a
    /// PLC refuses, such as an area too short, is the world's to say.
    pub fn check(&self) -> Result<(), ReturnCode> {
        if self.count == 0 || self.start > MAX_START {
            return Err(ReturnCode::INVALID_ADDRESS);
        }
        match self.size {
            TransportSize::Bit if self.count != 1 => Err(ReturnCode::TYPE_INCONSISTENT),
            TransportSize::Bit => Ok(()),
            _ if self.area.numbered() || self.bit_offset() == 0 => Ok(()),
            _ => Err(ReturnCode::INVALID_ADDRESS),
        }
    }

    /// Appends the item's twelve bytes. The start's high bits past 24 are
    /// dropped; [`check`](Self::check) refuses such an item.
    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[0x12, 0x0a, 0x10, self.size.code()]);
        out.extend_from_slice(&self.count.to_be_bytes());
        out.extend_from_slice(&self.area.number().to_be_bytes());
        out.push(self.area.code());
        out.extend_from_slice(&self.start.to_be_bytes()[1..]);
    }

    /// Reads one variable specification, all of `spec`. A specification in
    /// another syntax is an invalid address; an unknown type is not
    /// supported; an unknown area does not exist.
    pub fn parse(spec: &[u8]) -> Result<Item, ReturnCode> {
        let [0x12, 0x0a, 0x10, size, c0, c1, n0, n1, area, a0, a1, a2] = spec else {
            return Err(ReturnCode::INVALID_ADDRESS);
        };
        let size = TransportSize::from_code(*size).ok_or(ReturnCode::TYPE_NOT_SUPPORTED)?;
        let area = Area::from_wire(*area, u16::from_be_bytes([*n0, *n1]))
            .ok_or(ReturnCode::OBJECT_MISSING)?;
        Ok(Item {
            area,
            size,
            count: u16::from_be_bytes([*c0, *c1]),
            start: u32::from_be_bytes([0, *a0, *a1, *a2]),
        })
    }
}

/// The variable specifications of a read or write job, checked to lie
/// within its parameters. Each one reads as an [`Item`], or the return
/// code that answers it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Items<'a> {
    specs: &'a [u8],
    count: u8,
}

impl<'a> Items<'a> {
    /// The specifications after a read or write job's function byte: an
    /// item count and that many specifications, each a type byte, a length
    /// and that many bytes, with nothing after the last. `None` if they do
    /// not split so, or there are none.
    fn parse(after_function: &'a [u8]) -> Option<Items<'a>> {
        let (&count, specs) = after_function.split_first()?;
        if count == 0 {
            return None;
        }
        let mut rest = specs;
        for _ in 0..count {
            let [_, len, tail @ ..] = rest else {
                return None;
            };
            rest = tail.get(usize::from(*len)..)?;
        }
        rest.is_empty().then_some(Items { specs, count })
    }

    /// How many items there are.
    pub fn len(&self) -> usize {
        usize::from(self.count)
    }

    /// Whether there are none; a job always has at least one.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The items in order.
    pub fn iter(&self) -> ItemIter<'a> {
        ItemIter { rest: self.specs }
    }
}

/// The items of an [`Items`], in order.
#[derive(Clone, Debug)]
pub struct ItemIter<'a> {
    rest: &'a [u8],
}

impl Iterator for ItemIter<'_> {
    type Item = Result<Item, ReturnCode>;

    fn next(&mut self) -> Option<Self::Item> {
        let len = usize::from(*self.rest.get(1)?);
        let end = len.checked_add(2)?;
        let spec = self.rest.get(..end)?;
        self.rest = self.rest.get(end..).unwrap_or_default();
        Some(Item::parse(spec))
    }
}

/// The data items of a write job, checked to lie within its data: each a
/// return code, a transport size, a length and the bytes, padded to an
/// even length except the last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Values<'a> {
    data: &'a [u8],
    count: usize,
}

impl<'a> Values<'a> {
    fn parse(data: &'a [u8], count: usize) -> Option<Values<'a>> {
        let values = Values { data, count };
        let mut iter = values.iter();
        for _ in 0..count {
            iter.next()?;
        }
        iter.rest.is_empty().then_some(values)
    }

    /// The data items in order: each one's transport size, if it is one
    /// this module knows, and bytes.
    pub fn iter(&self) -> ValueIter<'a> {
        ValueIter {
            rest: self.data,
            left: self.count,
        }
    }
}

/// The data items of a [`Values`], in order.
#[derive(Clone, Debug)]
pub struct ValueIter<'a> {
    rest: &'a [u8],
    left: usize,
}

impl<'a> Iterator for ValueIter<'a> {
    type Item = (Option<DataSize>, &'a [u8]);

    fn next(&mut self) -> Option<Self::Item> {
        self.left = self.left.checked_sub(1)?;
        let [_, size, l0, l1, rest @ ..] = self.rest else {
            self.left = 0;
            return None;
        };
        let size = DataSize::from_code(*size);
        let field = u16::from_be_bytes([*l0, *l1]);
        // An unknown size leaves the length's unit unknown: its bytes are
        // read as the length counts them, and the item is refused for its
        // size.
        let len = size.map_or(usize::from(field), |s| s.bytes_of(field));
        let Some(bytes) = rest.get(..len) else {
            self.left = 0;
            return None;
        };
        let after = rest.get(len..).unwrap_or_default();
        // Padding follows an odd item when another comes after it.
        self.rest = if self.left > 0 && len % 2 == 1 {
            match after.split_first() {
                Some((_, after)) => after,
                None => {
                    self.left = 0;
                    return None;
                }
            }
        } else {
            after
        };
        Some((size, bytes))
    }
}

/// A read job, to write.
#[derive(Clone, Copy, Debug)]
pub struct ReadRequest<'a>(pub &'a [Item]);

impl Body for ReadRequest<'_> {
    fn param_len(&self) -> usize {
        2 + ITEM_LEN * self.0.len()
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.push(function::READ);
        out.push(self.0.len() as u8);
        for item in self.0 {
            item.write(out);
        }
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// The bytes a data item of `len` bytes takes in a read answer or write
/// job, with its padding when another item follows.
fn value_len(len: usize, last: bool) -> usize {
    DATA_ITEM_HEADER + len + usize::from(!last && len % 2 == 1)
}

/// A write job, to write: each item with the bytes to write there.
#[derive(Clone, Copy, Debug)]
pub struct WriteRequest<'a>(pub &'a [(Item, &'a [u8])]);

impl Body for WriteRequest<'_> {
    fn param_len(&self) -> usize {
        2 + ITEM_LEN * self.0.len()
    }
    fn data_len(&self) -> usize {
        let n = self.0.len();
        self.0
            .iter()
            .enumerate()
            .map(|(i, (_, bytes))| value_len(bytes.len(), i + 1 == n))
            .sum()
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.push(function::WRITE);
        out.push(self.0.len() as u8);
        for (item, _) in self.0 {
            item.write(out);
        }
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        let n = self.0.len();
        for (i, (item, bytes)) in self.0.iter().enumerate() {
            let size = item.size.data_size();
            out.push(ReturnCode::RESERVED.0);
            out.push(size.code());
            let field = size.length_field(bytes.len()).unwrap_or(u16::MAX);
            out.extend_from_slice(&field.to_be_bytes());
            out.extend_from_slice(bytes);
            if i + 1 < n && bytes.len() % 2 == 1 {
                out.push(0);
            }
        }
    }
}

/// The results of a read, as its answer carries them: each item's data
/// and its transport size, or the code it failed with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadResults<'a> {
    data: &'a [u8],
    count: u8,
}

impl<'a> ReadResults<'a> {
    fn parse(param: &[u8], data: &'a [u8]) -> Option<ReadResults<'a>> {
        let [function::READ, count] = param else {
            return None;
        };
        let results = ReadResults {
            data,
            count: *count,
        };
        let mut iter = results.iter();
        for _ in 0..*count {
            // A failed item reads; a torn one ends the iterator.
            let _ = iter.next()?;
        }
        iter.rest.is_empty().then_some(results)
    }

    /// How many items were answered.
    pub fn len(&self) -> usize {
        usize::from(self.count)
    }

    /// Whether none were.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The results in order.
    pub fn iter(&self) -> ReadIter<'a> {
        ReadIter {
            rest: self.data,
            left: self.count,
        }
    }
}

/// The results of a [`ReadResults`], in order.
#[derive(Clone, Debug)]
pub struct ReadIter<'a> {
    rest: &'a [u8],
    left: u8,
}

impl<'a> Iterator for ReadIter<'a> {
    type Item = Result<(DataSize, &'a [u8]), ReturnCode>;

    fn next(&mut self) -> Option<Self::Item> {
        self.left = self.left.checked_sub(1)?;
        let [code, size, l0, l1, rest @ ..] = self.rest else {
            self.left = 0;
            return None;
        };
        let code = ReturnCode(*code);
        if code != ReturnCode::SUCCESS {
            // A failed item is its header alone, whatever its length says.
            self.rest = rest;
            return Some(Err(code));
        }
        let Some(size) = DataSize::from_code(*size) else {
            self.left = 0;
            return None;
        };
        let len = size.bytes_of(u16::from_be_bytes([*l0, *l1]));
        let Some(bytes) = rest.get(..len) else {
            self.left = 0;
            return None;
        };
        let after = rest.get(len..).unwrap_or_default();
        self.rest = if self.left > 0 && len % 2 == 1 {
            after.get(1..).unwrap_or_default()
        } else {
            after
        };
        Some(Ok((size, bytes)))
    }
}

/// A read answer, to write, from each item's result.
#[derive(Clone, Copy, Debug)]
pub struct ReadReply<'a>(pub &'a [Result<(DataSize, &'a [u8]), ReturnCode>]);

impl Body for ReadReply<'_> {
    fn param_len(&self) -> usize {
        2
    }
    fn data_len(&self) -> usize {
        let n = self.0.len();
        self.0
            .iter()
            .enumerate()
            .map(|(i, r)| match r {
                Ok((_, bytes)) => value_len(bytes.len(), i + 1 == n),
                Err(_) => DATA_ITEM_HEADER,
            })
            .sum()
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[function::READ, self.0.len() as u8]);
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        let n = self.0.len();
        for (i, result) in self.0.iter().enumerate() {
            match result {
                Ok((size, bytes)) => {
                    write_value_header(out, ReturnCode::SUCCESS, *size, bytes.len());
                    out.extend_from_slice(bytes);
                    if i + 1 < n && bytes.len() % 2 == 1 {
                        out.push(0);
                    }
                }
                Err(code) => out.extend_from_slice(&[code.0, 0, 0, 0]),
            }
        }
    }
}

fn write_value_header(out: &mut Vec<u8>, code: ReturnCode, size: DataSize, len: usize) {
    out.push(code.0);
    out.push(size.code());
    let field = size.length_field(len).unwrap_or(u16::MAX);
    out.extend_from_slice(&field.to_be_bytes());
}

/// The results of a write, one return code an item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WriteResults<'a>(pub &'a [u8]);

impl WriteResults<'_> {
    /// Each item's code, in order.
    pub fn iter(&self) -> impl Iterator<Item = ReturnCode> + '_ {
        self.0.iter().map(|c| ReturnCode(*c))
    }
}

/// A write answer, to write.
#[derive(Clone, Copy, Debug)]
pub struct WriteReply<'a>(pub &'a [ReturnCode]);

impl Body for WriteReply<'_> {
    fn param_len(&self) -> usize {
        2
    }
    fn data_len(&self) -> usize {
        self.0.len()
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[function::WRITE, self.0.len() as u8]);
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        out.extend(self.0.iter().map(|c| c.0));
    }
}

// ---------------------------------------------------------------------------
// Blocks
// ---------------------------------------------------------------------------

/// The kind of a program block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BlockType {
    /// Organization block.
    Ob,
    /// Data block.
    Db,
    /// System data block.
    Sdb,
    /// Function.
    Fc,
    /// System function.
    Sfc,
    /// Function block.
    Fb,
    /// System function block.
    Sfb,
}

impl BlockType {
    /// Every kind, in the order a block list answers them.
    pub const ALL: [BlockType; 7] = [
        BlockType::Ob,
        BlockType::Fb,
        BlockType::Fc,
        BlockType::Db,
        BlockType::Sdb,
        BlockType::Sfc,
        BlockType::Sfb,
    ];

    /// The ASCII byte that names the kind.
    pub fn code(self) -> u8 {
        match self {
            BlockType::Ob => 0x38,
            BlockType::Db => 0x41,
            BlockType::Sdb => 0x42,
            BlockType::Fc => 0x43,
            BlockType::Sfc => 0x44,
            BlockType::Fb => 0x45,
            BlockType::Sfb => 0x46,
        }
    }

    /// The kind this byte names, if any.
    pub fn from_code(code: u8) -> Option<BlockType> {
        Some(match code {
            0x38 => BlockType::Ob,
            0x41 => BlockType::Db,
            0x42 => BlockType::Sdb,
            0x43 => BlockType::Fc,
            0x44 => BlockType::Sfc,
            0x45 => BlockType::Fb,
            0x46 => BlockType::Sfb,
            _ => return None,
        })
    }

    /// The subblock type a block's header and its block info carry.
    pub fn subblock(self) -> u8 {
        match self {
            BlockType::Ob => 0x08,
            BlockType::Db => 0x0a,
            BlockType::Sdb => 0x0b,
            BlockType::Fc => 0x0c,
            BlockType::Sfc => 0x0d,
            BlockType::Fb => 0x0e,
            BlockType::Sfb => 0x0f,
        }
    }
}

/// A program block: its kind and number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Block {
    /// The kind.
    pub kind: BlockType,
    /// The number.
    pub number: u16,
}

/// Where a block lives: the file system byte of a block's file name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Filesystem {
    /// The active (work) memory, `A`.
    Active,
    /// The passive (load) memory, `P`.
    Passive,
    /// Both, `B`.
    Both,
}

impl Filesystem {
    fn code(self) -> u8 {
        match self {
            Filesystem::Active => b'A',
            Filesystem::Passive => b'P',
            Filesystem::Both => b'B',
        }
    }

    fn from_code(code: u8) -> Option<Filesystem> {
        match code {
            b'A' => Some(Filesystem::Active),
            b'P' => Some(Filesystem::Passive),
            b'B' => Some(Filesystem::Both),
            _ => None,
        }
    }
}

/// A block and the memory it is in, as block functions name them: `0`,
/// the kind byte, five ASCII digits of the number and the file system.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockFile {
    /// The block.
    pub block: Block,
    /// The memory.
    pub filesystem: Filesystem,
}

/// The length of a [`BlockFile`] on the wire.
pub const BLOCK_FILE_LEN: usize = 8;

impl BlockFile {
    /// Reads the eight bytes of `b`.
    pub fn parse(b: &[u8]) -> Result<BlockFile, ErrorCode> {
        let [b'0', kind, digits @ .., fs] = b else {
            return Err(ErrorCode::BLOCK_NAME_SYNTAX);
        };
        let kind = BlockType::from_code(*kind).ok_or(ErrorCode::BLOCK_NAME_SYNTAX)?;
        let number = ascii_number(digits, 5).ok_or(ErrorCode::BLOCK_NAME_SYNTAX)?;
        let number = u16::try_from(number).map_err(|_| ErrorCode::BLOCK_NAME_SYNTAX)?;
        let filesystem = Filesystem::from_code(*fs).ok_or(ErrorCode::BLOCK_NAME_SYNTAX)?;
        Ok(BlockFile {
            block: Block { kind, number },
            filesystem,
        })
    }

    /// Appends the eight bytes.
    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[b'0', self.block.kind.code()]);
        write_ascii(out, u32::from(self.block.number), 5);
        out.push(self.filesystem.code());
    }
}

/// The number in `digits` ASCII digits, all of `b`.
fn ascii_number(b: &[u8], digits: usize) -> Option<u32> {
    if b.len() != digits {
        return None;
    }
    b.iter().try_fold(0u32, |n, d| {
        d.is_ascii_digit().then(|| n * 10 + u32::from(d - b'0'))
    })
}

/// Appends `n` as `digits` ASCII digits, keeping the low ones.
fn write_ascii(out: &mut Vec<u8>, n: u32, digits: u32) {
    for place in (0..digits).rev() {
        out.push(b'0' + (n / 10u32.pow(place) % 10) as u8);
    }
}

/// The file name of an upload or download: `_` and a [`BlockFile`].
const FILE_NAME_LEN: usize = 1 + BLOCK_FILE_LEN;

fn parse_file_name(b: &[u8]) -> Result<(BlockFile, &[u8]), ErrorCode> {
    let [len, rest @ ..] = b else {
        return Err(ErrorCode::BLOCK_NAME_SYNTAX);
    };
    let name = rest
        .get(..usize::from(*len))
        .ok_or(ErrorCode::BLOCK_NAME_SYNTAX)?;
    let [b'_', file @ ..] = name else {
        return Err(ErrorCode::BLOCK_NAME_SYNTAX);
    };
    let after = rest.get(usize::from(*len)..).unwrap_or_default();
    Ok((BlockFile::parse(file)?, after))
}

fn write_file_name(out: &mut Vec<u8>, file: &BlockFile) {
    out.extend_from_slice(&[FILE_NAME_LEN as u8, b'_']);
    file.write(out);
}

// ---------------------------------------------------------------------------
// Upload and download
// ---------------------------------------------------------------------------

/// The parameters an upload or download job starts with after its function:
/// a status, two bytes and four of session.
const BLOCK_JOB_HEAD: usize = 8;
/// The function status bit that says more of the block follows.
const MORE: u8 = 0x01;

/// A start upload job, to write.
#[derive(Clone, Copy, Debug)]
pub struct StartUploadRequest(pub BlockFile);

impl Body for StartUploadRequest {
    fn param_len(&self) -> usize {
        BLOCK_JOB_HEAD + 1 + FILE_NAME_LEN
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[function::START_UPLOAD, 0, 0, 0, 0, 0, 0, 0]);
        write_file_name(out, &self.0);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// An upload or end upload job, to write: the next part of upload `id`, or
/// its end.
#[derive(Clone, Copy, Debug)]
pub struct UploadRequest {
    /// The session the start upload answered with.
    pub id: u32,
    /// Whether this ends the upload.
    pub end: bool,
}

impl Body for UploadRequest {
    fn param_len(&self) -> usize {
        BLOCK_JOB_HEAD
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        let f = if self.end {
            function::END_UPLOAD
        } else {
            function::UPLOAD
        };
        out.extend_from_slice(&[f, 0, 0, 0]);
        out.extend_from_slice(&self.id.to_be_bytes());
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// The answer to a start upload: the session and the block's length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UploadStarted {
    /// The session the upload jobs name.
    pub id: u32,
    /// The bytes the block takes.
    pub len: u32,
}

/// The digits of a start upload answer's length.
const UPLOAD_LEN_DIGITS: u32 = 7;
/// The longest block a start upload answer can say the length of.
pub const MAX_UPLOAD: u32 = 9_999_999;

impl Body for UploadStarted {
    fn param_len(&self) -> usize {
        BLOCK_JOB_HEAD + 1 + UPLOAD_LEN_DIGITS as usize
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        // The two bytes after the status are 01 00 in every answer.
        out.extend_from_slice(&[function::START_UPLOAD, 0, 1, 0]);
        out.extend_from_slice(&self.id.to_be_bytes());
        out.push(UPLOAD_LEN_DIGITS as u8);
        write_ascii(out, self.len, UPLOAD_LEN_DIGITS);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// A part of a block: the answer to an upload job, or a client's answer
/// to a download job. The data says its length and carries `00 FB` before
/// the bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockPart<'a> {
    /// The upload function or the download block function.
    pub function: u8,
    /// Whether more parts follow.
    pub more: bool,
    /// The bytes of this part.
    pub bytes: &'a [u8],
}

/// The bytes a block part's data has before the block's bytes.
const PART_HEADER: usize = 4;

impl Body for BlockPart<'_> {
    fn param_len(&self) -> usize {
        2
    }
    fn data_len(&self) -> usize {
        PART_HEADER + self.bytes.len()
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[self.function, u8::from(self.more)]);
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.bytes.len() as u16).to_be_bytes());
        out.extend_from_slice(&[0x00, 0xfb]);
        out.extend_from_slice(self.bytes);
    }
}

impl<'a> BlockPart<'a> {
    fn parse(param: &[u8], data: &'a [u8]) -> Option<BlockPart<'a>> {
        let [function, status, ..] = param else {
            return None;
        };
        let bytes = match data {
            [] => &[][..],
            [l0, l1, _, _, bytes @ ..]
                if usize::from(u16::from_be_bytes([*l0, *l1])) == bytes.len() =>
            {
                bytes
            }
            _ => return None,
        };
        Some(BlockPart {
            function: *function,
            more: status & MORE != 0,
            bytes,
        })
    }
}

/// A request download job, to write: the block and its lengths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DownloadRequest {
    /// The block and where it goes.
    pub file: BlockFile,
    /// The bytes it takes in load memory: what the download carries.
    pub load_len: u32,
    /// The bytes of its MC7 code.
    pub mc7_len: u32,
}

/// The digits of each length in a request download.
const DOWNLOAD_LEN_DIGITS: u32 = 6;
/// The longest block a request download can say the length of.
pub const MAX_DOWNLOAD: u32 = 999_999;

impl Body for DownloadRequest {
    fn param_len(&self) -> usize {
        BLOCK_JOB_HEAD + 1 + FILE_NAME_LEN + 2 + 2 * DOWNLOAD_LEN_DIGITS as usize
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[function::REQUEST_DOWNLOAD, 0, 1, 0, 0, 0, 0, 0]);
        write_file_name(out, &self.file);
        out.extend_from_slice(&[1 + 2 * DOWNLOAD_LEN_DIGITS as u8, b'1']);
        write_ascii(out, self.load_len, DOWNLOAD_LEN_DIGITS);
        write_ascii(out, self.mc7_len, DOWNLOAD_LEN_DIGITS);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// A download block or download ended job, which the PLC sends the client.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DownloadJob {
    /// The block.
    pub file: BlockFile,
    /// For download ended, the error the download ended with.
    /// [`None`] for download block.
    pub ended: Option<ErrorCode>,
}

impl Body for DownloadJob {
    fn param_len(&self) -> usize {
        BLOCK_JOB_HEAD + 1 + FILE_NAME_LEN
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        match self.ended {
            None => out.extend_from_slice(&[function::DOWNLOAD_BLOCK, 0, 0, 0]),
            Some(error) => {
                out.extend_from_slice(&[function::DOWNLOAD_ENDED, 0]);
                out.extend_from_slice(&error.0.to_be_bytes());
            }
        }
        out.extend_from_slice(&[0, 0, 0, 0]);
        write_file_name(out, &self.file);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

/// The answer to a job that carries only its function: request download,
/// download ended, end upload, a PI service, PLC stop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Done(pub u8);

impl Body for Done {
    fn param_len(&self) -> usize {
        1
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.push(self.0);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

// ---------------------------------------------------------------------------
// PI services and stop
// ---------------------------------------------------------------------------

/// The program invocation that starts the CPU and the one stop names.
const P_PROGRAM: &[u8] = b"P_PROGRAM";
const INSERT: &[u8] = b"_INSE";
const DELETE: &[u8] = b"_DELE";
const COMPRESS: &[u8] = b"_GARB";
const COPY_RAM_TO_ROM: &[u8] = b"_MODU";
/// The bytes a PI service job has before its parameter block's length.
const PI_HEAD: usize = 8;

/// How the CPU starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Restart {
    /// A warm restart (complete restart): `P_PROGRAM` with no argument.
    Warm,
    /// A cold restart: `P_PROGRAM` with `C `.
    Cold,
}

/// A program invocation service.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control<'a> {
    /// Start the CPU.
    Start(Restart),
    /// Make downloaded blocks active.
    Insert(Blocks<'a>),
    /// Delete blocks.
    Delete(Blocks<'a>),
    /// Compress the memory.
    Compress,
    /// Copy RAM to ROM.
    CopyRamToRom,
}

/// The blocks an insert or delete names: a count, a byte, and that many
/// [`BlockFile`]s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blocks<'a> {
    files: &'a [u8],
}

impl<'a> Blocks<'a> {
    fn parse(block: &'a [u8]) -> Option<Blocks<'a>> {
        let [count, _, files @ ..] = block else {
            return None;
        };
        (files.len() == usize::from(*count) * BLOCK_FILE_LEN && *count > 0)
            .then_some(Blocks { files })
    }

    /// How many blocks.
    pub fn len(&self) -> usize {
        self.files.len() / BLOCK_FILE_LEN
    }

    /// Whether there are none; a service always names one.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Each block in turn, or why its name does not read.
    pub fn iter(&self) -> impl Iterator<Item = Result<BlockFile, ErrorCode>> + 'a {
        self.files
            .as_chunks::<BLOCK_FILE_LEN>()
            .0
            .iter()
            .map(|file| BlockFile::parse(file))
    }
}

/// A PI service job, to write.
#[derive(Clone, Copy, Debug)]
pub enum ControlRequest<'a> {
    /// Start the CPU.
    Start(Restart),
    /// Insert the blocks.
    Insert(&'a [BlockFile]),
    /// Delete the blocks.
    Delete(&'a [BlockFile]),
    /// Compress the memory.
    Compress,
    /// Copy RAM to ROM.
    CopyRamToRom,
}

impl ControlRequest<'_> {
    fn parts(&self) -> (usize, &'static [u8]) {
        match self {
            ControlRequest::Start(Restart::Warm) => (0, P_PROGRAM),
            ControlRequest::Start(Restart::Cold) => (2, P_PROGRAM),
            ControlRequest::Insert(files) => (2 + files.len() * BLOCK_FILE_LEN, INSERT),
            ControlRequest::Delete(files) => (2 + files.len() * BLOCK_FILE_LEN, DELETE),
            ControlRequest::Compress => (0, COMPRESS),
            ControlRequest::CopyRamToRom => (2, COPY_RAM_TO_ROM),
        }
    }
}

impl Body for ControlRequest<'_> {
    fn param_len(&self) -> usize {
        let (block, name) = self.parts();
        PI_HEAD + 2 + block + 1 + name.len()
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        let (block, name) = self.parts();
        out.extend_from_slice(&[function::PI_SERVICE, 0, 0, 0, 0, 0, 0, 0xfd]);
        out.extend_from_slice(&(block as u16).to_be_bytes());
        match self {
            ControlRequest::Start(Restart::Cold) => out.extend_from_slice(b"C "),
            ControlRequest::CopyRamToRom => out.extend_from_slice(b"EP"),
            ControlRequest::Insert(files) | ControlRequest::Delete(files) => {
                out.extend_from_slice(&[files.len() as u8, 0]);
                for file in *files {
                    file.write(out);
                }
            }
            ControlRequest::Start(Restart::Warm) | ControlRequest::Compress => {}
        }
        out.push(name.len() as u8);
        out.extend_from_slice(name);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

impl<'a> Control<'a> {
    fn parse(param: &'a [u8]) -> Result<Control<'a>, ErrorCode> {
        let rest = param.get(PI_HEAD..).ok_or(ErrorCode::WRONG_FRAMES)?;
        let len = usize::from(be16(rest, 0).ok_or(ErrorCode::WRONG_FRAMES)?);
        let block = rest.get(2..2 + len).ok_or(ErrorCode::WRONG_FRAMES)?;
        let [name_len, name @ ..] = rest.get(2 + len..).unwrap_or_default() else {
            return Err(ErrorCode::WRONG_FRAMES);
        };
        if name.len() != usize::from(*name_len) {
            return Err(ErrorCode::WRONG_FRAMES);
        }
        match (name, block) {
            (P_PROGRAM, []) => Ok(Control::Start(Restart::Warm)),
            (P_PROGRAM, b"C ") => Ok(Control::Start(Restart::Cold)),
            (INSERT, _) => Blocks::parse(block)
                .map(Control::Insert)
                .ok_or(ErrorCode::PARAMETER_SYNTAX),
            (DELETE, _) => Blocks::parse(block)
                .map(Control::Delete)
                .ok_or(ErrorCode::PARAMETER_SYNTAX),
            (COMPRESS, []) => Ok(Control::Compress),
            (COPY_RAM_TO_ROM, [] | b"EP") => Ok(Control::CopyRamToRom),
            (P_PROGRAM | COMPRESS | COPY_RAM_TO_ROM, _) => Err(ErrorCode::PARAMETER_SYNTAX),
            _ => Err(ErrorCode::NOT_IMPLEMENTED),
        }
    }
}

/// A PLC stop job, to write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StopRequest;

/// The bytes a stop job has before its service name.
const STOP_HEAD: usize = 6;

impl Body for StopRequest {
    fn param_len(&self) -> usize {
        STOP_HEAD + 1 + P_PROGRAM.len()
    }
    fn data_len(&self) -> usize {
        0
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[function::PLC_STOP, 0, 0, 0, 0, 0]);
        out.push(P_PROGRAM.len() as u8);
        out.extend_from_slice(P_PROGRAM);
    }
    fn write_data(&self, _: &mut Vec<u8>) {}
}

// ---------------------------------------------------------------------------
// Jobs and replies
// ---------------------------------------------------------------------------

/// A job, as a server reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job<'a> {
    /// Setup communication.
    Setup(Setup),
    /// Read the items.
    Read(Items<'a>),
    /// Write the values to the items, one value an item.
    Write(Items<'a>, Values<'a>),
    /// The client asks the PLC to pull a block.
    RequestDownload(DownloadRequest),
    /// The PLC asks for the next part of a block (sent to the client).
    DownloadBlock(BlockFile),
    /// The PLC says the block is in, or why not (sent to the client).
    DownloadEnded(BlockFile, ErrorCode),
    /// Start uploading a block.
    StartUpload(BlockFile),
    /// The next part of upload `id`.
    Upload(u32),
    /// End upload `id`.
    EndUpload(u32),
    /// A program invocation service.
    Control(Control<'a>),
    /// Stop the CPU.
    Stop,
}

impl<'a> Job<'a> {
    /// Reads a job's parameters and data. A job this module does not read,
    /// or one whose parts do not split as its function says, gives the
    /// error a CPU answers it with.
    pub fn parse(param: &'a [u8], data: &'a [u8]) -> Result<Job<'a>, ErrorCode> {
        let (&f, rest) = param.split_first().ok_or(ErrorCode::WRONG_FRAMES)?;
        match f {
            function::SETUP => Setup::parse(param)
                .map(Job::Setup)
                .ok_or(ErrorCode::WRONG_FRAMES),
            function::READ => Items::parse(rest)
                .map(Job::Read)
                .ok_or(ErrorCode::WRONG_FRAMES),
            function::WRITE => {
                let items = Items::parse(rest).ok_or(ErrorCode::WRONG_FRAMES)?;
                let values = Values::parse(data, items.len()).ok_or(ErrorCode::WRONG_FRAMES)?;
                Ok(Job::Write(items, values))
            }
            function::START_UPLOAD => {
                let name = param.get(BLOCK_JOB_HEAD..).ok_or(ErrorCode::WRONG_FRAMES)?;
                match parse_file_name(name)? {
                    (file, []) => Ok(Job::StartUpload(file)),
                    _ => Err(ErrorCode::WRONG_FRAMES),
                }
            }
            function::UPLOAD | function::END_UPLOAD => {
                let [_, _, _, _, a, b, c, d] = param else {
                    return Err(ErrorCode::WRONG_FRAMES);
                };
                let id = u32::from_be_bytes([*a, *b, *c, *d]);
                Ok(if f == function::UPLOAD {
                    Job::Upload(id)
                } else {
                    Job::EndUpload(id)
                })
            }
            function::REQUEST_DOWNLOAD => {
                let name = param.get(BLOCK_JOB_HEAD..).ok_or(ErrorCode::WRONG_FRAMES)?;
                let (file, part2) = parse_file_name(name)?;
                let [len, b'1', lengths @ ..] = part2 else {
                    return Err(ErrorCode::WRONG_FRAMES);
                };
                let digits = DOWNLOAD_LEN_DIGITS as usize;
                if usize::from(*len) != 1 + 2 * digits || lengths.len() != 2 * digits {
                    return Err(ErrorCode::WRONG_FRAMES);
                }
                let load_len =
                    ascii_number(&lengths[..digits], digits).ok_or(ErrorCode::PARAMETER_SYNTAX)?;
                let mc7_len =
                    ascii_number(&lengths[digits..], digits).ok_or(ErrorCode::PARAMETER_SYNTAX)?;
                Ok(Job::RequestDownload(DownloadRequest {
                    file,
                    load_len,
                    mc7_len,
                }))
            }
            function::DOWNLOAD_BLOCK | function::DOWNLOAD_ENDED => {
                let name = param.get(BLOCK_JOB_HEAD..).ok_or(ErrorCode::WRONG_FRAMES)?;
                let (file, []) = parse_file_name(name)? else {
                    return Err(ErrorCode::WRONG_FRAMES);
                };
                if f == function::DOWNLOAD_BLOCK {
                    Ok(Job::DownloadBlock(file))
                } else {
                    let error = ErrorCode(be16(param, 2).ok_or(ErrorCode::WRONG_FRAMES)?);
                    Ok(Job::DownloadEnded(file, error))
                }
            }
            function::PI_SERVICE => Control::parse(param).map(Job::Control),
            function::PLC_STOP => {
                let [len, name @ ..] = param.get(STOP_HEAD..).unwrap_or_default() else {
                    return Err(ErrorCode::WRONG_FRAMES);
                };
                match name {
                    P_PROGRAM if usize::from(*len) == P_PROGRAM.len() => Ok(Job::Stop),
                    _ if usize::from(*len) == name.len() => Err(ErrorCode::PARAMETER_SYNTAX),
                    _ => Err(ErrorCode::WRONG_FRAMES),
                }
            }
            _ => Err(ErrorCode::NOT_IMPLEMENTED),
        }
    }
}

/// An answer to a job, as a client reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply<'a> {
    /// Setup communication: what was settled.
    Setup(Setup),
    /// A read's results.
    Read(ReadResults<'a>),
    /// A write's results.
    Write(WriteResults<'a>),
    /// A start upload's session and length.
    UploadStarted(UploadStarted),
    /// A part of a block: an upload's answer, or a client's answer to the
    /// PLC's download block job.
    Part(BlockPart<'a>),
    /// A job answered with its function alone.
    Done(u8),
}

/// Why an acknowledgement does not read as an answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplyError {
    /// The job failed, with this error.
    Refused(ErrorCode),
    /// The PDU is not an acknowledgement.
    NotAck,
    /// Its parameters or data do not split as its function says.
    Malformed,
}

fictionet::error_display!(ReplyError, f, {
    ReplyError::Refused(code) => write!(f, "refused with error {:#06x}", code.0),
    ReplyError::NotAck => f.write_str("not an acknowledgement"),
    ReplyError::Malformed => f.write_str("a malformed acknowledgement"),
});

impl<'a> Reply<'a> {
    /// Reads the answer in `message`.
    pub fn parse(message: &Message<'a>) -> Result<Reply<'a>, ReplyError> {
        if !matches!(message.header.rosctr, Rosctr::Ack | Rosctr::AckData) {
            return Err(ReplyError::NotAck);
        }
        if message.header.error.is_error() {
            return Err(ReplyError::Refused(message.header.error));
        }
        let (param, data) = (message.param, message.data);
        let malformed = ReplyError::Malformed;
        match param.first().copied().ok_or(malformed)? {
            function::SETUP => Setup::parse(param).map(Reply::Setup).ok_or(malformed),
            function::READ => ReadResults::parse(param, data)
                .map(Reply::Read)
                .ok_or(malformed),
            function::WRITE => match param {
                [_, n] if usize::from(*n) == data.len() => Ok(Reply::Write(WriteResults(data))),
                _ => Err(malformed),
            },
            function::START_UPLOAD => {
                let id = be32(param, 4).ok_or(malformed)?;
                let [len, digits @ ..] = param.get(BLOCK_JOB_HEAD..).unwrap_or_default() else {
                    return Err(malformed);
                };
                let len = ascii_number(digits, usize::from(*len)).ok_or(malformed)?;
                Ok(Reply::UploadStarted(UploadStarted { id, len }))
            }
            function::UPLOAD | function::DOWNLOAD_BLOCK => BlockPart::parse(param, data)
                .map(Reply::Part)
                .ok_or(malformed),
            f => Ok(Reply::Done(f)),
        }
    }
}

// ---------------------------------------------------------------------------
// User data
// ---------------------------------------------------------------------------

/// A user data function group: four bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Group(pub u8);

impl Group {
    /// Mode transitions.
    pub const MODE: Group = Group(0x0);
    /// Programmer commands.
    pub const PROGRAMMER: Group = Group(0x1);
    /// Cyclic data.
    pub const CYCLIC: Group = Group(0x2);
    /// Block functions: list blocks, block info.
    pub const BLOCK: Group = Group(0x3);
    /// CPU functions: the system status list.
    pub const CPU: Group = Group(0x4);
    /// Security.
    pub const SECURITY: Group = Group(0x5);
    /// Time functions.
    pub const TIME: Group = Group(0x7);
}

/// The subfunctions of the groups this module reads.
pub mod subfunction {
    /// Block functions: list how many blocks of each kind there are.
    pub const LIST_BLOCKS: u8 = 0x01;
    /// Block functions: list the blocks of one kind.
    pub const LIST_BLOCKS_OF_TYPE: u8 = 0x02;
    /// Block functions: one block's information.
    pub const BLOCK_INFO: u8 = 0x03;
    /// CPU functions: read a system status list.
    pub const READ_SZL: u8 = 0x01;
}

/// Which way a user data PDU goes: the type in the high four bits of its
/// type and group byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    /// Sent unasked, such as an alarm.
    Push,
    /// A request.
    Request,
    /// An answer.
    Response,
}

impl Direction {
    fn code(self) -> u8 {
        match self {
            Direction::Push => 0x0,
            Direction::Request => 0x4,
            Direction::Response => 0x8,
        }
    }

    fn from_code(code: u8) -> Option<Direction> {
        match code {
            0x0 => Some(Direction::Push),
            0x4 => Some(Direction::Request),
            0x8 => Some(Direction::Response),
            _ => None,
        }
    }
}

/// What the longer form of user data parameters adds: answers and
/// follow-up requests carry it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Follow {
    /// The data unit reference: which fragmented answer this belongs to.
    pub unit: u8,
    /// Whether more fragments follow.
    pub more: bool,
    /// The error of an answer.
    pub error: ErrorCode,
}

/// The parameters of a user data PDU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UserdataParam {
    /// Which way it goes.
    pub direction: Direction,
    /// The function group.
    pub group: Group,
    /// The function within the group.
    pub subfunction: u8,
    /// Which conversation it belongs to: 0 for a new request, and the
    /// number an answer gave for the follow-ups of a fragmented answer.
    pub sequence: u8,
    /// The longer form's fields.
    pub follow: Option<Follow>,
}

const USERDATA_HEAD: [u8; 3] = [0x00, 0x01, 0x12];

impl UserdataParam {
    fn len(&self) -> usize {
        if self.follow.is_some() {
            USERDATA_PARAM_FOLLOW
        } else {
            USERDATA_PARAM
        }
    }

    fn parse(param: &[u8]) -> Option<UserdataParam> {
        let [
            0x00,
            0x01,
            0x12,
            len,
            _method,
            kind,
            subfunction,
            sequence,
            rest @ ..,
        ] = param
        else {
            return None;
        };
        let follow = match (len, rest) {
            (4, []) => None,
            (8, [unit, last, e0, e1]) => Some(Follow {
                unit: *unit,
                more: *last != 0,
                error: ErrorCode(u16::from_be_bytes([*e0, *e1])),
            }),
            _ => return None,
        };
        Some(UserdataParam {
            direction: Direction::from_code(kind >> 4)?,
            group: Group(kind & 0x0f),
            subfunction: *subfunction,
            sequence: *sequence,
            follow,
        })
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&USERDATA_HEAD);
        // The method byte: 0x12 for answers and follow-ups, 0x11 for the
        // first request.
        let method = if self.direction == Direction::Response || self.follow.is_some() {
            0x12
        } else {
            0x11
        };
        let len = (self.len() - 4) as u8;
        out.extend_from_slice(&[
            len,
            method,
            self.direction.code() << 4 | (self.group.0 & 0x0f),
            self.subfunction,
            self.sequence,
        ]);
        if let Some(follow) = self.follow {
            out.extend_from_slice(&[follow.unit, u8::from(follow.more)]);
            out.extend_from_slice(&follow.error.0.to_be_bytes());
        }
    }
}

/// A user data PDU: its parameters, and its data's return code, size and
/// payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Userdata<'a> {
    /// The parameters.
    pub param: UserdataParam,
    /// The data's return code: [`ReturnCode::SUCCESS`] in a request that
    /// carries data and in a good answer.
    pub code: ReturnCode,
    /// The data's transport size byte.
    pub size: u8,
    /// The payload.
    pub payload: &'a [u8],
}

impl<'a> Userdata<'a> {
    /// Reads the user data in `message`. Parameters that do not read give
    /// [`ErrorCode::PARAMETER_CODING`], data that does not
    /// [`ErrorCode::DATA_CODING`].
    pub fn parse(message: &Message<'a>) -> Result<Userdata<'a>, ErrorCode> {
        let param = UserdataParam::parse(message.param).ok_or(ErrorCode::PARAMETER_CODING)?;
        let [code, size, l0, l1, payload @ ..] = message.data else {
            return Err(ErrorCode::DATA_CODING);
        };
        if usize::from(u16::from_be_bytes([*l0, *l1])) != payload.len() {
            return Err(ErrorCode::DATA_CODING);
        }
        Ok(Userdata {
            param,
            code: ReturnCode(*code),
            size: *size,
            payload,
        })
    }
}

/// Which fragmented answer a follow-up asks the next part of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Listing {
    /// A system status list.
    Szl,
    /// A list of the blocks of one kind.
    BlocksOfType,
}

impl Listing {
    fn group(self) -> (Group, u8) {
        match self {
            Listing::Szl => (Group::CPU, subfunction::READ_SZL),
            Listing::BlocksOfType => (Group::BLOCK, subfunction::LIST_BLOCKS_OF_TYPE),
        }
    }
}

/// A user data request this module reads and writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UserdataRequest {
    /// Read the system status list `id`, extract `index`.
    ReadSzl {
        /// Which list.
        id: SzlId,
        /// Which part of it, for the lists that take one.
        index: u16,
    },
    /// How many blocks of each kind there are.
    ListBlocks,
    /// The blocks of one kind.
    ListBlocksOfType(BlockType),
    /// One block's information.
    BlockInfo(BlockFile),
    /// The next part of a fragmented answer, by the sequence it gave.
    Next(Listing, u8),
}

/// A user data request's data when it carries none: return code 0x0A,
/// no size, no length.
const NO_DATA: [u8; 4] = [ReturnCode::OBJECT_MISSING.0, 0, 0, 0];

impl UserdataRequest {
    fn param(&self) -> UserdataParam {
        let (group, subfunction, sequence, follow) = match self {
            UserdataRequest::ReadSzl { .. } => (Group::CPU, subfunction::READ_SZL, 0, None),
            UserdataRequest::ListBlocks => (Group::BLOCK, subfunction::LIST_BLOCKS, 0, None),
            UserdataRequest::ListBlocksOfType(_) => {
                (Group::BLOCK, subfunction::LIST_BLOCKS_OF_TYPE, 0, None)
            }
            UserdataRequest::BlockInfo(_) => (Group::BLOCK, subfunction::BLOCK_INFO, 0, None),
            UserdataRequest::Next(listing, sequence) => {
                let (group, subfunction) = listing.group();
                let follow = Follow {
                    unit: 0,
                    more: false,
                    error: ErrorCode::NONE,
                };
                (group, subfunction, *sequence, Some(follow))
            }
        };
        UserdataParam {
            direction: Direction::Request,
            group,
            subfunction,
            sequence,
            follow,
        }
    }

    fn payload_len(&self) -> usize {
        match self {
            UserdataRequest::ReadSzl { .. } => 4,
            UserdataRequest::ListBlocksOfType(_) => 2,
            UserdataRequest::BlockInfo(_) => BLOCK_FILE_LEN,
            UserdataRequest::ListBlocks | UserdataRequest::Next(..) => 0,
        }
    }

    /// Reads a user data request. A group or function this module does not
    /// read gives [`ErrorCode::NOT_IMPLEMENTED`]; data that does not fit
    /// the function, [`ErrorCode::DATA_CODING`].
    pub fn parse(userdata: &Userdata<'_>) -> Result<UserdataRequest, ErrorCode> {
        let p = &userdata.param;
        let listing = match (p.group, p.subfunction) {
            (Group::CPU, subfunction::READ_SZL) => Listing::Szl,
            (Group::BLOCK, subfunction::LIST_BLOCKS_OF_TYPE) => Listing::BlocksOfType,
            (Group::BLOCK, subfunction::LIST_BLOCKS) => return Ok(UserdataRequest::ListBlocks),
            (Group::BLOCK, subfunction::BLOCK_INFO) => {
                return match userdata.payload {
                    file if file.len() == BLOCK_FILE_LEN => {
                        BlockFile::parse(file).map(UserdataRequest::BlockInfo)
                    }
                    _ => Err(ErrorCode::DATA_CODING),
                };
            }
            _ => return Err(ErrorCode::NOT_IMPLEMENTED),
        };
        if p.follow.is_some() && p.sequence != 0 {
            return Ok(UserdataRequest::Next(listing, p.sequence));
        }
        match (listing, userdata.payload) {
            (Listing::Szl, [i0, i1, x0, x1]) => Ok(UserdataRequest::ReadSzl {
                id: SzlId(u16::from_be_bytes([*i0, *i1])),
                index: u16::from_be_bytes([*x0, *x1]),
            }),
            (Listing::BlocksOfType, [b'0', kind]) => BlockType::from_code(*kind)
                .map(UserdataRequest::ListBlocksOfType)
                .ok_or(ErrorCode::BLOCK_NAME_SYNTAX),
            _ => Err(ErrorCode::DATA_CODING),
        }
    }
}

impl Body for UserdataRequest {
    fn param_len(&self) -> usize {
        self.param().len()
    }
    fn data_len(&self) -> usize {
        USERDATA_DATA_HEADER + self.payload_len()
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        self.param().write(out);
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        let n = self.payload_len() as u16;
        if n == 0 {
            out.extend_from_slice(&NO_DATA);
            return;
        }
        out.extend_from_slice(&[ReturnCode::SUCCESS.0, DataSize::Octet.code()]);
        out.extend_from_slice(&n.to_be_bytes());
        match self {
            UserdataRequest::ReadSzl { id, index } => {
                out.extend_from_slice(&id.0.to_be_bytes());
                out.extend_from_slice(&index.to_be_bytes());
            }
            UserdataRequest::ListBlocksOfType(kind) => out.extend_from_slice(&[b'0', kind.code()]),
            UserdataRequest::BlockInfo(file) => file.write(out),
            UserdataRequest::ListBlocks | UserdataRequest::Next(..) => {}
        }
    }
}

/// What a good user data answer carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payload<'a> {
    /// Bytes: a list or a part of one, or what an answer read carries.
    Bytes(&'a [u8]),
    /// How many blocks of each kind.
    Counts(BlockCounts),
    /// A block's information.
    Info(BlockInfo),
}

impl<'a> Payload<'a> {
    /// The bytes [`write`](Self::write) appends.
    pub fn len(&self) -> usize {
        match self {
            Payload::Bytes(b) => b.len(),
            Payload::Counts(_) => BlockCounts::LEN,
            Payload::Info(_) => BlockInfo::LEN,
        }
    }

    /// Whether it is empty.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Appends it.
    pub fn write(&self, out: &mut Vec<u8>) {
        match self {
            Payload::Bytes(b) => out.extend_from_slice(b),
            Payload::Counts(counts) => counts.write(out),
            Payload::Info(info) => info.write(out),
        }
    }

    /// The bytes, as an answer read carries them.
    pub fn bytes(self) -> Option<&'a [u8]> {
        match self {
            Payload::Bytes(b) => Some(b),
            Payload::Counts(_) | Payload::Info(_) => None,
        }
    }
}

/// A user data answer: to write, as a server answers, and to read, as a
/// client does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UserdataReply<'a> {
    /// The group of the request.
    pub group: Group,
    /// Its function.
    pub subfunction: u8,
    /// The sequence that follow-ups name, or the request's.
    pub sequence: u8,
    /// The data unit reference.
    pub unit: u8,
    /// Whether more fragments follow.
    pub more: bool,
    /// The payload, or the error and the return code of a failure.
    pub result: Result<Payload<'a>, (ErrorCode, ReturnCode)>,
}

impl<'a> UserdataReply<'a> {
    /// The answer to `request` that fails with `error`.
    pub fn failure(request: &UserdataParam, error: ErrorCode) -> UserdataReply<'static> {
        UserdataReply {
            group: request.group,
            subfunction: request.subfunction,
            sequence: request.sequence,
            unit: 0,
            more: false,
            result: Err((error, ReturnCode::OBJECT_MISSING)),
        }
    }

    /// Reads the answer in `message`.
    pub fn parse(message: &Message<'a>) -> Result<UserdataReply<'a>, ErrorCode> {
        let userdata = Userdata::parse(message)?;
        let p = userdata.param;
        let follow = match (p.direction, p.follow) {
            (Direction::Response, Some(follow)) => follow,
            _ => return Err(ErrorCode::PARAMETER_CODING),
        };
        let result = if follow.error.is_error() || userdata.code != ReturnCode::SUCCESS {
            Err((follow.error, userdata.code))
        } else {
            Ok(Payload::Bytes(userdata.payload))
        };
        Ok(UserdataReply {
            group: p.group,
            subfunction: p.subfunction,
            sequence: p.sequence,
            unit: follow.unit,
            more: follow.more,
            result,
        })
    }

    fn param(&self) -> UserdataParam {
        UserdataParam {
            direction: Direction::Response,
            group: self.group,
            subfunction: self.subfunction,
            sequence: self.sequence,
            follow: Some(Follow {
                unit: self.unit,
                more: self.more,
                error: match self.result {
                    Ok(_) => ErrorCode::NONE,
                    Err((error, _)) => error,
                },
            }),
        }
    }
}

impl Body for UserdataReply<'_> {
    fn param_len(&self) -> usize {
        USERDATA_PARAM_FOLLOW
    }
    fn data_len(&self) -> usize {
        USERDATA_DATA_HEADER + self.result.map_or(0, |p| p.len())
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        self.param().write(out);
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        match self.result {
            Ok(payload) => {
                out.extend_from_slice(&[ReturnCode::SUCCESS.0, DataSize::Octet.code()]);
                out.extend_from_slice(&(payload.len() as u16).to_be_bytes());
                payload.write(out);
            }
            Err((_, code)) => out.extend_from_slice(&[code.0, 0, 0, 0]),
        }
    }
}

// ---------------------------------------------------------------------------
// The system status list
// ---------------------------------------------------------------------------

/// A system status list's id: the partial list in the low byte and the
/// extract in the high one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SzlId(pub u16);

impl SzlId {
    /// The ids of the lists the CPU has.
    pub const IDS: SzlId = SzlId(0x0000);
    /// Every module identification record.
    pub const MODULES: SzlId = SzlId(0x0011);
    /// The module identification record of one index.
    pub const MODULE: SzlId = SzlId(0x0111);
    /// Every component identification record.
    pub const COMPONENTS: SzlId = SzlId(0x001c);
    /// The component identification record of one index.
    pub const COMPONENT: SzlId = SzlId(0x011c);
    /// The protection levels, index 4.
    pub const PROTECTION: SzlId = SzlId(0x0232);
    /// The current mode and the last mode transition.
    pub const MODE: SzlId = SzlId(0x0424);
}

/// Pads `text` to `N` bytes with `pad`, cutting what does not fit.
fn padded<const N: usize>(text: &[u8], pad: u8) -> [u8; N] {
    let mut out = [pad; N];
    let n = text.len().min(N);
    out[..n].copy_from_slice(&text[..n]);
    out
}

/// A module identification record (SZL 0x0011): the order number and
/// version of the module, its hardware or its firmware.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModuleIdentification {
    /// What the record identifies: [`module::MODULE`],
    /// [`module::BASIC_HARDWARE`] or [`module::BASIC_FIRMWARE`].
    pub index: u16,
    /// The order number (MLFB), space padded.
    pub order_number: [u8; 20],
    /// The module type id.
    pub module_type: u16,
    /// The version as the record keeps it, `Ausbg` and `Ausbe`: for the
    /// firmware, `V` and the three parts of its version.
    pub version: [u8; 4],
}

/// The indexes of module identification records.
pub mod module {
    /// The module.
    pub const MODULE: u16 = 0x0001;
    /// Its basic hardware.
    pub const BASIC_HARDWARE: u16 = 0x0006;
    /// Its basic firmware.
    pub const BASIC_FIRMWARE: u16 = 0x0007;
}

impl ModuleIdentification {
    /// The bytes of one record.
    pub const LEN: usize = 28;

    /// A record with `order_number` padded with spaces.
    pub fn new(
        index: u16,
        order_number: &str,
        module_type: u16,
        version: [u8; 4],
    ) -> ModuleIdentification {
        ModuleIdentification {
            index,
            order_number: padded(order_number.as_bytes(), b' '),
            module_type,
            version,
        }
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.index.to_be_bytes());
        out.extend_from_slice(&self.order_number);
        out.extend_from_slice(&self.module_type.to_be_bytes());
        out.extend_from_slice(&self.version);
    }

    fn parse(b: &[u8]) -> Option<ModuleIdentification> {
        let b: &[u8; Self::LEN] = b.try_into().ok()?;
        Some(ModuleIdentification {
            index: u16::from_be_bytes([b[0], b[1]]),
            order_number: padded(&b[2..22], b' '),
            module_type: u16::from_be_bytes([b[22], b[23]]),
            version: [b[24], b[25], b[26], b[27]],
        })
    }
}

/// A component identification record (SZL 0x001C): a name, a serial
/// number, a copyright.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComponentIdentification {
    /// What the record holds: one of [`component`].
    pub index: u16,
    /// The text, zero padded.
    pub text: [u8; 32],
}

/// The indexes of component identification records.
pub mod component {
    /// The name of the automation system.
    pub const AUTOMATION_SYSTEM: u16 = 0x0001;
    /// The name of the module.
    pub const MODULE_NAME: u16 = 0x0002;
    /// The plant designation of the module.
    pub const PLANT_DESIGNATION: u16 = 0x0003;
    /// The copyright.
    pub const COPYRIGHT: u16 = 0x0004;
    /// The serial number of the module.
    pub const SERIAL_NUMBER: u16 = 0x0005;
    /// The module type name.
    pub const MODULE_TYPE_NAME: u16 = 0x0007;
    /// The serial number of the memory card.
    pub const MEMORY_CARD_SERIAL: u16 = 0x0008;
    /// The manufacturer and profile of a CPU module.
    pub const MANUFACTURER: u16 = 0x0009;
    /// The OEM id.
    pub const OEM: u16 = 0x000a;
    /// The location designation.
    pub const LOCATION: u16 = 0x000b;
}

impl ComponentIdentification {
    /// The bytes of one record.
    pub const LEN: usize = 34;

    /// A record of `text`, zero padded.
    pub fn new(index: u16, text: &str) -> ComponentIdentification {
        ComponentIdentification {
            index,
            text: padded(text.as_bytes(), 0),
        }
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.index.to_be_bytes());
        out.extend_from_slice(&self.text);
    }

    fn parse(b: &[u8]) -> Option<ComponentIdentification> {
        let b: &[u8; Self::LEN] = b.try_into().ok()?;
        Some(ComponentIdentification {
            index: u16::from_be_bytes([b[0], b[1]]),
            text: padded(&b[2..], 0),
        })
    }
}

/// A CPU operating mode, as the mode records code it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// Not known.
    Undefined,
    /// STOP while the operating system updates.
    StopUpdate,
    /// STOP for a memory reset.
    StopReset,
    /// STOP while it initializes itself.
    StopInit,
    /// STOP.
    Stop,
    /// STARTUP: a cold restart.
    StartupCold,
    /// STARTUP: a warm restart.
    StartupWarm,
    /// STARTUP: a hot restart.
    StartupHot,
    /// RUN.
    Run,
    /// HOLD.
    Hold,
    /// DEFECT.
    Defect,
}

impl Mode {
    /// The four bits a mode record codes it in.
    pub fn code(self) -> u8 {
        match self {
            Mode::Undefined => 0x0,
            Mode::StopUpdate => 0x1,
            Mode::StopReset => 0x2,
            Mode::StopInit => 0x3,
            Mode::Stop => 0x4,
            Mode::StartupCold => 0x5,
            Mode::StartupWarm => 0x6,
            Mode::StartupHot => 0x7,
            Mode::Run => 0x8,
            Mode::Hold => 0xa,
            Mode::Defect => 0xd,
        }
    }

    /// The mode with these four bits; codes no mode has are undefined.
    pub fn from_code(code: u8) -> Mode {
        match code & 0x0f {
            0x1 => Mode::StopUpdate,
            0x2 => Mode::StopReset,
            0x3 => Mode::StopInit,
            0x4 => Mode::Stop,
            0x5 => Mode::StartupCold,
            0x6 => Mode::StartupWarm,
            0x7 => Mode::StartupHot,
            0x8 => Mode::Run,
            0xa => Mode::Hold,
            0xd => Mode::Defect,
            _ => Mode::Undefined,
        }
    }
}

/// The record of SZL 0x0424: the mode the CPU is going to and came from,
/// the event of the transition and when it was.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModeStatus {
    /// The event id of the last mode transition.
    pub event: u16,
    /// The mode asked for: the current one, once reached.
    pub requested: Mode,
    /// The mode before it.
    pub previous: Mode,
    /// The startup information bytes, `anlinfo1` to `anlinfo4`.
    pub startup: [u8; 4],
    /// When the transition happened, as S7 date and time (BCD).
    pub time: [u8; 8],
}

impl ModeStatus {
    /// The bytes of the record.
    pub const LEN: usize = 20;

    /// The status of a CPU in `mode`, with nothing else known.
    pub fn of(mode: Mode) -> ModeStatus {
        ModeStatus {
            event: 0,
            requested: mode,
            previous: Mode::Undefined,
            startup: [0; 4],
            time: [0; 8],
        }
    }

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.event.to_be_bytes());
        out.push(0xff);
        out.push(self.previous.code() << 4 | self.requested.code());
        out.extend_from_slice(&[0; 4]);
        out.extend_from_slice(&self.startup);
        out.extend_from_slice(&self.time);
    }

    fn parse(b: &[u8]) -> Option<ModeStatus> {
        let b: &[u8; Self::LEN] = b.try_into().ok()?;
        Some(ModeStatus {
            event: u16::from_be_bytes([b[0], b[1]]),
            requested: Mode::from_code(b[3]),
            previous: Mode::from_code(b[3] >> 4),
            startup: [b[8], b[9], b[10], b[11]],
            time: [b[12], b[13], b[14], b[15], b[16], b[17], b[18], b[19]],
        })
    }
}

/// The protection record of SZL 0x0232 index 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Protection {
    /// The protection level the mode selector sets (`sch_schal`), 1 to 3.
    pub switch_level: u16,
    /// The protection level a password sets (`sch_par`), 0 for none.
    pub password_level: u16,
    /// The protection level in force (`sch_rel`).
    pub level: u16,
    /// The mode selector (`bart_sch`): 1 RUN, 2 RUN-P, 3 STOP, 4 MRES.
    pub mode_switch: u16,
    /// The startup switch (`anl_sch`): 1 CRST, 2 WRST.
    pub startup_switch: u16,
}

impl Default for Protection {
    /// No protection: level 1 by the selector and in force, no password.
    fn default() -> Protection {
        Protection {
            switch_level: 1,
            password_level: 0,
            level: 1,
            mode_switch: 0,
            startup_switch: 0,
        }
    }
}

impl Protection {
    /// The bytes of the record.
    pub const LEN: usize = 40;
    /// The index of the record.
    pub const INDEX: u16 = 0x0004;

    fn write(&self, out: &mut Vec<u8>) {
        for word in [
            Self::INDEX,
            self.switch_level,
            self.password_level,
            self.level,
            self.mode_switch,
            self.startup_switch,
        ] {
            out.extend_from_slice(&word.to_be_bytes());
        }
        out.extend_from_slice(&[0; Self::LEN - 12]);
    }

    fn parse(b: &[u8]) -> Option<Protection> {
        if b.len() != Self::LEN {
            return None;
        }
        let w = |i: usize| be16(b, 2 * i);
        Some(Protection {
            switch_level: w(1)?,
            password_level: w(2)?,
            level: w(3)?,
            mode_switch: w(4)?,
            startup_switch: w(5)?,
        })
    }
}

/// The records of one system status list, which the world supplies and
/// this module encodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Szl {
    /// The ids of the lists the CPU has (SZL 0x0000).
    Ids(Vec<SzlId>),
    /// Module identification records (SZL 0x0011, 0x0111).
    Modules(Vec<ModuleIdentification>),
    /// Component identification records (SZL 0x001C, 0x011C).
    Components(Vec<ComponentIdentification>),
    /// The mode record (SZL 0x0424).
    Mode(ModeStatus),
    /// The protection record (SZL 0x0232 index 4).
    Protection(Protection),
}

/// What comes before a list's records: its id, its index, the length of
/// each record and how many there are.
pub const SZL_HEADER: usize = 8;

impl Szl {
    /// The bytes of each record.
    pub fn record_len(&self) -> usize {
        match self {
            Szl::Ids(_) => 2,
            Szl::Modules(_) => ModuleIdentification::LEN,
            Szl::Components(_) => ComponentIdentification::LEN,
            Szl::Mode(_) => ModeStatus::LEN,
            Szl::Protection(_) => Protection::LEN,
        }
    }

    /// How many records.
    pub fn count(&self) -> usize {
        match self {
            Szl::Ids(ids) => ids.len(),
            Szl::Modules(records) => records.len(),
            Szl::Components(records) => records.len(),
            Szl::Mode(_) | Szl::Protection(_) => 1,
        }
    }

    /// The bytes the list takes with its header, or `None` when it has
    /// more records than a list can count.
    pub fn encoded_len(&self) -> Option<usize> {
        u16::try_from(self.count()).ok()?;
        Some(SZL_HEADER + self.record_len() * self.count())
    }

    /// Appends the list, its header first, answering `id` and `index`.
    /// Writes nothing when [`encoded_len`](Self::encoded_len) is `None`.
    pub fn write(&self, id: SzlId, index: u16, out: &mut Vec<u8>) {
        let Ok(count) = u16::try_from(self.count()) else {
            return;
        };
        out.extend_from_slice(&id.0.to_be_bytes());
        out.extend_from_slice(&index.to_be_bytes());
        out.extend_from_slice(&(self.record_len() as u16).to_be_bytes());
        out.extend_from_slice(&count.to_be_bytes());
        match self {
            Szl::Ids(ids) => ids
                .iter()
                .for_each(|id| out.extend_from_slice(&id.0.to_be_bytes())),
            Szl::Modules(records) => records.iter().for_each(|r| r.write(out)),
            Szl::Components(records) => records.iter().for_each(|r| r.write(out)),
            Szl::Mode(status) => status.write(out),
            Szl::Protection(protection) => protection.write(out),
        }
    }
}

/// A system status list as it reads: its header, and its records as bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SzlList<'a> {
    /// The id answered.
    pub id: SzlId,
    /// The index answered.
    pub index: u16,
    /// The bytes of each record.
    pub record_len: u16,
    /// How many records.
    pub count: u16,
    /// The records.
    pub records: &'a [u8],
}

impl<'a> SzlList<'a> {
    /// Reads a list, all of `b`: the payloads of a list's fragments, joined.
    pub fn parse(b: &'a [u8]) -> Option<SzlList<'a>> {
        let records = b.get(SZL_HEADER..)?;
        let list = SzlList {
            id: SzlId(be16(b, 0)?),
            index: be16(b, 2)?,
            record_len: be16(b, 4)?,
            count: be16(b, 6)?,
            records,
        };
        (usize::from(list.record_len) * usize::from(list.count) == records.len()).then_some(list)
    }

    /// The records as `T`, each read by `read`.
    fn each<T>(&self, len: usize, read: fn(&[u8]) -> Option<T>) -> Option<Vec<T>> {
        if usize::from(self.record_len) != len {
            return None;
        }
        self.records.chunks_exact(len).map(read).collect()
    }

    /// The records, read as the kind of list `id` names.
    pub fn records(&self) -> Option<Szl> {
        match self.id.0 & 0x00ff {
            0x00 => self.each(2, |b| be16(b, 0).map(SzlId)).map(Szl::Ids),
            0x11 => self
                .each(ModuleIdentification::LEN, ModuleIdentification::parse)
                .map(Szl::Modules),
            0x1c => self
                .each(ComponentIdentification::LEN, ComponentIdentification::parse)
                .map(Szl::Components),
            0x24 => match self.each(ModeStatus::LEN, ModeStatus::parse)?.as_slice() {
                [status] => Some(Szl::Mode(*status)),
                _ => None,
            },
            0x32 => match self.each(Protection::LEN, Protection::parse)?.as_slice() {
                [protection] => Some(Szl::Protection(*protection)),
                _ => None,
            },
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Block lists and block information
// ---------------------------------------------------------------------------

/// The language a block is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Language(pub u8);

impl Language {
    /// Statement list (AWL, STL).
    pub const STL: Language = Language(0x01);
    /// Ladder (KOP, LAD).
    pub const LAD: Language = Language(0x02);
    /// Function block diagram (FUP, FBD).
    pub const FBD: Language = Language(0x03);
    /// Structured control language.
    pub const SCL: Language = Language(0x04);
    /// A data block.
    pub const DB: Language = Language(0x05);
    /// S7-GRAPH.
    pub const GRAPH: Language = Language(0x06);
    /// A system data block.
    pub const SDB: Language = Language(0x07);
}

/// How many blocks of each kind the PLC holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BlockCounts {
    counts: [u16; 7],
}

impl BlockCounts {
    /// The bytes of the list.
    pub const LEN: usize = 28;

    fn slot(kind: BlockType) -> usize {
        BlockType::ALL
            .iter()
            .position(|k| *k == kind)
            .unwrap_or_default()
    }

    /// How many blocks of `kind`.
    pub fn get(&self, kind: BlockType) -> u16 {
        self.counts[Self::slot(kind)]
    }

    /// Says there are `count` blocks of `kind`.
    pub fn set(&mut self, kind: BlockType, count: u16) {
        self.counts[Self::slot(kind)] = count;
    }

    /// Appends the list.
    pub fn write(&self, out: &mut Vec<u8>) {
        for (kind, count) in BlockType::ALL.iter().zip(self.counts) {
            out.extend_from_slice(&[b'0', kind.code()]);
            out.extend_from_slice(&count.to_be_bytes());
        }
    }

    /// Reads a list: entries of `0`, a kind and a count, in any order.
    pub fn parse(b: &[u8]) -> Option<BlockCounts> {
        let (entries, []) = b.as_chunks::<4>() else {
            return None;
        };
        let mut counts = BlockCounts::default();
        for entry in entries {
            let [b'0', kind, c0, c1] = entry else {
                return None;
            };
            counts.set(BlockType::from_code(*kind)?, u16::from_be_bytes([*c0, *c1]));
        }
        Some(counts)
    }
}

/// One block in a list of the blocks of a kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockEntry {
    /// The block's number.
    pub number: u16,
    /// Its flags.
    pub flags: u8,
    /// Its language.
    pub language: Language,
}

impl BlockEntry {
    /// The bytes of one entry.
    pub const LEN: usize = 4;

    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.number.to_be_bytes());
        out.extend_from_slice(&[self.flags, self.language.0]);
    }

    /// Reads the entries of a list, all of `b`: the payloads of its
    /// fragments, joined.
    pub fn parse_all(b: &[u8]) -> Option<Vec<BlockEntry>> {
        let (entries, []) = b.as_chunks::<{ Self::LEN }>() else {
            return None;
        };
        Some(
            entries
                .iter()
                .map(|e| BlockEntry {
                    number: u16::from_be_bytes([e[0], e[1]]),
                    flags: e[2],
                    language: Language(e[3]),
                })
                .collect(),
        )
    }
}

/// When a block was changed: milliseconds since midnight and days since
/// 1 January 1984.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Timestamp {
    /// Milliseconds since midnight.
    pub ms: u32,
    /// Days since 1 January 1984.
    pub days: u16,
}

/// A block's information, as the block info function answers it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockInfo {
    /// The block.
    pub block: Block,
    /// The language it is written in.
    pub language: Language,
    /// Its flags.
    pub flags: u8,
    /// The bytes it takes in load memory.
    pub load_len: u32,
    /// Its know-how protection.
    pub security: u32,
    /// When its code was last changed.
    pub code_time: Timestamp,
    /// When its interface was last changed.
    pub interface_time: Timestamp,
    /// The length of its segment table.
    pub sbb_len: u16,
    /// The length of its additional data.
    pub add_len: u16,
    /// The length of its local data.
    pub local_data_len: u16,
    /// The length of its MC7 code.
    pub mc7_len: u16,
    /// Its author.
    pub author: [u8; 8],
    /// Its family.
    pub family: [u8; 8],
    /// Its name.
    pub name: [u8; 8],
    /// Its version.
    pub version: u8,
    /// Its checksum.
    pub checksum: u16,
}

impl BlockInfo {
    /// The bytes of a block's information.
    pub const LEN: usize = 78;
    /// The length a block's information says it has after its first four
    /// bytes.
    const INFO_LEN: u16 = 0x004a;

    /// A block of `block` with `mc7_len` bytes of code and nothing else
    /// known.
    pub fn new(block: Block, language: Language, mc7_len: u16) -> BlockInfo {
        BlockInfo {
            block,
            language,
            flags: 0x01,
            load_len: u32::from(mc7_len),
            security: 0,
            code_time: Timestamp::default(),
            interface_time: Timestamp::default(),
            sbb_len: 0,
            add_len: 0,
            local_data_len: 0,
            mc7_len,
            author: [0; 8],
            family: [0; 8],
            name: [0; 8],
            version: 0,
            checksum: 0,
        }
    }

    /// Appends the information.
    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&[b'0', self.block.kind.code()]);
        out.extend_from_slice(&Self::INFO_LEN.to_be_bytes());
        out.extend_from_slice(&[0x22, 0x00, b'p', b'p', 0x01, self.flags]);
        out.extend_from_slice(&[self.language.0, self.block.kind.subblock()]);
        out.extend_from_slice(&self.block.number.to_be_bytes());
        out.extend_from_slice(&self.load_len.to_be_bytes());
        out.extend_from_slice(&self.security.to_be_bytes());
        for time in [self.code_time, self.interface_time] {
            out.extend_from_slice(&time.ms.to_be_bytes());
            out.extend_from_slice(&time.days.to_be_bytes());
        }
        for len in [
            self.sbb_len,
            self.add_len,
            self.local_data_len,
            self.mc7_len,
        ] {
            out.extend_from_slice(&len.to_be_bytes());
        }
        out.extend_from_slice(&self.author);
        out.extend_from_slice(&self.family);
        out.extend_from_slice(&self.name);
        out.extend_from_slice(&[self.version, 0]);
        out.extend_from_slice(&self.checksum.to_be_bytes());
        out.extend_from_slice(&[0; 8]);
    }

    /// Reads a block's information, all of `b`.
    pub fn parse(b: &[u8]) -> Option<BlockInfo> {
        let b: &[u8; Self::LEN] = b.try_into().ok()?;
        let kind = BlockType::from_code(b[1])?;
        let w = |at: usize| u16::from_be_bytes([b[at], b[at + 1]]);
        let d = |at: usize| u32::from_be_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]);
        Some(BlockInfo {
            block: Block {
                kind,
                number: w(12),
            },
            language: Language(b[10]),
            flags: b[9],
            load_len: d(14),
            security: d(18),
            code_time: Timestamp {
                ms: d(22),
                days: w(26),
            },
            interface_time: Timestamp {
                ms: d(28),
                days: w(32),
            },
            sbb_len: w(34),
            add_len: w(36),
            local_data_len: w(38),
            mc7_len: w(40),
            author: padded(&b[42..50], 0),
            family: padded(&b[50..58], 0),
            name: padded(&b[58..66], 0),
            version: b[66],
            checksum: w(68),
        })
    }
}

// ---------------------------------------------------------------------------
// The world's PLC
// ---------------------------------------------------------------------------

/// What a module says about itself in the system status list: its
/// module and component identification records.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Identity {
    /// The module identification records, SZL 0x0011.
    pub modules: Vec<ModuleIdentification>,
    /// The component identification records, SZL 0x001C.
    pub components: Vec<ComponentIdentification>,
}

/// The PLC behind a [`Server`]: world code that holds the memory, the
/// program and the run state. The server reads the wire and calls these
/// with typed values; the world never sees bytes it must decode.
///
/// Only [`read`](Self::read) and [`write`](Self::write) are required. The
/// defaults answer as a CPU with no blocks and no identity: the system
/// status list from [`identity`](Self::identity), [`mode`](Self::mode)
/// and [`protection`](Self::protection) ([`standard_szl`]), no blocks, and
/// "not implemented" for control and stop.
pub trait Plc {
    /// Reads `item` into `out`, which holds exactly
    /// [`Item::data_len`] bytes, or says why not: an area too short is
    /// [`ReturnCode::INVALID_ADDRESS`], a data block not there
    /// [`ReturnCode::OBJECT_MISSING`]. The item has passed
    /// [`Item::check`].
    fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode>;

    /// Writes `data`, exactly [`Item::data_len`] bytes, to `item`, or says
    /// why not. The item has passed [`Item::check`].
    fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), ReturnCode>;

    /// The records of system status list `id`, extract `index`, or the
    /// error that answers it ([`ErrorCode::SZL_UNAVAILABLE`] for one the
    /// CPU does not have).
    fn szl(&mut self, id: SzlId, index: u16) -> Result<Szl, ErrorCode> {
        standard_szl(&*self, id, index)
    }

    /// The module and component identification records.
    fn identity(&self) -> Identity {
        Identity::default()
    }

    /// The operating mode.
    fn mode(&self) -> ModeStatus {
        ModeStatus::of(Mode::Run)
    }

    /// The protection levels.
    fn protection(&self) -> Protection {
        Protection::default()
    }

    /// How many blocks of each kind there are.
    fn block_counts(&self) -> BlockCounts {
        BlockCounts::default()
    }

    /// The blocks of `kind`.
    fn blocks(&self, _kind: BlockType) -> Vec<BlockEntry> {
        Vec::new()
    }

    /// One block's information.
    fn block_info(&self, _block: Block) -> Result<BlockInfo, ErrorCode> {
        Err(ErrorCode::BLOCK_NOT_FOUND)
    }

    /// How many bytes a block's upload sends.
    fn block_len(&mut self, _block: Block) -> Result<usize, ErrorCode> {
        Err(ErrorCode::BLOCK_NOT_FOUND)
    }

    /// Copies a block's bytes from `offset` into `out`, which ends no
    /// later than [`block_len`](Self::block_len) says the block does.
    fn upload(&mut self, _block: Block, _offset: usize, _out: &mut [u8]) -> Result<(), ErrorCode> {
        Err(ErrorCode::BLOCK_NOT_FOUND)
    }

    /// A block downloaded into `file`'s memory.
    fn download(&mut self, _file: BlockFile, _bytes: &[u8]) -> Result<(), ErrorCode> {
        Err(ErrorCode::NOT_IMPLEMENTED)
    }

    /// Runs a program invocation service.
    fn control(&mut self, _service: &Control<'_>) -> Result<(), ErrorCode> {
        Err(ErrorCode::NOT_IMPLEMENTED)
    }

    /// Stops the CPU.
    fn stop(&mut self) -> Result<(), ErrorCode> {
        Err(ErrorCode::NOT_IMPLEMENTED)
    }
}

/// The lists [`standard_szl`] answers.
const STANDARD_IDS: [SzlId; 7] = [
    SzlId::IDS,
    SzlId::MODULES,
    SzlId::MODULE,
    SzlId::COMPONENTS,
    SzlId::COMPONENT,
    SzlId::PROTECTION,
    SzlId::MODE,
];

/// The system status lists every CPU has, from what `plc` says of itself:
/// the ids (0x0000), module identification (0x0011 all, 0x0111 one index),
/// component identification (0x001C all, 0x011C one index), the
/// protection record (0x0232 index 4) and the mode record (0x0424). Any
/// other list, or an index no record has, is
/// [`ErrorCode::SZL_UNAVAILABLE`].
pub fn standard_szl<P: Plc + ?Sized>(plc: &P, id: SzlId, index: u16) -> Result<Szl, ErrorCode> {
    let missing = ErrorCode::SZL_UNAVAILABLE;
    match id {
        SzlId::IDS => Ok(Szl::Ids(STANDARD_IDS.to_vec())),
        SzlId::MODULES => Ok(Szl::Modules(plc.identity().modules)),
        SzlId::MODULE => {
            let mut records = plc.identity().modules;
            records.retain(|r| r.index == index);
            if records.is_empty() {
                return Err(missing);
            }
            Ok(Szl::Modules(records))
        }
        SzlId::COMPONENTS => Ok(Szl::Components(plc.identity().components)),
        SzlId::COMPONENT => {
            let mut records = plc.identity().components;
            records.retain(|r| r.index == index);
            if records.is_empty() {
                return Err(missing);
            }
            Ok(Szl::Components(records))
        }
        SzlId::PROTECTION if index == Protection::INDEX => Ok(Szl::Protection(plc.protection())),
        SzlId::MODE => Ok(Szl::Mode(plc.mode())),
        _ => Err(missing),
    }
}

// ---------------------------------------------------------------------------
// The transport layer: TPKT and COTP class 0
// ---------------------------------------------------------------------------

/// A transport selector, up to 255 bytes, as a COTP connection request
/// carries it. S7 uses two: the connection type (1 PG, 2 OP, 3 S7 basic)
/// and the rack and slot, `rack * 32 + slot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tsap {
    len: u8,
    bytes: [u8; cotp::MAX_PARAMETER],
}

impl Tsap {
    /// The selector `bytes`, or `None` if they are longer than a
    /// parameter holds.
    pub fn new(bytes: &[u8]) -> Option<Tsap> {
        let len = u8::try_from(bytes.len()).ok()?;
        let mut out = [0; cotp::MAX_PARAMETER];
        out[..bytes.len()].copy_from_slice(bytes);
        Some(Tsap { len, bytes: out })
    }

    /// Its bytes.
    pub fn as_slice(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

/// A connection request, as [`Transport`] hands it up to be accepted or
/// refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnectRequest {
    /// The caller's selector.
    pub calling: Tsap,
    /// The selector called: in S7, the rack and slot.
    pub called: Tsap,
    /// The TPDU size the connection will have if accepted.
    pub tpdu_size: usize,
}

/// What [`Transport`] hands up.
// A connection request comes once a connection and holds its selectors
// inline, so it allocates nothing.
#[allow(clippy::large_enum_variant)]
#[derive(Audit, Debug)]
pub enum TransportEvent {
    /// A connection request: answer it with [`TransportCommand::Accept`] or
    /// [`TransportCommand::Refuse`]. Nothing more is read until then.
    Connect(#[audit(skip)] ConnectRequest),
    /// One whole message, put back together from its data TPDUs, in
    /// storage charged to the connection's budget.
    Message(ChargedBytes),
}

/// What [`Transport`] takes from above.
#[derive(Audit, Debug)]
pub enum TransportCommand {
    /// Accept the connection request with a connection confirm.
    Accept,
    /// Refuse it with a disconnect request giving this reason, then close.
    Refuse(u8),
    /// Send one message in data TPDUs.
    Message(ChargedBytes),
    /// Refuse messages longer than this from now on: the PDU length.
    Limit(usize),
}

/// The port [`Transport`] offers.
pub type TransportPort = Messages<TransportEvent, TransportCommand>;

/// The transport's settings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransportSettings {
    /// The largest TPDU size accepted, from 128 to 2048 bytes, the class 0
    /// range. A connection gets the largest power of two no more than this
    /// and no more than the request asks.
    pub tpdu_size: usize,
    /// The reference the connection confirm gives the connection.
    pub reference: u16,
    /// The longest message taken before the upper layer sets a limit.
    pub message_limit: usize,
}

impl Default for TransportSettings {
    fn default() -> TransportSettings {
        TransportSettings {
            tpdu_size: cotp::MAX_CLASS0_TPDU_SIZE,
            reference: 1,
            message_limit: usize::from(Settings::default().most.pdu),
        }
    }
}

/// Where the COTP connection is.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    /// Waiting for a connection request.
    Listening,
    /// A request went up; nothing is read until it is answered.
    Offered { peer: u16, tpdu: usize },
    /// Connected.
    Open { peer: u16, tpdu: usize },
    /// Closed: nothing more is read or sent but what is queued.
    Closed,
}

/// The bytes of a TPKT header and a class 0 data TPDU's header.
const DT_OVERHEAD: usize = tpkt::HEADER_LEN + 3;

/// The most a connection request's parse may allocate: a copy of the
/// TPDU's bytes, and the list of its parameters, each one as large as
/// a parameter is, at most one a two bytes of header, doubled once for
/// the list's growth.
fn control_parse_bound(len: usize) -> usize {
    len + 2 * (cotp::MAX_HEADER / 2) * size_of::<cotp::Parameter>()
}

/// The COTP class 0 connection of RFC 1006 and X.224 on a byte stream:
/// TPKT packets in, the connection request handed up, whole messages up
/// and down.
///
/// A malformed TPKT stream, an oversize TPDU or message, a TPDU out of
/// place, or a disconnect request closes the connection: in class 0 a
/// connection is released by closing TCP. A TPDU that does not read is
/// answered with the error TPDU first. Before the connection is offered
/// up, a request that does not allow class 0 is refused.
///
/// Its input, each message as it is put back together, and each answer
/// it writes are charged to the connection's budget before they are
/// allocated. With no room it reads nothing more, and waits.
#[derive(Audit)]
pub struct Transport {
    #[audit(skip)]
    settings: TransportSettings,
    input: Buffer<ChargedBytes>,
    /// Whether the input has moved to the connection's budget.
    bound: bool,
    phase: Phase,
    message: Option<ChargedBytes>,
    limit: usize,
    up: Option<MessageEvent<TransportEvent>>,
    out: Option<Chunk>,
    /// The connection closes once `out` is written.
    closing: bool,
    end_sent: bool,
    /// The peer ended its direction.
    input_ended: bool,
    ended_sent: bool,
}

impl Transport {
    /// A transport waiting for a connection request.
    pub fn new(settings: TransportSettings) -> Transport {
        let unbound = ChargedBytes::new(&Budget::new(0));
        Transport {
            settings,
            input: Buffer::in_storage(tpkt::MAX_PACKET, unbound),
            bound: false,
            phase: Phase::Listening,
            message: None,
            limit: settings.message_limit,
            up: None,
            out: None,
            closing: false,
            end_sent: false,
            input_ended: false,
            ended_sent: false,
        }
    }

    /// The TPDU size of the connection, once it is open.
    pub fn tpdu_size(&self) -> Option<usize> {
        match self.phase {
            Phase::Open { tpdu, .. } => Some(tpdu),
            _ => None,
        }
    }

    fn bind(&mut self, budget: &Budget) -> bool {
        if !self.bound {
            self.bound = self.input.storage_mut().transfer(budget);
        }
        self.bound
    }

    /// Closes the connection: what is queued goes out, then the stream
    /// ends, and the layer above hears that input is over.
    fn close(&mut self) {
        self.phase = Phase::Closed;
        self.closing = true;
        self.message = None;
    }

    /// Writes `tpdu` in a TPKT packet as the next output, charged first.
    /// `false`, changing nothing, when the budget has no room.
    fn send_tpdu(&mut self, budget: &Budget, tpdu: &cotp::Tpdu) -> bool {
        let Ok(bytes) = cotp::over_tpkt::from_tpdu(tpdu) else {
            return true;
        };
        let len = tpkt::HEADER_LEN + bytes.payload.len();
        let Some(mut out) = ChargedBytes::with_capacity(budget, len) else {
            return false;
        };
        let written = out.fill(|v| bytes.write(v));
        if written.is_ok() {
            self.out = Some(Chunk::from(out));
        }
        true
    }

    /// Reads what the input holds while nothing waits to go up or out.
    /// Returns whether anything changed.
    fn pump(&mut self, budget: &Budget) -> bool {
        let mut moved = false;
        while self.up.is_none() && self.out.is_none() {
            if matches!(self.phase, Phase::Offered { .. } | Phase::Closed) {
                break;
            }
            let limit = match self.phase {
                Phase::Open { tpdu, .. } => tpdu + tpkt::HEADER_LEN,
                _ => tpkt::MAX_PACKET,
            };
            let header = match tpkt::Header::parse(self.input.unread(), limit) {
                Ok(Some(header)) => header,
                Ok(None) => break,
                Err(_) => {
                    // No reader can find the next packet.
                    self.close();
                    moved = true;
                    break;
                }
            };
            let len = usize::from(header.length);
            if self.input.len() < len {
                break;
            }
            match self.packet(budget, len) {
                Step::Took => {
                    self.input.consume(len);
                    moved = true;
                }
                Step::Wait => break,
            }
        }
        if self.up.is_none() && !self.ended_sent && self.input_over() {
            self.up = Some(MessageEvent::Ended);
            self.ended_sent = true;
            moved = true;
        }
        moved
    }

    /// Whether no more input will be read.
    fn input_over(&self) -> bool {
        self.phase == Phase::Closed
            || (self.input_ended && self.input.is_empty() && self.up.is_none())
    }

    /// Handles the packet of `len` bytes at the start of the input.
    fn packet(&mut self, budget: &Budget, len: usize) -> Step {
        let tpdu = self
            .input
            .unread()
            .get(tpkt::HEADER_LEN..len)
            .unwrap_or_default();
        // A class 0 data TPDU: its header is the length indicator 2, the
        // code and the EOT bit with the TPDU number.
        if let [2, cotp::code::DATA, flags, ..] = tpdu {
            let (eot, tpdu_len) = (flags & cotp::code::EOT != 0, tpdu.len());
            let Phase::Open { tpdu: size, .. } = self.phase else {
                self.close();
                return Step::Took;
            };
            if tpdu_len > size {
                self.close();
                return Step::Took;
            }
            let data = self
                .input
                .unread()
                .get(tpkt::HEADER_LEN + 3..len)
                .unwrap_or_default();
            return match reassemble(&mut self.message, budget, data, eot, self.limit) {
                Segment::Pending => Step::Took,
                Segment::Whole(message) => {
                    self.up = Some(MessageEvent::Message(TransportEvent::Message(message)));
                    Step::Took
                }
                Segment::Wait => Step::Wait,
                Segment::TooLong => {
                    self.close();
                    Step::Took
                }
            };
        }
        // Any other TPDU is parsed whole, with what parsing allocates
        // charged first.
        let Some(_parse) = budget.charge(control_parse_bound(tpdu.len())) else {
            return Step::Wait;
        };
        let peer = match self.phase {
            Phase::Open { peer, .. } | Phase::Offered { peer, .. } => peer,
            _ => 0,
        };
        match cotp::Tpdu::parse(tpdu) {
            Ok(cotp::Tpdu::ConnectionRequest(request)) if self.phase == Phase::Listening => {
                self.offer(budget, &request)
            }
            Ok(_) => {
                // A disconnect, an error, a confirm or a second request:
                // the connection is over.
                self.close();
                Step::Took
            }
            Err(error) => {
                let reply = cotp::Tpdu::Error(cotp::ErrorTpdu::rejecting(peer, tpdu, &error));
                if !self.send_tpdu(budget, &reply) {
                    return Step::Wait;
                }
                self.close();
                Step::Took
            }
        }
    }

    /// Offers `request` up, or refuses one class 0 cannot answer.
    fn offer(&mut self, budget: &Budget, request: &cotp::Connect) -> Step {
        let Some(confirm) = request.confirm(self.settings.reference) else {
            let refusal =
                cotp::Tpdu::DisconnectRequest(request.refuse(cotp::reason::NOT_SPECIFIED));
            if !self.send_tpdu(budget, &refusal) {
                return Step::Wait;
            }
            self.close();
            return Step::Took;
        };
        let asked = request.tpdu_size().unwrap_or(cotp::DEFAULT_TPDU_SIZE);
        let confirm = confirm.with_tpdu_size(asked.min(self.settings.tpdu_size));
        let tpdu = confirm.tpdu_size().unwrap_or(cotp::ISO_DEFAULT_TPDU_SIZE);
        let tsap = |t: Option<&[u8]>| Tsap::new(t.unwrap_or_default());
        let (Some(calling), Some(called)) =
            (tsap(request.calling_tsap()), tsap(request.called_tsap()))
        else {
            self.close();
            return Step::Took;
        };
        self.phase = Phase::Offered {
            peer: request.src_ref,
            tpdu,
        };
        self.up = Some(MessageEvent::Message(TransportEvent::Connect(
            ConnectRequest {
                calling,
                called,
                tpdu_size: tpdu,
            },
        )));
        Step::Took
    }

    /// The data TPDUs that carry `message` on a connection of `tpdu`
    /// bytes, each in its TPKT packet, in storage charged first.
    fn segments(budget: &Budget, message: &[u8], tpdu: usize) -> Option<ChargedBytes> {
        let room = tpdu - 3;
        let count = message.len().div_ceil(room).max(1);
        let mut out = ChargedBytes::with_capacity(budget, message.len() + count * DT_OVERHEAD)?;
        let written = out.fill(|v| {
            let mut pieces = message.chunks(room).peekable();
            if pieces.peek().is_none() {
                write_segment(v, &[], true);
            }
            while let Some(piece) = pieces.next() {
                write_segment(v, piece, pieces.peek().is_none());
            }
            Ok::<(), Infallible>(())
        });
        written.ok().map(|()| out)
    }
}

/// Appends one data TPDU in its TPKT packet.
fn write_segment(out: &mut Vec<u8>, piece: &[u8], last: bool) {
    let len = (DT_OVERHEAD + piece.len()) as u16;
    out.extend_from_slice(&[tpkt::VERSION, 0]);
    out.extend_from_slice(&len.to_be_bytes());
    let eot = if last { cotp::code::EOT } else { 0 };
    out.extend_from_slice(&[2, cotp::code::DATA, eot]);
    out.extend_from_slice(piece);
}

/// What a data TPDU did to the message being put back together.
#[derive(Debug)]
enum Segment {
    /// More segments are to come.
    Pending,
    /// It was the last: the whole message.
    Whole(ChargedBytes),
    /// The budget has no room for the message; nothing changed.
    Wait,
    /// The message would pass the limit.
    TooLong,
}

/// Takes a data TPDU's bytes, `data`, into `message`. The first segment
/// charges the message's room before it allocates it: exactly its own
/// bytes when it is also the last, or the whole `limit` when more come, so
/// later segments are copied into room already paid for and the message
/// never moves.
fn reassemble(
    message: &mut Option<ChargedBytes>,
    budget: &Budget,
    data: &[u8],
    eot: bool,
    limit: usize,
) -> Segment {
    let held = message.as_ref().map_or(0, |m| m.len());
    if held + data.len() > limit {
        return Segment::TooLong;
    }
    if message.is_none() {
        let room = if eot { data.len() } else { limit };
        let Some(fresh) = ChargedBytes::with_capacity(budget, room) else {
            return Segment::Wait;
        };
        *message = Some(fresh);
    }
    let Some(held) = message else {
        return Segment::Wait;
    };
    if held.extend_within(data).is_err() {
        return Segment::TooLong;
    }
    match message.take() {
        Some(whole) if eot => Segment::Whole(whole),
        other => {
            *message = other;
            Segment::Pending
        }
    }
}

/// What became of a packet.
enum Step {
    /// It was handled and can be dropped.
    Took,
    /// It waits for memory and stays in the input.
    Wait,
}

impl Layer for Transport {
    type Lower = ByteStream;
    type Upper = TransportPort;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        match event {
            StreamEvent::Written(_) => Ok(Admit::Taken),
            event if self.phase == Phase::Closed || self.input_ended => Ok(Admit::Closed(event)),
            StreamEvent::Data(mut chunk) => {
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                if !self.bind(env.budget()) {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                let n = self.input.push(&chunk);
                self.pump(env.budget());
                if n == 0 {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                chunk.advance(n);
                Ok(if chunk.is_empty() {
                    Admit::Taken
                } else {
                    Admit::Partial(StreamEvent::Data(chunk))
                })
            }
            StreamEvent::Ended => {
                self.input_ended = true;
                self.pump(env.budget());
                Ok(Admit::Taken)
            }
            StreamEvent::Reset => {
                // A reset connection takes nothing more and sends nothing.
                self.close();
                self.out = None;
                self.end_sent = true;
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Infallible>,
        command: MessageCommand<TransportCommand>,
    ) -> Result<Admit<MessageCommand<TransportCommand>>, Infallible> {
        if self.closing {
            return Ok(Admit::Closed(command));
        }
        let budget = env.budget().clone();
        match command {
            MessageCommand::Send(TransportCommand::Limit(limit)) => {
                self.limit = limit;
                Ok(Admit::Taken)
            }
            MessageCommand::Send(command) if self.out.is_some() => {
                Ok(Admit::Blocked(MessageCommand::Send(command)))
            }
            MessageCommand::Send(TransportCommand::Accept) => {
                let Phase::Offered { peer, tpdu } = self.phase else {
                    return Ok(Admit::Taken);
                };
                let confirm = cotp::Connect {
                    dst_ref: peer,
                    src_ref: self.settings.reference,
                    ..cotp::Connect::default()
                }
                .with_tpdu_size(tpdu);
                if !self.send_tpdu(&budget, &cotp::Tpdu::ConnectionConfirm(confirm)) {
                    return Ok(Admit::Blocked(MessageCommand::Send(
                        TransportCommand::Accept,
                    )));
                }
                self.phase = Phase::Open { peer, tpdu };
                self.input.set_limit(tpdu + tpkt::HEADER_LEN);
                self.pump(&budget);
                Ok(Admit::Taken)
            }
            MessageCommand::Send(TransportCommand::Refuse(reason)) => {
                let Phase::Offered { peer, .. } = self.phase else {
                    return Ok(Admit::Taken);
                };
                let refusal = cotp::Disconnect {
                    dst_ref: peer,
                    src_ref: 0,
                    reason,
                    ..cotp::Disconnect::default()
                };
                if !self.send_tpdu(&budget, &cotp::Tpdu::DisconnectRequest(refusal)) {
                    return Ok(Admit::Blocked(MessageCommand::Send(
                        TransportCommand::Refuse(reason),
                    )));
                }
                self.close();
                Ok(Admit::Taken)
            }
            MessageCommand::Send(TransportCommand::Message(message)) => {
                let Phase::Open { tpdu, .. } = self.phase else {
                    return Ok(Admit::Closed(MessageCommand::Send(
                        TransportCommand::Message(message),
                    )));
                };
                let Some(out) = Transport::segments(&budget, &message, tpdu) else {
                    return Ok(Admit::Blocked(MessageCommand::Send(
                        TransportCommand::Message(message),
                    )));
                };
                drop(message);
                self.out = Some(Chunk::from(out));
                Ok(Admit::Taken)
            }
            MessageCommand::End => {
                self.close();
                Ok(Admit::Taken)
            }
        }
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        if !self.bind(env.budget()) {
            return Ok(false);
        }
        // Packets read from the input, or the end of it.
        let pumped = self.pump(env.budget());
        if pumped {
            env.took_input();
        }
        Ok(pumped)
    }

    fn take_command(&mut self, env: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
        if let Some(chunk) = self.out.take() {
            self.pump(env.budget());
            return Some(StreamCommand::Write(chunk));
        }
        if self.closing && !self.end_sent {
            self.end_sent = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<MessageEvent<TransportEvent>> {
        self.up.take()
    }
}

// ---------------------------------------------------------------------------
// The server layer
// ---------------------------------------------------------------------------

/// A rack and slot: which CPU a connection request may call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Station {
    /// The rack, 0 to 7.
    pub rack: u8,
    /// The slot, 0 to 31.
    pub slot: u8,
}

impl Station {
    /// Whether `called` names this station: two bytes, a connection type
    /// and `rack * 32 + slot`.
    pub fn called_by(&self, called: &[u8]) -> bool {
        matches!(called, [_, rs] if *rs == (self.rack << 5 | (self.slot & 0x1f)))
    }
}

/// A server's settings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// The most the server allows in setup communication: the PDU length
    /// and the jobs outstanding each way.
    pub most: Setup,
    /// The station connection requests must call, or `None` to accept any
    /// selector.
    pub station: Option<Station>,
}

impl Default for Settings {
    fn default() -> Settings {
        Settings {
            most: Setup {
                amq_calling: 8,
                amq_called: 8,
                pdu: 960,
            },
            station: None,
        }
    }
}

/// Why a [`Server`] gave up on its connection.
#[derive(Debug)]
pub enum ServerError {
    /// An answer took more bytes than it was given: a bug in this module.
    Encoding,
}

fictionet::error_display!(ServerError, f, {
    ServerError::Encoding => f.write_str("an answer took more room than it was charged"),
});

/// One thing to send down, and whether it answers a client's job.
#[derive(Audit, Debug)]
struct Outgoing {
    command: TransportCommand,
    answers_job: bool,
}

/// The rest of a fragmented answer.
#[derive(Audit)]
struct Continuation {
    #[audit(skip)]
    listing: Listing,
    sequence: u8,
    unit: u8,
    bytes: ChargedBytes,
    sent: usize,
}

/// An upload under way.
#[derive(Audit)]
struct Upload {
    id: u32,
    #[audit(skip)]
    block: Block,
    len: usize,
    sent: usize,
}

/// A download under way: the block coming in, and the job the PLC waits
/// on.
#[derive(Audit)]
struct Download {
    #[audit(skip)]
    file: BlockFile,
    expect: usize,
    bytes: ChargedBytes,
    awaiting: u16,
    ending: bool,
}

/// What an answer came to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sent {
    /// The answer is queued.
    Answer,
    /// The budget had no room for it; the fallback failure is queued.
    Fallback,
    /// There was no room for either.
    Wait,
}

impl From<Sent> for Handled {
    fn from(sent: Sent) -> Handled {
        match sent {
            Sent::Answer | Sent::Fallback => Handled::Done,
            Sent::Wait => Handled::Wait,
        }
    }
}

/// What became of a message from the peer.
enum Handled {
    /// It was answered, or needs no answer.
    Done,
    /// It waits for memory, unread.
    Wait,
    /// The connection is over.
    Close,
}

/// Where the S7 connection is.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    /// Waiting for the transport's connection request.
    Connecting,
    /// Connected; waiting for setup communication.
    Setup,
    /// Running with what was settled.
    Ready(#[audit(skip)] Setup),
}

/// The S7 connection of one client to one PLC, on [`Transport`]: setup
/// communication, then each job answered from the world's [`Plc`].
///
/// It keeps to what was settled: no answer longer than the PDU, the
/// client's jobs past the AmQ left unread until answers go out, and at
/// most one job of its own outstanding at the client (a download's). The
/// answers waiting to go out, the rest of a fragmented list and a
/// download's block are charged to the connection's budget before they
/// are allocated.
#[derive(Audit)]
pub struct Server<P> {
    #[audit(skip)]
    plc: P,
    #[audit(skip)]
    settings: Settings,
    stage: Stage,
    queue: Option<ChargedDeque<Outgoing>>,
    answers: usize,
    continuation: Option<Continuation>,
    upload: Option<Upload>,
    download: Option<Download>,
    sequence: u8,
    unit: u8,
    upload_id: u8,
    job_reference: u16,
    input_over: bool,
    end_sent: bool,
}

/// The most a server queues: the largest AmQ and two more, for a job of
/// its own and the transport's commands.
const MOST_QUEUED: usize = u16::MAX as usize + 2;

impl<P: Plc> Server<P> {
    /// A server for `plc`.
    pub fn new(plc: P, settings: Settings) -> Server<P> {
        Server {
            plc,
            settings,
            stage: Stage::Connecting,
            queue: None,
            answers: 0,
            continuation: None,
            upload: None,
            download: None,
            sequence: 0,
            unit: 0,
            upload_id: 0,
            job_reference: 0,
            input_over: false,
            end_sent: false,
        }
    }

    /// The world's PLC.
    pub fn plc(&self) -> &P {
        &self.plc
    }

    /// The world's PLC, to change.
    pub fn plc_mut(&mut self) -> &mut P {
        &mut self.plc
    }

    /// What setup communication settled, once it has.
    pub fn negotiated(&self) -> Option<Setup> {
        match self.stage {
            Stage::Ready(setup) => Some(setup),
            _ => None,
        }
    }

    /// The bytes held for a fragmented answer and a download.
    pub fn held(&self) -> usize {
        self.continuation.as_ref().map_or(0, |c| c.bytes.charged())
            + self.download.as_ref().map_or(0, |d| d.bytes.charged())
    }

    fn queue(&mut self, budget: &Budget) -> &mut ChargedDeque<Outgoing> {
        self.queue
            .get_or_insert_with(|| ChargedDeque::new(budget, MOST_QUEUED))
    }

    /// The jobs the client may have outstanding.
    fn amq(&self) -> usize {
        match self.stage {
            Stage::Ready(setup) => usize::from(setup.amq_calling),
            _ => 1,
        }
    }

    fn pdu(&self) -> usize {
        match self.stage {
            Stage::Ready(setup) => usize::from(setup.pdu),
            _ => usize::from(MIN_PDU),
        }
    }

    /// Queues `command`, in a place reserved before.
    fn push(&mut self, budget: &Budget, command: TransportCommand, answers_job: bool) {
        if answers_job {
            self.answers += 1;
        }
        let pushed = self.queue(budget).push_back(Outgoing {
            command,
            answers_job,
        });
        debug_assert!(pushed.is_ok(), "a place was reserved for every answer");
    }

    /// Writes `pdu` in storage charged first. `None` when the budget has
    /// no room.
    fn encode<B: Body>(budget: &Budget, pdu: &Pdu<B>) -> Option<Result<ChargedBytes, ServerError>> {
        let mut out = ChargedBytes::with_capacity(budget, pdu.encoded_len())?;
        Some(match out.fill(|v| pdu.write(v)) {
            Ok(()) => Ok(out),
            Err(_) => Err(ServerError::Encoding),
        })
    }

    /// Answers with `pdu`, or with the failure `fallback` makes when the
    /// budget has no room for it, or waits when it has no room for that
    /// either.
    fn answer<B: Body, F: Body>(
        &mut self,
        budget: &Budget,
        pdu: &Pdu<B>,
        fallback: &Pdu<F>,
    ) -> Result<Sent, ServerError> {
        let (bytes, sent) = match Self::encode(budget, pdu) {
            Some(bytes) => (bytes?, Sent::Answer),
            None => match Self::encode(budget, fallback) {
                Some(bytes) => (bytes?, Sent::Fallback),
                None => return Ok(Sent::Wait),
            },
        };
        self.push(budget, TransportCommand::Message(bytes), true);
        Ok(sent)
    }

    /// Refuses the job `reference` with `error`.
    fn refuse(
        &mut self,
        budget: &Budget,
        reference: u16,
        error: ErrorCode,
    ) -> Result<Handled, ServerError> {
        let pdu = ack(reference, error);
        let memory = ack(reference, ErrorCode::OUT_OF_MEMORY);
        Ok(self.answer(budget, &pdu, &memory)?.into())
    }

    /// Answers the user data request `request` with `reply`, or with
    /// [`ErrorCode::OUT_OF_MEMORY`] when there is no room for it.
    fn userdata_answer(
        &mut self,
        budget: &Budget,
        reference: u16,
        request: &UserdataParam,
        reply: UserdataReply<'_>,
    ) -> Result<Handled, ServerError> {
        let pdu = Pdu {
            rosctr: Rosctr::Userdata,
            reference,
            error: ErrorCode::NONE,
            body: reply,
        };
        let memory = Pdu {
            body: UserdataReply::failure(request, ErrorCode::OUT_OF_MEMORY),
            ..pdu
        };
        Ok(self.answer(budget, &pdu, &memory)?.into())
    }

    /// Handles one message from the client.
    fn message(&mut self, budget: &Budget, bytes: &[u8]) -> Result<Handled, ServerError> {
        // Every message is answered by at most two things queued: an
        // answer and a job of the server's own.
        if !self.queue(budget).reserve(2) {
            return Ok(Handled::Wait);
        }
        let message = match Message::parse(bytes) {
            Ok(message) => message,
            Err(malformed) => {
                return match malformed.reference() {
                    Some(reference) if self.answers < self.amq() => {
                        self.refuse(budget, reference, ErrorCode::WRONG_FRAMES)
                    }
                    Some(_) => Ok(Handled::Wait),
                    // Not S7comm at all, such as S7comm-plus: a CPU that
                    // does not speak it closes the connection.
                    None => Ok(Handled::Close),
                };
            }
        };
        let reference = message.header.reference;
        match message.header.rosctr {
            Rosctr::Ack | Rosctr::AckData => self.acknowledged(budget, &message),
            Rosctr::Job | Rosctr::Userdata if self.answers >= self.amq() => Ok(Handled::Wait),
            Rosctr::Job => match self.stage {
                Stage::Ready(setup) => match Job::parse(message.param, message.data) {
                    Ok(job) => self.job(budget, reference, setup, job),
                    Err(error) => self.refuse(budget, reference, error),
                },
                _ => match Job::parse(message.param, message.data) {
                    Ok(Job::Setup(asked)) => self.setup(budget, reference, asked),
                    Ok(_) => self.refuse(budget, reference, ErrorCode::INVALID_SEQUENCE),
                    Err(error) => self.refuse(budget, reference, error),
                },
            },
            Rosctr::Userdata => self.userdata(budget, &message),
        }
    }

    fn setup(
        &mut self,
        budget: &Budget,
        reference: u16,
        asked: Setup,
    ) -> Result<Handled, ServerError> {
        let settled = asked.negotiate(self.settings.most);
        let pdu = Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body: SetupRequest(settled),
        };
        let sent = self.refuse_or(budget, &pdu)?;
        if sent == Sent::Answer {
            self.stage = Stage::Ready(settled);
            self.push(
                budget,
                TransportCommand::Limit(usize::from(settled.pdu)),
                false,
            );
        }
        Ok(sent.into())
    }

    /// Answers with `pdu`, or [`ErrorCode::OUT_OF_MEMORY`] with no room.
    fn refuse_or<B: Body>(&mut self, budget: &Budget, pdu: &Pdu<B>) -> Result<Sent, ServerError> {
        let memory = ack(pdu.reference, ErrorCode::OUT_OF_MEMORY);
        self.answer(budget, pdu, &memory)
    }

    fn job(
        &mut self,
        budget: &Budget,
        reference: u16,
        setup: Setup,
        job: Job<'_>,
    ) -> Result<Handled, ServerError> {
        match job {
            // Settled once: a second setup is answered with what was.
            Job::Setup(_) => {
                let pdu = Pdu {
                    rosctr: Rosctr::AckData,
                    reference,
                    error: ErrorCode::NONE,
                    body: SetupRequest(setup),
                };
                Ok(self.refuse_or(budget, &pdu)?.into())
            }
            Job::Read(items) => self.read(budget, reference, items),
            Job::Write(items, values) => self.write(budget, reference, items, values),
            Job::StartUpload(file) => self.start_upload(budget, reference, file),
            Job::Upload(id) => self.upload_part(budget, reference, id),
            Job::EndUpload(id) => {
                if self.upload.as_ref().is_none_or(|u| u.id != id) {
                    return self.refuse(budget, reference, ErrorCode::INVALID_SEQUENCE);
                }
                let sent = self.refuse_or(budget, &done(reference, function::END_UPLOAD))?;
                if sent == Sent::Answer {
                    self.upload = None;
                }
                Ok(sent.into())
            }
            Job::RequestDownload(request) => self.request_download(budget, reference, request),
            // Jobs only a PLC sends.
            Job::DownloadBlock(_) | Job::DownloadEnded(..) => {
                self.refuse(budget, reference, ErrorCode::NOT_IMPLEMENTED)
            }
            Job::Control(service) => {
                // The answer's room is charged before the world acts.
                let Some(bytes) = Self::encode(budget, &done(reference, function::PI_SERVICE))
                else {
                    return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
                };
                let bytes = bytes?;
                match self.plc.control(&service) {
                    Ok(()) => {
                        self.push(budget, TransportCommand::Message(bytes), true);
                        Ok(Handled::Done)
                    }
                    Err(error) => {
                        drop(bytes);
                        self.refuse(budget, reference, error)
                    }
                }
            }
            Job::Stop => {
                let Some(bytes) = Self::encode(budget, &done(reference, function::PLC_STOP)) else {
                    return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
                };
                let bytes = bytes?;
                match self.plc.stop() {
                    Ok(()) => {
                        self.push(budget, TransportCommand::Message(bytes), true);
                        Ok(Handled::Done)
                    }
                    Err(error) => {
                        drop(bytes);
                        self.refuse(budget, reference, error)
                    }
                }
            }
        }
    }

    fn read(
        &mut self,
        budget: &Budget,
        reference: u16,
        items: Items<'_>,
    ) -> Result<Handled, ServerError> {
        let len = read_answer_len(items);
        if len > self.pdu() {
            return self.refuse(budget, reference, ErrorCode::WRONG_FRAMES);
        }
        let Some(mut out) = ChargedBytes::with_capacity(budget, len) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let plc = &mut self.plc;
        let written = out.fill(|v| {
            write_read_answer(v, reference, items, plc);
            Ok::<(), Infallible>(())
        });
        if written.is_err() {
            return Err(ServerError::Encoding);
        }
        self.push(budget, TransportCommand::Message(out), true);
        Ok(Handled::Done)
    }

    fn write(
        &mut self,
        budget: &Budget,
        reference: u16,
        items: Items<'_>,
        values: Values<'_>,
    ) -> Result<Handled, ServerError> {
        let len = ACK_HEADER_LEN + 2 + items.len();
        if len > self.pdu() {
            return self.refuse(budget, reference, ErrorCode::WRONG_FRAMES);
        }
        let Some(mut out) = ChargedBytes::with_capacity(budget, len) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let plc = &mut self.plc;
        let written = out.fill(|v| {
            let header = Pdu {
                rosctr: Rosctr::AckData,
                reference,
                error: ErrorCode::NONE,
                body: WriteReply(&[]),
            };
            let _ = header.write(v);
            let count = items.len();
            // The header said no items: the count and data length follow.
            v[ACK_HEADER_LEN + 1] = count as u8;
            v[8..10].copy_from_slice(&(count as u16).to_be_bytes());
            for (spec, (size, bytes)) in items.iter().zip(values.iter()) {
                let code = match spec.and_then(|item| item.check().map(|()| item)) {
                    Err(code) => code,
                    Ok(item)
                        if size.is_none_or(|s| s == DataSize::Null)
                            || bytes.len() != item.data_len() =>
                    {
                        ReturnCode::TYPE_INCONSISTENT
                    }
                    Ok(item) => match plc.write(&item, bytes) {
                        Ok(()) => ReturnCode::SUCCESS,
                        Err(code) => code,
                    },
                };
                v.push(code.0);
            }
            Ok::<(), Infallible>(())
        });
        if written.is_err() {
            return Err(ServerError::Encoding);
        }
        self.push(budget, TransportCommand::Message(out), true);
        Ok(Handled::Done)
    }

    fn start_upload(
        &mut self,
        budget: &Budget,
        reference: u16,
        file: BlockFile,
    ) -> Result<Handled, ServerError> {
        if self.upload.is_some() {
            return self.refuse(budget, reference, ErrorCode::NO_PARALLEL_UPLOAD);
        }
        let len = match self.plc.block_len(file.block) {
            Ok(len) => len,
            Err(error) => return self.refuse(budget, reference, error),
        };
        let Ok(len32) = u32::try_from(len) else {
            return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
        };
        if len32 > MAX_UPLOAD {
            return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
        }
        // Sessions are numbered 1 to 255.
        let id = u32::from(self.upload_id % u8::MAX + 1);
        let pdu = Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body: UploadStarted { id, len: len32 },
        };
        let sent = self.refuse_or(budget, &pdu)?;
        if sent == Sent::Answer {
            self.upload_id = id as u8;
            self.upload = Some(Upload {
                id,
                block: file.block,
                len,
                sent: 0,
            });
        }
        Ok(sent.into())
    }

    fn upload_part(
        &mut self,
        budget: &Budget,
        reference: u16,
        id: u32,
    ) -> Result<Handled, ServerError> {
        let Some(upload) = self.upload.as_ref().filter(|u| u.id == id) else {
            return self.refuse(budget, reference, ErrorCode::INVALID_SEQUENCE);
        };
        let (block, len, sent) = (upload.block, upload.len, upload.sent);
        let room = self.pdu() - ACK_HEADER_LEN - 2 - PART_HEADER;
        if self.plc.block_len(block) != Ok(len) {
            // The block changed under the upload.
            self.upload = None;
            return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
        }
        let end = len.min(sent + room);
        let header = Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body: BlockPart {
                function: function::UPLOAD,
                more: end < len,
                bytes: &[],
            },
        };
        let n = end - sent;
        // The part's room is charged, then the world copies the block's
        // bytes straight into it.
        let Some(mut out) = ChargedBytes::with_capacity(budget, header.encoded_len() + n) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let plc = &mut self.plc;
        let filled = out.fill(|v| {
            let _ = header.write(v);
            v[8..10].copy_from_slice(&((PART_HEADER + n) as u16).to_be_bytes());
            v[ACK_HEADER_LEN + 2..ACK_HEADER_LEN + 4].copy_from_slice(&(n as u16).to_be_bytes());
            let at = v.len();
            v.resize(at + n, 0);
            plc.upload(block, sent, &mut v[at..])
        });
        match filled {
            Ok(()) => {}
            Err(WriteFailure::Value(_)) => {
                drop(out);
                self.upload = None;
                return self.refuse(budget, reference, ErrorCode::TRANSFER_FAILED);
            }
            Err(WriteFailure::Bound) => return Err(ServerError::Encoding),
        }
        self.push(budget, TransportCommand::Message(out), true);
        if let Some(upload) = &mut self.upload {
            upload.sent = end;
        }
        Ok(Handled::Done)
    }

    fn request_download(
        &mut self,
        budget: &Budget,
        reference: u16,
        request: DownloadRequest,
    ) -> Result<Handled, ServerError> {
        if self.download.is_some() {
            return self.refuse(budget, reference, ErrorCode::OBJECT_STATE);
        }
        if request.load_len == 0 {
            return self.refuse(budget, reference, ErrorCode::PARAMETER_SYNTAX);
        }
        let Some(bytes) = ChargedBytes::with_capacity(budget, request.load_len as usize) else {
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let job_reference = self.job_reference.wrapping_add(1);
        let job = Pdu {
            rosctr: Rosctr::Job,
            reference: job_reference,
            error: ErrorCode::NONE,
            body: DownloadJob {
                file: request.file,
                ended: None,
            },
        };
        let (Some(answer), Some(first)) = (
            Self::encode(budget, &done(reference, function::REQUEST_DOWNLOAD)),
            Self::encode(budget, &job),
        ) else {
            drop(bytes);
            return self.refuse(budget, reference, ErrorCode::OUT_OF_MEMORY);
        };
        let (answer, first) = (answer?, first?);
        self.push(budget, TransportCommand::Message(answer), true);
        self.push(budget, TransportCommand::Message(first), false);
        self.job_reference = job_reference;
        self.download = Some(Download {
            file: request.file,
            expect: request.load_len as usize,
            bytes,
            awaiting: job_reference,
            ending: false,
        });
        Ok(Handled::Done)
    }

    /// The client's answer to a job of the server's: a download's. The next
    /// job is charged before the part is taken in, so a refusal leaves the
    /// download as it was and the answer is read again once memory frees.
    fn acknowledged(
        &mut self,
        budget: &Budget,
        message: &Message<'_>,
    ) -> Result<Handled, ServerError> {
        let Some(download) = &self.download else {
            return Ok(Handled::Done);
        };
        if message.header.reference != download.awaiting {
            return Ok(Handled::Done);
        }
        if download.ending {
            self.download = None;
            return Ok(Handled::Done);
        }
        let part = match Reply::parse(message) {
            Ok(Reply::Part(part)) if part.function == function::DOWNLOAD_BLOCK => part,
            // The client gave up on the download.
            Err(ReplyError::Refused(_)) => {
                self.download = None;
                return Ok(Handled::Done);
            }
            Ok(_) | Err(_) => return self.end_download(budget, &[], false),
        };
        if download.bytes.len() + part.bytes.len() > download.expect {
            return self.end_download(budget, &[], false);
        }
        if !part.more {
            return self.end_download(budget, part.bytes, true);
        }
        let job_reference = self.job_reference.wrapping_add(1);
        let job = Pdu {
            rosctr: Rosctr::Job,
            reference: job_reference,
            error: ErrorCode::NONE,
            body: DownloadJob {
                file: download.file,
                ended: None,
            },
        };
        let Some(next) = Self::encode(budget, &job) else {
            return Ok(Handled::Wait);
        };
        let next = next?;
        let Some(download) = &mut self.download else {
            return Ok(Handled::Done);
        };
        if download.bytes.extend_within(part.bytes).is_err() {
            return Err(ServerError::Encoding);
        }
        download.awaiting = job_reference;
        self.job_reference = job_reference;
        self.push(budget, TransportCommand::Message(next), false);
        Ok(Handled::Done)
    }

    /// Ends a download: with `last` taken in and the block handed to the
    /// world when `whole`, and with a transfer error otherwise. The job
    /// that tells the client is charged before anything changes.
    fn end_download(
        &mut self,
        budget: &Budget,
        last: &[u8],
        whole: bool,
    ) -> Result<Handled, ServerError> {
        let Some(download) = &mut self.download else {
            return Ok(Handled::Done);
        };
        let job_reference = self.job_reference.wrapping_add(1);
        let mut job = Pdu {
            rosctr: Rosctr::Job,
            reference: job_reference,
            error: ErrorCode::NONE,
            body: DownloadJob {
                file: download.file,
                ended: Some(ErrorCode::NONE),
            },
        };
        let Some(bytes) = Self::encode(budget, &job) else {
            return Ok(Handled::Wait);
        };
        let mut bytes = bytes?;
        let complete = whole
            && download.bytes.extend_within(last).is_ok()
            && download.bytes.len() == download.expect;
        let error = if complete {
            match self.plc.download(download.file, &download.bytes) {
                Ok(()) => ErrorCode::NONE,
                Err(error) => error,
            }
        } else {
            ErrorCode::TRANSFER_FAILED
        };
        if error.is_error() {
            job.body.ended = Some(error);
            bytes.clear();
            if bytes.fill(|v| job.write(v)).is_err() {
                return Err(ServerError::Encoding);
            }
        }
        // The block is let go; the download waits only for the answer.
        download.awaiting = job_reference;
        download.ending = true;
        download.bytes = ChargedBytes::new(budget);
        self.job_reference = job_reference;
        self.push(budget, TransportCommand::Message(bytes), false);
        Ok(Handled::Done)
    }

    fn userdata(&mut self, budget: &Budget, message: &Message<'_>) -> Result<Handled, ServerError> {
        let reference = message.header.reference;
        let Some(param) = UserdataParam::parse(message.param) else {
            return self.refuse(budget, reference, ErrorCode::PARAMETER_CODING);
        };
        if param.direction != Direction::Request {
            return Ok(Handled::Done);
        }
        if !matches!(self.stage, Stage::Ready(_)) {
            let reply = UserdataReply::failure(&param, ErrorCode::INVALID_SEQUENCE);
            return self.userdata_answer(budget, reference, &param, reply);
        }
        let request = Userdata::parse(message).and_then(|u| UserdataRequest::parse(&u));
        let request = match request {
            Ok(request) => request,
            Err(error) => {
                let reply = UserdataReply::failure(&param, error);
                return self.userdata_answer(budget, reference, &param, reply);
            }
        };
        match request {
            UserdataRequest::ReadSzl { id, index } => {
                let szl = match self.plc.szl(id, index) {
                    Ok(szl) => szl,
                    Err(error) => {
                        let reply = UserdataReply::failure(&param, error);
                        return self.userdata_answer(budget, reference, &param, reply);
                    }
                };
                let Some(len) = szl.encoded_len() else {
                    let reply = UserdataReply::failure(&param, ErrorCode::SZL_UNAVAILABLE);
                    return self.userdata_answer(budget, reference, &param, reply);
                };
                self.listing(budget, reference, &param, Listing::Szl, len, |out| {
                    szl.write(id, index, out)
                })
            }
            UserdataRequest::ListBlocksOfType(kind) => {
                let entries = self.plc.blocks(kind);
                if entries.is_empty() {
                    let reply = UserdataReply::failure(&param, ErrorCode::NO_MORE_BLOCKS);
                    return self.userdata_answer(budget, reference, &param, reply);
                }
                let len = entries.len() * BlockEntry::LEN;
                self.listing(
                    budget,
                    reference,
                    &param,
                    Listing::BlocksOfType,
                    len,
                    |out| entries.iter().for_each(|e| e.write(out)),
                )
            }
            UserdataRequest::ListBlocks => {
                let reply = UserdataReply {
                    group: param.group,
                    subfunction: param.subfunction,
                    sequence: param.sequence,
                    unit: 0,
                    more: false,
                    result: Ok(Payload::Counts(self.plc.block_counts())),
                };
                self.userdata_answer(budget, reference, &param, reply)
            }
            UserdataRequest::BlockInfo(file) => match self.plc.block_info(file.block) {
                Ok(info) => {
                    let reply = UserdataReply {
                        group: param.group,
                        subfunction: param.subfunction,
                        sequence: param.sequence,
                        unit: 0,
                        more: false,
                        result: Ok(Payload::Info(info)),
                    };
                    self.userdata_answer(budget, reference, &param, reply)
                }
                Err(error) => {
                    let reply = UserdataReply::failure(&param, error);
                    self.userdata_answer(budget, reference, &param, reply)
                }
            },
            UserdataRequest::Next(listing, sequence) => {
                self.next_part(budget, reference, &param, listing, sequence)
            }
        }
    }

    /// The payload room of a user data answer.
    fn userdata_room(&self) -> usize {
        self.pdu() - HEADER_LEN - USERDATA_PARAM_FOLLOW - USERDATA_DATA_HEADER
    }

    /// Answers with a list of `len` bytes that `write` appends, in one
    /// answer when it fits, or its first part, keeping the rest for the
    /// follow-ups.
    fn listing(
        &mut self,
        budget: &Budget,
        reference: u16,
        param: &UserdataParam,
        listing: Listing,
        len: usize,
        write: impl FnOnce(&mut Vec<u8>),
    ) -> Result<Handled, ServerError> {
        let room = self.userdata_room();
        if len <= room {
            // One answer holds it: the list is written straight into it.
            let header = Pdu {
                rosctr: Rosctr::Userdata,
                reference,
                error: ErrorCode::NONE,
                body: UserdataReply {
                    group: param.group,
                    subfunction: param.subfunction,
                    sequence: param.sequence,
                    unit: 0,
                    more: false,
                    result: Ok(Payload::Bytes(&[])),
                },
            };
            let Some(mut out) = ChargedBytes::with_capacity(budget, header.encoded_len() + len)
            else {
                let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
                return self.userdata_answer(budget, reference, param, reply);
            };
            let filled = out.fill(|v| {
                let _ = header.write(v);
                let data = HEADER_LEN + USERDATA_PARAM_FOLLOW;
                v[8..10].copy_from_slice(&((USERDATA_DATA_HEADER + len) as u16).to_be_bytes());
                v[data + 2..data + 4].copy_from_slice(&(len as u16).to_be_bytes());
                write(v);
                Ok::<(), Infallible>(())
            });
            if filled.is_err() {
                return Err(ServerError::Encoding);
            }
            self.push(budget, TransportCommand::Message(out), true);
            return Ok(Handled::Done);
        }
        let Some(mut bytes) = ChargedBytes::with_capacity(budget, len) else {
            let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
            return self.userdata_answer(budget, reference, param, reply);
        };
        if bytes
            .fill(|v| {
                write(v);
                Ok::<(), Infallible>(())
            })
            .is_err()
        {
            return Err(ServerError::Encoding);
        }
        // A later request for a list drops one not fetched to its end.
        self.continuation = None;
        let sequence = self.sequence % u8::MAX + 1;
        let unit = self.unit.wrapping_add(1);
        let reply = UserdataReply {
            group: param.group,
            subfunction: param.subfunction,
            sequence,
            unit,
            more: true,
            result: Ok(Payload::Bytes(bytes.get(..room).unwrap_or_default())),
        };
        let pdu = Pdu {
            rosctr: Rosctr::Userdata,
            reference,
            error: ErrorCode::NONE,
            body: reply,
        };
        let Some(first) = Self::encode(budget, &pdu) else {
            drop(bytes);
            let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
            return self.userdata_answer(budget, reference, param, reply);
        };
        let first = first?;
        self.push(budget, TransportCommand::Message(first), true);
        self.sequence = sequence;
        self.unit = unit;
        self.continuation = Some(Continuation {
            listing,
            sequence,
            unit,
            bytes,
            sent: room,
        });
        Ok(Handled::Done)
    }

    fn next_part(
        &mut self,
        budget: &Budget,
        reference: u16,
        param: &UserdataParam,
        listing: Listing,
        sequence: u8,
    ) -> Result<Handled, ServerError> {
        let room = self.userdata_room();
        let Some(c) = self
            .continuation
            .as_ref()
            .filter(|c| c.listing == listing && c.sequence == sequence)
        else {
            let error = match listing {
                Listing::Szl => ErrorCode::SZL_UNAVAILABLE,
                Listing::BlocksOfType => ErrorCode::NO_MORE_BLOCKS,
            };
            let reply = UserdataReply::failure(param, error);
            return self.userdata_answer(budget, reference, param, reply);
        };
        let end = c.bytes.len().min(c.sent + room);
        let more = end < c.bytes.len();
        let reply = UserdataReply {
            group: param.group,
            subfunction: param.subfunction,
            sequence,
            unit: c.unit,
            more,
            result: Ok(Payload::Bytes(c.bytes.get(c.sent..end).unwrap_or_default())),
        };
        let pdu = Pdu {
            rosctr: Rosctr::Userdata,
            reference,
            error: ErrorCode::NONE,
            body: reply,
        };
        let Some(part) = Self::encode(budget, &pdu) else {
            let reply = UserdataReply::failure(param, ErrorCode::OUT_OF_MEMORY);
            return self.userdata_answer(budget, reference, param, reply);
        };
        let part = part?;
        self.push(budget, TransportCommand::Message(part), true);
        if more {
            if let Some(c) = &mut self.continuation {
                c.sent = end;
            }
        } else {
            self.continuation = None;
        }
        Ok(Handled::Done)
    }
}

/// The failure of job `reference` with `error`: an acknowledgement with
/// no parameters or data.
fn ack(reference: u16, error: ErrorCode) -> Pdu<Empty> {
    Pdu {
        rosctr: Rosctr::Ack,
        reference,
        error,
        body: Empty,
    }
}

/// The answer to job `reference` that carries only its function.
fn done(reference: u16, function: u8) -> Pdu<Done> {
    Pdu {
        rosctr: Rosctr::AckData,
        reference,
        error: ErrorCode::NONE,
        body: Done(function),
    }
}

/// The most bytes the answer to a read of `items` takes: each item that
/// passes [`Item::check`] with all its data, the others with a header
/// alone.
pub fn read_answer_len(items: Items<'_>) -> usize {
    let n = items.len();
    let data: usize = items
        .iter()
        .enumerate()
        .map(
            |(i, item)| match item.and_then(|it| it.check().map(|()| it)) {
                Ok(item) => value_len(item.data_len(), i + 1 == n),
                Err(_) => DATA_ITEM_HEADER,
            },
        )
        .sum();
    ACK_HEADER_LEN + 2 + data
}

/// Appends the answer to a read of `items` from `plc`, at most
/// [`read_answer_len`] bytes.
fn write_read_answer<P: Plc + ?Sized>(
    out: &mut Vec<u8>,
    reference: u16,
    items: Items<'_>,
    plc: &mut P,
) {
    let start = out.len();
    let header = Pdu {
        rosctr: Rosctr::AckData,
        reference,
        error: ErrorCode::NONE,
        body: ReadReply(&[]),
    };
    let _ = header.write(out);
    let count = items.len();
    out[start + ACK_HEADER_LEN + 1] = count as u8;
    for (i, item) in items.iter().enumerate() {
        let item = match item.and_then(|it| it.check().map(|()| it)) {
            Ok(item) => item,
            Err(code) => {
                out.extend_from_slice(&[code.0, 0, 0, 0]);
                continue;
            }
        };
        let header_at = out.len();
        let len = item.data_len();
        write_value_header(out, ReturnCode::SUCCESS, item.size.data_size(), len);
        let at = out.len();
        out.resize(at + len, 0);
        match plc.read(&item, &mut out[at..at + len]) {
            Ok(()) => {
                if i + 1 < count && len % 2 == 1 {
                    out.push(0);
                }
            }
            Err(code) => {
                out.truncate(header_at);
                out.extend_from_slice(&[code.0, 0, 0, 0]);
            }
        }
    }
    let data_len = (out.len() - start - ACK_HEADER_LEN - 2) as u16;
    out[start + 8..start + 10].copy_from_slice(&data_len.to_be_bytes());
}

impl<P: Plc> Layer for Server<P> {
    type Lower = TransportPort;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = ServerError;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: MessageEvent<TransportEvent>,
    ) -> Result<Admit<MessageEvent<TransportEvent>>, ServerError> {
        if self.input_over {
            return Ok(Admit::Closed(event));
        }
        let budget = env.budget().clone();
        match event {
            MessageEvent::Message(TransportEvent::Connect(request)) => {
                if self.stage != Stage::Connecting {
                    return Ok(Admit::Taken);
                }
                if !self.queue(&budget).reserve(1) {
                    return Ok(Admit::Blocked(MessageEvent::Message(
                        TransportEvent::Connect(request),
                    )));
                }
                let accepted = self
                    .settings
                    .station
                    .is_none_or(|s| s.called_by(request.called.as_slice()));
                if accepted {
                    self.stage = Stage::Setup;
                    self.push(&budget, TransportCommand::Accept, false);
                } else {
                    let reason = cotp::reason::SESSION_ENTITY_NOT_ATTACHED;
                    self.push(&budget, TransportCommand::Refuse(reason), false);
                }
                Ok(Admit::Taken)
            }
            MessageEvent::Message(TransportEvent::Message(bytes)) => {
                match self.message(&budget, &bytes)? {
                    Handled::Done => Ok(Admit::Taken),
                    Handled::Wait => Ok(Admit::Blocked(MessageEvent::Message(
                        TransportEvent::Message(bytes),
                    ))),
                    Handled::Close => {
                        self.input_over = true;
                        Ok(Admit::Taken)
                    }
                }
            }
            MessageEvent::Ended => {
                self.input_over = true;
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, ServerError> {
        match command {}
    }

    fn take_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
    ) -> Option<MessageCommand<TransportCommand>> {
        if let Some(outgoing) = self.queue.as_mut().and_then(ChargedDeque::pop_front) {
            if outgoing.answers_job {
                self.answers -= 1;
            }
            return Some(MessageCommand::Send(outgoing.command));
        }
        if self.input_over && !self.end_sent {
            self.end_sent = true;
            return Some(MessageCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// One connection's stack: the transport on the byte stream, and the
/// server on top.
pub type Stack<P> = Chain<Transport, Server<P>>;

/// The stack for one connection to `plc`.
pub fn stack<P: Plc>(plc: P, settings: Settings, transport: TransportSettings) -> Stack<P> {
    Chain::new(Transport::new(transport), Server::new(plc, settings))
}

// ---------------------------------------------------------------------------
// The client codec
// ---------------------------------------------------------------------------

/// What [`Client::push`] reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClientEvent {
    /// The connection was confirmed with this TPDU size.
    Confirmed {
        /// The TPDU size.
        tpdu_size: usize,
    },
    /// The connection was refused, or closed with a disconnect request.
    Disconnected {
        /// The reason given.
        reason: u8,
    },
    /// An error TPDU came.
    Rejected {
        /// Its cause.
        cause: u8,
    },
    /// One whole S7comm PDU, put back together.
    Message(Vec<u8>),
}

/// The client side, with no I/O: it writes the connection request and
/// each job in TPKT packets, and reads what the PLC sends back. It holds
/// what it reads in plain vectors: it is for driving a server, and is
/// never what a peer talks to.
#[derive(Clone, Debug)]
pub struct Client {
    input: Vec<u8>,
    message: Vec<u8>,
    tpdu: usize,
    reference: u16,
}

impl Default for Client {
    fn default() -> Client {
        Client::new()
    }
}

impl Client {
    /// A client not yet connected.
    pub fn new() -> Client {
        Client {
            input: Vec::new(),
            message: Vec::new(),
            tpdu: cotp::ISO_DEFAULT_TPDU_SIZE,
            reference: 0,
        }
    }

    /// The connection request calling `called` from `calling`, asking for
    /// a TPDU size of `tpdu_size`.
    pub fn connect(&mut self, calling: &[u8], called: &[u8], tpdu_size: usize) -> Vec<u8> {
        let request = cotp::Connect::request(1)
            .with_tpdu_size(tpdu_size)
            .with_calling_tsap(calling)
            .with_called_tsap(called);
        self.tpdu = request.tpdu_size().unwrap_or(cotp::ISO_DEFAULT_TPDU_SIZE);
        let mut out = Vec::new();
        if let Ok(packet) = cotp::over_tpkt::from_tpdu(&cotp::Tpdu::ConnectionRequest(request)) {
            let _ = packet.write(&mut out);
        }
        out
    }

    /// Wraps `pdu` in data TPDUs.
    fn wrap<B: Body>(&self, pdu: &Pdu<B>) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(pdu.encoded_len());
        let _ = pdu.write(&mut bytes);
        let mut out = Vec::new();
        let room = self.tpdu - 3;
        let mut pieces = bytes.chunks(room).peekable();
        if pieces.peek().is_none() {
            write_segment(&mut out, &[], true);
        }
        while let Some(piece) = pieces.next() {
            write_segment(&mut out, piece, pieces.peek().is_none());
        }
        out
    }

    /// A job with a new reference, and the bytes that carry it.
    pub fn job<B: Body>(&mut self, body: &B) -> (u16, Vec<u8>) {
        self.send(Rosctr::Job, body)
    }

    /// A user data request with a new reference, and its bytes.
    pub fn userdata(&mut self, request: &UserdataRequest) -> (u16, Vec<u8>) {
        self.send(Rosctr::Userdata, request)
    }

    fn send<B: Body>(&mut self, rosctr: Rosctr, body: &B) -> (u16, Vec<u8>) {
        self.reference = self.reference.wrapping_add(1);
        let pdu = Pdu {
            rosctr,
            reference: self.reference,
            error: ErrorCode::NONE,
            body,
        };
        (self.reference, self.wrap(&pdu))
    }

    /// The answer to the PLC's job `reference`.
    pub fn answer<B: Body>(&mut self, reference: u16, body: &B) -> Vec<u8> {
        self.wrap(&Pdu {
            rosctr: Rosctr::AckData,
            reference,
            error: ErrorCode::NONE,
            body,
        })
    }

    /// Reads `bytes` from the PLC and returns what they complete.
    pub fn push(&mut self, bytes: &[u8]) -> Result<Vec<ClientEvent>, cotp::Error> {
        self.input.extend_from_slice(bytes);
        let mut events = Vec::new();
        loop {
            let header =
                tpkt::Header::parse(&self.input, tpkt::MAX_PACKET).map_err(cotp::Error::Packet)?;
            let Some(header) = header else {
                break;
            };
            let len = usize::from(header.length);
            if self.input.len() < len {
                break;
            }
            let tpdu = cotp::Tpdu::parse(&self.input[tpkt::HEADER_LEN..len])?;
            self.input.drain(..len);
            match tpdu {
                cotp::Tpdu::ConnectionConfirm(confirm) => {
                    self.tpdu = confirm.tpdu_size().unwrap_or(self.tpdu);
                    events.push(ClientEvent::Confirmed {
                        tpdu_size: self.tpdu,
                    });
                }
                cotp::Tpdu::DisconnectRequest(d) => {
                    events.push(ClientEvent::Disconnected { reason: d.reason })
                }
                cotp::Tpdu::Error(e) => events.push(ClientEvent::Rejected { cause: e.cause }),
                cotp::Tpdu::Data(data) => {
                    self.message.extend_from_slice(&data.data);
                    if data.eot {
                        events.push(ClientEvent::Message(core::mem::take(&mut self.message)));
                    }
                }
                cotp::Tpdu::ConnectionRequest(_) => {
                    return Err(cotp::Error::Unsupported(cotp::code::CONNECTION_REQUEST));
                }
            }
        }
        Ok(events)
    }
}

impl<B: Body> Body for &B {
    fn param_len(&self) -> usize {
        (*self).param_len()
    }
    fn data_len(&self) -> usize {
        (*self).data_len()
    }
    fn write_param(&self, out: &mut Vec<u8>) {
        (*self).write_param(out)
    }
    fn write_data(&self, out: &mut Vec<u8>) {
        (*self).write_data(out)
    }
}

#[cfg(kani)]
#[path = "../../../verification/s7/kani/mod.rs"]
mod proofs;

#[cfg(kani)]
#[path = "../../../verification/s7/kani/resources.rs"]
mod resource_proofs;

#[cfg(test)]
mod tests {
    //! The tests compare what is read back with what was written, what the
    //! server answers with what its PLC holds, and what a budget holds with
    //! what it was charged. None compares bytes with bytes this module made.

    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::codec::Lcg;
    use fictionet::stdlib::layer::Harness;
    use fictionet::stdlib::test_support;
    use std::collections::BTreeMap;

    // -- The PLC the tests serve -----------------------------------------

    /// A PLC with a few areas, some blocks and a run state, which notes the
    /// services it ran.
    struct Memory {
        flags: Vec<u8>,
        inputs: Vec<u8>,
        outputs: Vec<u8>,
        timers: Vec<u8>,
        dbs: BTreeMap<u16, Vec<u8>>,
        blocks: BTreeMap<Block, Vec<u8>>,
        downloaded: Vec<(BlockFile, Vec<u8>)>,
        inserted: Vec<Block>,
        identity: Identity,
        mode: Mode,
        reads: usize,
    }

    impl Memory {
        fn new() -> Memory {
            let mut dbs = BTreeMap::new();
            dbs.insert(1, (0..400u16).map(|i| (i * 7) as u8).collect());
            dbs.insert(2, vec![0; 3]);
            let mut blocks = BTreeMap::new();
            for n in 0..300u16 {
                blocks.insert(
                    Block {
                        kind: BlockType::Db,
                        number: n + 1,
                    },
                    vec![n as u8; 10],
                );
            }
            blocks.insert(
                Block {
                    kind: BlockType::Ob,
                    number: 1,
                },
                (0..2000u32).map(|i| (i % 251) as u8).collect(),
            );
            Memory {
                flags: vec![0; 64],
                inputs: (0..32).collect(),
                outputs: vec![0; 32],
                timers: vec![0; 2 * 16],
                dbs,
                blocks,
                downloaded: Vec::new(),
                inserted: Vec::new(),
                identity: Identity {
                    modules: vec![
                        ModuleIdentification::new(module::MODULE, "TEST-CPU-1", 0, [0, 1, 0, 1]),
                        ModuleIdentification::new(module::BASIC_FIRMWARE, "", 0, [b'V', 3, 2, 1]),
                    ],
                    components: (1..=40)
                        .map(|i| ComponentIdentification::new(i, &format!("component {i}")))
                        .collect(),
                },
                mode: Mode::Run,
                reads: 0,
            }
        }

        fn area(&mut self, area: Area) -> Result<&mut Vec<u8>, ReturnCode> {
            match area {
                Area::Flags => Ok(&mut self.flags),
                Area::Inputs | Area::Peripheral => Ok(&mut self.inputs),
                Area::Outputs => Ok(&mut self.outputs),
                Area::Timers => Ok(&mut self.timers),
                Area::DataBlock(n) => self.dbs.get_mut(&n).ok_or(ReturnCode::OBJECT_MISSING),
                _ => Err(ReturnCode::OBJECT_MISSING),
            }
        }

        /// Where `item` lies in its area's bytes.
        fn span(item: &Item) -> (usize, usize) {
            if item.area.numbered() {
                let start = item.start as usize * item.size.element_len();
                (start, start + item.data_len())
            } else if item.size == TransportSize::Bit {
                (item.byte_offset() as usize, item.byte_offset() as usize + 1)
            } else {
                let start = item.byte_offset() as usize;
                (start, start + item.data_len())
            }
        }
    }

    impl Plc for Memory {
        fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
            self.reads += 1;
            let (start, end) = Memory::span(item);
            let area = self.area(item.area)?;
            let bytes = area.get(start..end).ok_or(ReturnCode::INVALID_ADDRESS)?;
            if item.size == TransportSize::Bit {
                out[0] = (bytes[0] >> item.bit_offset()) & 1;
            } else {
                out.copy_from_slice(bytes);
            }
            Ok(())
        }

        fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), ReturnCode> {
            let (start, end) = Memory::span(item);
            let bit = item.bit_offset();
            let is_bit = item.size == TransportSize::Bit;
            let area = self.area(item.area)?;
            let bytes = area
                .get_mut(start..end)
                .ok_or(ReturnCode::INVALID_ADDRESS)?;
            if is_bit {
                bytes[0] = bytes[0] & !(1 << bit) | (data[0] & 1) << bit;
            } else {
                bytes.copy_from_slice(data);
            }
            Ok(())
        }

        fn identity(&self) -> Identity {
            self.identity.clone()
        }

        fn mode(&self) -> ModeStatus {
            ModeStatus::of(self.mode)
        }

        fn block_counts(&self) -> BlockCounts {
            let mut counts = BlockCounts::default();
            for kind in BlockType::ALL {
                let n = self.blocks.keys().filter(|b| b.kind == kind).count();
                counts.set(kind, n as u16);
            }
            counts
        }

        fn blocks(&self, kind: BlockType) -> Vec<BlockEntry> {
            self.blocks
                .keys()
                .filter(|b| b.kind == kind)
                .map(|b| BlockEntry {
                    number: b.number,
                    flags: 0x22,
                    language: Language::DB,
                })
                .collect()
        }

        fn block_info(&self, block: Block) -> Result<BlockInfo, ErrorCode> {
            let bytes = self.blocks.get(&block).ok_or(ErrorCode::BLOCK_NOT_FOUND)?;
            Ok(BlockInfo::new(block, Language::STL, bytes.len() as u16))
        }

        fn block_len(&mut self, block: Block) -> Result<usize, ErrorCode> {
            self.blocks
                .get(&block)
                .map(Vec::len)
                .ok_or(ErrorCode::BLOCK_NOT_FOUND)
        }

        fn upload(&mut self, block: Block, offset: usize, out: &mut [u8]) -> Result<(), ErrorCode> {
            let bytes = self.blocks.get(&block).ok_or(ErrorCode::BLOCK_NOT_FOUND)?;
            out.copy_from_slice(&bytes[offset..offset + out.len()]);
            Ok(())
        }

        fn download(&mut self, file: BlockFile, bytes: &[u8]) -> Result<(), ErrorCode> {
            self.downloaded.push((file, bytes.to_vec()));
            Ok(())
        }

        fn control(&mut self, service: &Control<'_>) -> Result<(), ErrorCode> {
            match service {
                Control::Start(_) if self.mode == Mode::Run => Err(ErrorCode::WRONG_MODE),
                Control::Start(_) => {
                    self.mode = Mode::Run;
                    Ok(())
                }
                Control::Insert(blocks) => {
                    for file in blocks.iter() {
                        self.inserted.push(file?.block);
                    }
                    Ok(())
                }
                _ => Err(ErrorCode::NOT_IMPLEMENTED),
            }
        }

        fn stop(&mut self) -> Result<(), ErrorCode> {
            self.mode = Mode::Stop;
            Ok(())
        }
    }

    // -- Driving a server ------------------------------------------------

    struct Session {
        h: Harness<Stack<Memory>>,
        client: Client,
        budget: Budget,
    }

    impl Session {
        fn with(budget: Budget, settings: Settings) -> Session {
            let stack = stack(Memory::new(), settings, TransportSettings::default());
            Session {
                h: Harness::with_budget(Seed::from_u64(7), stack, budget.clone()),
                client: Client::new(),
                budget,
            }
        }

        /// A session connected and set up with a PDU of `pdu` and an AmQ of
        /// `amq`.
        fn open(pdu: u16, amq: u16) -> Session {
            let mut s = Session::with(Budget::new(1 << 22), Settings::default());
            let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
            let events = s.send(&cr);
            assert!(matches!(events.as_slice(), [ClientEvent::Confirmed { .. }]));
            let (_, setup) = s.client.job(&SetupRequest(Setup {
                amq_calling: amq,
                amq_called: amq,
                pdu,
            }));
            let answer = s.message(&setup);
            let settled = Reply::parse(&Message::parse(&answer).unwrap()).unwrap();
            assert!(matches!(settled, Reply::Setup(_)));
            s
        }

        fn send(&mut self, bytes: &[u8]) -> Vec<ClientEvent> {
            self.h.push(bytes).unwrap();
            let out = self.h.take_output();
            self.client.push(&out).unwrap()
        }

        /// Sends `bytes` and returns the one message that answers.
        fn message(&mut self, bytes: &[u8]) -> Vec<u8> {
            match self.send(bytes).as_slice() {
                [ClientEvent::Message(m)] => m.clone(),
                other => panic!("one message answers, not {other:?}"),
            }
        }

        fn reply(&mut self, bytes: &[u8]) -> Result<Vec<u8>, ReplyError> {
            let m = self.message(bytes);
            let message = Message::parse(&m).unwrap();
            Reply::parse(&message).map(|_| m.clone())
        }

        fn read(&mut self, items: &[Item]) -> Vec<Result<Vec<u8>, ReturnCode>> {
            let (_, job) = self.client.job(&ReadRequest(items));
            let m = self.message(&job);
            let message = Message::parse(&m).unwrap();
            let Ok(Reply::Read(results)) = Reply::parse(&message) else {
                panic!("a read is answered with its results");
            };
            results
                .iter()
                .map(|r| r.map(|(_, bytes)| bytes.to_vec()))
                .collect()
        }

        fn write(&mut self, values: &[(Item, &[u8])]) -> Vec<ReturnCode> {
            let (_, job) = self.client.job(&WriteRequest(values));
            let m = self.message(&job);
            let message = Message::parse(&m).unwrap();
            let Ok(Reply::Write(results)) = Reply::parse(&message) else {
                panic!("a write is answered with its results");
            };
            results.iter().collect()
        }

        /// Reads a list through its fragments, joined.
        fn list(
            &mut self,
            request: UserdataRequest,
            listing: Listing,
        ) -> Result<Vec<u8>, ErrorCode> {
            let (_, bytes) = self.client.userdata(&request);
            let mut joined = Vec::new();
            let mut next = bytes;
            loop {
                let m = self.message(&next);
                let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
                match reply.result {
                    Ok(payload) => joined.extend_from_slice(payload.bytes().unwrap()),
                    Err((error, _)) => return Err(error),
                }
                if !reply.more {
                    return Ok(joined);
                }
                next = self
                    .client
                    .userdata(&UserdataRequest::Next(listing, reply.sequence))
                    .1;
            }
        }
    }

    fn db(n: u16, offset: u32, count: u16) -> Item {
        Item::bytes(Area::DataBlock(n), offset, count)
    }

    // -- Wire round trips ------------------------------------------------

    fn random_item(rng: &mut Lcg) -> Item {
        let areas = [
            Area::Peripheral,
            Area::Inputs,
            Area::Outputs,
            Area::Flags,
            Area::DataBlock(rng.next() as u16),
            Area::InstanceDataBlock(rng.next() as u16),
            Area::Local,
            Area::Counters,
            Area::Timers,
        ];
        let sizes = [
            TransportSize::Bit,
            TransportSize::Byte,
            TransportSize::Word,
            TransportSize::DInt,
            TransportSize::Real,
            TransportSize::DateAndTime,
            TransportSize::Counter,
            TransportSize::IecTimer,
        ];
        Item {
            area: areas[rng.index(areas.len())],
            size: sizes[rng.index(sizes.len())],
            count: rng.next() as u16,
            start: rng.next() as u32 & MAX_START,
        }
    }

    fn job_of(bytes: &[u8]) -> Job<'_> {
        let message = Message::parse(bytes).unwrap();
        Job::parse(message.param, message.data).unwrap()
    }

    fn pdu<B: Body>(rosctr: Rosctr, body: B) -> Vec<u8> {
        Pdu {
            rosctr,
            reference: 0x4242,
            error: ErrorCode::NONE,
            body,
        }
        .to_bytes()
        .unwrap()
    }

    #[test]
    fn items_and_values_read_back_as_written() {
        let mut rng = Lcg::new(1);
        for _ in 0..test_support::rounds(500) {
            let n = 1 + rng.index(20);
            let items: Vec<Item> = (0..n).map(|_| random_item(&mut rng)).collect();
            let read = pdu(Rosctr::Job, ReadRequest(&items));
            let Job::Read(parsed) = job_of(&read) else {
                panic!("a read job reads as one");
            };
            let back: Vec<Item> = parsed.iter().map(Result::unwrap).collect();
            assert_eq!(back, items);

            let data: Vec<Vec<u8>> = items
                .iter()
                .map(|_| {
                    let mut v = vec![0; rng.index(9)];
                    rng.fill(&mut v);
                    v
                })
                .collect();
            let values: Vec<(Item, &[u8])> = items
                .iter()
                .zip(&data)
                .map(|(i, d)| (*i, d.as_slice()))
                .collect();
            let write = pdu(Rosctr::Job, WriteRequest(&values));
            let Job::Write(parsed, parsed_values) = job_of(&write) else {
                panic!("a write job reads as one");
            };
            assert_eq!(parsed.iter().map(Result::unwrap).collect::<Vec<_>>(), items);
            let bytes: Vec<&[u8]> = parsed_values.iter().map(|(_, b)| b).collect();
            let want: Vec<&[u8]> = data.iter().map(Vec::as_slice).collect();
            assert_eq!(bytes, want);
        }
    }

    #[test]
    fn answers_read_back_as_written() {
        let mut rng = Lcg::new(2);
        for _ in 0..test_support::rounds(500) {
            let n = 1 + rng.index(12);
            let data: Vec<Vec<u8>> = (0..n)
                .map(|_| {
                    let mut v = vec![0; rng.index(7)];
                    rng.fill(&mut v);
                    v
                })
                .collect();
            let sizes = [
                DataSize::Byte,
                DataSize::Int,
                DataSize::Real,
                DataSize::Octet,
            ];
            let results: Vec<Result<(DataSize, &[u8]), ReturnCode>> = data
                .iter()
                .map(|d| {
                    if rng.below(4) == 0 {
                        Err(ReturnCode::OBJECT_MISSING)
                    } else {
                        Ok((sizes[rng.index(sizes.len())], d.as_slice()))
                    }
                })
                .collect();
            let bytes = pdu(Rosctr::AckData, ReadReply(&results));
            let message = Message::parse(&bytes).unwrap();
            let Ok(Reply::Read(back)) = Reply::parse(&message) else {
                panic!("a read answer reads as one");
            };
            assert_eq!(back.iter().collect::<Vec<_>>(), results);

            let codes: Vec<ReturnCode> = (0..n).map(|_| ReturnCode(rng.next() as u8)).collect();
            let bytes = pdu(Rosctr::AckData, WriteReply(&codes));
            let message = Message::parse(&bytes).unwrap();
            let Ok(Reply::Write(back)) = Reply::parse(&message) else {
                panic!("a write answer reads as one");
            };
            assert_eq!(back.iter().collect::<Vec<_>>(), codes);
        }
    }

    #[test]
    fn block_jobs_read_back_as_written() {
        let file = |kind, number, filesystem| BlockFile {
            block: Block { kind, number },
            filesystem,
        };
        for f in [
            file(BlockType::Db, 1, Filesystem::Active),
            file(BlockType::Ob, 65535, Filesystem::Passive),
            file(BlockType::Sfb, 0, Filesystem::Both),
        ] {
            assert_eq!(
                job_of(&pdu(Rosctr::Job, StartUploadRequest(f))),
                Job::StartUpload(f)
            );
            let request = DownloadRequest {
                file: f,
                load_len: 123_456,
                mc7_len: 99,
            };
            assert_eq!(
                job_of(&pdu(Rosctr::Job, request)),
                Job::RequestDownload(request)
            );
            assert_eq!(
                job_of(&pdu(
                    Rosctr::Job,
                    DownloadJob {
                        file: f,
                        ended: None
                    }
                )),
                Job::DownloadBlock(f)
            );
            let ended = DownloadJob {
                file: f,
                ended: Some(ErrorCode::TRANSFER_FAILED),
            };
            assert_eq!(
                job_of(&pdu(Rosctr::Job, ended)),
                Job::DownloadEnded(f, ErrorCode::TRANSFER_FAILED)
            );
            let files = [f, f];
            match job_of(&pdu(Rosctr::Job, ControlRequest::Insert(&files))) {
                Job::Control(Control::Insert(blocks)) => {
                    assert_eq!(blocks.iter().collect::<Vec<_>>(), vec![Ok(f), Ok(f)])
                }
                other => panic!("insert reads as {other:?}"),
            }
        }
        for id in [1, 0xdead_beef] {
            assert_eq!(
                job_of(&pdu(Rosctr::Job, UploadRequest { id, end: false })),
                Job::Upload(id)
            );
            assert_eq!(
                job_of(&pdu(Rosctr::Job, UploadRequest { id, end: true })),
                Job::EndUpload(id)
            );
        }
        for (request, control) in [
            (
                ControlRequest::Start(Restart::Warm),
                Control::Start(Restart::Warm),
            ),
            (
                ControlRequest::Start(Restart::Cold),
                Control::Start(Restart::Cold),
            ),
            (ControlRequest::Compress, Control::Compress),
            (ControlRequest::CopyRamToRom, Control::CopyRamToRom),
        ] {
            assert_eq!(job_of(&pdu(Rosctr::Job, request)), Job::Control(control));
        }
        assert_eq!(job_of(&pdu(Rosctr::Job, StopRequest)), Job::Stop);
        let started = UploadStarted { id: 7, len: 1234 };
        let m = pdu(Rosctr::AckData, started);
        assert_eq!(
            Reply::parse(&Message::parse(&m).unwrap()),
            Ok(Reply::UploadStarted(started))
        );
        let part = BlockPart {
            function: function::UPLOAD,
            more: true,
            bytes: b"abc",
        };
        let m = pdu(Rosctr::AckData, part);
        assert_eq!(
            Reply::parse(&Message::parse(&m).unwrap()),
            Ok(Reply::Part(part))
        );
    }

    #[test]
    fn userdata_reads_back_as_written() {
        let file = BlockFile {
            block: Block {
                kind: BlockType::Fb,
                number: 42,
            },
            filesystem: Filesystem::Active,
        };
        for request in [
            UserdataRequest::ReadSzl {
                id: SzlId::COMPONENTS,
                index: 7,
            },
            UserdataRequest::ListBlocks,
            UserdataRequest::ListBlocksOfType(BlockType::Sdb),
            UserdataRequest::BlockInfo(file),
            UserdataRequest::Next(Listing::Szl, 9),
            UserdataRequest::Next(Listing::BlocksOfType, 200),
        ] {
            let m = pdu(Rosctr::Userdata, request);
            let message = Message::parse(&m).unwrap();
            let userdata = Userdata::parse(&message).unwrap();
            assert_eq!(UserdataRequest::parse(&userdata), Ok(request));
        }
        let reply = UserdataReply {
            group: Group::CPU,
            subfunction: subfunction::READ_SZL,
            sequence: 3,
            unit: 4,
            more: true,
            result: Ok(Payload::Bytes(b"records")),
        };
        let m = pdu(Rosctr::Userdata, reply);
        assert_eq!(
            UserdataReply::parse(&Message::parse(&m).unwrap()),
            Ok(reply)
        );
        let failure = UserdataReply::failure(&reply.param(), ErrorCode::SZL_UNAVAILABLE);
        let m = pdu(Rosctr::Userdata, failure);
        assert_eq!(
            UserdataReply::parse(&Message::parse(&m).unwrap()),
            Ok(failure)
        );
    }

    #[test]
    fn records_read_back_as_written() {
        let memory = Memory::new();
        let info = BlockInfo {
            security: 3,
            code_time: Timestamp { ms: 1, days: 2 },
            author: *b"author\0\0",
            checksum: 0xbeef,
            ..BlockInfo::new(
                Block {
                    kind: BlockType::Fc,
                    number: 9,
                },
                Language::SCL,
                77,
            )
        };
        let mut b = Vec::new();
        info.write(&mut b);
        assert_eq!(b.len(), BlockInfo::LEN);
        assert_eq!(BlockInfo::parse(&b), Some(info));
        let counts = memory.block_counts();
        let mut b = Vec::new();
        counts.write(&mut b);
        assert_eq!(BlockCounts::parse(&b), Some(counts));
        for szl in [
            Szl::Ids(vec![SzlId::IDS, SzlId::MODE]),
            Szl::Modules(memory.identity.modules.clone()),
            Szl::Components(memory.identity.components.clone()),
            Szl::Mode(ModeStatus {
                event: 0x4302,
                requested: Mode::Run,
                previous: Mode::Stop,
                startup: [1, 2, 3, 4],
                time: [9; 8],
            }),
            Szl::Protection(Protection {
                password_level: 2,
                ..Protection::default()
            }),
        ] {
            let id = match &szl {
                Szl::Ids(_) => SzlId::IDS,
                Szl::Modules(_) => SzlId::MODULES,
                Szl::Components(_) => SzlId::COMPONENTS,
                Szl::Mode(_) => SzlId::MODE,
                Szl::Protection(_) => SzlId::PROTECTION,
            };
            let mut b = Vec::new();
            szl.write(id, 4, &mut b);
            assert_eq!(Some(b.len()), szl.encoded_len());
            let list = SzlList::parse(&b).unwrap();
            assert_eq!((list.id, list.index), (id, 4));
            assert_eq!(list.records(), Some(szl));
        }
    }

    // -- Readers on any bytes ----------------------------------------------

    /// Every reader on every prefix and on random edits of real PDUs:
    /// none panics, and what a reader accepts reads the same again.
    #[test]
    fn readers_take_any_bytes() {
        let items = [db(1, 0, 4), Item::bit(Area::Flags, 3, 5)];
        let file = BlockFile {
            block: Block {
                kind: BlockType::Db,
                number: 3,
            },
            filesystem: Filesystem::Passive,
        };
        let seeds = [
            pdu(Rosctr::Job, ReadRequest(&items)),
            pdu(
                Rosctr::Job,
                WriteRequest(&[(items[0], b"abcd"), (items[1], b"\x01")]),
            ),
            pdu(
                Rosctr::Job,
                DownloadRequest {
                    file,
                    load_len: 10,
                    mc7_len: 2,
                },
            ),
            pdu(Rosctr::Job, ControlRequest::Delete(&[file])),
            pdu(Rosctr::Job, StopRequest),
            pdu(
                Rosctr::Userdata,
                UserdataRequest::ReadSzl {
                    id: SzlId::MODULES,
                    index: 0,
                },
            ),
            pdu(Rosctr::Userdata, UserdataRequest::BlockInfo(file)),
            pdu(
                Rosctr::AckData,
                ReadReply(&[
                    Ok((DataSize::Byte, b"xyz")),
                    Err(ReturnCode::INVALID_ADDRESS),
                ]),
            ),
        ];
        let mut rng = Lcg::new(3);
        let read_all = |b: &[u8]| {
            if let Ok(message) = Message::parse(b) {
                if let Ok(job) = Job::parse(message.param, message.data) {
                    match job {
                        Job::Read(items) => items.iter().for_each(drop),
                        Job::Write(items, values) => {
                            items.iter().for_each(drop);
                            values.iter().for_each(drop);
                        }
                        Job::Control(Control::Insert(b) | Control::Delete(b)) => {
                            b.iter().for_each(drop)
                        }
                        _ => {}
                    }
                }
                if let Ok(Reply::Read(results)) = Reply::parse(&message) {
                    results.iter().for_each(drop);
                }
                if let Ok(userdata) = Userdata::parse(&message) {
                    let _ = UserdataRequest::parse(&userdata);
                }
                let _ = UserdataReply::parse(&message);
                assert_eq!(Message::parse(b), Ok(message));
            }
            let _ = SzlList::parse(b).map(|l| l.records());
            let _ = BlockInfo::parse(b);
            let _ = BlockCounts::parse(b);
            let _ = BlockEntry::parse_all(b);
        };
        for seed in &seeds {
            for end in 0..=seed.len() {
                read_all(&seed[..end]);
            }
            let mut bytes = seed.clone();
            for _ in 0..test_support::rounds(2000) {
                test_support::mutate(&mut rng, &mut bytes);
                read_all(&bytes);
                if bytes.len() > 4 * seed.len() {
                    bytes = seed.clone();
                }
            }
        }
    }

    // -- The server ------------------------------------------------------

    #[test]
    fn reads_and_writes_reach_the_plc() {
        let mut s = Session::open(480, 4);
        let results = s.read(&[
            db(1, 10, 5),
            Item::bit(Area::Inputs, 5, 2),
            db(9, 0, 1),
            db(2, 2, 4),
        ]);
        let memory = Memory::new();
        assert_eq!(results[0].as_deref(), Ok(&memory.dbs[&1][10..15]));
        assert_eq!(results[1], Ok(vec![(memory.inputs[5] >> 2) & 1]));
        assert_eq!(results[2], Err(ReturnCode::OBJECT_MISSING));
        assert_eq!(results[3], Err(ReturnCode::INVALID_ADDRESS));

        let codes = s.write(&[
            (db(1, 100, 3), b"xyz"),
            (Item::bit(Area::Flags, 2, 6), &[1]),
            (db(1, 0, 4), b"no"),
        ]);
        assert_eq!(
            codes,
            [
                ReturnCode::SUCCESS,
                ReturnCode::SUCCESS,
                ReturnCode::TYPE_INCONSISTENT
            ]
        );
        let back = s.read(&[db(1, 100, 3), Item::bytes(Area::Flags, 2, 1), db(1, 0, 4)]);
        assert_eq!(back[0].as_deref(), Ok(&b"xyz"[..]));
        assert_eq!(back[1], Ok(vec![1 << 6]));
        assert_eq!(back[2].as_deref(), Ok(&memory.dbs[&1][..4]));
    }

    #[test]
    fn items_a_cpu_refuses_are_refused_one_by_one() {
        let mut s = Session::open(480, 1);
        let bad_bit = Item {
            count: 2,
            ..Item::bit(Area::Flags, 0, 0)
        };
        let unaligned = Item {
            start: 3,
            ..db(1, 0, 2)
        };
        let results = s.read(&[bad_bit, unaligned, db(1, 0, 0), db(1, 1, 1)]);
        assert_eq!(results[0], Err(ReturnCode::TYPE_INCONSISTENT));
        assert_eq!(results[1], Err(ReturnCode::INVALID_ADDRESS));
        assert_eq!(results[2], Err(ReturnCode::INVALID_ADDRESS));
        assert_eq!(results[3], Ok(vec![Memory::new().dbs[&1][1]]));
    }

    #[test]
    fn an_answer_longer_than_the_pdu_is_refused() {
        let mut s = Session::open(240, 1);
        let (_, job) = s.client.job(&ReadRequest(&[db(1, 0, 230)]));
        assert_eq!(
            s.reply(&job),
            Err(ReplyError::Refused(ErrorCode::WRONG_FRAMES))
        );
        // The most one item can carry in a PDU of 240 is read whole.
        let room = 240 - ACK_HEADER_LEN - 2 - DATA_ITEM_HEADER;
        assert_eq!(
            s.read(&[db(1, 0, room as u16)])[0].as_ref().map(Vec::len),
            Ok(room)
        );
    }

    #[test]
    fn jobs_before_setup_and_unknown_jobs_are_refused() {
        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
        s.send(&cr);
        let (_, read) = s.client.job(&ReadRequest(&[db(1, 0, 1)]));
        assert_eq!(
            s.reply(&read),
            Err(ReplyError::Refused(ErrorCode::INVALID_SEQUENCE))
        );
        let mut s = Session::open(480, 1);
        let unknown = Pdu {
            rosctr: Rosctr::Job,
            reference: 9,
            error: ErrorCode::NONE,
            body: Done(0x77),
        };
        let bytes = s.client.wrap(&unknown);
        assert_eq!(
            s.reply(&bytes),
            Err(ReplyError::Refused(ErrorCode::NOT_IMPLEMENTED))
        );
    }

    #[test]
    fn setup_settles_on_the_least_of_both_and_only_once() {
        let most = Settings::default().most;
        let greedy = Setup {
            amq_calling: 0,
            amq_called: 900,
            pdu: 9000,
        };
        let settled = greedy.negotiate(most);
        assert_eq!(settled.amq_calling, 1);
        assert_eq!(settled.amq_called, most.amq_called);
        assert_eq!(settled.pdu, most.pdu);
        let tiny = Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 20,
        };
        assert_eq!(tiny.negotiate(most).pdu, MIN_PDU);

        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
        s.send(&cr);
        let first = Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 480,
        };
        for asked in [first, greedy] {
            // The second setup is answered with what the first settled.
            let (_, job) = s.client.job(&SetupRequest(asked));
            let m = s.message(&job);
            let got = Reply::parse(&Message::parse(&m).unwrap());
            assert_eq!(got, Ok(Reply::Setup(first)));
        }
        assert_eq!(s.h.layer().upper().negotiated(), Some(first));
    }

    #[test]
    fn a_station_refuses_requests_for_another_rack_and_slot() {
        let settings = Settings {
            station: Some(Station { rack: 0, slot: 2 }),
            ..Settings::default()
        };
        let mut s = Session::with(Budget::new(1 << 20), settings);
        let cr = s.client.connect(&[1, 0], &[1, 3], 1024);
        assert_eq!(
            s.send(&cr),
            [ClientEvent::Disconnected {
                reason: cotp::reason::SESSION_ENTITY_NOT_ATTACHED
            }]
        );
        assert!(s.h.ended());
        let mut s = Session::with(Budget::new(1 << 20), settings);
        let cr = s.client.connect(&[1, 0], &[3, 2], 1024);
        assert!(matches!(
            s.send(&cr).as_slice(),
            [ClientEvent::Confirmed { .. }]
        ));
    }

    #[test]
    fn segmented_messages_are_put_back_together() {
        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 128);
        assert_eq!(s.send(&cr), [ClientEvent::Confirmed { tpdu_size: 128 }]);
        let (_, setup) = s.client.job(&SetupRequest(Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 960,
        }));
        s.message(&setup);
        // A write of 300 bytes goes in three TPDUs of 128 and comes back
        // in as many.
        let data: Vec<u8> = (0..300).map(|i| i as u8).collect();
        let (_, write) = s.client.job(&WriteRequest(&[(db(1, 0, 300), &data)]));
        assert!(write.len() > 2 * 128);
        let m = s.message(&write);
        assert!(matches!(
            Reply::parse(&Message::parse(&m).unwrap()),
            Ok(Reply::Write(_))
        ));
        assert_eq!(s.read(&[db(1, 0, 300)])[0].as_deref(), Ok(&data[..]));
        // Byte by byte, too.
        let (_, read) = s.client.job(&ReadRequest(&[db(1, 0, 150)]));
        let mut events = Vec::new();
        for b in &read {
            events.extend(s.send(std::slice::from_ref(b)));
        }
        assert!(matches!(events.as_slice(), [ClientEvent::Message(_)]));
    }

    #[test]
    fn a_message_past_the_pdu_closes_the_connection() {
        let mut s = Session::open(240, 1);
        let data = vec![0u8; 300];
        let (_, write) = s.client.job(&WriteRequest(&[
            (db(1, 0, 150), &data[..150]),
            (db(1, 0, 150), &data[..150]),
        ]));
        assert!(s.send(&write).is_empty());
        assert!(s.h.ended());
    }

    #[test]
    fn other_protocols_and_broken_streams_close_the_connection() {
        // S7comm-plus.
        let mut s = Session::open(480, 1);
        let mut plus = Vec::new();
        write_segment(
            &mut plus,
            &[PLUS_PROTOCOL_ID, 1, 0, 0, 0, 0, 0, 0, 0, 0],
            true,
        );
        assert!(s.send(&plus).is_empty());
        assert!(s.h.ended());
        // Not TPKT.
        let mut s = Session::open(480, 1);
        assert!(s.send(b"GET / HTTP/1.1\r\n\r\n").is_empty());
        assert!(s.h.ended());
        // A TPDU no class 0 reader takes is answered with an error TPDU.
        let mut s = Session::with(Budget::new(1 << 20), Settings::default());
        let events = s.send(&[3, 0, 0, 7, 2, 0x10, 0]);
        assert!(matches!(events.as_slice(), [ClientEvent::Rejected { .. }]));
        assert!(s.h.ended());
    }

    #[test]
    fn the_system_status_list_comes_from_the_plc() {
        let mut s = Session::open(240, 1);
        let memory = Memory::new();
        let modules = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::MODULES,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        let list = SzlList::parse(&modules).unwrap();
        assert_eq!(
            list.records(),
            Some(Szl::Modules(memory.identity.modules.clone()))
        );
        // Forty component records do not fit one PDU of 240.
        let components = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::COMPONENTS,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        assert!(components.len() > 240);
        let list = SzlList::parse(&components).unwrap();
        assert_eq!(
            list.records(),
            Some(Szl::Components(memory.identity.components.clone()))
        );
        let one = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::COMPONENT,
                    index: 5,
                },
                Listing::Szl,
            )
            .unwrap();
        assert_eq!(
            SzlList::parse(&one).unwrap().records(),
            Some(Szl::Components(vec![memory.identity.components[4]]))
        );
        let mode = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::MODE,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        assert_eq!(
            SzlList::parse(&mode).unwrap().records(),
            Some(Szl::Mode(ModeStatus::of(Mode::Run)))
        );
        assert_eq!(
            s.list(
                UserdataRequest::ReadSzl {
                    id: SzlId(0x0a00),
                    index: 0
                },
                Listing::Szl
            ),
            Err(ErrorCode::SZL_UNAVAILABLE)
        );
        // A follow-up nothing is pending for.
        assert_eq!(
            s.list(UserdataRequest::Next(Listing::Szl, 77), Listing::Szl),
            Err(ErrorCode::SZL_UNAVAILABLE)
        );
    }

    #[test]
    fn blocks_are_listed_and_described() {
        let mut s = Session::open(240, 1);
        let memory = Memory::new();
        let (_, list) = s.client.userdata(&UserdataRequest::ListBlocks);
        let m = s.message(&list);
        let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
        let counts = BlockCounts::parse(reply.result.unwrap().bytes().unwrap()).unwrap();
        assert_eq!(counts, memory.block_counts());
        // Three hundred data blocks take several PDUs.
        let dbs = s
            .list(
                UserdataRequest::ListBlocksOfType(BlockType::Db),
                Listing::BlocksOfType,
            )
            .unwrap();
        let entries = BlockEntry::parse_all(&dbs).unwrap();
        assert_eq!(entries, memory.blocks(BlockType::Db));
        assert_eq!(
            s.list(
                UserdataRequest::ListBlocksOfType(BlockType::Sfc),
                Listing::BlocksOfType
            ),
            Err(ErrorCode::NO_MORE_BLOCKS)
        );
        let ob1 = Block {
            kind: BlockType::Ob,
            number: 1,
        };
        let file = BlockFile {
            block: ob1,
            filesystem: Filesystem::Active,
        };
        let (_, info) = s.client.userdata(&UserdataRequest::BlockInfo(file));
        let m = s.message(&info);
        let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
        let info = BlockInfo::parse(reply.result.unwrap().bytes().unwrap()).unwrap();
        assert_eq!(info, memory.block_info(ob1).unwrap());
        let missing = BlockFile {
            block: Block {
                kind: BlockType::Fc,
                number: 1,
            },
            ..file
        };
        let (_, info) = s.client.userdata(&UserdataRequest::BlockInfo(missing));
        let m = s.message(&info);
        let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
        assert_eq!(
            reply.result.map(|_| ()),
            Err((ErrorCode::BLOCK_NOT_FOUND, ReturnCode::OBJECT_MISSING))
        );
    }

    #[test]
    fn a_block_uploads_a_pdu_at_a_time() {
        let mut s = Session::open(240, 1);
        let ob1 = Block {
            kind: BlockType::Ob,
            number: 1,
        };
        let file = BlockFile {
            block: ob1,
            filesystem: Filesystem::Active,
        };
        let (_, start) = s.client.job(&StartUploadRequest(file));
        let m = s.message(&start);
        let Ok(Reply::UploadStarted(started)) = Reply::parse(&Message::parse(&m).unwrap()) else {
            panic!("start upload is answered with a session");
        };
        let want = Memory::new().blocks[&ob1].clone();
        assert_eq!(started.len as usize, want.len());
        // A second upload waits for the first to end.
        let (_, again) = s.client.job(&StartUploadRequest(file));
        assert_eq!(
            s.reply(&again),
            Err(ReplyError::Refused(ErrorCode::NO_PARALLEL_UPLOAD))
        );
        let mut got = Vec::new();
        loop {
            let (_, part) = s.client.job(&UploadRequest {
                id: started.id,
                end: false,
            });
            let m = s.message(&part);
            let Ok(Reply::Part(part)) = Reply::parse(&Message::parse(&m).unwrap()) else {
                panic!("an upload job is answered with a part");
            };
            assert!(m.len() <= 240);
            got.extend_from_slice(part.bytes);
            if !part.more {
                break;
            }
        }
        assert_eq!(got, want);
        let (_, wrong) = s.client.job(&UploadRequest {
            id: started.id + 1,
            end: true,
        });
        assert_eq!(
            s.reply(&wrong),
            Err(ReplyError::Refused(ErrorCode::INVALID_SEQUENCE))
        );
        let (_, end) = s.client.job(&UploadRequest {
            id: started.id,
            end: true,
        });
        assert!(s.reply(&end).is_ok());
        let missing = BlockFile {
            block: Block {
                kind: BlockType::Fb,
                number: 9,
            },
            ..file
        };
        let (_, start) = s.client.job(&StartUploadRequest(missing));
        assert_eq!(
            s.reply(&start),
            Err(ReplyError::Refused(ErrorCode::BLOCK_NOT_FOUND))
        );
    }

    /// Runs a download of `block` in parts of `part` bytes, the client
    /// answering each download job of the PLC, and returns how the PLC
    /// ended it.
    fn download(
        s: &mut Session,
        file: BlockFile,
        declared: usize,
        block: &[u8],
        part: usize,
    ) -> ErrorCode {
        let request = DownloadRequest {
            file,
            load_len: declared as u32,
            mc7_len: block.len() as u32,
        };
        let (_, job) = s.client.job(&request);
        let mut events = s.send(&job);
        let mut sent = 0;
        loop {
            let mut next = Vec::new();
            for event in events {
                let ClientEvent::Message(m) = event else {
                    panic!("only messages come, not {event:?}");
                };
                let message = Message::parse(&m).unwrap();
                match message.header.rosctr {
                    Rosctr::AckData => {
                        assert_eq!(
                            Reply::parse(&message),
                            Ok(Reply::Done(function::REQUEST_DOWNLOAD))
                        )
                    }
                    Rosctr::Job => match Job::parse(message.param, message.data).unwrap() {
                        Job::DownloadBlock(f) => {
                            assert_eq!(f, file);
                            let end = block.len().min(sent + part);
                            let answer = BlockPart {
                                function: function::DOWNLOAD_BLOCK,
                                more: end < block.len(),
                                bytes: &block[sent..end],
                            };
                            sent = end;
                            next.push(s.client.answer(message.header.reference, &answer));
                        }
                        Job::DownloadEnded(f, error) => {
                            assert_eq!(f, file);
                            let bytes = s
                                .client
                                .answer(message.header.reference, &Done(function::DOWNLOAD_ENDED));
                            assert!(s.send(&bytes).is_empty());
                            return error;
                        }
                        other => panic!("the PLC sends download jobs, not {other:?}"),
                    },
                    other => panic!("unexpected {other:?}"),
                }
            }
            assert!(!next.is_empty(), "the download goes on");
            events = next.iter().flat_map(|b| s.send(b)).collect();
        }
    }

    #[test]
    fn a_download_is_pulled_by_the_plc() {
        let mut s = Session::open(240, 2);
        let file = BlockFile {
            block: Block {
                kind: BlockType::Fc,
                number: 12,
            },
            filesystem: Filesystem::Passive,
        };
        let block: Vec<u8> = (0..1000u32).map(|i| (i % 253) as u8).collect();
        assert_eq!(
            download(&mut s, file, block.len(), &block, 200),
            ErrorCode::NONE
        );
        assert_eq!(
            s.h.layer().upper().plc().downloaded,
            vec![(file, block.clone())]
        );
        assert_eq!(s.h.layer().upper().held(), 0, "the block is let go");
        // More than declared is refused, and the world gets nothing.
        assert_eq!(
            download(&mut s, file, 10, &block[..20], 8),
            ErrorCode::TRANSFER_FAILED
        );
        assert_eq!(
            download(&mut s, file, 30, &block[..20], 8),
            ErrorCode::TRANSFER_FAILED
        );
        assert_eq!(s.h.layer().upper().plc().downloaded.len(), 1);
        let (_, insert) = s.client.job(&ControlRequest::Insert(&[file]));
        assert!(s.reply(&insert).is_ok());
        assert_eq!(s.h.layer().upper().plc().inserted, vec![file.block]);
    }

    #[test]
    fn stop_and_start_reach_the_plc() {
        let mut s = Session::open(480, 1);
        let (_, start) = s.client.job(&ControlRequest::Start(Restart::Warm));
        assert_eq!(
            s.reply(&start),
            Err(ReplyError::Refused(ErrorCode::WRONG_MODE))
        );
        let (_, stop) = s.client.job(&StopRequest);
        assert!(s.reply(&stop).is_ok());
        assert_eq!(s.h.layer().upper().plc().mode, Mode::Stop);
        let mode = s
            .list(
                UserdataRequest::ReadSzl {
                    id: SzlId::MODE,
                    index: 0,
                },
                Listing::Szl,
            )
            .unwrap();
        assert_eq!(
            SzlList::parse(&mode).unwrap().records(),
            Some(Szl::Mode(ModeStatus::of(Mode::Stop)))
        );
        let (_, start) = s.client.job(&ControlRequest::Start(Restart::Cold));
        assert!(s.reply(&start).is_ok());
        assert_eq!(s.h.layer().upper().plc().mode, Mode::Run);
        let (_, compress) = s.client.job(&ControlRequest::Compress);
        assert_eq!(
            s.reply(&compress),
            Err(ReplyError::Refused(ErrorCode::NOT_IMPLEMENTED))
        );
    }

    #[test]
    fn jobs_past_the_amq_wait_until_answers_go_out() {
        let mut s = Session::open(480, 2);
        s.h.withhold();
        let mut bytes = Vec::new();
        for i in 0..5 {
            bytes.extend(s.client.job(&ReadRequest(&[db(1, i, 1)])).1);
        }
        s.h.push(&bytes).unwrap();
        assert!(s.h.output().is_empty());
        let server = s.h.layer().upper();
        assert!(server.answers <= 2, "the server holds at most the AmQ");
        // The answers the transport and its peer hold besides are a fixed
        // few; the rest of the jobs wait unread.
        assert!(server.plc().reads < 5, "jobs past the AmQ wait");
        s.h.allow_all().unwrap();
        let out = s.h.take_output();
        let events = s.client.push(&out).unwrap();
        assert_eq!(events.len(), 5, "every job is answered once answers go out");
        assert_eq!(s.h.layer().upper().plc().reads, 5);
    }

    #[test]
    fn a_budget_with_no_room_for_an_answer_answers_out_of_memory() {
        let mut s = Session::open(480, 1);
        let (_, read) = s.client.job(&ReadRequest(&[db(1, 0, 150)]));
        // Room for the job and an acknowledgement, not the read's answer.
        let room = s.budget.limit() - s.budget.used();
        let hold = s.h.hold(s.budget.charge(room - 2 * read.len()).unwrap());
        let m = s.message(&read);
        assert_eq!(
            Reply::parse(&Message::parse(&m).unwrap()),
            Err(ReplyError::Refused(ErrorCode::OUT_OF_MEMORY))
        );
        drop(hold);
        assert_eq!(
            s.read(&[db(1, 0, 150)])[0].as_deref(),
            Ok(&Memory::new().dbs[&1][..150])
        );
    }

    #[test]
    fn a_download_with_no_room_for_its_block_is_refused() {
        let file = BlockFile {
            block: Block {
                kind: BlockType::Db,
                number: 4,
            },
            filesystem: Filesystem::Passive,
        };
        let request = DownloadRequest {
            file,
            load_len: MAX_DOWNLOAD,
            mc7_len: 1,
        };
        let mut s = Session::with(Budget::new(64 * 1024), Settings::default());
        let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
        s.send(&cr);
        let (_, setup) = s.client.job(&SetupRequest(Setup {
            amq_calling: 1,
            amq_called: 1,
            pdu: 480,
        }));
        s.message(&setup);
        let (_, job) = s.client.job(&request);
        assert_eq!(
            s.reply(&job),
            Err(ReplyError::Refused(ErrorCode::OUT_OF_MEMORY))
        );
        assert_eq!(s.h.layer().upper().held(), 0);
        // With room, the same request starts a download: its answer and the
        // PLC's first download job.
        let mut s = Session::open(480, 1);
        let (_, job) = s.client.job(&request);
        assert_eq!(s.send(&job).len(), 2);
        assert!(s.h.layer().upper().held() >= MAX_DOWNLOAD as usize);
    }

    #[test]
    fn a_budget_with_no_room_at_all_reads_nothing_until_memory_frees() {
        let mut s = Session::open(480, 1);
        let room = s.budget.limit() - s.budget.used();
        let hold = s.h.hold(s.budget.charge(room).unwrap());
        let (_, write) = s.client.job(&WriteRequest(&[(db(1, 0, 2), b"ab")]));
        assert!(s.send(&write).is_empty());
        let before = Memory::new().dbs[&1][..2].to_vec();
        assert_eq!(
            s.h.layer().upper().plc().dbs[&1][..2],
            before[..],
            "nothing changed"
        );
        drop(hold);
        s.h.settle().unwrap();
        let out = s.h.take_output();
        let events = s.client.push(&out).unwrap();
        assert!(matches!(events.as_slice(), [ClientEvent::Message(_)]));
        assert_eq!(&s.h.layer().upper().plc().dbs[&1][..2], b"ab");
    }

    #[test]
    fn a_closed_connection_gives_back_everything_it_was_charged() {
        let budget = Budget::new(1 << 22);
        {
            let mut s = Session::with(budget.clone(), Settings::default());
            let cr = s.client.connect(&[1, 0], &[1, 2], 1024);
            s.send(&cr);
            let (_, setup) = s.client.job(&SetupRequest(Setup {
                amq_calling: 1,
                amq_called: 1,
                pdu: 240,
            }));
            s.message(&setup);
            // A fragmented list left half read, and a download left open.
            let (_, list) = s
                .client
                .userdata(&UserdataRequest::ListBlocksOfType(BlockType::Db));
            s.message(&list);
            let file = BlockFile {
                block: Block {
                    kind: BlockType::Db,
                    number: 4,
                },
                filesystem: Filesystem::Passive,
            };
            let (_, job) = s.client.job(&DownloadRequest {
                file,
                load_len: 5000,
                mc7_len: 1,
            });
            s.send(&job);
            assert!(s.h.layer().upper().held() > 5000);
            s.h.end().unwrap();
        }
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_memory_only_plc_answers_with_the_defaults() {
        struct Bare([u8; 16]);
        impl Plc for Bare {
            fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
                let at = item.byte_offset() as usize;
                out.copy_from_slice(
                    self.0
                        .get(at..at + out.len())
                        .ok_or(ReturnCode::INVALID_ADDRESS)?,
                );
                Ok(())
            }
            fn write(&mut self, _: &Item, _: &[u8]) -> Result<(), ReturnCode> {
                Err(ReturnCode::ACCESS_DENIED)
            }
        }
        let stack = stack(
            Bare([5; 16]),
            Settings::default(),
            TransportSettings::default(),
        );
        let mut h = Harness::with_budget(Seed::from_u64(1), stack, Budget::new(1 << 20));
        let mut client = Client::new();
        h.push(&client.connect(&[1, 0], &[1, 2], 1024)).unwrap();
        h.push(
            &client
                .job(&SetupRequest(Setup {
                    amq_calling: 1,
                    amq_called: 1,
                    pdu: 240,
                }))
                .1,
        )
        .unwrap();
        h.push(
            &client
                .userdata(&UserdataRequest::ReadSzl {
                    id: SzlId::IDS,
                    index: 0,
                })
                .1,
        )
        .unwrap();
        h.push(&client.job(&StopRequest).1).unwrap();
        let events = client.push(&h.take_output()).unwrap();
        let messages: Vec<&Vec<u8>> = events
            .iter()
            .filter_map(|e| match e {
                ClientEvent::Message(m) => Some(m),
                _ => None,
            })
            .collect();
        assert_eq!(messages.len(), 3);
        let ids = UserdataReply::parse(&Message::parse(messages[1]).unwrap()).unwrap();
        let list = SzlList::parse(ids.result.unwrap().bytes().unwrap()).unwrap();
        assert_eq!(list.records(), Some(Szl::Ids(STANDARD_IDS.to_vec())));
        assert_eq!(
            Reply::parse(&Message::parse(messages[2]).unwrap()),
            Err(ReplyError::Refused(ErrorCode::NOT_IMPLEMENTED))
        );
    }

    // -- Costed replays --------------------------------------------------
    //
    // Every step of these sessions is costed with
    // verification/resources/cost.rs (verification/README.md, "Resource
    // properties"; the bounds are in verification/s7/README.md). A step's
    // charge is what the connection's budget held before it; what the step
    // charges besides is read from the budget after it, with the message it
    // took in, which it charged and dropped.

    use crate::cost::{Charged, Costs, Linear};
    use fictionet::stdlib::layer::FIRST_PLACES;

    /// One byte asked for each byte of input, and the charge besides.
    const COPY_ONCE: Linear = Linear {
        num: 1,
        den: 1,
        fixed: 0,
    };

    /// The places the server's queue first grows to, once a session: the
    /// first step that queues an answer allocates them.
    const QUEUE_PLACES: usize = FIRST_PLACES * size_of::<Outgoing>();

    /// A PLC whose answers allocate nothing of their own: memory, the
    /// mode record, a block it uploads, and downloads it takes.
    struct Flat {
        flags: [u8; 256],
        block: [u8; 700],
    }

    impl Plc for Flat {
        fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
            let at = item.byte_offset() as usize;
            out.copy_from_slice(
                self.flags
                    .get(at..at + out.len())
                    .ok_or(ReturnCode::INVALID_ADDRESS)?,
            );
            Ok(())
        }
        fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), ReturnCode> {
            let at = item.byte_offset() as usize;
            self.flags
                .get_mut(at..at + data.len())
                .ok_or(ReturnCode::INVALID_ADDRESS)?
                .copy_from_slice(data);
            Ok(())
        }
        fn szl(&mut self, id: SzlId, _index: u16) -> Result<Szl, ErrorCode> {
            match id {
                SzlId::MODE => Ok(Szl::Mode(ModeStatus::of(Mode::Run))),
                SzlId::PROTECTION => Ok(Szl::Protection(Protection::default())),
                _ => Err(ErrorCode::SZL_UNAVAILABLE),
            }
        }
        fn block_len(&mut self, _block: Block) -> Result<usize, ErrorCode> {
            Ok(self.block.len())
        }
        fn upload(
            &mut self,
            _block: Block,
            offset: usize,
            out: &mut [u8],
        ) -> Result<(), ErrorCode> {
            out.copy_from_slice(&self.block[offset..offset + out.len()]);
            Ok(())
        }
        fn download(&mut self, _file: BlockFile, _bytes: &[u8]) -> Result<(), ErrorCode> {
            Ok(())
        }
    }

    /// The PDU of `body`, as a client sends it.
    fn wire<B: Body>(rosctr: Rosctr, reference: u16, body: B) -> Vec<u8> {
        Pdu {
            rosctr,
            reference,
            error: ErrorCode::NONE,
            body,
        }
        .to_bytes()
        .unwrap()
    }

    /// Takes `message` into `server` as one costed step: the message is
    /// charged and copied in, handled, dropped, and what the server queued
    /// is taken out and kept, as the transport takes it.
    fn costed(
        costs: &mut Costs,
        server: &mut Server<Flat>,
        budget: &Budget,
        message: &[u8],
        fixed: usize,
        sent: &mut Vec<TransportCommand>,
    ) {
        let before = budget.used();
        let linear = Linear { fixed, ..COPY_ONCE };
        let handled = costs.step(message.len(), before, linear, || {
            let held = server.held();
            let bytes = ChargedBytes::copy_of(budget, message).expect("room");
            let handled = server.message(budget, &bytes);
            drop(bytes);
            // What the step charged: what the budget holds now, past what
            // it held, with what the step let go of what it held (a
            // download's block, a list fetched to its end) and the message.
            let released = held.saturating_sub(server.held());
            let charged = (budget.used() + released).saturating_sub(before) + message.len();
            Charged::new(matches!(handled, Ok(Handled::Done)), charged)
        });
        assert!(handled, "the step is handled");
        while let Some(out) = server.queue.as_mut().and_then(ChargedDeque::pop_front) {
            if out.answers_job {
                server.answers -= 1;
            }
            sent.push(out.command);
        }
    }

    /// The answers in `sent`, as PDUs.
    fn answers(sent: &[TransportCommand]) -> Vec<&ChargedBytes> {
        sent.iter()
            .filter_map(|c| match c {
                TransportCommand::Message(m) => Some(m),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn costed_server_sessions_stay_within_their_charge_and_copy_linearly() {
        let mut all = Costs::new("s7 server sessions");
        for pdu in [240u16, 480, 960] {
            let budget = Budget::new(1 << 22);
            let mut costs = Costs::new(format!("s7 server, PDU {pdu}"));
            let mut server = Server::new(
                Flat {
                    flags: [7; 256],
                    block: [9; 700],
                },
                Settings::default(),
            );
            server.stage = Stage::Setup;
            let mut sent = Vec::new();
            let setup = wire(
                Rosctr::Job,
                1,
                SetupRequest(Setup {
                    amq_calling: 1,
                    amq_called: 1,
                    pdu,
                }),
            );
            costed(
                &mut costs,
                &mut server,
                &budget,
                &setup,
                QUEUE_PLACES,
                &mut sent,
            );
            // Reads of every length that fits, and writes.
            for len in [1u16, 2, 17, 64, 200] {
                let read = wire(
                    Rosctr::Job,
                    2,
                    ReadRequest(&[Item::bytes(Area::Flags, 0, len)]),
                );
                costed(&mut costs, &mut server, &budget, &read, 0, &mut sent);
                let data = vec![len as u8; usize::from(len)];
                let write = wire(
                    Rosctr::Job,
                    3,
                    WriteRequest(&[(Item::bytes(Area::Flags, 0, len), &data)]),
                );
                costed(&mut costs, &mut server, &budget, &write, 0, &mut sent);
            }
            // The mode and protection records, and one not there.
            for id in [SzlId::MODE, SzlId::PROTECTION, SzlId::COMPONENTS] {
                let request = wire(
                    Rosctr::Userdata,
                    4,
                    UserdataRequest::ReadSzl { id, index: 4 },
                );
                costed(&mut costs, &mut server, &budget, &request, 0, &mut sent);
            }
            // An upload in parts.
            let file = BlockFile {
                block: Block {
                    kind: BlockType::Ob,
                    number: 1,
                },
                filesystem: Filesystem::Active,
            };
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 5, StartUploadRequest(file)),
                0,
                &mut sent,
            );
            let id = match Reply::parse(&Message::parse(answers(&sent).last().unwrap()).unwrap()) {
                Ok(Reply::UploadStarted(started)) => started.id,
                other => panic!("an upload starts, not {other:?}"),
            };
            loop {
                costed(
                    &mut costs,
                    &mut server,
                    &budget,
                    &wire(Rosctr::Job, 6, UploadRequest { id, end: false }),
                    0,
                    &mut sent,
                );
                let last = answers(&sent).last().copied().unwrap();
                let Ok(Reply::Part(part)) = Reply::parse(&Message::parse(last).unwrap()) else {
                    panic!("an upload part");
                };
                if !part.more {
                    break;
                }
            }
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 7, UploadRequest { id, end: true }),
                0,
                &mut sent,
            );
            // A download of 600 bytes the PLC pulls in parts of 150.
            let request = DownloadRequest {
                file,
                load_len: 600,
                mc7_len: 1,
            };
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 8, request),
                0,
                &mut sent,
            );
            let block = [5u8; 600];
            for at in (0..600).step_by(150) {
                let job = Message::parse(answers(&sent).last().unwrap())
                    .unwrap()
                    .header
                    .reference;
                let part = BlockPart {
                    function: function::DOWNLOAD_BLOCK,
                    more: at + 150 < 600,
                    bytes: &block[at..at + 150],
                };
                costed(
                    &mut costs,
                    &mut server,
                    &budget,
                    &wire(Rosctr::AckData, job, part),
                    0,
                    &mut sent,
                );
            }
            let ended = Message::parse(answers(&sent).last().unwrap())
                .unwrap()
                .header
                .reference;
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::AckData, ended, Done(function::DOWNLOAD_ENDED)),
                0,
                &mut sent,
            );
            assert_eq!(server.held(), 0, "the download is let go");
            // Jobs refused.
            costed(
                &mut costs,
                &mut server,
                &budget,
                &wire(Rosctr::Job, 9, Done(0x77)),
                0,
                &mut sent,
            );
            costs.print();
            all.absorb(&costs);
        }
        all.print();
    }

    #[test]
    fn costed_reassembly_stays_within_its_charge_and_copies_linearly() {
        let mut all = Costs::new("s7 reassembly");
        for (limit, piece) in [(240usize, 1usize), (240, 125), (960, 61), (960, 960)] {
            let budget = Budget::new(1 << 20);
            let mut costs = Costs::new(format!("s7 reassembly, limit {limit}, pieces of {piece}"));
            let mut message = None;
            for round in 0..3 {
                let mut taken = 0;
                while taken < limit {
                    let n = piece.min(limit - taken);
                    let last = taken + n == limit;
                    let data = vec![round as u8; n];
                    let before = budget.used();
                    let took = costs.step(n, before, COPY_ONCE, || {
                        let segment = reassemble(&mut message, &budget, &data, last, limit);
                        let charged = budget.used().saturating_sub(before);
                        // The taker reads the whole message and drops it.
                        let took = match segment {
                            Segment::Whole(whole) => {
                                last && whole.len() == limit
                                    && whole.iter().all(|b| *b == round as u8)
                            }
                            Segment::Pending => !last,
                            Segment::Wait | Segment::TooLong => false,
                        };
                        Charged::new(took, charged)
                    });
                    assert!(took, "a segment within the limit is taken");
                    taken += n;
                }
            }
            costs.print();
            all.absorb(&costs);
        }
        all.print();
    }
}
