//! TPKT and COTP: reading and writing ISO transport packets on TCP, with no
//! I/O.
//!
//! `Tpdu` reads and writes complete values, while `Tpdus` and `messages`
//! compose TPKT decoding and segment reassembly. These helpers do not implement
//! connection establishment as a session, a server layer, or a live TCP transport.
//!
//! ISO transport (COTP, the connection-oriented transport protocol) runs
//! under Siemens S7 PLCs, IEC 61850 substations, ICCP links between control
//! centers, and the start of every RDP session. On TCP, usually port 102
//! (3389 for RDP), each transport message (a TPDU) travels in a TPKT: a
//! 4-byte header with a version and a length. This module follows RFC 1006
//! for TPKT and ITU-T X.224 (ISO 8073) for the TPDUs of class 0, the class
//! RFC 1006 uses: connection request and confirm, data, disconnect request,
//! and error.
//!
//! Nothing here reads a socket. A world that plays a server pushes bytes
//! from a TCP connection into a [`Stream<Tpdus>`](fictionet::stdlib::codec::Stream) and
//! gets each packet's TPDU back. Data TPDUs carry a message in segments;
//! [`messages`] puts them back together, and [`segment`] cuts a message
//! into them. Which TSAPs exist, what TPDU size to accept, and what the
//! data means are up to world code.
//!
//! [`over_tpkt`] wraps TPDUs in TPKT packets and writes segmented messages.
//! [`Tpdu::parse`] and [`Wire::parse`] accept at most [`MAX_TPDU`] bytes,
//! including the TPDU header. Larger inputs return [`Error::TpduTooLong`]
//! before header checks or allocation. [`over_tpkt::tpdu`] uses the same
//! bound, including for hand-built packets. There is no unbounded parser.
//!
//! ```
//! use fictionet::stdlib::{codec::{Assembled, Stream, finish, pump}, protocols::{cotp, tpkt}};
//!
//! let bytes = cotp::over_tpkt::write_message(b"hello", 128).unwrap();
//! let mut stream = Stream::new(cotp::messages(tpkt::MAX_PACKET, cotp::MAX_MESSAGE));
//! let mut items = Vec::new();
//! for byte in bytes.chunks(1) {
//!     pump(&mut stream, byte, |item| items.push(item)).unwrap();
//! }
//! finish(&mut stream, |item| items.push(item)).unwrap();
//! assert_eq!(items, vec![Assembled::Message(b"hello".to_vec())]);
//!
//! // A single data TPDU can also be read through the packet conversion.
//! let packet = tpkt::Packet::new(vec![2, 0xf0, 0x80, b'h', b'i']);
//! let Ok(cotp::Tpdu::Data(data)) = cotp::over_tpkt::tpdu(&packet) else { panic!() };
//! let mut messages = cotp::Reassembler::new();
//! assert_eq!(messages.push(&data), Ok(Some(b"hi".to_vec())));
//! assert_eq!(cotp::over_tpkt::write_message(b"ok", 1024).unwrap(), [3, 0, 0, 9, 2, 0xf0, 0x80, b'o', b'k']);
//! ```
//!
//! A TPDU this module cannot read gives a [`Error`] that
//! [`ErrorTpdu::rejecting`] turns into the error TPDU a real stack sends.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::cotp::{Reassembler, Tpdu, over_tpkt, tpdus};
//! use fictionet::stdlib::protocols::tpkt;
//!
//! let mut decoder = Stream::new(tpdus(tpkt::MAX_PACKET));
//! // A connection request: source reference 1, class 0, TPDU size 1024
//! // (code 10), calling TSAP 01 00 and called TSAP 01 02.
//! let bytes = [3, 0, 0, 22, 17, 0xe0, 0, 0, 0, 1, 0, 0xc0, 1, 10, 0xc1, 2, 1, 0, 0xc2, 2, 1, 2];
//! assert_eq!(decoder.push(&bytes), bytes.len());
//! let tpdu = decoder.next().unwrap().unwrap();
//! let Ok(Tpdu::ConnectionRequest(request)) = tpdu else { panic!() };
//! assert_eq!(request.called_tsap(), Some(&[1, 2][..]));
//! assert_eq!(request.tpdu_size(), Some(1024));
//!
//! // Accept it with source reference 0x4242, echoing its parameters.
//! let confirm = Tpdu::ConnectionConfirm(request.confirm(0x4242).unwrap());
//! assert_eq!(
//!     over_tpkt::from_tpdu(&confirm).unwrap().to_bytes().unwrap(),
//!     [3, 0, 0, 22, 17, 0xd0, 0, 1, 0x42, 0x42, 0, 0xc0, 1, 10, 0xc1, 2, 1, 0, 0xc2, 2, 1, 2]
//! );
//!
//! // Then a message, "hi", in one data TPDU marked as the last.
//! let bytes = [3, 0, 0, 9, 2, 0xf0, 0x80, b'h', b'i'];
//! assert_eq!(decoder.push(&bytes), bytes.len());
//! let tpdu = decoder.next().unwrap().unwrap();
//! let Ok(Tpdu::Data(data)) = tpdu else { panic!() };
//! let mut messages = Reassembler::new();
//! assert_eq!(messages.push(&data), Ok(Some(b"hi".to_vec())));
//! ```

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::{
    codec::{Assemble, Decode, Fragment, Map, Wire},
    protocols::tpkt,
};

/// The TCP port ISO transport servers listen on.
pub const PORT: u16 = tpkt::PORT;
/// The shortest TPDU: a data TPDU's 3-byte header with no data.
pub const MIN_TPDU: usize = tpkt::MIN_PAYLOAD;
/// The longest TPDU one packet can carry.
pub const MAX_TPDU: usize = tpkt::MAX_PAYLOAD;
/// The largest length indicator: the most header bytes after the first.
/// The value 255 is reserved.
pub const MAX_HEADER: usize = 254;
/// The longest parameter value: its length is one byte.
pub const MAX_PARAMETER: usize = 255;
/// The TPDU size on TCP when a connection request names none. RFC 1006
/// raises it to the largest TPDU a packet carries.
pub const DEFAULT_TPDU_SIZE: usize = MAX_TPDU;
/// The TPDU size ISO 8073 class 0 uses on other networks when a connection
/// request names none.
pub const ISO_DEFAULT_TPDU_SIZE: usize = 128;
/// The largest TPDU size parameter class 0 allows. X.224 does not allow
/// 4096 or 8192 in class 0.
pub const MAX_CLASS0_TPDU_SIZE: usize = 2048;
/// The longest message a [`Reassembler`] will put back together.
pub const MAX_MESSAGE: usize = 1 << 20;

/// TPDU codes: the high four bits of a TPDU's second byte.
pub mod code {
    /// Connection request (CR). The low four bits are the credit.
    pub const CONNECTION_REQUEST: u8 = 0xe0;
    /// Connection confirm (CC). The low four bits are the credit.
    pub const CONNECTION_CONFIRM: u8 = 0xd0;
    /// Disconnect request (DR).
    pub const DISCONNECT_REQUEST: u8 = 0x80;
    /// Data (DT).
    pub const DATA: u8 = 0xf0;
    /// Error (ER), also called TPDU error.
    pub const ERROR: u8 = 0x70;
    /// Set in a data TPDU's third byte on the last segment of a message.
    pub const EOT: u8 = 0x80;
}

/// Parameter codes in the variable part of a TPDU's header.
pub mod parameter {
    /// In CR and CC: the TPDU size, as a power of two from 7 to 13.
    pub const TPDU_SIZE: u8 = 0xc0;
    /// In CR and CC: the calling transport selector (TSAP).
    pub const CALLING_TSAP: u8 = 0xc1;
    /// In CR and CC: the called transport selector (TSAP).
    pub const CALLED_TSAP: u8 = 0xc2;
    /// In CR: the classes the caller accepts besides its preferred one,
    /// one byte each, with the class in the high four bits. A class 0
    /// request does not carry it.
    pub const ALTERNATIVE_CLASSES: u8 = 0xc7;
    /// In ER: the header of the TPDU that was rejected.
    pub const INVALID_TPDU: u8 = 0xc1;
    /// In DR: free text on why the connection is closing.
    pub const ADDITIONAL_INFORMATION: u8 = 0xe0;
}

/// Reasons a disconnect request gives. X.224 13.5.3 allows only the
/// first four, 0 to 3, in class 0; the others, from 128 up, belong to
/// classes 1 to 4. A world that plays a strict class 0 stack refuses
/// with one of the first four.
pub mod reason {
    /// No reason given.
    pub const NOT_SPECIFIED: u8 = 0;
    /// The TSAP is congested.
    pub const CONGESTION_AT_TSAP: u8 = 1;
    /// No session entity is attached to the TSAP.
    pub const SESSION_ENTITY_NOT_ATTACHED: u8 = 2;
    /// The address is unknown.
    pub const ADDRESS_UNKNOWN: u8 = 3;
    /// A normal disconnect, asked for by the session entity.
    pub const NORMAL: u8 = 128;
    /// The remote transport entity was congested at connect time.
    pub const REMOTE_CONGESTION: u8 = 129;
    /// The connection's options could not be agreed.
    pub const NEGOTIATION_FAILED: u8 = 130;
    /// The source reference is already in use.
    pub const DUPLICATE_SOURCE_REFERENCE: u8 = 131;
    /// The references do not match a connection.
    pub const MISMATCHED_REFERENCES: u8 = 132;
    /// The peer broke the protocol.
    pub const PROTOCOL_ERROR: u8 = 133;
    /// No references are left.
    pub const REFERENCE_OVERFLOW: u8 = 135;
    /// The connection request was refused.
    pub const REFUSED: u8 = 136;
    /// A header or parameter length is invalid.
    pub const HEADER_LENGTH_INVALID: u8 = 138;
}

/// Reject causes an error TPDU gives.
pub mod cause {
    /// No cause given.
    pub const NOT_SPECIFIED: u8 = 0;
    /// A parameter code is not allowed.
    pub const INVALID_PARAMETER_CODE: u8 = 1;
    /// The TPDU's code is not one the receiver reads.
    pub const INVALID_TPDU_TYPE: u8 = 2;
    /// A parameter's value is not allowed.
    pub const INVALID_PARAMETER_VALUE: u8 = 3;
}

/// One parameter in a TPDU header's variable part: a code and a value of
/// up to [`MAX_PARAMETER`] bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    /// What the parameter is, such as [`parameter::CALLED_TSAP`].
    pub code: u8,
    /// Its value.
    pub value: Vec<u8>,
}

/// The variable part of a TPDU's header: the bytes after the fixed part,
/// up to the end the length indicator gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Variable {
    /// The bytes split cleanly into parameters, kept in order.
    Parameters(Vec<Parameter>),
    /// The bytes do not split into parameters, and are kept as they came.
    /// RDP's connection request does this: its cookie and negotiation
    /// request sit in the header, where the parameters would be.
    Raw(Vec<u8>),
}

impl Default for Variable {
    fn default() -> Variable {
        Variable::Parameters(Vec::new())
    }
}

impl Variable {
    /// Reads a variable part. It is [`Variable::Parameters`] when every
    /// parameter's length stays inside `b`, and [`Variable::Raw`]
    /// otherwise. Bytes longer than [`MAX_HEADER`] cannot be a header's
    /// variable part, and are always [`Variable::Raw`], so the list of
    /// parameters stays small whatever the input.
    pub fn parse(b: &[u8]) -> Variable {
        if b.len() > MAX_HEADER {
            return Variable::Raw(b.to_vec());
        }
        let mut params = Vec::new();
        let mut rest = b;
        while let [code, len, tail @ ..] = rest {
            let Some(value) = tail.get(..usize::from(*len)) else {
                return Variable::Raw(b.to_vec());
            };
            params.push(Parameter {
                code: *code,
                value: value.to_vec(),
            });
            rest = tail.get(usize::from(*len)..).unwrap_or_default();
        }
        if rest.is_empty() {
            Variable::Parameters(params)
        } else {
            Variable::Raw(b.to_vec())
        }
    }

    /// The value of the last parameter with `code`, if this is a list of
    /// parameters that has one. X.224 13.2.3 says that when a parameter
    /// comes more than once, the later value is used.
    pub fn get(&self, code: u8) -> Option<&[u8]> {
        match self {
            Variable::Parameters(params) => params
                .iter()
                .rev()
                .find(|p| p.code == code)
                .map(|p| p.value.as_slice()),
            Variable::Raw(_) => None,
        }
    }

    /// Appends a complete variable header within `room` bytes.
    fn write(&self, out: &mut Vec<u8>, room: usize) -> Result<(), Error> {
        match self {
            Variable::Parameters(params) => {
                let mut left = room;
                for p in params {
                    let need = p.value.len().checked_add(2).ok_or(Error::Unwritable)?;
                    if p.value.len() > MAX_PARAMETER || need > left {
                        return Err(Error::Unwritable);
                    }
                    out.push(p.code);
                    out.push(u8::try_from(p.value.len()).map_err(|_| Error::Unwritable)?);
                    out.extend_from_slice(&p.value);
                    left -= need;
                }
            }
            Variable::Raw(bytes) => {
                if bytes.len() > room || !matches!(Variable::parse(bytes), Variable::Raw(_)) {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(bytes);
            }
        }
        Ok(())
    }

    /// Sets the parameter with `code` to `value`. The first parameter with
    /// that code keeps its place and takes the new value, and any later
    /// ones are removed, so [`Variable::get`] returns `value`. With none, it is added at the end. Raw bytes are
    /// replaced by a list holding just this parameter. A value longer than
    /// [`MAX_PARAMETER`] is refused when the TPDU is written.
    pub fn set(&mut self, code: u8, value: Vec<u8>) {
        if let Variable::Raw(_) = self {
            *self = Variable::Parameters(Vec::new());
        }
        if let Variable::Parameters(params) = self {
            match params.iter().position(|p| p.code == code) {
                Some(i) => {
                    params[i].value = value;
                    let mut seen = 0;
                    params.retain(|p| {
                        if p.code != code {
                            return true;
                        }
                        seen += 1;
                        seen == 1
                    });
                }
                None => params.push(Parameter { code, value }),
            }
        }
    }
}

/// A connection request (CR) or connection confirm (CC).
///
/// X.224 13.3 limits a CR to 128 bytes. Neither the reader nor the writers
/// hold to that, since RDP clients send longer requests (a cookie or
/// routing token in the header); a world that plays a strict stack checks
/// the length itself.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Connect {
    /// The initial credit, four bits. Class 0 always uses 0.
    pub credit: u8,
    /// The destination reference: 0 in a request, and the request's
    /// source reference in a confirm.
    pub dst_ref: u16,
    /// The sender's reference for this connection.
    pub src_ref: u16,
    /// The protocol class, four bits: 0 to 4.
    pub class: u8,
    /// The option bits, four bits: 2 for extended formats and 1 for
    /// explicit flow control. Class 0 uses neither.
    pub options: u8,
    /// The parameters, such as the TSAPs and the TPDU size.
    pub variable: Variable,
    /// User data after the header. ISO 8073 class 0 does not allow it,
    /// but RFC 1006 lets a connection request and confirm carry it.
    pub data: Vec<u8>,
}

/// The fixed part of a CR or CC after the length indicator: the code,
/// two references and the class byte.
const CONNECT_FIXED: usize = 6;
/// The fixed part of a DR after the length indicator.
const DISCONNECT_FIXED: usize = 6;
/// The fixed part of an ER after the length indicator.
const ERROR_FIXED: usize = 4;
/// The fixed part of a class 0 DT after the length indicator.
const DATA_FIXED: usize = 2;

impl Connect {
    /// A class 0 connection request from `src_ref` with no parameters.
    pub fn request(src_ref: u16) -> Connect {
        Connect {
            src_ref,
            ..Connect::default()
        }
    }

    /// The TPDU size, in bytes, if the TPDU size parameter is there and
    /// holds a code from 7 (128 bytes) to 13 (8192 bytes).
    pub fn tpdu_size(&self) -> Option<usize> {
        match self.variable.get(parameter::TPDU_SIZE)? {
            [n @ 7..=13] => Some(1usize << n),
            _ => None,
        }
    }

    /// The calling TSAP, if the parameter is there.
    pub fn calling_tsap(&self) -> Option<&[u8]> {
        self.variable.get(parameter::CALLING_TSAP)
    }

    /// The called TSAP, if the parameter is there.
    pub fn called_tsap(&self) -> Option<&[u8]> {
        self.variable.get(parameter::CALLED_TSAP)
    }

    /// Sets the TPDU size parameter to the largest power of two from 128 to
    /// 8192 that is no more than `bytes`, or 128 if `bytes` is smaller.
    /// In class 0 the most is [`MAX_CLASS0_TPDU_SIZE`], 2048, since X.224
    /// does not allow 4096 or 8192 there; set [`Connect::class`] first to
    /// ask for more in another class. A size already there is replaced.
    pub fn with_tpdu_size(mut self, bytes: usize) -> Connect {
        let max = if self.class == 0 {
            MAX_CLASS0_TPDU_SIZE.trailing_zeros() as u8
        } else {
            13
        };
        let n = (7..=max).rev().find(|n| 1usize << n <= bytes).unwrap_or(7);
        self.variable.set(parameter::TPDU_SIZE, vec![n]);
        self
    }

    /// Sets the calling TSAP parameter, replacing one already there. A
    /// value longer than [`MAX_PARAMETER`] is refused when the TPDU is written.
    pub fn with_calling_tsap(mut self, tsap: &[u8]) -> Connect {
        self.variable.set(parameter::CALLING_TSAP, tsap.to_vec());
        self
    }

    /// Sets the called TSAP parameter, replacing one already there. A value
    /// longer than [`MAX_PARAMETER`] is refused when the TPDU is written.
    pub fn with_called_tsap(mut self, tsap: &[u8]) -> Connect {
        self.variable.set(parameter::CALLED_TSAP, tsap.to_vec());
        self
    }

    /// Whether a responder may answer this request in class 0, by X.224
    /// table 3: the request offers class 0 or 1, as its preferred class or
    /// as an alternative, and pairs its classes as the table allows. A
    /// request whose preferred class is 2, with no alternative class 0,
    /// may not be answered in class 0.
    pub fn allows_class0(&self) -> bool {
        let alternatives: Vec<u8> = self
            .variable
            .get(parameter::ALTERNATIVE_CLASSES)
            .unwrap_or(&[])
            .iter()
            .map(|a| a >> 4)
            .collect();
        let pairs = |a: &u8| match self.class {
            1 => *a <= 1,
            2 => *a == 0 || *a == 2,
            3 => *a <= 3,
            4 => *a <= 4,
            _ => false,
        };
        self.class <= 4
            && alternatives.iter().all(pairs)
            && (self.class <= 1 || alternatives.iter().any(|a| *a <= 1))
    }

    /// A class 0 confirm that accepts this request, from `src_ref`, or
    /// `None` when the request does not allow class 0 (see
    /// [`Connect::allows_class0`]); a world refuses such a request. The
    /// confirm echoes the request's TSAP parameters and TPDU size, in
    /// their order, each once with the value that counts: the last one,
    /// when a parameter comes more than once. A TPDU size above
    /// [`MAX_CLASS0_TPDU_SIZE`] is lowered to it, and a size value that is
    /// not a code from 7 to 13 is left out. A world that wants a smaller
    /// TPDU size or other TSAPs changes them.
    pub fn confirm(&self, src_ref: u16) -> Option<Connect> {
        if !self.allows_class0() {
            return None;
        }
        // 2048 is 2 to the 11th, so this is 11.
        let max_code = MAX_CLASS0_TPDU_SIZE.trailing_zeros() as u8;
        let echo = |p: &Parameter| match (p.code, p.value.as_slice()) {
            (parameter::TPDU_SIZE, [n @ 7..=13]) => Some(Parameter {
                code: p.code,
                value: vec![(*n).min(max_code)],
            }),
            (parameter::CALLING_TSAP | parameter::CALLED_TSAP, _) => Some(p.clone()),
            _ => None,
        };
        let params = match &self.variable {
            Variable::Parameters(params) => params
                .iter()
                .enumerate()
                .filter(|(i, p)| !params[i + 1..].iter().any(|q| q.code == p.code))
                .filter_map(|(_, p)| echo(p))
                .collect(),
            Variable::Raw(_) => Vec::new(),
        };
        Some(Connect {
            dst_ref: self.src_ref,
            src_ref,
            variable: Variable::Parameters(params),
            ..Connect::default()
        })
    }

    /// The disconnect request that refuses this request, giving `reason`
    /// from [`reason`]; class 0 allows only 0 to 3. Its source reference
    /// is 0, since no connection was made.
    pub fn refuse(&self, reason: u8) -> Disconnect {
        Disconnect {
            dst_ref: self.src_ref,
            src_ref: 0,
            reason,
            ..Disconnect::default()
        }
    }
}

/// A disconnect request (DR).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Disconnect {
    /// The peer's reference for the connection.
    pub dst_ref: u16,
    /// The sender's reference for the connection, or 0 when refusing a
    /// request.
    pub src_ref: u16,
    /// Why, from [`reason`].
    pub reason: u8,
    /// The parameters, such as additional information.
    pub variable: Variable,
    /// User data after the header. Class 0 does not use it, but it is
    /// kept if it comes.
    pub data: Vec<u8>,
}

impl Disconnect {
    /// The additional information parameter, if it is there.
    pub fn additional_information(&self) -> Option<&[u8]> {
        self.variable.get(parameter::ADDITIONAL_INFORMATION)
    }

    /// Sets the additional information parameter, replacing one already
    /// there. A value longer than [`MAX_PARAMETER`] is refused when the TPDU is written.
    pub fn with_additional_information(mut self, text: &[u8]) -> Disconnect {
        self.variable
            .set(parameter::ADDITIONAL_INFORMATION, text.to_vec());
        self
    }
}

/// A data TPDU (DT): one segment of a message.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Data {
    /// Whether this is the last segment of its message (EOT).
    pub eot: bool,
    /// The TPDU number, seven bits. Class 0 does not use it, and senders
    /// set it to 0.
    pub number: u8,
    /// The segment's bytes.
    pub data: Vec<u8>,
}

/// An error TPDU (ER): the answer to a TPDU the receiver could not read.
/// Class 0 requires the invalid TPDU parameter, which
/// [`ErrorTpdu::rejecting`] always sets; the reader takes an ER without it.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ErrorTpdu {
    /// The peer's reference for the connection, or 0 if there is none.
    pub dst_ref: u16,
    /// Why, from [`cause`].
    pub cause: u8,
    /// The parameters, such as the rejected TPDU's header.
    pub variable: Variable,
}

impl ErrorTpdu {
    /// The header of the rejected TPDU, if the parameter is there.
    pub fn invalid_tpdu(&self) -> Option<&[u8]> {
        self.variable.get(parameter::INVALID_TPDU)
    }

    /// The error TPDU that answers the bytes `bad`, which failed to read
    /// with `error`, on the connection the peer calls `dst_ref`. It
    /// carries `bad`'s header, as far as it goes, cut to fit.
    pub fn rejecting(dst_ref: u16, bad: &[u8], error: &Error) -> ErrorTpdu {
        let header = match bad.first() {
            Some(&li) => &bad[..bad.len().min(usize::from(li) + 1)],
            None => &[][..],
        };
        let room = MAX_HEADER - ERROR_FIXED - 2;
        let value = header[..header.len().min(room)].to_vec();
        let variable = Variable::Parameters(vec![Parameter {
            code: parameter::INVALID_TPDU,
            value,
        }]);
        ErrorTpdu {
            dst_ref,
            cause: error.reject_cause(),
            variable,
        }
    }
}

/// One class 0 TPDU.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tpdu {
    /// A connection request (CR).
    ConnectionRequest(Connect),
    /// A connection confirm (CC).
    ConnectionConfirm(Connect),
    /// A disconnect request (DR).
    DisconnectRequest(Disconnect),
    /// A data TPDU (DT).
    Data(Data),
    /// An error TPDU (ER).
    Error(ErrorTpdu),
}

/// Why bytes are not a class 0 TPDU this module reads, why a TPDU or a
/// message cannot be written, or why a [`Reassembler`] gave up on a
/// message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// There were no bytes.
    Empty,
    /// The length indicator is 255, which is reserved, or does not fit the
    /// TPDU's fixed part.
    LengthIndicator(u8),
    /// The length indicator says the header runs past the bytes there are.
    Truncated {
        /// How many bytes the header needs, the length indicator included.
        needed: usize,
        /// How many bytes there are.
        have: usize,
    },
    /// The TPDU code is not one class 0 uses, or the header is too short
    /// to hold one.
    Unsupported(u8),
    /// An error TPDU has bytes after its header, which it may not.
    UnexpectedData,
    /// The TPDU cannot fit in a TPKT payload.
    TpduTooLong {
        /// Number of input bytes, greater than [`MAX_TPDU`].
        length: usize,
    },
    /// A field, parameter, header, or payload exceeds its wire limit, or a
    /// [`Variable::Raw`] value would parse as [`Variable::Parameters`].
    Unwritable,
    /// The TPKT packet cannot hold its payload.
    Packet(tpkt::Error),
    /// A message to write exceeds [`MAX_MESSAGE`], with its byte length.
    MessageTooLong(usize),
    /// A message ran past the longest a [`Reassembler`] takes.
    OverLimit {
        /// The longest message the reassembler takes.
        limit: usize,
    },
}

impl Error {
    /// The reject cause an error TPDU gives for this error.
    pub fn reject_cause(&self) -> u8 {
        match self {
            Error::Unsupported(_) => cause::INVALID_TPDU_TYPE,
            _ => cause::NOT_SPECIFIED,
        }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Empty => f.write_str("empty TPDU"),
            Error::LengthIndicator(li) => {
                write!(f, "length indicator {li} does not fit the TPDU")
            }
            Error::Truncated { needed, have } => {
                write!(f, "TPDU header needs {needed} bytes, has {have}")
            }
            Error::Unsupported(c) => write!(f, "TPDU code {c:#04x} is not class 0"),
            Error::UnexpectedData => f.write_str("error TPDU with data after its header"),
            Error::TpduTooLong { length } => write!(f, "TPDU of {length} bytes, above {MAX_TPDU}"),
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::Packet(_) => f.write_str("malformed TPKT packet"),
            Error::MessageTooLong(length) => {
                write!(f, "COTP message of {length} bytes, over {MAX_MESSAGE}")
            }
            Error::OverLimit { limit } => write!(f, "message longer than {limit} bytes"),
        }
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Error::Packet(error) => Some(error),
            _ => None,
        }
    }
}

impl Wire for Tpdu {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one TPDU through the bounded [`Tpdu::parse`].
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Tpdu::parse(bytes)
    }

    /// Appends one TPDU. Returns [`Error::Unwritable`] for credit,
    /// class, or options over 15; a data number over 127; parameters or a
    /// header over their wire limits; or a TPDU over [`MAX_TPDU`]. Raw
    /// parameters that would parse as structured parameters also return it.
    /// Errors leave the destination unchanged.
    fn write(&self, destination: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = vec![0u8];
        let data: &[u8] = match self {
            Tpdu::ConnectionRequest(c) | Tpdu::ConnectionConfirm(c) => {
                let kind = match self {
                    Tpdu::ConnectionRequest(_) => code::CONNECTION_REQUEST,
                    _ => code::CONNECTION_CONFIRM,
                };
                if c.credit > 15 || c.class > 15 || c.options > 15 {
                    return Err(Error::Unwritable);
                }
                out.push(kind | c.credit);
                out.extend_from_slice(&c.dst_ref.to_be_bytes());
                out.extend_from_slice(&c.src_ref.to_be_bytes());
                out.push(c.class << 4 | c.options);
                c.variable.write(&mut out, MAX_HEADER - CONNECT_FIXED)?;
                &c.data
            }
            Tpdu::DisconnectRequest(d) => {
                out.push(code::DISCONNECT_REQUEST);
                out.extend_from_slice(&d.dst_ref.to_be_bytes());
                out.extend_from_slice(&d.src_ref.to_be_bytes());
                out.push(d.reason);
                d.variable.write(&mut out, MAX_HEADER - DISCONNECT_FIXED)?;
                &d.data
            }
            Tpdu::Data(d) => {
                if d.number > 127 {
                    return Err(Error::Unwritable);
                }
                out.push(code::DATA);
                out.push(if d.eot { code::EOT } else { 0 } | d.number);
                &d.data
            }
            Tpdu::Error(e) => {
                out.push(code::ERROR);
                out.extend_from_slice(&e.dst_ref.to_be_bytes());
                out.push(e.cause);
                e.variable.write(&mut out, MAX_HEADER - ERROR_FIXED)?;
                &[]
            }
        };
        // The header is at most MAX_HEADER + 1 bytes, so this fits a byte.
        let li = (out.len() - 1) as u8;
        if let Some(first) = out.first_mut() {
            *first = li;
        }
        if out
            .len()
            .checked_add(data.len())
            .is_none_or(|n| n > MAX_TPDU)
        {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(data);
        destination.extend_from_slice(&out);
        Ok(())
    }
}

/// COTP TPDUs and messages carried by the shared TPKT codec.
///
/// Use [`Wire::write`] on a [`Tpdu`] for strict encoding;
/// [`over_tpkt::write_message`] uses that writer and the TPKT writer.
pub mod over_tpkt {
    use super::{Error, MAX_MESSAGE, Tpdu, Wire, segment, tpkt};
    use tpkt::Packet;

    /// Wraps a strictly encoded TPDU in a TPKT packet.
    pub fn from_tpdu(tpdu: &Tpdu) -> Result<Packet, Error> {
        Ok(Packet::new(Wire::to_bytes(tpdu)?))
    }

    /// Reads the payload as one COTP TPDU through [`Tpdu::parse`].
    /// Payloads over [`super::MAX_TPDU`] return [`Error::TpduTooLong`],
    /// including in hand-built packets.
    pub fn tpdu(packet: &Packet) -> Result<Tpdu, Error> {
        Tpdu::parse(&packet.payload)
    }

    /// The packets carrying `message` as data TPDUs, with EOT on the last.
    /// [`segment`] clamps `tpdu_size`, including the TPDU header. A message
    /// longer than [`MAX_MESSAGE`] is refused. Both layers use [`Wire::write`].
    pub fn write_message(message: &[u8], tpdu_size: usize) -> Result<Vec<u8>, Error> {
        if message.len() > MAX_MESSAGE {
            return Err(Error::MessageTooLong(message.len()));
        }
        let mut out = Vec::new();
        for data in segment(message, tpdu_size) {
            from_tpdu(&Tpdu::Data(data))?
                .write(&mut out)
                .map_err(Error::Packet)?;
        }
        Ok(out)
    }
}

/// One bounded TPDU parse per TPKT packet, composed with [`Map`].
///
/// Items are `Result<Tpdu, Error>`. A malformed TPDU is an item error;
/// it does not end framing and can be answered with [`ErrorTpdu::rejecting`].
/// TPKT already bounds each payload to [`MAX_TPDU`], so these items cannot
/// contain [`Error::TpduTooLong`]. Framing errors are [`tpkt::Error`].
pub type Tpdus = Map<Frames<tpkt::Packet>, fn(tpkt::Packet) -> Result<Tpdu, Error>>;

/// Creates a TPDU decoder with a TPKT packet limit, including its header.
/// Clamps `packet_limit` to [`tpkt::MIN_PACKET`] through [`tpkt::MAX_PACKET`].
/// TPDU errors do not retain the refused bytes. To build an error reply
/// with [`ErrorTpdu::rejecting`], use [`fictionet::stdlib::codec::Stream::with_next`]:
/// its raw bytes are the TPKT packet, whose TPDU starts at [`tpkt::HEADER_LEN`].
pub fn tpdus(packet_limit: usize) -> Tpdus {
    Frames::<tpkt::Packet>::with_limit(packet_limit).map(|packet| Tpdu::parse(&packet.payload))
}

/// Data TPDUs joined into messages by [`Assemble`].
///
/// Items are [`fictionet::stdlib::codec::Assembled`]. Control TPDUs and TPDU parse
/// errors pass through as `Whole(Result<Tpdu, Error>)` items without
/// clearing a pending message.
/// DT payloads join in order until EOT. TPDU numbers are not checked.
/// EOF before EOT reports [`fictionet::stdlib::codec::AssembleError::Incomplete`], even
/// for an empty fragment. A torn TPKT reports [`fictionet::stdlib::codec::Fail::Truncated`].
/// Framing errors and message overflow end the stream.
pub type Messages = Assemble<Tpdus, fn(Result<Tpdu, Error>) -> Fragment<Result<Tpdu, Error>>>;

/// Creates a TPKT, TPDU, and message decoder with separate size limits.
///
/// `packet_limit` includes the TPKT header and is clamped by [`tpdus`].
/// `message_limit` counts DT payload bytes and is capped at [`MAX_MESSAGE`].
/// Zero permits empty messages. The decoder holds at most `message_limit`
/// bytes outside its driver's input buffer.
/// For `Whole(Err(_))`, obtain refused TPDU bytes through
/// [`fictionet::stdlib::codec::Stream::with_next`] as described on [`tpdus`].
pub fn messages(packet_limit: usize, message_limit: usize) -> Messages {
    Assemble::new(
        tpdus(packet_limit),
        message_limit.min(MAX_MESSAGE),
        |tpdu| match tpdu {
            Ok(Tpdu::Data(data)) => Fragment::Part {
                data: data.data,
                last: data.eot,
            },
            other => Fragment::Whole(other),
        },
    )
}

impl Tpdu {
    /// Reads the TPDU in `b`: all of it, as one packet carries.
    ///
    /// Input over [`MAX_TPDU`] bytes, including the header, returns
    /// [`Error::TpduTooLong`] before header checks or allocation.
    /// Invalid length indicators, short headers, unsupported codes, or an
    /// unexpected header or data length return the corresponding [`Error`].
    /// [`Wire::parse`] uses this same parser.
    pub fn parse(b: &[u8]) -> Result<Tpdu, Error> {
        if b.len() > MAX_TPDU {
            return Err(Error::TpduTooLong { length: b.len() });
        }
        let (&li, rest) = b.split_first().ok_or(Error::Empty)?;
        if usize::from(li) > MAX_HEADER {
            return Err(Error::LengthIndicator(li));
        }
        let Some(header) = rest.get(..usize::from(li)) else {
            return Err(Error::Truncated {
                needed: usize::from(li) + 1,
                have: b.len(),
            });
        };
        let data = rest.get(usize::from(li)..).unwrap_or_default();
        let Some(&code_byte) = header.first() else {
            return Err(Error::Unsupported(0));
        };
        match code_byte & 0xf0 {
            code::CONNECTION_REQUEST | code::CONNECTION_CONFIRM => {
                let [_, dst_hi, dst_lo, src_hi, src_lo, class, variable @ ..] = header else {
                    return Err(Error::LengthIndicator(li));
                };
                let connect = Connect {
                    credit: code_byte & 0x0f,
                    dst_ref: u16::from_be_bytes([*dst_hi, *dst_lo]),
                    src_ref: u16::from_be_bytes([*src_hi, *src_lo]),
                    class: class >> 4,
                    options: class & 0x0f,
                    variable: Variable::parse(variable),
                    data: data.to_vec(),
                };
                Ok(if code_byte & 0xf0 == code::CONNECTION_REQUEST {
                    Tpdu::ConnectionRequest(connect)
                } else {
                    Tpdu::ConnectionConfirm(connect)
                })
            }
            _ if code_byte == code::DISCONNECT_REQUEST => {
                let [_, dst_hi, dst_lo, src_hi, src_lo, reason, variable @ ..] = header else {
                    return Err(Error::LengthIndicator(li));
                };
                Ok(Tpdu::DisconnectRequest(Disconnect {
                    dst_ref: u16::from_be_bytes([*dst_hi, *dst_lo]),
                    src_ref: u16::from_be_bytes([*src_hi, *src_lo]),
                    reason: *reason,
                    variable: Variable::parse(variable),
                    data: data.to_vec(),
                }))
            }
            _ if code_byte == code::DATA => {
                // Class 0 data has no variable part; a longer header is
                // another class's format.
                let [_, flags] = header else {
                    return Err(Error::LengthIndicator(li));
                };
                let eot = flags & code::EOT != 0;
                Ok(Tpdu::Data(Data {
                    eot,
                    number: flags & 0x7f,
                    data: data.to_vec(),
                }))
            }
            _ if code_byte == code::ERROR => {
                let [_, dst_hi, dst_lo, cause, variable @ ..] = header else {
                    return Err(Error::LengthIndicator(li));
                };
                if !data.is_empty() {
                    return Err(Error::UnexpectedData);
                }
                Ok(Tpdu::Error(ErrorTpdu {
                    dst_ref: u16::from_be_bytes([*dst_hi, *dst_lo]),
                    cause: *cause,
                    variable: Variable::parse(variable),
                }))
            }
            _ => Err(Error::Unsupported(code_byte)),
        }
    }
}

/// Puts a message back together from the data TPDUs that carry it.
#[derive(Clone, Debug)]
pub struct Reassembler {
    buf: Vec<u8>,
    limit: usize,
    /// Set after a message ran past the limit, until its last segment.
    skipping: bool,
}

impl Default for Reassembler {
    fn default() -> Reassembler {
        Reassembler::new()
    }
}

impl Reassembler {
    /// A reassembler that takes messages of up to [`MAX_MESSAGE`] bytes.
    pub fn new() -> Reassembler {
        Reassembler::with_limit(MAX_MESSAGE)
    }

    /// A reassembler that takes messages of up to `limit` bytes, or
    /// [`MAX_MESSAGE`] if `limit` is larger.
    pub fn with_limit(limit: usize) -> Reassembler {
        Reassembler {
            buf: Vec::new(),
            limit: limit.min(MAX_MESSAGE),
            skipping: false,
        }
    }

    /// Adds the next segment. It returns the whole message once its last
    /// segment comes, and `Ok(None)` before then. A message that runs past
    /// the limit gives [`Error::OverLimit`] once; the rest of its segments,
    /// up to its last, are dropped. A real stack disconnects instead, and
    /// a world can too.
    pub fn push(&mut self, segment: &Data) -> Result<Option<Vec<u8>>, Error> {
        if self.skipping {
            if segment.eot {
                self.skipping = false;
            }
            return Ok(None);
        }
        let total = self.buf.len().checked_add(segment.data.len());
        if total.is_none_or(|n| n > self.limit) {
            self.buf = Vec::new();
            self.skipping = !segment.eot;
            return Err(Error::OverLimit { limit: self.limit });
        }
        self.buf.extend_from_slice(&segment.data);
        if segment.eot {
            Ok(Some(core::mem::take(&mut self.buf)))
        } else {
            Ok(None)
        }
    }

    /// How many bytes of an unfinished message are held.
    pub fn pending(&self) -> usize {
        self.buf.len()
    }
}

/// Cuts `message` into data TPDUs no longer than `tpdu_size` bytes each,
/// header included, with EOT on the last. A size below 128, the smallest
/// TPDU size X.224 allows, is taken as 128, and one above [`MAX_TPDU`] as
/// that, so the segments never hold much more memory than the message.
/// An empty message is one empty TPDU.
pub fn segment(message: &[u8], tpdu_size: usize) -> Vec<Data> {
    let room = tpdu_size.clamp(ISO_DEFAULT_TPDU_SIZE, MAX_TPDU) - (DATA_FIXED + 1);
    let mut out: Vec<Data> = message
        .chunks(room)
        .map(|c| Data {
            eot: false,
            number: 0,
            data: c.to_vec(),
        })
        .collect();
    match out.last_mut() {
        Some(last) => last.eot = true,
        None => out.push(Data {
            eot: true,
            number: 0,
            data: Vec::new(),
        }),
    }
    out
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Error, ErrorTpdu, MAX_MESSAGE, Reassembler, Tpdu, messages, over_tpkt, segment, tpdus,
    };
    use fictionet::stdlib::codec::{Frames, Stream, Wire};
    use fictionet::stdlib::protocols::tpkt;
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// Checks decoder and writer contracts, TPDU round trips, connection
    /// confirms, error replies, and segment reassembly. `message_limit` bounds
    /// message decoding and retained TPDU data.
    pub fn check_buffer(data: &[u8], message_limit: usize) {
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Frames::<tpkt::Packet>::new()),
                chunks(data, &[1, 7, 64]),
                |_| {}
            ),
            decode_all(Frames::<tpkt::Packet>::new, data)
        );
        assert_eq!(
            decode_chunks(
                &mut Stream::new(tpdus(tpkt::MAX_PACKET)),
                chunks(data, &[1, 7, 64]),
                |_| {}
            ),
            decode_all(|| tpdus(tpkt::MAX_PACKET), data)
        );
        assert_eq!(
            decode_chunks(
                &mut Stream::new(messages(tpkt::MAX_PACKET, message_limit)),
                chunks(data, &[1, 7, 64]),
                |s| assert!(s.held() <= message_limit)
            ),
            decode_all(|| messages(tpkt::MAX_PACKET, message_limit), data)
        );
        if let Ok(value) = Tpdu::parse(data) {
            assert_write(&value).unwrap();
        }
        let (packets, _) = decode_all(Frames::<tpkt::Packet>::new, data);

        let mut messages = Reassembler::with_limit(message_limit);
        // Each packet's TPDU, and any bytes as a TPDU on their own.
        for payload in packets
            .iter()
            .map(|packet| packet.payload.as_slice())
            .chain([data])
        {
            if let Ok(value) = Tpdu::parse(payload) {
                assert_write(&value).unwrap();
            }
            let packet = tpkt::Packet::new(payload.to_vec());
            let _ = assert_write(&packet);
            let parsed = Tpdu::parse(payload);
            // These check the documented delegation to Tpdu::parse.
            assert_eq!(parsed, <Tpdu as Wire>::parse(payload));
            assert_eq!(parsed, over_tpkt::tpdu(&packet));
            match parsed {
                Ok(t) => {
                    let bytes = assert_write(&t).unwrap();
                    assert_eq!(Tpdu::parse(&bytes), Ok(t.clone()), "{payload:?}");
                    let bytes = over_tpkt::from_tpdu(&t).unwrap().to_bytes().unwrap();
                    let (packet, used) = tpkt::Packet::parse_prefix(&bytes).unwrap().unwrap();
                    assert_eq!(used, bytes.len());
                    assert_eq!(Tpdu::parse(&packet.payload), Ok(t.clone()));
                    match &t {
                        Tpdu::Data(d) => {
                            let pending = messages.pending();
                            if let Err(error) = messages.push(d) {
                                let limit = message_limit.min(MAX_MESSAGE);
                                assert_eq!(error, Error::OverLimit { limit });
                                assert!(pending + d.data.len() > limit);
                            }
                            assert!(messages.pending() <= message_limit);
                        }
                        Tpdu::ConnectionRequest(c) => match c.confirm(1) {
                            Some(cc) => {
                                assert!(c.allows_class0());
                                assert_eq!(cc.class, 0);
                                let cc = Tpdu::ConnectionConfirm(cc);
                                assert_eq!(Tpdu::parse(&cc.to_bytes().unwrap()), Ok(cc));
                            }
                            None => assert!(!c.allows_class0()),
                        },
                        _ => {}
                    }
                }
                Err(Error::TpduTooLong { .. }) => {}
                Err(e) => {
                    let er = Tpdu::Error(ErrorTpdu::rejecting(0, payload, &e));
                    assert_eq!(Tpdu::parse(&er.to_bytes().unwrap()), Ok(er));
                }
            }
        }
        // Any bytes cut into segments read back as the same data TPDUs, and
        // put back together, they are the bytes again.
        if data.len() <= MAX_MESSAGE {
            let size = data.first().map_or(128, |&b| usize::from(b) * 3);
            let mut whole = Reassembler::new();
            let mut got = None;
            for s in segment(data, size) {
                let Ok(Tpdu::Data(back)) = Tpdu::parse(&Tpdu::Data(s.clone()).to_bytes().unwrap())
                else {
                    panic!()
                };
                assert_eq!(back, s);
                assert!(got.is_none());
                got = whole.push(&back).unwrap();
            }
            assert_eq!(got.as_deref(), Some(data));
        }
    }
}


