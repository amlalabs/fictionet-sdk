//! Modbus/TCP frames, requests and responses.
//! Modbus Application Protocol Specification V1.1b3 and
//! Modbus Messaging on TCP/IP Implementation Guide V1.0b.
//! Parsers pull bytes and retain numbers, spans and list positions.
//! Call end at a PDU boundary for unknown functions.

use core::fmt;

use fictionet_codec::{Flaw, layout};

/// The TCP port Modbus/TCP servers listen on.
pub const PORT: u16 = 502;
/// The longest PDU (function code and data) a frame may carry.
pub const MAX_PDU: usize = 253;
/// The length of the MBAP header, before the PDU.
pub const HEADER_LEN: usize = 7;
/// The longest frame: the header and the longest PDU.
pub const MAX_FRAME: usize = HEADER_LEN + MAX_PDU;

/// Function codes this module reads and writes.
pub mod function {
    #![allow(missing_docs)]
    pub const READ_COILS: u8 = 0x01;
    pub const READ_DISCRETE_INPUTS: u8 = 0x02;
    pub const READ_HOLDING_REGISTERS: u8 = 0x03;
    pub const READ_INPUT_REGISTERS: u8 = 0x04;
    pub const WRITE_SINGLE_COIL: u8 = 0x05;
    pub const WRITE_SINGLE_REGISTER: u8 = 0x06;
    pub const WRITE_MULTIPLE_COILS: u8 = 0x0f;
    pub const WRITE_MULTIPLE_REGISTERS: u8 = 0x10;
    /// The encapsulated interface transport, which carries an MEI type.
    pub const ENCAPSULATED_INTERFACE: u8 = 0x2b;
    /// The MEI type of read device identification, under function 43.
    pub const MEI_DEVICE_IDENTIFICATION: u8 = 0x0e;
    /// Added to a function code in the response to say it failed.
    pub const EXCEPTION_FLAG: u8 = 0x80;
}

/// The most coils or discrete inputs one read may ask for.
pub const MAX_READ_BITS: u16 = 2000;
/// The most registers one read may ask for.
pub const MAX_READ_REGISTERS: u16 = 125;
/// The most coils one write may set.
pub const MAX_WRITE_BITS: u16 = 1968;
/// The most registers one write may set.
pub const MAX_WRITE_REGISTERS: u16 = 123;
/// The most bytes of coils or registers one response to a read carries.
pub const MAX_READ_BYTES: u8 = 250;

/// The value that switches a coil on, in a write of one coil.
pub const COIL_ON: u16 = 0xff00;
/// The value that switches a coil off, in a write of one coil.
pub const COIL_OFF: u16 = 0x0000;

/// Why bytes are not a Modbus/TCP frame, request or response, or why a
/// value cannot be written as one. After an error in a frame's header the
/// connection holds no more frames a reader can find, and a real server
/// closes it. An error in a request has an [`Exception`] to answer with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The protocol identifier was not 0, so this is not Modbus.
    Protocol,
    /// The length field was below 2 (a unit and a function code) or above
    /// what a frame may hold.
    Length,
    /// A quantity of 0, or of more than the function allows.
    Quantity,
    /// A range of addresses that runs past the last one, 65535.
    Address,
    /// A byte count that does not match the quantity it goes with, or that
    /// a response may not have.
    Count,
    /// A value outside the ones the specification gives it: a coil that is
    /// neither on nor off, a Read Device ID code outside 1 to 4, a
    /// conformity level, a more follows byte, or a next object without
    /// more to follow.
    Value,
    /// The bytes do not have the shape of the message.
    Shape(Flaw),
}

impl Error {
    /// The exception a server answers a request with after this error, or
    /// `None` for an error in the frame around it, which has no answer. A
    /// range past the last address is [`Exception::IllegalDataAddress`].
    /// Everything else wrong with a request is
    /// [`Exception::IllegalDataValue`].
    pub const fn exception(self) -> Option<Exception> {
        match self {
            Error::Protocol | Error::Length => None,
            Error::Address => Some(Exception::IllegalDataAddress),
            Error::Quantity | Error::Count | Error::Value | Error::Shape(_) => {
                Some(Exception::IllegalDataValue)
            }
        }
    }
}

impl From<Flaw> for Error {
    fn from(flaw: Flaw) -> Error {
        Error::Shape(flaw)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Protocol => f.write_str("a protocol identifier other than 0 (Modbus)"),
            Error::Length => f.write_str("a length field outside 2..=254"),
            Error::Quantity => f.write_str("a quantity outside what the function allows"),
            Error::Address => f.write_str("a range of addresses past 65535"),
            Error::Count => f.write_str("a byte count that does not match its quantity"),
            Error::Value => f.write_str("a value the specification does not allow"),
            Error::Shape(flaw) => flaw.fmt(f),
        }
    }
}

impl core::error::Error for Error {}

/// Why a server refused a request: the exception code of its response.
/// Two exceptions are equal when their codes are, so `Other(1)` equals
/// `IllegalFunction`, as it reads back.
#[derive(Clone, Copy, Debug, Eq)]
pub enum Exception {
    /// The server does not support this function.
    IllegalFunction,
    /// An address, or an address plus quantity, is outside what the server
    /// has.
    IllegalDataAddress,
    /// A value in the request is not allowed, such as a quantity out of
    /// range or a byte count that does not match.
    IllegalDataValue,
    /// The server failed while doing what was asked.
    ServerDeviceFailure,
    /// The server accepted the request and will take a long time.
    Acknowledge,
    /// The server is busy; try later.
    ServerDeviceBusy,
    /// A gateway could not reach the device the unit identifier names.
    GatewayPathUnavailable,
    /// The device behind a gateway did not answer.
    GatewayTargetFailedToRespond,
    /// Any other code.
    Other(u8),
}

impl Exception {
    /// The exception code's number.
    pub const fn code(self) -> u8 {
        match self {
            Exception::IllegalFunction => 0x01,
            Exception::IllegalDataAddress => 0x02,
            Exception::IllegalDataValue => 0x03,
            Exception::ServerDeviceFailure => 0x04,
            Exception::Acknowledge => 0x05,
            Exception::ServerDeviceBusy => 0x06,
            Exception::GatewayPathUnavailable => 0x0a,
            Exception::GatewayTargetFailedToRespond => 0x0b,
            Exception::Other(c) => c,
        }
    }

    /// The exception for code `c`.
    pub const fn from_code(c: u8) -> Exception {
        match c {
            0x01 => Exception::IllegalFunction,
            0x02 => Exception::IllegalDataAddress,
            0x03 => Exception::IllegalDataValue,
            0x04 => Exception::ServerDeviceFailure,
            0x05 => Exception::Acknowledge,
            0x06 => Exception::ServerDeviceBusy,
            0x0a => Exception::GatewayPathUnavailable,
            0x0b => Exception::GatewayTargetFailedToRespond,
            c => Exception::Other(c),
        }
    }
}

impl PartialEq for Exception {
    fn eq(&self, other: &Exception) -> bool {
        self.code() == other.code()
    }
}

impl fmt::Display for Exception {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Exception::IllegalFunction => f.write_str("illegal function"),
            Exception::IllegalDataAddress => f.write_str("illegal data address"),
            Exception::IllegalDataValue => f.write_str("illegal data value"),
            Exception::ServerDeviceFailure => f.write_str("server device failure"),
            Exception::Acknowledge => f.write_str("acknowledge"),
            Exception::ServerDeviceBusy => f.write_str("server device busy"),
            Exception::GatewayPathUnavailable => f.write_str("gateway path unavailable"),
            Exception::GatewayTargetFailedToRespond => {
                f.write_str("gateway target device failed to respond")
            }
            Exception::Other(c) => write!(f, "exception code {c}"),
        }
    }
}

impl core::error::Error for Exception {}

/// Whether `quantity` addresses from `address` on end at or before the
/// last address, 65535.
const fn in_range(address: u16, quantity: u16) -> bool {
    address as u32 + quantity as u32 <= 0x1_0000
}

layout! {
    /// One Modbus/TCP frame: the MBAP header's fields and the PDU it
    /// carries. The header's length is worked out from the PDU, so it is
    /// not kept.
    pub struct Frame else Error {
        /// Set by the client and copied into the reply, so it can match
        /// replies to requests.
        transaction: u16 be,
        /// The protocol identifier, which is always 0.
        protocol: u16 be where (0, else Error::Protocol),
        length: u16 be where (2..=254, else Error::Length) covers {
            /// The unit identifier: which device behind a gateway the
            /// frame is for. A device on its own usually ignores it.
            unit: u8,
            /// The function code and its data: 1 to [`MAX_PDU`] bytes,
            /// read as a [`Request`] or a [`Response`].
            pdu: bytes,
        },
    }
}

layout! {
    /// Functions 1 and 2: read `quantity` coils or discrete inputs from
    /// `address`.
    pub struct ReadBits else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_READ_BITS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// Functions 3 and 4: read `quantity` holding or input registers from
    /// `address`.
    pub struct ReadRegisters else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_READ_REGISTERS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// Function 5, and its response, which echoes it: switch the coil at
    /// `address` on ([`COIL_ON`]) or off ([`COIL_OFF`]).
    pub struct WriteCoil else Error {
        address: u16 be,
        value: u16 be where (COIL_ON | COIL_OFF, else Error::Value),
    }
}

layout! {
    /// Function 6, and its response, which echoes it: set the holding
    /// register at `address`.
    pub struct WriteRegister {
        address: u16 be,
        value: u16 be,
    }
}

layout! {
    /// Function 15: set `quantity` coils from `address`. The coils are
    /// packed eight to a byte, the first in the lowest bit of the first
    /// byte.
    pub struct WriteCoils else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_BITS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
        count: u8 where { count as u16 == quantity.div_ceil(8), else Error::Count } covers {
            values: bytes,
        },
    }
}

layout! {
    /// Function 16: set `quantity` holding registers from `address`.
    pub struct WriteRegisters else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_REGISTERS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
        count: u8 where { count as u32 == 2 * quantity as u32, else Error::Count } covers {
            values: list(u16 be; quantity),
        },
    }
}

layout! {
    /// Function 43, MEI type 14: read the device identification objects
    /// that `code` names (1 basic, 2 regular, 3 extended, 4 the one
    /// object), starting at `object`.
    pub struct ReadDeviceId else Error {
        code: u8 where (1..=4, else Error::Value),
        object: u8,
    }
}

layout! {
    /// What function 43 asks for, by its MEI type.
    pub enum Encapsulated: u8 else Error {
        /// MEI type 14: read device identification.
        DeviceIdentification(ReadDeviceId) = 0x0e,
        _ => Other(bytes),
    }
}

layout! {
    /// A request: what a client asks a server to do, read from a PDU.
    /// Whether an address exists is the server's business. A function
    /// code this module does not read, 0 and one with the exception flag
    /// among them, is `Other`, which a server answers with
    /// [`Exception::IllegalFunction`].
    pub enum Request: u8 else Error {
        ReadCoils(ReadBits) = 0x01,
        ReadDiscreteInputs(ReadBits) = 0x02,
        ReadHoldingRegisters(ReadRegisters) = 0x03,
        ReadInputRegisters(ReadRegisters) = 0x04,
        WriteSingleCoil(WriteCoil) = 0x05,
        WriteSingleRegister(WriteRegister) = 0x06,
        WriteMultipleCoils(WriteCoils) = 0x0f,
        WriteMultipleRegisters(WriteRegisters) = 0x10,
        Encapsulated(Encapsulated) = 0x2b,
        _ => Other(bytes),
    }
}

layout! {
    /// The response to functions 1 and 2: the coils or inputs read, packed
    /// eight to a byte, the first in the lowest bit of the first byte. It
    /// does not say how many were asked for: the bits past that are
    /// padding, which the specification fills with zeros.
    pub struct Bits else Error {
        count: u8 where (1..=MAX_READ_BYTES, else Error::Count) covers {
            status: bytes,
        },
    }
}

layout! {
    /// The response to functions 3 and 4: the registers read.
    pub struct Registers else Error {
        count: u8 where (2..=MAX_READ_BYTES, else Error::Count)
            where { count.is_multiple_of(2), else Error::Count }
        covers {
            values: list(u16 be),
        },
    }
}

layout! {
    /// The response to function 15: where the write started and how many
    /// coils it set.
    pub struct WroteCoils else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_BITS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// The response to function 16: where the write started and how many
    /// registers it set.
    pub struct WroteRegisters else Error {
        address: u16 be,
        quantity: u16 be where (1..=MAX_WRITE_REGISTERS, else Error::Quantity)
            where { in_range(address, quantity), else Error::Address },
    }
}

layout! {
    /// One device identification object: its id and its value. The
    /// specification names ids 0 to 6 (vendor name, product code, revision,
    /// vendor URL, product name, model name, user application name) and
    /// makes ids up to 0x7F ASCII text.
    pub struct Object {
        id: u8,
        value: bytes(u8),
    }
}

layout! {
    /// The response to function 43, MEI type 14: the device identification
    /// objects read.
    pub struct DeviceIdentification else Error {
        /// The code of the request it answers.
        code: u8 where (1..=4, else Error::Value),
        /// The device's conformity level: 1, 2 or 3 for the highest
        /// category of objects it has, plus 0x80 if it also answers a
        /// request for one object.
        conformity: u8 where (0x01..=0x03 | 0x81..=0x83, else Error::Value),
        /// 0xFF when the objects asked for did not fit this response, 0
        /// otherwise.
        more_follows: u8 where (0x00 | 0xff, else Error::Value),
        /// The object the next request starts at, when more follow.
        next_object: u8 where { more_follows == 0xff || next_object == 0, else Error::Value },
        /// How many objects this response carries.
        count: u8,
        objects: list(Object; count),
    }
}

layout! {
    /// What function 43 answers, by its MEI type.
    pub enum EncapsulatedReply: u8 else Error {
        /// MEI type 14: read device identification.
        DeviceIdentification(DeviceIdentification) = 0x0e,
        _ => Other(bytes),
    }
}

layout! {
    /// A response: what a server answers, read from a PDU. An exception
    /// holds the function code it answers, without the exception flag, and
    /// the exception's code, which [`Exception::from_code`] reads.
    pub enum Response: u8 else Error {
        ReadCoils(Bits) = 0x01,
        ReadDiscreteInputs(Bits) = 0x02,
        ReadHoldingRegisters(Registers) = 0x03,
        ReadInputRegisters(Registers) = 0x04,
        WriteSingleCoil(WriteCoil) = 0x05,
        WriteSingleRegister(WriteRegister) = 0x06,
        WriteMultipleCoils(WroteCoils) = 0x0f,
        WriteMultipleRegisters(WroteRegisters) = 0x10,
        Encapsulated(EncapsulatedReply) = 0x2b,
        _ & 0x80 => Exception(u8),
        _ => Other(bytes),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{self, Varied};
    use crate::ssh::tests::{property, read};
    use fictionet_codec::layout::{Layout, List};
    use fictionet_codec::parse::Span;
    use fictionet_codec::{Fed, Parse};
    use fictionet_core::{Piece, SM, Source, Time};
    use std::vec::Vec;

    #[test]
    fn independent_modbus_requests_decode_to_application_values() -> Result<(), Error> {
        use rmodbus::client::ModbusRequest;
        for code in [1u8, 2, 3, 4, 5, 6, 15, 16] {
            let mut request = ModbusRequest::new_tcp_udp(9, 0x0bad);
            let mut wire = Vec::new();
            let made = match code {
                1 => request.generate_get_coils(3, 19, &mut wire),
                2 => request.generate_get_discretes(3, 19, &mut wire),
                3 => request.generate_get_holdings(7, 12, &mut wire),
                4 => request.generate_get_inputs(7, 12, &mut wire),
                5 => request.generate_set_coil(20, true, &mut wire),
                6 => request.generate_set_holding(21, 0xcafe, &mut wire),
                15 => request.generate_set_coils_bulk(30, &[true, false, true], &mut wire),
                _ => request.generate_set_holdings_bulk(40, &[1, 2, 3], &mut wire),
            };
            made.map_err(|_| Flaw::Tag)?;
            let frame = read(Frame::parser(), &wire)?;
            assert_eq!(
                frame.transaction, request.tr_id,
                "the transaction remains attached to its PDU"
            );
            let pdu = frame.pdu.of(&wire).ok_or(Flaw::Span)?;
            let ours = read(Request::parser(), pdu)?;
            match ours {
                Request::ReadCoils(read) | Request::ReadDiscreteInputs(read) => {
                    assert_eq!(
                        (read.address, read.quantity),
                        (3, 19),
                        "the independent read selects the same bits"
                    );
                }
                Request::ReadHoldingRegisters(read) | Request::ReadInputRegisters(read) => {
                    assert_eq!(
                        (read.address, read.quantity),
                        (7, 12),
                        "the independent read selects the same registers"
                    );
                }
                Request::WriteSingleCoil(write) => {
                    assert!(write.address == 20 && write.value == COIL_ON)
                }
                Request::WriteSingleRegister(write) => {
                    assert!(write.address == 21 && write.value == 0xcafe)
                }
                Request::WriteMultipleCoils(write) => {
                    assert!(write.address == 30 && write.quantity == 3)
                }
                Request::WriteMultipleRegisters(write) => {
                    assert_eq!(
                        write.values.items(pdu).collect::<Vec<_>>(),
                        [1, 2, 3],
                        "register values retain their order"
                    );
                }
                _ => assert!(false, "the independent function has the expected shape"),
            }

            use rmodbus::ModbusProto;
            use rmodbus::server::ModbusFrame;
            use rmodbus::server::storage::ModbusStorageSmall;
            let mut buffer = [0; 256];
            buffer
                .get_mut(..wire.len())
                .ok_or(Flaw::Long)?
                .copy_from_slice(&wire);
            let mut response = Vec::new();
            let mut server = ModbusFrame::new(9, &buffer, ModbusProto::TcpUdp, &mut response);
            server.parse().map_err(|_| Flaw::Tag)?;
            let mut context = ModbusStorageSmall::new();
            if server.processing_required {
                if server.readonly {
                    server.process_read(&context).map_err(|_| Flaw::Tag)?;
                } else {
                    server.process_write(&mut context).map_err(|_| Flaw::Tag)?;
                }
            }
            server.finalize_response().map_err(|_| Flaw::Tag)?;
            let reply = read(Frame::parser(), &response)?;
            assert_eq!(
                reply.transaction, frame.transaction,
                "responses match their requests"
            );
            let pdu = reply.pdu.of(&response).ok_or(Flaw::Span)?;
            let value = read(Response::parser(), pdu)?;
            property::<Response>(&value, pdu)?;
        }
        Ok(())
    }

    #[derive(Default)]
    struct Wire(Vec<u8>);

    impl Wire {
        fn put(&mut self, bytes: &[u8]) -> Span {
            let start = self.0.len();
            self.0.extend_from_slice(bytes);
            Span {
                start,
                end: self.0.len(),
            }
        }

        fn be(&mut self, numbers: &[u16]) -> Span {
            let bytes: Vec<u8> = numbers.iter().flat_map(|n| n.to_be_bytes()).collect();
            self.put(&bytes)
        }
    }

    fn requests() -> Vec<(Vec<u8>, Request)> {
        let mut all = Vec::new();
        for (address, quantity) in [(0u16, 1u16), (0x1234, 2000), (65535, 1), (63536, 2000)] {
            let read = ReadBits { address, quantity };
            for (code, request) in [
                (function::READ_COILS, Request::ReadCoils(read)),
                (
                    function::READ_DISCRETE_INPUTS,
                    Request::ReadDiscreteInputs(read),
                ),
            ] {
                let mut wire = Wire::default();
                wire.put(&[code]);
                wire.be(&[address, quantity]);
                all.push((wire.0, request));
            }
        }
        for (address, quantity) in [(0u16, 1u16), (0xbeef, 125), (65535, 1), (65411, 125)] {
            let read = ReadRegisters { address, quantity };
            for (code, request) in [
                (
                    function::READ_HOLDING_REGISTERS,
                    Request::ReadHoldingRegisters(read),
                ),
                (
                    function::READ_INPUT_REGISTERS,
                    Request::ReadInputRegisters(read),
                ),
            ] {
                let mut wire = Wire::default();
                wire.put(&[code]);
                wire.be(&[address, quantity]);
                all.push((wire.0, request));
            }
        }
        for (address, value) in [(0u16, COIL_ON), (9, COIL_OFF), (65535, COIL_ON)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_COIL]);
            wire.be(&[address, value]);
            let write = WriteCoil { address, value };
            all.push((wire.0, Request::WriteSingleCoil(write)));
        }
        for (address, value) in [(0u16, 0u16), (0x0102, 0xa55a), (65535, 65535)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_REGISTER]);
            wire.be(&[address, value]);
            let write = WriteRegister { address, value };
            all.push((wire.0, Request::WriteSingleRegister(write)));
        }
        let mut varied = Varied(41);
        for (address, quantity) in [(0u16, 1u16), (7, 8), (300, 9), (10, 1968)] {
            let packed = varied.bytes(usize::from(quantity).div_ceil(8));
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_COILS]);
            wire.be(&[address, quantity]);
            wire.put(&[packed.len() as u8]);
            let values = wire.put(&packed);
            let write = WriteCoils {
                address,
                quantity,
                values,
            };
            all.push((wire.0, Request::WriteMultipleCoils(write)));
        }
        for (address, quantity) in [(0u16, 1u16), (40000, 3), (65413, 123)] {
            let numbers: Vec<u16> = (0..quantity).map(|_| varied.next() as u16).collect();
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_REGISTERS]);
            wire.be(&[address, quantity]);
            wire.put(&[(quantity as u8).saturating_mul(2)]);
            let values = List::new(wire.be(&numbers), usize::from(quantity));
            let write = WriteRegisters {
                address,
                quantity,
                values,
            };
            all.push((wire.0, Request::WriteMultipleRegisters(write)));
        }
        for (code, object) in [(1u8, 0u8), (2, 3), (3, 0x80), (4, 6)] {
            let wire = vec![
                function::ENCAPSULATED_INTERFACE,
                function::MEI_DEVICE_IDENTIFICATION,
                code,
                object,
            ];
            let read = Encapsulated::DeviceIdentification(ReadDeviceId { code, object });
            all.push((wire, Request::Encapsulated(read)));
        }
        // Function 43 with another MEI type, and other functions.
        let mut wire = Wire::default();
        wire.put(&[function::ENCAPSULATED_INTERFACE, 0x0d]);
        let rest = wire.put(&[1, 2, 3]);
        let other = Encapsulated::Other(0x0d, rest);
        all.push((wire.0, Request::Encapsulated(other)));
        for (code, length) in [
            (0x07u8, 0usize),
            (0x16, 6),
            (0x00, 2),
            (0x91, 3),
            (0x41, 252),
        ] {
            let mut wire = Wire::default();
            wire.put(&[code]);
            let rest = wire.put(&varied.bytes(length));
            all.push((wire.0, Request::Other(code, rest)));
        }
        all
    }

    /// Responses built by hand, a few of each function: the PDU's bytes
    /// and the value they are.
    fn responses() -> Vec<(Vec<u8>, Response)> {
        let mut all = Vec::new();
        let mut varied = Varied(42);
        for length in [1usize, 2, 250] {
            let packed = varied.bytes(length);
            for code in [function::READ_COILS, function::READ_DISCRETE_INPUTS] {
                let mut wire = Wire::default();
                wire.put(&[code, length as u8]);
                let bits = Bits {
                    status: wire.put(&packed),
                };
                let response = if code == function::READ_COILS {
                    Response::ReadCoils(bits)
                } else {
                    Response::ReadDiscreteInputs(bits)
                };
                all.push((wire.0, response));
            }
        }
        for quantity in [1usize, 2, 125] {
            let numbers: Vec<u16> = (0..quantity).map(|_| varied.next() as u16).collect();
            for code in [
                function::READ_HOLDING_REGISTERS,
                function::READ_INPUT_REGISTERS,
            ] {
                let mut wire = Wire::default();
                wire.put(&[code, (quantity as u8).saturating_mul(2)]);
                let registers = Registers {
                    values: List::new(wire.be(&numbers), quantity),
                };
                let response = if code == function::READ_HOLDING_REGISTERS {
                    Response::ReadHoldingRegisters(registers)
                } else {
                    Response::ReadInputRegisters(registers)
                };
                all.push((wire.0, response));
            }
        }
        for (address, value) in [(0u16, COIL_ON), (65535, COIL_OFF)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_COIL]);
            wire.be(&[address, value]);
            let write = WriteCoil { address, value };
            all.push((wire.0, Response::WriteSingleCoil(write)));
        }
        for (address, value) in [(0u16, 0u16), (0x0102, 0xa55a)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_SINGLE_REGISTER]);
            wire.be(&[address, value]);
            let write = WriteRegister { address, value };
            all.push((wire.0, Response::WriteSingleRegister(write)));
        }
        for (address, quantity) in [(0u16, 1u16), (63568, 1968)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_COILS]);
            wire.be(&[address, quantity]);
            let wrote = WroteCoils { address, quantity };
            all.push((wire.0, Response::WriteMultipleCoils(wrote)));
        }
        for (address, quantity) in [(0u16, 1u16), (65413, 123)] {
            let mut wire = Wire::default();
            wire.put(&[function::WRITE_MULTIPLE_REGISTERS]);
            wire.be(&[address, quantity]);
            let wrote = WroteRegisters { address, quantity };
            all.push((wire.0, Response::WriteMultipleRegisters(wrote)));
        }
        for (code, conformity, more, next, values) in [
            (
                1u8,
                0x01u8,
                0x00u8,
                0u8,
                &[&b"Fictionet"[..], b"PLC-1", b"1.0"][..],
            ),
            (2, 0x82, 0xff, 5, &[&b"https://example.test"[..], b""][..]),
            (4, 0x83, 0x00, 0, &[][..]),
        ] {
            let mut wire = Wire::default();
            wire.put(&[
                function::ENCAPSULATED_INTERFACE,
                function::MEI_DEVICE_IDENTIFICATION,
                code,
                conformity,
                more,
                next,
                values.len() as u8,
            ]);
            let start = wire.0.len();
            for (id, value) in values.iter().enumerate() {
                wire.put(&[id as u8, value.len() as u8]);
                wire.put(value);
            }
            let objects = Span {
                start,
                end: wire.0.len(),
            };
            let identification = DeviceIdentification {
                code,
                conformity,
                more_follows: more,
                next_object: next,
                count: values.len() as u8,
                objects: List::new(objects, values.len()),
            };
            let reply = EncapsulatedReply::DeviceIdentification(identification);
            all.push((wire.0, Response::Encapsulated(reply)));
        }
        let mut wire = Wire::default();
        wire.put(&[function::ENCAPSULATED_INTERFACE, 0x0d]);
        let rest = wire.put(&[9, 8]);
        let other = EncapsulatedReply::Other(0x0d, rest);
        all.push((wire.0, Response::Encapsulated(other)));
        for (code, exception) in [(0x01u8, 1u8), (0x10, 3), (0x2b, 0x0b), (0x7f, 0xee)] {
            let wire = vec![code | function::EXCEPTION_FLAG, exception];
            all.push((wire, Response::Exception(code, exception)));
        }
        for (code, length) in [(0x07u8, 1usize), (0x18, 40), (0x00, 0)] {
            let mut wire = Wire::default();
            wire.put(&[code]);
            let rest = wire.put(&varied.bytes(length));
            all.push((wire.0, Response::Other(code, rest)));
        }
        all
    }

    fn numbers(code: u8, numbers: &[u16]) -> Vec<u8> {
        let mut wire = vec![code];
        wire.extend(numbers.iter().flat_map(|number| number.to_be_bytes()));
        wire
    }

    #[test]
    fn all_functions_preserve_fields_spans_lists_and_views() -> Result<(), Error> {
        for (wire, value) in requests() {
            assert_eq!(
                read(Request::parser(), &wire)?,
                value,
                "the function decodes its application values"
            );
            property::<Request>(&value, &wire)?;
        }
        for (wire, value) in responses() {
            assert_eq!(
                read(Response::parser(), &wire)?,
                value,
                "the function decodes its application values"
            );
            property::<Response>(&value, &wire)?;
        }
        Ok(())
    }

    #[test]
    fn frames_keep_pdu_positions_and_leave_the_next_frame_for_reset() -> Result<(), Error> {
        let mut stream = Vec::new();
        let mut expected = Vec::new();
        for (wire, _) in requests().into_iter().take(12) {
            let frame = Frame {
                transaction: wire.len() as u16,
                protocol: 0,
                unit: 9,
                pdu: fictionet_codec::parse::Span {
                    start: 7,
                    end: 7usize.saturating_add(wire.len()),
                },
            };
            let mut source = vec![0; 7];
            source.extend_from_slice(&wire);
            stream.extend_from_slice(&property::<Frame>(&frame, &source)?);
            expected.push(Fed::Last(frame));
        }
        for cut in 0..=stream.len() {
            let (first, second) = stream.split_at(cut);
            assert_eq!(
                drive::run(Frame::parser(), &[first, second])?,
                expected,
                "frame boundaries do not depend on chunk boundaries"
            );
        }
        Ok(())
    }

    #[test]
    fn mbap_protocol_and_length_are_validated_before_pdu_bytes() {
        for protocol in [0u16, 1, u16::MAX] {
            for length in [0u16, 1, 2, 254, 255, u16::MAX] {
                let mut header = Vec::new();
                for number in [17u16, protocol, length] {
                    header.extend_from_slice(&number.to_be_bytes());
                }
                let mut parser = Frame::parser();
                let mut piece = Piece::new(header.as_slice());
                parser.step(Time(0), &mut piece);
                let allowed = protocol == 0 && (2..=254).contains(&length);
                assert_eq!(parser.next().is_none(), allowed);
                if allowed {
                    assert!(
                        parser.end().is_err(),
                        "a valid header still needs its unit and PDU"
                    );
                }
            }
        }
    }

    #[test]
    fn read_and_write_quantities_fit_their_functions_and_address_space() {
        for (code, most) in [
            (1, MAX_READ_BITS),
            (2, MAX_READ_BITS),
            (3, MAX_READ_REGISTERS),
            (4, MAX_READ_REGISTERS),
        ] {
            for quantity in [0, 1, most, most.saturating_add(1)] {
                for address in [0u16, u16::MAX] {
                    let wire = numbers(code, &[address, quantity]);
                    let allowed = quantity > 0
                        && quantity <= most
                        && u32::from(address).saturating_add(u32::from(quantity)) <= 65536;
                    assert_eq!(read(Request::parser(), &wire).is_ok(), allowed);
                }
            }
        }
        for (code, most) in [(15, MAX_WRITE_BITS), (16, MAX_WRITE_REGISTERS)] {
            for quantity in [0, 1, most, most.saturating_add(1)] {
                for address in [0u16, u16::MAX] {
                    let wire = numbers(code, &[address, quantity]);
                    let allowed = quantity > 0
                        && quantity <= most
                        && u32::from(address).saturating_add(u32::from(quantity)) <= 65536;
                    assert_eq!(read(Response::parser(), &wire).is_ok(), allowed);
                }
            }
        }
    }

    #[test]
    fn single_coils_are_binary_and_count_fields_match_quantities() {
        for value in [COIL_ON, COIL_OFF, 1, 0xff01] {
            let wire = numbers(5, &[5, value]);
            let allowed = matches!(value, COIL_ON | COIL_OFF);
            assert_eq!(read(Request::parser(), &wire).is_ok(), allowed);
            assert_eq!(read(Response::parser(), &wire).is_ok(), allowed);
        }
        for (code, quantity, right) in [(15, 10u16, 2u8), (16, 3, 6)] {
            for count in [right.saturating_sub(1), right, right.saturating_add(1)] {
                let mut wire = numbers(code, &[0, quantity]);
                wire.push(count);
                let mut parser = Request::parser();
                parser.step(Time(0), &mut Piece::new(wire.as_slice()));
                assert_eq!(
                    parser.next().is_none(),
                    count == right,
                    "a wrong count is rejected before values arrive"
                );
                wire.resize(wire.len().saturating_add(usize::from(count)), 0);
                assert_eq!(read(Request::parser(), &wire).is_ok(), count == right);
                if count == right {
                    let mut shorter = wire.clone();
                    shorter.pop();
                    assert!(read(Request::parser(), &shorter).is_err());
                    wire.push(0);
                    assert!(read(Request::parser(), &wire).is_err());
                }
            }
        }
    }

    #[test]
    fn read_responses_have_nonempty_bounded_counts_and_whole_registers() {
        for count in 0..=u8::MAX {
            for code in [1u8, 2, 3, 4] {
                let mut wire = vec![code, count];
                wire.resize(usize::from(count).saturating_add(2), 0);
                let allowed =
                    (1..=MAX_READ_BYTES).contains(&count) && (code < 3 || count.is_multiple_of(2));
                assert_eq!(read(Response::parser(), &wire).is_ok(), allowed);
            }
        }
    }

    #[test]
    fn device_identification_enforces_codes_flags_and_object_counts() {
        for code in 0..=5u8 {
            assert_eq!(
                read(Request::parser(), &[43, 14, code, 0]).is_ok(),
                (1..=4).contains(&code)
            );
            for conformity in [0, 1, 2, 3, 4, 0x80, 0x81, 0x83, 0x84] {
                for more in [0u8, 1, 0xff] {
                    for next in [0u8, 3] {
                        let wire = [43, 14, code, conformity, more, next, 0];
                        let allowed = (1..=4).contains(&code)
                            && matches!(conformity, 1..=3 | 0x81..=0x83)
                            && matches!(more, 0 | 0xff)
                            && (more == 0xff || next == 0);
                        assert_eq!(read(Response::parser(), &wire).is_ok(), allowed);
                    }
                }
            }
        }
        assert!(read(Response::parser(), &[43, 14, 1, 1, 0, 0, 2, 0, 1, b'a']).is_err());
    }

    #[test]
    fn exceptions_preserve_the_unflagged_function_and_map_request_errors() -> Result<(), Error> {
        for code in 0..=0x7fu8 {
            for exception in [1u8, 2, 3, 4, 5, 6, 10, 11, 0x55] {
                let response = read(Response::parser(), &[code | 0x80, exception])?;
                assert_eq!(
                    response,
                    Response::Exception(code, exception),
                    "an exception preserves its function and exception code"
                );
                assert_eq!(
                    Exception::from_code(exception).code(),
                    exception,
                    "named and unknown exception codes roundtrip"
                );
            }
        }
        for (error, address) in [
            (Error::Quantity, false),
            (Error::Count, false),
            (Error::Value, false),
            (Error::Shape(Flaw::Cut), false),
            (Error::Address, true),
        ] {
            assert_eq!(
                error.exception(),
                Some(if address {
                    Exception::IllegalDataAddress
                } else {
                    Exception::IllegalDataValue
                })
            );
        }
        assert!(Error::Protocol.exception().is_none());
        assert!(Error::Length.exception().is_none());
        assert!(Response::emitter(&Response::Exception(0x83, 1), &[]).is_err());
        assert!(read(Response::parser(), &[0x83]).is_err());
        assert!(read(Response::parser(), &[0x83, 1, 2]).is_err());
        Ok(())
    }
}
