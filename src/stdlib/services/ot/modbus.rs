//! A Modbus/TCP server over a device the world defines.
//!
//! [`stack`] puts a [`Server`] on [`Framed`]: each frame's request goes to
//! the [`Device`], and the device's answer, or the exception it gives,
//! goes back in a frame with the request's transaction and unit. A request
//! the codec refuses gets the exception [`Request::parse`] names. A
//! function the device does not implement gets illegal function. The unit
//! identifier is not checked: a device on its own answers every unit.
//!
//! Read device identification (function 43, MEI type 14) is answered from
//! the device's [`Identification`], which keeps the specification's rules
//! for streams, more follows and single objects.
//!
//! Nothing the peer sends is allocated before it is paid for: the frame
//! layer charges each frame, and the [`Responder`] charges [`MOST_HELD`]
//! before each answer, which covers the request's values, the scratch the
//! device reads into and the reply.

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::layer::{Chain, Framed};
use fictionet::stdlib::protocols::modbus::{
    Exception, Frame, Identification, MAX_PDU, MAX_READ_BITS, MAX_READ_BYTES, Request, Response,
};

use super::{Answer, Outcome, Responder};

/// What a Modbus device holds, as the server asks for it. Each method
/// gets a request the codec has already checked: a quantity within the
/// function's limit and a range within the 65536 addresses. Whether the
/// addresses exist is the device's call; one it lacks is
/// [`Exception::IllegalDataAddress`]. A method the device leaves as it is
/// answers [`Exception::IllegalFunction`].
pub trait Device: Send + 'static {
    /// Fills `out` with the coils from `address` (function 1).
    fn read_coils(&mut self, address: u16, out: &mut [bool]) -> Result<(), Exception> {
        let _ = (address, out);
        Err(Exception::IllegalFunction)
    }

    /// Fills `out` with the discrete inputs from `address` (function 2).
    fn read_discrete_inputs(&mut self, address: u16, out: &mut [bool]) -> Result<(), Exception> {
        let _ = (address, out);
        Err(Exception::IllegalFunction)
    }

    /// Fills `out` with the holding registers from `address` (function 3).
    fn read_holding_registers(&mut self, address: u16, out: &mut [u16]) -> Result<(), Exception> {
        let _ = (address, out);
        Err(Exception::IllegalFunction)
    }

    /// Fills `out` with the input registers from `address` (function 4).
    fn read_input_registers(&mut self, address: u16, out: &mut [u16]) -> Result<(), Exception> {
        let _ = (address, out);
        Err(Exception::IllegalFunction)
    }

    /// Sets the coils from `address` (functions 5 and 15), all or none.
    fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
        let _ = (address, values);
        Err(Exception::IllegalFunction)
    }

    /// Sets the holding registers from `address` (functions 6 and 16), all
    /// or none.
    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
        let _ = (address, values);
        Err(Exception::IllegalFunction)
    }

    /// What the device says it is, for read device identification; `None`
    /// for a device without it.
    fn identification(&self) -> Option<&Identification> {
        None
    }
}

/// The most one answer holds at once: the larger of a write's values and
/// a read's scratch (at most 2000 coils, one byte each), the coils packed
/// for the reply, and the reply's PDU.
pub const MOST_HELD: usize = MAX_READ_BITS as usize + MAX_READ_BYTES + MAX_PDU;

/// The connection's stack: frames over the byte stream, and the server on
/// top.
pub type Stack<D> = Chain<Framed<Frames<Frame>, Frame>, Responder<Server<D>>>;

/// The stack for one connection to `device`.
pub fn stack<D: Device>(device: D) -> Stack<D> {
    Chain::new(
        Framed::new(Frames::new()),
        Responder::new(Server::new(device)),
    )
}

/// The Modbus half of a [`Responder`]: answers each frame from a
/// [`Device`].
pub struct Server<D> {
    device: D,
}

impl<D: Device> Server<D> {
    /// A server for `device`.
    pub fn new(device: D) -> Server<D> {
        Server { device }
    }

    /// The device.
    pub fn device(&self) -> &D {
        &self.device
    }

    /// The device, to change.
    pub fn device_mut(&mut self) -> &mut D {
        &mut self.device
    }

    /// The reply PDU to one request PDU.
    pub fn respond(&mut self, pdu: &[u8]) -> Vec<u8> {
        let function = pdu.first().copied().unwrap_or(0);
        let request = match Request::parse(pdu) {
            Ok(request) => request,
            Err(exception) => return exception.to_pdu(function),
        };
        let device = &mut self.device;
        let answered = match request {
            Request::ReadCoils { address, quantity } => {
                read(quantity, false, |out| device.read_coils(address, out)).map(Response::Bits)
            }
            Request::ReadDiscreteInputs { address, quantity } => read(quantity, false, |out| {
                device.read_discrete_inputs(address, out)
            })
            .map(Response::Bits),
            Request::ReadHoldingRegisters { address, quantity } => read(quantity, 0, |out| {
                device.read_holding_registers(address, out)
            })
            .map(Response::Registers),
            Request::ReadInputRegisters { address, quantity } => {
                read(quantity, 0, |out| device.read_input_registers(address, out))
                    .map(Response::Registers)
            }
            Request::WriteSingleCoil { address, value } => device
                .write_coils(address, &[value])
                .map(|()| Response::WriteSingleCoil { address, value }),
            Request::WriteSingleRegister { address, value } => device
                .write_registers(address, &[value])
                .map(|()| Response::WriteSingleRegister { address, value }),
            Request::WriteMultipleCoils { address, values } => {
                device
                    .write_coils(address, &values)
                    .map(|()| Response::WriteMultiple {
                        address,
                        // The codec read at most 1968 values.
                        quantity: values.len() as u16,
                    })
            }
            Request::WriteMultipleRegisters { address, values } => {
                device
                    .write_registers(address, &values)
                    .map(|()| Response::WriteMultiple {
                        address,
                        // The codec read at most 123 values.
                        quantity: values.len() as u16,
                    })
            }
            Request::ReadDeviceIdentification { code, object } => {
                return match device.identification() {
                    None => Exception::IllegalFunction.to_pdu(function),
                    Some(identification) => match identification.answer(code, object) {
                        Ok(identified) => identified
                            .to_pdu()
                            .unwrap_or_else(|_| Exception::ServerDeviceFailure.to_pdu(function)),
                        Err(exception) => exception.to_pdu(function),
                    },
                };
            }
            Request::Other { .. } => Err(Exception::IllegalFunction),
        };
        match answered {
            // A response to a request the codec read is one it writes; a
            // device that broke that gets a device failure.
            Ok(response) => response
                .to_pdu(function)
                .unwrap_or_else(|_| Exception::ServerDeviceFailure.to_pdu(function)),
            Err(exception) => exception.to_pdu(function),
        }
    }
}

/// `quantity` values read by `fill` into a scratch of that many.
fn read<T: Clone>(
    quantity: u16,
    zero: T,
    fill: impl FnOnce(&mut [T]) -> Result<(), Exception>,
) -> Result<Vec<T>, Exception> {
    let mut values = vec![zero; usize::from(quantity)];
    fill(&mut values)?;
    Ok(values)
}

impl<D: Device> Answer for Server<D> {
    type Decoder = Frames<Frame>;
    type Reply = Frame;

    fn most_held(&self) -> usize {
        MOST_HELD
    }

    fn held(reply: &Frame) -> usize {
        reply.pdu.capacity()
    }

    fn answer(&mut self, frame: Frame) -> Outcome<Frame> {
        let pdu = self.respond(&frame.pdu);
        Outcome::Reply(frame.reply(pdu))
    }
}


