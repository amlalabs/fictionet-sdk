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

#[cfg(kani)]
#[path = "../../../../verification/ot/kani/modbus_resources.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::layer::{Budget, Harness};
    use fictionet::stdlib::protocols::modbus::{ObjectId, ReadDeviceId, function};

    /// Sixty-four coils and sixty-four holding registers from address 0.
    struct Table {
        coils: [bool; 64],
        registers: [u16; 64],
        identification: Option<Identification>,
    }

    impl Table {
        fn new() -> Table {
            Table {
                coils: [false; 64],
                registers: [0; 64],
                identification: Some(
                    Identification::new("Acme", "AC-100", "V1.02")
                        .unwrap()
                        .model_name("AC-100 Controller")
                        .unwrap()
                        .extended(0x80, vec![b'e'; 200])
                        .unwrap()
                        .extended(0x81, vec![b'f'; 200])
                        .unwrap(),
                ),
            }
        }
    }

    fn range<T>(table: &mut [T], address: u16, n: usize) -> Result<&mut [T], Exception> {
        let start = usize::from(address);
        table
            .get_mut(start..start + n)
            .ok_or(Exception::IllegalDataAddress)
    }

    impl Device for Table {
        fn read_coils(&mut self, address: u16, out: &mut [bool]) -> Result<(), Exception> {
            out.copy_from_slice(range(&mut self.coils, address, out.len())?);
            Ok(())
        }
        fn read_holding_registers(
            &mut self,
            address: u16,
            out: &mut [u16],
        ) -> Result<(), Exception> {
            out.copy_from_slice(range(&mut self.registers, address, out.len())?);
            Ok(())
        }
        fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
            range(&mut self.coils, address, values.len())?.copy_from_slice(values);
            Ok(())
        }
        fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
            range(&mut self.registers, address, values.len())?.copy_from_slice(values);
            Ok(())
        }
        fn identification(&self) -> Option<&Identification> {
            self.identification.as_ref()
        }
    }

    /// Sends `request` as transaction `transaction` and reads the reply as
    /// a client would.
    fn exchange(
        harness: &mut Harness<Stack<Table>>,
        transaction: u16,
        request: &Request,
    ) -> Response {
        let frame = Frame {
            transaction,
            unit: 1,
            pdu: request.to_pdu().unwrap(),
        };
        harness.push(&frame.to_bytes().unwrap()).unwrap();
        let reply = Frame::parse(&harness.take_output()).unwrap();
        assert_eq!((reply.transaction, reply.unit), (transaction, 1));
        let (function, response) = Response::parse(&reply.pdu).unwrap();
        assert_eq!(function, request.function());
        response
    }

    #[test]
    fn reads_see_what_writes_set() {
        let mut harness = Harness::new(Seed::from_u64(1), stack(Table::new()));
        let write = Request::WriteMultipleRegisters {
            address: 10,
            values: vec![7, 8, 9],
        };
        assert_eq!(
            exchange(&mut harness, 1, &write),
            Response::WriteMultiple {
                address: 10,
                quantity: 3
            }
        );
        let read = Request::ReadHoldingRegisters {
            address: 9,
            quantity: 5,
        };
        assert_eq!(
            exchange(&mut harness, 2, &read),
            Response::Registers(vec![0, 7, 8, 9, 0])
        );
        let coil = Request::WriteSingleCoil {
            address: 3,
            value: true,
        };
        assert_eq!(
            exchange(&mut harness, 3, &coil),
            Response::WriteSingleCoil {
                address: 3,
                value: true
            }
        );
        let Response::Bits(bits) = exchange(
            &mut harness,
            4,
            &Request::ReadCoils {
                address: 0,
                quantity: 5,
            },
        ) else {
            panic!("coils read as bits")
        };
        assert_eq!(&bits[..5], &[false, false, false, true, false]);
        assert!(bits[5..].iter().all(|&b| !b));
        assert_eq!(harness.layer().upper().answer().device().registers[11], 8);
    }

    #[test]
    fn requests_the_device_cannot_do_get_its_exception() {
        let mut harness = Harness::new(Seed::from_u64(2), stack(Table::new()));
        for (request, exception) in [
            (
                Request::ReadHoldingRegisters {
                    address: 60,
                    quantity: 5,
                },
                Exception::IllegalDataAddress,
            ),
            (
                Request::ReadInputRegisters {
                    address: 0,
                    quantity: 1,
                },
                Exception::IllegalFunction,
            ),
            (
                Request::Other {
                    function: 0x41,
                    data: vec![1, 2],
                },
                Exception::IllegalFunction,
            ),
            (
                Request::ReadDeviceIdentification {
                    code: ReadDeviceId::Individual,
                    object: ObjectId::VENDOR_URL,
                },
                Exception::IllegalDataAddress,
            ),
        ] {
            assert_eq!(
                exchange(&mut harness, 9, &request),
                Response::Exception(exception)
            );
        }
        // A request the codec refuses gets the exception it names.
        let bad = Frame {
            transaction: 5,
            unit: 1,
            pdu: vec![function::READ_HOLDING_REGISTERS, 0, 0, 0, 0],
        };
        harness.push(&bad.to_bytes().unwrap()).unwrap();
        let reply = Frame::parse(&harness.take_output()).unwrap();
        assert_eq!(
            Response::parse(&reply.pdu),
            Ok((3, Response::Exception(Exception::IllegalDataValue)))
        );
    }

    #[test]
    fn device_identification_streams_through_the_server() {
        let mut harness = Harness::new(Seed::from_u64(3), stack(Table::new()));
        let mut object = ObjectId(0);
        let mut seen = Vec::new();
        loop {
            let request = Request::ReadDeviceIdentification {
                code: ReadDeviceId::Extended,
                object,
            };
            let Response::DeviceIdentification(identified) = exchange(&mut harness, 1, &request)
            else {
                panic!("an identification response")
            };
            seen.extend(identified.objects);
            match identified.next {
                Some(next) => object = next,
                None => break,
            }
        }
        let table = Table::new();
        assert_eq!(seen, table.identification.as_ref().unwrap().objects());

        let mut without = Table::new();
        without.identification = None;
        let mut harness = Harness::new(Seed::from_u64(4), stack(without));
        let request = Request::ReadDeviceIdentification {
            code: ReadDeviceId::Basic,
            object: ObjectId(0),
        };
        assert_eq!(
            exchange(&mut harness, 1, &request),
            Response::Exception(Exception::IllegalFunction)
        );
    }

    #[test]
    fn a_framing_error_ends_the_connection() {
        let mut harness = Harness::new(Seed::from_u64(5), stack(Table::new()));
        // Protocol identifier 5 is not Modbus.
        harness.push(&[0, 1, 0, 5, 0, 6, 1, 3, 0, 0, 0, 1]).unwrap();
        assert!(harness.take_output().is_empty());
        assert!(harness.ended());
    }

    /// With less room than an answer may hold, a request waits, and
    /// nothing is allocated for it; with the room, it is answered, and
    /// once the reply is written only the frame layer's state stays
    /// charged.
    #[test]
    fn a_request_waits_until_its_answer_is_paid_for() {
        let request = Frame {
            transaction: 1,
            unit: 1,
            pdu: Request::ReadCoils {
                address: 0,
                quantity: 8,
            }
            .to_pdu()
            .unwrap(),
        }
        .to_bytes()
        .unwrap();
        // Room for the frame layer's buffer and the frame, short of the
        // answer.
        let budget = Budget::new(MOST_HELD - 1);
        let mut harness =
            Harness::with_budget(Seed::from_u64(6), stack(Table::new()), budget.clone());
        harness.push(&request).unwrap();
        assert!(harness.output().is_empty());
        assert!(budget.used() < MOST_HELD);

        let budget = Budget::new(MOST_HELD + 2 * MAX_PDU + 64);
        let mut harness =
            Harness::with_budget(Seed::from_u64(6), stack(Table::new()), budget.clone());
        harness.push(&request).unwrap();
        let idle = budget.used();
        assert!(!harness.take_output().is_empty());
        harness.push(&request).unwrap();
        assert!(!harness.take_output().is_empty());
        assert_eq!(budget.used(), idle);
    }

    /// Every address of every table, for the replay's reads and writes.
    struct Everything {
        coils: Vec<bool>,
        registers: Vec<u16>,
        identification: Identification,
    }

    impl Device for Everything {
        fn read_coils(&mut self, address: u16, out: &mut [bool]) -> Result<(), Exception> {
            out.copy_from_slice(range(&mut self.coils, address, out.len())?);
            Ok(())
        }
        fn read_holding_registers(
            &mut self,
            address: u16,
            out: &mut [u16],
        ) -> Result<(), Exception> {
            out.copy_from_slice(range(&mut self.registers, address, out.len())?);
            Ok(())
        }
        fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
            range(&mut self.coils, address, values.len())?.copy_from_slice(values);
            Ok(())
        }
        fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
            range(&mut self.registers, address, values.len())?.copy_from_slice(values);
            Ok(())
        }
        fn identification(&self) -> Option<&Identification> {
            Some(&self.identification)
        }
    }

    /// A request PDU drawn from `entropy`: mostly well formed requests of
    /// every function, at every size up to the largest, with some
    /// malformed ones and some of any bytes.
    fn drawn(entropy: &impl fictionet::Entropy) -> Vec<u8> {
        let below = |n: u64| entropy.random_below(n);
        let quantity = |max: u16| match below(4) {
            0 => max,
            1 => 1,
            _ => below(u64::from(max)) as u16 + 1,
        };
        let address = || below(65536) as u16;
        let request = match below(10) {
            0 => Request::ReadCoils {
                address: 0,
                quantity: quantity(2000),
            },
            1 => Request::ReadHoldingRegisters {
                address: address() & 0xff00,
                quantity: quantity(125),
            },
            2 => Request::WriteMultipleCoils {
                address: 0,
                values: (0..quantity(1968)).map(|_| below(2) == 1).collect(),
            },
            3 => Request::WriteMultipleRegisters {
                address: address() & 0xff00,
                values: (0..quantity(123)).map(|_| below(65536) as u16).collect(),
            },
            4 => Request::WriteSingleRegister {
                address: address(),
                value: below(65536) as u16,
            },
            5 | 6 => Request::ReadDeviceIdentification {
                code: ReadDeviceId::from_code(below(4) as u8 + 1).unwrap(),
                object: ObjectId(below(256) as u8),
            },
            7 => Request::ReadInputRegisters {
                address: address(),
                quantity: quantity(125),
            },
            _ => {
                let mut pdu = vec![0u8; below(MAX_PDU as u64) as usize + 1];
                entropy.fill_random(&mut pdu);
                if below(2) == 0 {
                    pdu[0] = [1, 3, 15, 16, 43][below(5) as usize];
                }
                return pdu;
            }
        };
        request
            .to_pdu()
            .unwrap_or_else(|_| vec![function::READ_COILS, 0, 0, 0, 0])
    }

    /// Each answer of a long session, on every kind of request, holds at
    /// most the responder's charge at any moment, and asks the allocator
    /// for at most that much (per input byte 0, fixed [`MOST_HELD`], as
    /// in the counted proofs).
    #[test]
    fn costed_answers_stay_within_the_charge() {
        use crate::cost::{Charged, Costs, Linear};
        let entropy = fictionet::SeededEntropy::new(Seed::from_u64(8));
        let linear = Linear {
            num: 0,
            den: 1,
            fixed: MOST_HELD,
        };
        // The device's own tables are the world's, not the peer's, and are
        // made before the session.
        let mut server = Server::new(Everything {
            coils: vec![false; 65536],
            registers: vec![0; 65536],
            identification: Table::new().identification.unwrap(),
        });
        let mut costs = Costs::new("Modbus server answers");
        let mut last: Option<Vec<u8>> = None;
        for _ in 0..fictionet::stdlib::test_support::rounds(20_000) {
            let pdu = drawn(&entropy);
            let reply = costs.step(pdu.len(), MOST_HELD, linear, || {
                // The reply before this one has been written by now.
                drop(last.take());
                Charged::new(server.respond(&pdu), 0)
            });
            assert!(!reply.is_empty() && reply.len() <= MAX_PDU);
            last = Some(reply);
        }
        costs.print();
    }
}
