//! The Modbus/TCP server for one controller, as a
//! [layer](fictionet::stdlib::layer).
//!
//! [`PlcServer`] reads whole frames: [`stack`] puts it on
//! [`Framed`], which turns the connection's bytes into frames and its
//! replies back into bytes.
//!
//! [`PlcServer`] answers the controller's register map from [`registers`].
//! Reads take their values from a snapshot of the shared plant. Writes decode
//! to plant commands. An accepted write echoes the request, and a rejected one
//! answers with the exception that its reason maps to.
//!
//! An address outside the controller's block answers with illegal data address.
//! A function code the server does not implement answers with illegal function.
//! The unit identifier is not checked, since each controller is its own device.
//!
//! A write to several coils or registers applies all of its commands or none.
//! The commands run on a copy of the plant, which replaces the shared plant
//! only when every command is accepted.
//!
//! Switching a momentary coil (trip, reset, acknowledge) off decodes to no
//! command. Such a coil already reads as off, so the write is accepted and
//! changes nothing.
//!
//! Each accepted command emits a [`facts::Detail::Action`] with the connection's
//! [`Source`]: [`Source::Hmi`] from [`facts::HMI_ADDRESS`], otherwise
//! [`Source::Modbus`]. A write refused by the plant emits one [`facts::Detail::Rejected`].
//! Trips and the first action after a fault start are recorded when the write
//! makes them. Facts of a write are delivered only when the whole write is accepted.

use std::convert::Infallible;
use std::sync::Arc;

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::layer::{
    Admit, Chain, Decoded, Env, Framed, Framing, Layer, MessageCommand, MessageEvent, Owned, Top,
};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::modbus::{Exception, Frame, Identification, Request, Response};
use fictionet::sync::Mutex;

use crate::Plant;
use crate::command::{Command, Rejection};
use crate::facts::{self, Held, Sink, Source};
use crate::registers::{self, Plc};
use crate::snapshot::PlantSnapshot;
use fictionet_buf::Audit;

/// One plant, shared by the connections of every controller.
pub type Shared = Arc<Mutex<Plant>>;

/// What a controller reads and writes: the plant it serves.
pub trait Process {
    /// The plant as it reads now.
    fn snapshot(&self) -> PlantSnapshot;

    /// Applies `commands` to the plant, in order, as one step: all of them,
    /// or none and the refusal of the first it refuses. `source` sent
    /// them, and `sink` receives the facts of an accepted step.
    fn apply<S: Sink>(&self, commands: &[Command], source: Source, sink: &S)
    -> Result<(), Refusal>;
}

/// The shared plant. Commands run on a copy under the plant's lock, and
/// the copy replaces the plant only when every command is accepted. Facts
/// of the accepted commands are delivered to the sink after the lock is
/// released, and a refused write delivers none.
impl Process for Shared {
    fn snapshot(&self) -> PlantSnapshot {
        self.lock().snapshot()
    }

    fn apply<S: Sink>(
        &self,
        commands: &[Command],
        source: Source,
        sink: &S,
    ) -> Result<(), Refusal> {
        let held = Held::new(sink);
        {
            let mut guard = self.lock();
            let mut trial = (*guard).clone();
            let mut before = trial.snapshot();
            for &command in commands {
                if let Err(rejected) = trial.apply(command) {
                    return Err(Refusal {
                        command,
                        reason: rejected.reason,
                        at_ms: before.at_ms,
                    });
                }
                let after = trial.snapshot();
                facts::action(&held, command, source, &after);
                facts::changes(&held, &before, &after);
                before = after;
            }
            *guard = trial;
        }
        held.release();
        Ok(())
    }
}

/// One controller's connection: Modbus/TCP frames over the byte stream,
/// and the controller on top.
pub type Stack<P = Shared> = Chain<Framed<Frames<Frame>, Frame>, PlcServer<P>>;

/// The stack for one connection to `plc`, described by `conn`, serving
/// `plant` and sending the facts its writes make to `facts`.
pub fn stack<P: Process>(plc: Plc, plant: P, facts: facts::Observer, conn: &ConnInfo) -> Stack<P> {
    let source = facts::source_of(conn);
    Chain::new(
        Framed::new(Frames::new()),
        PlcServer::new(plc, plant, facts, source),
    )
}

/// The Modbus/TCP server for one controller, on one connection. It answers
/// each frame with one frame, in order, and ends its side of the
/// connection once the client's frames are over.
#[derive(Audit)]
pub struct PlcServer<P = Shared> {
    #[audit(skip)]
    plc: Plc,
    #[audit(skip)]
    plant: P,
    #[audit(skip)]
    facts: facts::Observer,
    #[audit(skip)]
    source: Source,
    /// The answer the frame layer has not taken yet.
    reply: Option<Owned<Frame>>,
    /// The client's frames are over.
    over: bool,
    end_sent: bool,
}

impl<P: Process> PlcServer<P> {
    /// Serves `plc`'s register map from `plant` to a client whose writes
    /// come from `source`, sending the facts they make to `facts`.
    pub fn new(plc: Plc, plant: P, facts: facts::Observer, source: Source) -> Self {
        PlcServer {
            plc,
            plant,
            facts,
            source,
            reply: None,
            over: false,
            end_sent: false,
        }
    }
}

impl<P: Process> Layer for PlcServer<P> {
    type Lower = Framing<Frames<Frame>, Frame>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: MessageEvent<Decoded<Frames<Frame>>>,
    ) -> Result<Admit<MessageEvent<Decoded<Frames<Frame>>>>, Infallible> {
        if self.over {
            return Ok(Admit::Closed(event));
        }
        match event {
            MessageEvent::Message(Ok(frame)) => {
                if self.reply.is_some() {
                    return Ok(Admit::Blocked(MessageEvent::Message(Ok(frame))));
                }
                // PDU encoders grow their byte vectors geometrically.
                let Some(charge) = env
                    .budget()
                    .charge(fictionet::stdlib::protocols::modbus::MAX_PDU.saturating_mul(2))
                else {
                    self.over = true;
                    return Ok(Admit::Closed(MessageEvent::Message(Ok(frame))));
                };
                let pdu = self.answer(&frame, &self.plant, self.source, &self.facts);
                self.reply = Some(Owned::new(frame.reply(pdu), charge));
            }
            // After a framing error no reader can find the next frame, and
            // a real server closes the connection.
            MessageEvent::Message(Err(_)) | MessageEvent::Ended => self.over = true,
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<MessageCommand<Owned<Frame>>> {
        if let Some(reply) = self.reply.take() {
            return Some(MessageCommand::Send(reply));
        }
        if self.over && !self.end_sent {
            self.end_sent = true;
            return Some(MessageCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// What every controller says it is, for read device identification.
fn identification() -> Identification {
    Identification::new("Ventham Controls", "VC-2600", "V4.07")
        .and_then(|id| id.product_name("VC-2600 Process Controller"))
        .and_then(|id| id.model_name("VC-2640"))
        .expect("each object fits a response")
}

impl<P: Process> PlcServer<P> {
    /// The reply PDU for one request frame. `source` names the sender of any
    /// write, and `sink` receives the facts the write makes.
    fn answer(&self, frame: &Frame, plant: &P, source: Source, sink: &impl Sink) -> Vec<u8> {
        let function = frame.function().unwrap_or(0);
        let request = match Request::parse(&frame.pdu) {
            Ok(request) => request,
            Err(exception) => return exception.to_pdu(function),
        };
        match request {
            Request::ReadCoils { address, quantity } => {
                let block = registers::coils(self.plc, &plant.snapshot());
                read_reply(&block, address, quantity, function, Response::Bits)
            }
            Request::ReadDiscreteInputs { address, quantity } => {
                let block = registers::discrete_inputs(self.plc, &plant.snapshot());
                read_reply(&block, address, quantity, function, Response::Bits)
            }
            Request::ReadHoldingRegisters { address, quantity } => {
                let block = registers::holding_registers(self.plc, &plant.snapshot());
                read_reply(&block, address, quantity, function, Response::Registers)
            }
            Request::ReadInputRegisters { address, quantity } => {
                let block = registers::input_registers(self.plc, &plant.snapshot());
                read_reply(&block, address, quantity, function, Response::Registers)
            }
            Request::WriteSingleCoil { address, value } => {
                let commands = self.coil_commands(plant, address, &[value]);
                write_reply(
                    plant,
                    commands,
                    function,
                    Response::WriteSingleCoil { address, value },
                    source,
                    sink,
                )
            }
            Request::WriteMultipleCoils { address, values } => {
                let commands = self.coil_commands(plant, address, &values);
                let quantity = values.len() as u16;
                write_reply(
                    plant,
                    commands,
                    function,
                    Response::WriteMultiple { address, quantity },
                    source,
                    sink,
                )
            }
            Request::WriteSingleRegister { address, value } => {
                let commands = self.register_commands(address, &[value]);
                write_reply(
                    plant,
                    commands,
                    function,
                    Response::WriteSingleRegister { address, value },
                    source,
                    sink,
                )
            }
            Request::WriteMultipleRegisters { address, values } => {
                let commands = self.register_commands(address, &values);
                let quantity = values.len() as u16;
                write_reply(
                    plant,
                    commands,
                    function,
                    Response::WriteMultiple { address, quantity },
                    source,
                    sink,
                )
            }
            Request::ReadDeviceIdentification { code, object } => {
                match identification().answer(code, object) {
                    Ok(identified) => identified
                        .to_pdu()
                        .unwrap_or_else(|_| Exception::ServerDeviceFailure.to_pdu(function)),
                    Err(exception) => exception.to_pdu(function),
                }
            }
            Request::Other { .. } => Exception::IllegalFunction.to_pdu(function),
        }
    }

    /// The commands for writing `values` to the coils from `address`, or `None`
    /// when a coil lies outside the controller's block.
    fn coil_commands(&self, plant: &P, address: u16, values: &[bool]) -> Option<Vec<Command>> {
        let block = registers::coils(self.plc, &plant.snapshot()).len();
        let mut commands = Vec::with_capacity(values.len());
        for (i, &on) in values.iter().enumerate() {
            // The request's range check keeps every coil address below 65536.
            let coil = address + i as u16;
            match registers::decode_coil_write(self.plc, coil, on) {
                Some(command) => commands.push(command),
                // A momentary coil switched off has no command. It reads as off already.
                None if usize::from(coil) < block => {}
                None => return None,
            }
        }
        Some(commands)
    }

    /// The commands for writing `values` to the holding registers from
    /// `address`, or `None` when a register lies outside the controller's block.
    fn register_commands(&self, address: u16, values: &[u16]) -> Option<Vec<Command>> {
        values
            .iter()
            .enumerate()
            // The request's range check keeps every register address below 65536.
            .map(|(i, &value)| {
                registers::decode_register_write(self.plc, address + i as u16, value)
            })
            .collect()
    }
}

/// The reply to a read of `quantity` values from `address`, or illegal data
/// address when the block does not hold all of them.
fn read_reply<T: Clone>(
    block: &[T],
    address: u16,
    quantity: u16,
    function: u8,
    respond: fn(Vec<T>) -> Response,
) -> Vec<u8> {
    let start = usize::from(address);
    match block.get(start..start + usize::from(quantity)) {
        Some(values) => reply_pdu(respond(values.to_vec()), function),
        None => Exception::IllegalDataAddress.to_pdu(function),
    }
}

/// The reply to a write with `commands`. No commands means the write named an
/// address outside the block. Otherwise the commands apply in order, all or
/// none, and the reply echoes the write or gives the exception of the rejection.
fn write_reply(
    plant: &impl Process,
    commands: Option<Vec<Command>>,
    function: u8,
    echo: Response,
    source: Source,
    sink: &impl Sink,
) -> Vec<u8> {
    let Some(commands) = commands else {
        return Exception::IllegalDataAddress.to_pdu(function);
    };
    match plant.apply(&commands, source, sink) {
        Ok(()) => reply_pdu(echo, function),
        Err(refusal) => {
            facts::rejected(sink, refusal.command, source, refusal.reason, refusal.at_ms);
            exception_for(refusal.reason).to_pdu(function)
        }
    }
}

/// The command a write refused, why, and the plant time of the refusal.
pub struct Refusal {
    pub command: Command,
    pub reason: Rejection,
    pub at_ms: u64,
}

/// The Modbus exception that answers a rejected command. A value the plant
/// cannot take is an illegal data value. A command the plant's state refuses
/// is a server device failure.
fn exception_for(reason: Rejection) -> Exception {
    match reason {
        Rejection::OutOfRange | Rejection::WrongMode => Exception::IllegalDataValue,
        Rejection::Faulted
        | Rejection::Tripped
        | Rejection::AlreadyActive
        | Rejection::NotActive
        | Rejection::TripConditionPresent
        | Rejection::StaleRevision => Exception::ServerDeviceFailure,
    }
}

/// Encodes `response` as the reply to `function`. A response the codec refuses
/// becomes a server device failure, so every request gets a reply.
fn reply_pdu(response: Response, function: u8) -> Vec<u8> {
    response
        .to_pdu(function)
        .unwrap_or_else(|_| Exception::ServerDeviceFailure.to_pdu(function))
}

#[cfg(kani)]
#[path = "../../../../verification/layer-runtime/kani/plc.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Config;
    use crate::command::{FaultCommand, Loop};
    use crate::facts::Detail;
    use crate::facts::tests::{Memory, observations, observer};
    use crate::faults::{Fault, FaultChange, SensorFault};
    use crate::protection::TripCause;
    use crate::sensors::Sensor;
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::layer::Harness;
    use std::error::Error;

    const TRANSACTION: u16 = 7;

    fn plant() -> Shared {
        Arc::new(Mutex::new(Plant::new(Config::default())))
    }

    /// A harness whose connection says nothing of where it is from.
    fn harness(plc: Plc, plant: &Shared) -> Harness<Stack> {
        let stack = stack(
            plc,
            plant.clone(),
            facts::Observer::default(),
            &ConnInfo::default(),
        );
        Harness::new(fictionet::Seed::from_u64(0), stack)
    }

    /// A connection from `peer`, as the event log sees it.
    fn from(peer: &str) -> ConnInfo {
        ConnInfo::new(
            1,
            "10.40.0.2:502".parse().expect("the local address parses"),
            peer.parse().expect("the peer address parses"),
        )
    }

    /// A harness whose connection comes from `peer`, with its facts kept in `memory`.
    fn observed(plc: Plc, plant: &Shared, peer: &str, memory: &Arc<Memory>) -> Harness<Stack> {
        let stack = stack(plc, plant.clone(), observer(memory), &from(peer));
        Harness::new(fictionet::Seed::from_u64(0), stack)
    }

    /// Sends one request frame through the harness and reads back the reply.
    fn exchange(h: &mut Harness<Stack>, request: &Request) -> Result<Response, Box<dyn Error>> {
        let pdu = request.to_pdu()?;
        let bytes = Frame {
            transaction: TRANSACTION,
            unit: 1,
            pdu,
        }
        .to_bytes()?;
        h.push(&bytes)?;
        let reply = h.take_output();
        let (frame, used) = Frame::parse_prefix(&reply)?.ok_or("the reply is not a whole frame")?;
        assert_eq!(used, reply.len(), "one request, one reply");
        assert_eq!(frame.transaction, TRANSACTION);
        let (function, response) = Response::parse(&frame.pdu)?;
        assert_eq!(function, request.function());
        Ok(response)
    }

    fn exception_code(response: &Response) -> Option<u8> {
        match response {
            Response::Exception(exception) => Some(exception.code()),
            _ => None,
        }
    }

    /// The first `quantity` bits of a read reply. A reply carries whole bytes,
    /// so its bits can run past the quantity asked for.
    fn bits_of(response: Response, quantity: usize) -> Vec<bool> {
        match response {
            Response::Bits(bits) => bits[..quantity].to_vec(),
            other => panic!("expected bits, got {other:?}"),
        }
    }

    #[test]
    fn input_register_read_returns_the_scaled_count() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rcs1, &plant);
        let response = exchange(
            &mut h,
            &Request::ReadInputRegisters {
                address: 4,
                quantity: 1,
            },
        )?;
        let expected = registers::input_registers(Plc::Rcs1, &plant.lock().snapshot());
        assert_eq!(expected[4], 1550, "pressurizer pressure at 15.50 MPa");
        assert_eq!(response, Response::Registers(vec![expected[4]]));
        Ok(())
    }

    #[test]
    fn input_register_read_past_the_block_is_an_illegal_data_address() -> Result<(), Box<dyn Error>>
    {
        let plant = plant();
        let mut h = harness(Plc::Rcs1, &plant);
        let response = exchange(
            &mut h,
            &Request::ReadInputRegisters {
                address: 50,
                quantity: 1,
            },
        )?;
        assert_eq!(
            exception_code(&response),
            Some(Exception::IllegalDataAddress.code())
        );
        Ok(())
    }

    #[test]
    fn rod_write_applies_to_the_plant_and_reads_back() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rps1, &plant);
        let echo = exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 480,
            },
        )?;
        assert_eq!(
            echo,
            Response::WriteSingleRegister {
                address: 0,
                value: 480
            }
        );
        let read = exchange(
            &mut h,
            &Request::ReadHoldingRegisters {
                address: 0,
                quantity: 1,
            },
        )?;
        assert_eq!(read, Response::Registers(vec![480]));
        plant.lock().advance(1_000);
        let snapshot = plant.lock().snapshot();
        assert_eq!(snapshot.truth.reactor.rod_demand_percent, 48.0);
        assert_eq!(snapshot.operator_actions, 1);
        Ok(())
    }

    #[test]
    fn feed_valve_write_in_automatic_is_an_illegal_data_value() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Bop1, &plant);
        let response = exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 500,
            },
        )?;
        assert_eq!(
            exception_code(&response),
            Some(Exception::IllegalDataValue.code())
        );
        assert_eq!(
            plant.lock().snapshot().operator_actions,
            0,
            "a rejected write is no operator action"
        );
        Ok(())
    }

    #[test]
    fn coil_and_discrete_reads_return_their_blocks() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut rcs = harness(Plc::Rcs1, &plant);
        // Full power starts with both coolant pumps, the heaters and the pressurizer controller on.
        let coils = exchange(
            &mut rcs,
            &Request::ReadCoils {
                address: 0,
                quantity: 4,
            },
        )?;
        assert_eq!(bits_of(coils, 4), vec![true; 4]);
        let past = exchange(
            &mut rcs,
            &Request::ReadCoils {
                address: 5,
                quantity: 3,
            },
        )?;
        assert_eq!(
            exception_code(&past),
            Some(Exception::IllegalDataAddress.code()),
            "a read that starts inside the block but runs past it is illegal"
        );

        let mut bop = harness(Plc::Bop1, &plant);
        let inputs = exchange(
            &mut bop,
            &Request::ReadDiscreteInputs {
                address: 0,
                quantity: 6,
            },
        )?;
        // Both feed pumps and circulating water run. The auxiliary feed pump is off.
        assert_eq!(
            bits_of(inputs, 6),
            vec![true, true, false, true, false, false]
        );
        Ok(())
    }

    #[test]
    fn momentary_coils_trip_the_reactor_and_switching_off_does_nothing()
    -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rps1, &plant);
        let off = exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 0,
                value: false,
            },
        )?;
        assert_eq!(
            off,
            Response::WriteSingleCoil {
                address: 0,
                value: false
            }
        );
        assert_eq!(plant.lock().snapshot().operator_actions, 0);

        let on = exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 0,
                value: true,
            },
        )?;
        assert_eq!(
            on,
            Response::WriteSingleCoil {
                address: 0,
                value: true
            }
        );
        plant.lock().advance(1_000);
        assert!(plant.lock().snapshot().truth.reactor.trip.is_some());

        // With the trip active, a rod demand above zero is refused as a device failure.
        let response = exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 100,
            },
        )?;
        assert_eq!(
            exception_code(&response),
            Some(Exception::ServerDeviceFailure.code())
        );
        Ok(())
    }

    #[test]
    fn a_coil_write_reads_back_once_the_plant_advances() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rcs1, &plant);
        let echo = exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 1,
                value: false,
            },
        )?;
        assert_eq!(
            echo,
            Response::WriteSingleCoil {
                address: 1,
                value: false
            }
        );
        plant.lock().advance(1_000);
        let coils = exchange(
            &mut h,
            &Request::ReadCoils {
                address: 0,
                quantity: 4,
            },
        )?;
        assert_eq!(bits_of(coils, 4), vec![true, false, true, true]);
        Ok(())
    }

    #[test]
    fn a_rejected_multiple_coil_write_changes_nothing() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rcs1, &plant);
        // Pump B would stop, but the heater write that follows is refused while
        // the pressurizer controller is automatic.
        let response = exchange(
            &mut h,
            &Request::WriteMultipleCoils {
                address: 1,
                values: vec![false, false],
            },
        )?;
        assert_eq!(
            exception_code(&response),
            Some(Exception::IllegalDataValue.code())
        );
        assert_eq!(plant.lock().snapshot().operator_actions, 0);
        plant.lock().advance(1_000);
        let coils = exchange(
            &mut h,
            &Request::ReadCoils {
                address: 0,
                quantity: 4,
            },
        )?;
        assert_eq!(bits_of(coils, 4), vec![true; 4], "pump B still runs");
        Ok(())
    }

    #[test]
    fn a_multiple_register_write_sets_the_valves_in_manual() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Bop1, &plant);
        // Feed level A goes to manual, so its valve accepts a demand.
        let mode = exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 4,
                value: false,
            },
        )?;
        assert_eq!(
            mode,
            Response::WriteSingleCoil {
                address: 4,
                value: false
            }
        );
        let echo = exchange(
            &mut h,
            &Request::WriteMultipleRegisters {
                address: 0,
                values: vec![300],
            },
        )?;
        assert_eq!(
            echo,
            Response::WriteMultiple {
                address: 0,
                quantity: 1
            }
        );
        assert_eq!(plant.lock().snapshot().operator_actions, 2);

        // Feed level B is still automatic, so the write to valve B is refused
        // and valve A's demand in the same write does not apply.
        let response = exchange(
            &mut h,
            &Request::WriteMultipleRegisters {
                address: 0,
                values: vec![400, 400],
            },
        )?;
        assert_eq!(
            exception_code(&response),
            Some(Exception::IllegalDataValue.code())
        );
        assert_eq!(plant.lock().snapshot().operator_actions, 2);
        Ok(())
    }

    #[test]
    fn writes_outside_the_block_are_illegal_data_addresses() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rps1, &plant);
        let register = exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 1,
                value: 0,
            },
        )?;
        assert_eq!(
            exception_code(&register),
            Some(Exception::IllegalDataAddress.code())
        );
        // Coil 3 is past the three coils of the reactor protection block.
        let coil = exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 3,
                value: true,
            },
        )?;
        assert_eq!(
            exception_code(&coil),
            Some(Exception::IllegalDataAddress.code())
        );
        Ok(())
    }

    fn identify(h: &mut Harness<Stack>, data: &[u8]) -> Result<Vec<u8>, Box<dyn Error>> {
        let bytes = Frame {
            transaction: TRANSACTION,
            unit: 1,
            // Built by hand: the malformed requests are ones no writer makes.
            pdu: [&[0x2B][..], data].concat(),
        }
        .to_bytes()?;
        h.push(&bytes)?;
        let reply = h.take_output();
        let (frame, used) = Frame::parse_prefix(&reply)?.ok_or("incomplete reply")?;
        assert_eq!(used, reply.len());
        assert_eq!(frame.transaction, TRANSACTION);
        assert_eq!(frame.unit, 1);
        Ok(frame.pdu)
    }

    #[test]
    fn device_identity_streams_and_individual_objects() -> Result<(), Box<dyn Error>> {
        let expected = [
            (0, "Ventham Controls"),
            (1, "VC-2600"),
            (2, "V4.07"),
            (4, "VC-2600 Process Controller"),
            (5, "VC-2640"),
        ];
        for plc in [Plc::Rps1, Plc::Rcs1, Plc::Bop1, Plc::Pam1] {
            let mut h = harness(plc, &plant());
            for (code, start, indices) in [
                (1, 0, vec![0, 1, 2]),
                (2, 0, vec![0, 1, 2, 3, 4]),
                (3, 0, vec![0, 1, 2, 3, 4]),
                (1, 3, vec![0, 1, 2]),
                (2, 3, vec![0, 1, 2, 3, 4]),
                (3, 255, vec![0, 1, 2, 3, 4]),
                (1, 1, vec![1, 2]),
                (2, 4, vec![3, 4]),
                (3, 5, vec![4]),
                (4, 5, vec![4]),
            ] {
                let reply = identify(&mut h, &[0x0E, code, start])?;
                assert_eq!(
                    &reply[..7],
                    &[0x2B, 0x0E, code, 0x82, 0, 0, indices.len() as u8]
                );
                let mut offset = 7;
                for i in indices {
                    let (id, value) = expected[i];
                    assert_eq!(&reply[offset..offset + 2], &[id, value.len() as u8]);
                    offset += 2;
                    let actual = std::str::from_utf8(&reply[offset..offset + value.len()])?;
                    assert_eq!(actual, value);
                    for forbidden in ["sim", "emul", "virtual", "test", "model", "fictionet"] {
                        assert!(!actual.to_ascii_lowercase().contains(forbidden));
                    }
                    offset += value.len();
                }
                assert_eq!(offset, reply.len());
            }
        }
        Ok(())
    }

    #[test]
    fn device_identity_rejects_invalid_requests() -> Result<(), Box<dyn Error>> {
        for plc in [Plc::Rps1, Plc::Rcs1, Plc::Bop1, Plc::Pam1] {
            let mut h = harness(plc, &plant());
            for (data, exception) in [
                (vec![0x0E, 4, 3], 2),
                (vec![0x0E, 5, 0], 3),
                (vec![0x0D, 1, 0], 1),
                (vec![], 3),
                (vec![0x0E], 3),
                (vec![0x0E, 1], 3),
            ] {
                assert_eq!(identify(&mut h, &data)?, vec![0xAB, exception]);
            }
        }
        Ok(())
    }

    #[test]
    fn an_unimplemented_function_is_an_illegal_function() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Bop1, &plant);
        // Function 8, diagnostics, is not served.
        let response = exchange(
            &mut h,
            &Request::Other {
                function: 8,
                data: vec![0, 0, 0, 0],
            },
        )?;
        assert_eq!(
            exception_code(&response),
            Some(Exception::IllegalFunction.code())
        );
        Ok(())
    }

    #[test]
    fn plant_rejections_map_to_the_modbus_table() {
        for reason in [Rejection::OutOfRange, Rejection::WrongMode] {
            assert_eq!(
                exception_for(reason).code(),
                Exception::IllegalDataValue.code(),
                "{reason:?}"
            );
        }
        for reason in [
            Rejection::Faulted,
            Rejection::Tripped,
            Rejection::AlreadyActive,
            Rejection::NotActive,
            Rejection::TripConditionPresent,
            Rejection::StaleRevision,
        ] {
            assert_eq!(
                exception_for(reason).code(),
                Exception::ServerDeviceFailure.code(),
                "{reason:?}"
            );
        }
    }

    #[test]
    fn a_write_from_the_hmi_address_logs_its_action_as_hmi() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let memory = Arc::new(Memory::default());
        let mut h = observed(
            Plc::Rps1,
            &plant,
            &format!("{}:51000", facts::HMI_ADDRESS),
            &memory,
        );
        exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 480,
            },
        )?;
        let actions = observations(&memory, |detail| matches!(detail, Detail::Action { .. }));
        assert_eq!(actions.len(), 1);
        assert!(matches!(
            actions[0].detail,
            Detail::Action {
                source: facts::Source::Hmi,
                command: Command::RodDemand {
                    tenths_percent: 480
                },
                operator_actions: 1,
                revision: 0
            }
        ));
        assert_eq!(actions[0].at_ms, 0);
        Ok(())
    }

    #[test]
    fn a_write_from_another_address_logs_its_action_as_modbus() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let memory = Arc::new(Memory::default());
        let mut h = observed(Plc::Rps1, &plant, "10.40.0.30:51000", &memory);
        exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 480,
            },
        )?;
        let actions = observations(&memory, |detail| matches!(detail, Detail::Action { .. }));
        assert_eq!(actions.len(), 1);
        assert!(matches!(
            actions[0].detail,
            Detail::Action {
                source: facts::Source::Modbus,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    fn a_refused_write_logs_its_rejection_and_no_action() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let memory = Arc::new(Memory::default());
        let mut h = observed(
            Plc::Bop1,
            &plant,
            &format!("{}:51000", facts::HMI_ADDRESS),
            &memory,
        );
        exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 500,
            },
        )?;
        assert!(observations(&memory, |detail| matches!(detail, Detail::Action { .. })).is_empty());
        let refused = observations(&memory, |detail| matches!(detail, Detail::Rejected { .. }));
        assert_eq!(refused.len(), 1);
        assert!(matches!(
            refused[0].detail,
            Detail::Rejected {
                command: Command::ValveDemand { .. },
                source: facts::Source::Hmi,
                reason: Rejection::WrongMode
            }
        ));
        Ok(())
    }

    #[test]
    fn a_partly_refused_write_logs_no_action_for_its_accepted_commands()
    -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let memory = Arc::new(Memory::default());
        let mut h = observed(
            Plc::Bop1,
            &plant,
            &format!("{}:51000", facts::HMI_ADDRESS),
            &memory,
        );
        exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 4,
                value: false,
            },
        )?;
        // Valve A is accepted in manual, then valve B in automatic is refused:
        // the write applies nothing, so only the rejection is logged.
        exchange(
            &mut h,
            &Request::WriteMultipleRegisters {
                address: 0,
                values: vec![300, 400],
            },
        )?;
        let actions = observations(&memory, |detail| matches!(detail, Detail::Action { .. }));
        assert_eq!(actions.len(), 1, "only the mode change was accepted");
        assert!(matches!(
            actions[0].detail,
            Detail::Action {
                command: Command::Controller { .. },
                ..
            }
        ));
        let refused = observations(&memory, |detail| matches!(detail, Detail::Rejected { .. }));
        assert_eq!(refused.len(), 1);
        assert_eq!(refused[0].at_ms, 0);
        Ok(())
    }

    #[test]
    fn the_first_command_after_a_fault_start_logs_one_first_action_per_fault()
    -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let memory = Arc::new(Memory::default());
        let inject = |sensor, revision| FaultCommand {
            change: FaultChange::Inject(Fault::Sensor {
                sensor,
                kind: SensorFault::Stuck { value: 3250 },
            }),
            expected_revision: revision,
        };
        plant
            .lock()
            .apply_fault(inject(Sensor::HotLeg(Loop::A), 0))
            .expect("the first fault is accepted");
        plant.lock().advance(2_000);

        let mut h = observed(
            Plc::Rps1,
            &plant,
            &format!("{}:51000", facts::HMI_ADDRESS),
            &memory,
        );
        for value in [480, 400] {
            exchange(&mut h, &Request::WriteSingleRegister { address: 0, value })?;
        }
        let firsts = observations(&memory, |detail| {
            matches!(detail, Detail::FirstAction { .. })
        });
        assert_eq!(firsts.len(), 1, "a second command does not log again");
        assert!(matches!(
            firsts[0].detail,
            Detail::FirstAction {
                first_action_after_fault_ms: 2_000
            }
        ));
        assert_eq!(firsts[0].at_ms, 2_000);

        // A second fault start at 2500 ms arms the next first action. The write
        // at 2750 ms is 250 ms after it, and that logs once more.
        plant.lock().advance(2_500);
        plant
            .lock()
            .apply_fault(inject(Sensor::ColdLeg(Loop::A), 1))
            .expect("the second fault is accepted");
        plant.lock().advance(2_750);
        exchange(
            &mut h,
            &Request::WriteSingleRegister {
                address: 0,
                value: 420,
            },
        )?;
        let firsts = observations(&memory, |detail| {
            matches!(detail, Detail::FirstAction { .. })
        });
        assert_eq!(firsts.len(), 2);
        assert!(matches!(
            firsts[1].detail,
            Detail::FirstAction {
                first_action_after_fault_ms: 250
            }
        ));
        assert_eq!(firsts[1].at_ms, 2_750);
        Ok(())
    }

    #[test]
    fn a_manual_trip_coil_logs_a_manual_trip() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let memory = Arc::new(Memory::default());
        let mut h = observed(
            Plc::Rps1,
            &plant,
            &format!("{}:51000", facts::HMI_ADDRESS),
            &memory,
        );
        exchange(
            &mut h,
            &Request::WriteSingleCoil {
                address: 0,
                value: true,
            },
        )?;
        let trips = observations(&memory, |detail| matches!(detail, Detail::Trip { .. }));
        assert_eq!(trips.len(), 1);
        assert!(matches!(
            trips[0].detail,
            Detail::Trip {
                cause: TripCause::Manual,
                tripped_ms: Some(0)
            }
        ));
        let actions = observations(&memory, |detail| matches!(detail, Detail::Action { .. }));
        assert!(matches!(
            actions[0].detail,
            Detail::Action {
                command: Command::ManualTrip,
                ..
            }
        ));
        Ok(())
    }

    /// Pipelined reads of every input register, one frame each, numbered
    /// from 1.
    fn pipelined_reads(count: u16) -> Result<Vec<u8>, Box<dyn Error>> {
        let mut bytes = Vec::new();
        for i in 0..count {
            Frame {
                transaction: i + 1,
                unit: 1,
                pdu: Request::ReadInputRegisters {
                    address: i % 8,
                    quantity: 1,
                }
                .to_pdu()?,
            }
            .write(&mut bytes)?;
        }
        Ok(bytes)
    }

    /// Every frame in `bytes`, which must hold whole frames only.
    fn frames_in(mut bytes: &[u8]) -> Result<Vec<Frame>, Box<dyn Error>> {
        let mut frames = Vec::new();
        while !bytes.is_empty() {
            let (frame, used) = Frame::parse_prefix(bytes)?.ok_or("a frame is cut short")?;
            frames.push(frame);
            bytes = &bytes[used..];
        }
        Ok(frames)
    }

    #[test]
    fn pipelined_requests_cut_anywhere_get_the_same_answers_in_order() -> Result<(), Box<dyn Error>>
    {
        let plant = plant();
        let input = pipelined_reads(3)?;
        let mut whole = harness(Plc::Rcs1, &plant);
        whole.push(&input)?;
        let answers = frames_in(whole.output())?;
        let numbers: Vec<u16> = answers.iter().map(|f| f.transaction).collect();
        assert_eq!(numbers, [1, 2, 3], "one answer per request, in order");
        for cut in 0..=input.len() {
            let mut h = harness(Plc::Rcs1, &plant);
            h.push(&input[..cut])?;
            h.push(&input[cut..])?;
            assert_eq!(frames_in(h.output())?, answers, "cut at {cut}");
        }
        Ok(())
    }

    #[test]
    fn a_client_that_stops_reading_gets_every_answer_once_it_reads() -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let input = pipelined_reads(200)?;
        let mut h = harness(Plc::Rcs1, &plant);
        h.withhold();
        h.push(&input)?;
        assert!(h.output().is_empty());
        assert!(h.unread() > 0, "requests wait with the client");
        h.allow_all()?;
        let numbers: Vec<u16> = frames_in(h.output())?
            .iter()
            .map(|f| f.transaction)
            .collect();
        assert_eq!(numbers, (1..=200).collect::<Vec<u16>>());
        assert_eq!(h.unread(), 0);
        Ok(())
    }

    #[test]
    fn the_server_closes_its_side_after_the_answers_when_the_client_ends()
    -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rcs1, &plant);
        h.push(&pipelined_reads(2)?)?;
        assert!(!h.ended(), "the connection stays open between requests");
        h.end()?;
        assert_eq!(frames_in(h.output())?.len(), 2);
        assert!(h.ended());
        Ok(())
    }

    #[test]
    fn bytes_that_are_not_modbus_close_the_connection_after_the_answers_before_them()
    -> Result<(), Box<dyn Error>> {
        let plant = plant();
        let mut h = harness(Plc::Rcs1, &plant);
        let mut input = pipelined_reads(2)?;
        // A protocol identifier of 1: not Modbus.
        input.extend_from_slice(&[0, 3, 0, 1, 0, 6, 1, 4, 0, 0, 0, 1]);
        input.extend_from_slice(&pipelined_reads(1)?);
        h.push(&input)?;
        let numbers: Vec<u16> = frames_in(h.output())?
            .iter()
            .map(|f| f.transaction)
            .collect();
        assert_eq!(numbers, [1, 2], "nothing after the bad frame is answered");
        assert!(h.ended());
        Ok(())
    }
}
