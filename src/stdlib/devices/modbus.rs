//! The Modbus/TCP view of a device, a gateway that routes by unit
//! identifier, and a client session.
//!
//! A device offers Modbus through [`Tables`]: its coils, discrete inputs,
//! input registers and holding registers, read and written by address.
//! [`answer`] turns one request PDU into its reply PDU against any
//! [`Tables`], including device identification (function 43, MEI type 14)
//! from the device's [`Identity`]. An [`Answer`] is what a connection
//! talks to: one device that ignores the unit identifier, a controller
//! seen through a [`MemoryMap`] ([`Mapped`]), or a [`Gateway`] that hands
//! each unit identifier to the device behind it. [`ModbusServer`] is the
//! connection's layer and [`ModbusView`] puts it on a port of a
//! [`Station`](super::station::Station).
//!
//! A controller's tables are windows onto its memory, never a copy: a
//! write to a holding register is a write to the memory bytes the map
//! names, and the program sees it at its next read.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::sync::Arc;

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::layer::{
    Admit, Chain, Decoded, Discard, Env, Framed, Framing, Layer, MessageCommand, MessageEvent,
    Owned, Top,
};
use fictionet::stdlib::protocols::modbus::{
    self, Exception, Frame, MAX_PDU, Request, Response, function,
};
use fictionet::stdlib::world::net::Host;
use fictionet::sync::Mutex;

use super::identity::Identity;
use super::memory::{AccessError, Area, Item, Size};
use super::plc::Controller;
use super::process::Shared;
use super::rtu::Value;
use super::station::View;

/// A device's four Modbus tables. Each method answers the whole request
/// or fails with the exception the device sends back.
pub trait Tables: Send {
    /// What the device says it is, for device identification.
    fn identity(&self) -> &Identity;
    /// `quantity` coils from `address`.
    fn read_coils(&mut self, address: u16, quantity: u16) -> Result<Vec<bool>, Exception>;
    /// `quantity` discrete inputs from `address`.
    fn read_discrete_inputs(&mut self, address: u16, quantity: u16)
    -> Result<Vec<bool>, Exception>;
    /// `quantity` input registers from `address`.
    fn read_input_registers(&mut self, address: u16, quantity: u16) -> Result<Vec<u16>, Exception>;
    /// `quantity` holding registers from `address`.
    fn read_holding_registers(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<u16>, Exception>;
    /// Sets coils from `address`, all or none.
    fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception>;
    /// Sets holding registers from `address`, all or none.
    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception>;
}

/// The reply PDU to the request PDU `pdu`, from `tables`. A request that
/// does not parse gets the exception the codec gives it; a function
/// outside the eight table functions and device identification gets
/// illegal function.
pub fn answer(tables: &mut dyn Tables, pdu: &[u8]) -> Vec<u8> {
    let code = pdu.first().copied().unwrap_or(0);
    let request = match Request::parse(pdu) {
        Ok(request) => request,
        Err(exception) => return exception.to_pdu(code),
    };
    let response = match request {
        Request::ReadCoils { address, quantity } => {
            tables.read_coils(address, quantity).map(Response::Bits)
        }
        Request::ReadDiscreteInputs { address, quantity } => tables
            .read_discrete_inputs(address, quantity)
            .map(Response::Bits),
        Request::ReadInputRegisters { address, quantity } => tables
            .read_input_registers(address, quantity)
            .map(Response::Registers),
        Request::ReadHoldingRegisters { address, quantity } => tables
            .read_holding_registers(address, quantity)
            .map(Response::Registers),
        Request::WriteSingleCoil { address, value } => tables
            .write_coils(address, &[value])
            .map(|()| Response::WriteSingleCoil { address, value }),
        Request::WriteSingleRegister { address, value } => tables
            .write_registers(address, &[value])
            .map(|()| Response::WriteSingleRegister { address, value }),
        Request::WriteMultipleCoils { address, values } => tables
            .write_coils(address, &values)
            .map(|()| Response::WriteMultiple {
                address,
                quantity: values.len() as u16,
            }),
        Request::WriteMultipleRegisters { address, values } => tables
            .write_registers(address, &values)
            .map(|()| Response::WriteMultiple {
                address,
                quantity: values.len() as u16,
            }),
        Request::Other {
            function: IDENTIFICATION,
            data,
        } => return identification(tables.identity(), &data),
        Request::Other { function, .. } => return Exception::IllegalFunction.to_pdu(function),
    };
    match response {
        // A read the codec accepted asks for no more than one reply holds.
        Ok(response) => response
            .to_pdu(code)
            .unwrap_or_else(|_| Exception::ServerDeviceFailure.to_pdu(code)),
        Err(exception) => exception.to_pdu(code),
    }
}

/// Encapsulated interface transport, which carries device identification.
const IDENTIFICATION: u8 = 0x2b;
/// The MEI type of Read Device Identification.
const READ_DEVICE_ID: u8 = 0x0e;

/// The reply to Read Device Identification (Modbus Application Protocol
/// v1.1b3, section 6.21). Objects 0 to 2 (vendor, product code, revision)
/// are always present; objects 3 to 6 (vendor URL, product name, model,
/// application name) when the identity has them. The revision reads
/// `V<major>.<minor>` with two minor digits. Objects that do not fit one
/// reply are left for the next request, which the reply's "more follows"
/// and next object identifier ask for.
fn identification(identity: &Identity, data: &[u8]) -> Vec<u8> {
    let &[mei, code, first] = data else {
        return Exception::IllegalDataValue.to_pdu(IDENTIFICATION);
    };
    if mei != READ_DEVICE_ID {
        return Exception::IllegalFunction.to_pdu(IDENTIFICATION);
    }
    let revision = format!(
        "V{}.{:02}",
        identity.firmware.major, identity.firmware.minor
    );
    let all: [(u8, &str); 7] = [
        (0, &identity.vendor),
        (1, &identity.order_number),
        (2, &revision),
        (3, &identity.vendor_url),
        (4, &identity.product),
        (5, &identity.model),
        (6, &identity.application),
    ];
    let objects: Vec<(u8, &[u8])> = all
        .iter()
        .filter(|(id, value)| *id < 3 || !value.is_empty())
        .map(|&(id, value)| (id, &value.as_bytes()[..value.len().min(MAX_OBJECT)]))
        .collect();
    let last_basic = objects.iter().take_while(|(id, _)| *id < 3).count();
    let start = objects.iter().position(|&(id, _)| id == first);
    let selected = match code {
        1 => &objects[start.filter(|&i| i < last_basic).unwrap_or(0)..last_basic],
        2 | 3 => &objects[start.unwrap_or(0)..],
        4 => match start {
            Some(i) => &objects[i..=i],
            None => return Exception::IllegalDataAddress.to_pdu(IDENTIFICATION),
        },
        _ => return Exception::IllegalDataValue.to_pdu(IDENTIFICATION),
    };
    // Function, MEI type, code, conformity (regular, with individual
    // access), more follows, next object, number of objects.
    let mut reply = vec![IDENTIFICATION, READ_DEVICE_ID, code, 0x82, 0, 0, 0];
    let mut count = 0u8;
    for (i, &(id, value)) in selected.iter().enumerate() {
        if reply.len() + 2 + value.len() > MAX_PDU {
            reply[4] = 0xff;
            reply[5] = selected[i].0;
            break;
        }
        reply.extend([id, value.len() as u8]);
        reply.extend_from_slice(value);
        count += 1;
    }
    reply[6] = count;
    reply
}

/// The longest object value one reply can carry: the PDU less the
/// reply's header and one object's id and length.
const MAX_OBJECT: usize = MAX_PDU - 9;

/// What a connection's requests go to.
pub trait Answer: Send + Sync + 'static {
    /// The reply PDU to the request PDU `pdu`, sent to unit `unit`.
    fn answer(&self, unit: u8, pdu: &[u8]) -> Vec<u8>;
}

/// A device on its own answers every unit identifier.
impl<D: Tables + 'static> Answer for Mutex<D> {
    fn answer(&self, _unit: u8, pdu: &[u8]) -> Vec<u8> {
        answer(&mut *self.lock(), pdu)
    }
}

/// A run of bits in a controller's memory that a bit table reads: Modbus
/// address 0 is bit `bit` of byte `byte` of `area`, and the table has
/// `count` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bits {
    /// The area.
    pub area: Area,
    /// The byte of address 0.
    pub byte: u32,
    /// The bit of address 0.
    pub bit: u8,
    /// The table's length.
    pub count: u16,
}

/// A run of words in a controller's memory that a register table reads:
/// Modbus address 0 is the word at byte `byte` of `area`, and the table
/// has `count` registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Words {
    /// The area.
    pub area: Area,
    /// The byte of address 0.
    pub byte: u32,
    /// The table's length.
    pub count: u16,
}

/// Where each Modbus table of a controller lies in its memory. A table
/// with no window answers every address with illegal data address. Coils
/// and holding registers are written through; the others are read only.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MemoryMap {
    /// The coils.
    pub coils: Option<Bits>,
    /// The discrete inputs.
    pub discrete_inputs: Option<Bits>,
    /// The input registers.
    pub input_registers: Option<Words>,
    /// The holding registers.
    pub holding_registers: Option<Words>,
}

/// A controller's Modbus tables, through a [`MemoryMap`].
pub struct Mapped {
    controller: Shared<dyn Controller>,
    map: MemoryMap,
}

impl Mapped {
    /// `controller`'s memory, seen through `map`.
    pub fn new(controller: Shared<dyn Controller>, map: MemoryMap) -> Mapped {
        Mapped { controller, map }
    }
}

impl Answer for Mapped {
    fn answer(&self, _unit: u8, pdu: &[u8]) -> Vec<u8> {
        let mut controller = self.controller.lock();
        answer(
            &mut Window {
                controller: &mut *controller,
                map: self.map,
            },
            pdu,
        )
    }
}

/// One request's view of a controller through its map.
struct Window<'a> {
    controller: &'a mut dyn Controller,
    map: MemoryMap,
}

/// The exception for a memory access that failed.
fn exception(error: AccessError) -> Exception {
    match error {
        AccessError::NoArea | AccessError::OutOfRange => Exception::IllegalDataAddress,
        AccessError::InvalidBit | AccessError::DataLength => Exception::ServerDeviceFailure,
    }
}

/// The memory item for `quantity` bits from `address` of `window`.
fn bit_item(window: Option<Bits>, address: u16, quantity: u16) -> Result<Item, Exception> {
    let window = window.ok_or(Exception::IllegalDataAddress)?;
    if u32::from(address) + u32::from(quantity) > u32::from(window.count) {
        return Err(Exception::IllegalDataAddress);
    }
    let first = u64::from(window.byte) * 8 + u64::from(window.bit) + u64::from(address);
    Ok(Item {
        area: window.area,
        byte: u32::try_from(first / 8).map_err(|_| Exception::IllegalDataAddress)?,
        bit: (first % 8) as u8,
        size: Size::Bit,
        count: quantity,
    })
}

/// The memory item for `quantity` registers from `address` of `window`.
fn word_item(window: Option<Words>, address: u16, quantity: u16) -> Result<Item, Exception> {
    let window = window.ok_or(Exception::IllegalDataAddress)?;
    if u32::from(address) + u32::from(quantity) > u32::from(window.count) {
        return Err(Exception::IllegalDataAddress);
    }
    Ok(Item {
        area: window.area,
        byte: window
            .byte
            .checked_add(2 * u32::from(address))
            .ok_or(Exception::IllegalDataAddress)?,
        bit: 0,
        size: Size::Word,
        count: quantity,
    })
}

impl Window<'_> {
    fn bits(
        &self,
        window: Option<Bits>,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<bool>, Exception> {
        let item = bit_item(window, address, quantity)?;
        let bytes = self.controller.memory().read(&item).map_err(exception)?;
        Ok(bytes.into_iter().map(|b| b != 0).collect())
    }

    fn words(
        &self,
        window: Option<Words>,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<u16>, Exception> {
        let item = word_item(window, address, quantity)?;
        let bytes = self.controller.memory().read(&item).map_err(exception)?;
        Ok(bytes
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&w| u16::from_be_bytes(w))
            .collect())
    }
}

impl Tables for Window<'_> {
    fn identity(&self) -> &Identity {
        self.controller.identity()
    }

    fn read_coils(&mut self, address: u16, quantity: u16) -> Result<Vec<bool>, Exception> {
        self.bits(self.map.coils, address, quantity)
    }

    fn read_discrete_inputs(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<bool>, Exception> {
        self.bits(self.map.discrete_inputs, address, quantity)
    }

    fn read_input_registers(&mut self, address: u16, quantity: u16) -> Result<Vec<u16>, Exception> {
        self.words(self.map.input_registers, address, quantity)
    }

    fn read_holding_registers(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<u16>, Exception> {
        self.words(self.map.holding_registers, address, quantity)
    }

    fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
        let item = bit_item(self.map.coils, address, values.len() as u16)?;
        let data: Vec<u8> = values.iter().map(|&on| u8::from(on)).collect();
        self.controller
            .memory_mut()
            .write(&item, &data)
            .map_err(exception)
    }

    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
        let item = word_item(self.map.holding_registers, address, values.len() as u16)?;
        let data: Vec<u8> = values.iter().flat_map(|v| v.to_be_bytes()).collect();
        self.controller
            .memory_mut()
            .write(&item, &data)
            .map_err(exception)
    }
}

/// A Modbus/TCP gateway in front of serial devices: each unit identifier
/// names the device behind it. A unit with no device gets gateway path
/// unavailable.
#[derive(Clone, Default)]
pub struct Gateway {
    units: BTreeMap<u8, Arc<dyn Answer>>,
}

impl Gateway {
    /// A gateway with no devices behind it.
    pub fn new() -> Gateway {
        Gateway::default()
    }

    /// Puts `device` behind the gateway at `unit`, replacing any device
    /// there.
    pub fn unit(mut self, unit: u8, device: Arc<dyn Answer>) -> Gateway {
        self.units.insert(unit, device);
        self
    }
}

impl Answer for Gateway {
    fn answer(&self, unit: u8, pdu: &[u8]) -> Vec<u8> {
        match self.units.get(&unit) {
            Some(device) => device.answer(unit, pdu),
            None => {
                Exception::GatewayPathUnavailable.to_pdu(pdu.first().copied().unwrap_or(0) & 0x7f)
            }
        }
    }
}

/// How a number travels in Modbus registers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Encoding {
    /// One register holding the value times `scale`, rounded, from 0 to
    /// 65535.
    Unsigned {
        /// What the value is multiplied by.
        scale: f64,
    },
    /// One register holding the value times `scale`, rounded, as a two's
    /// complement number from -32768 to 32767.
    Signed {
        /// What the value is multiplied by.
        scale: f64,
    },
    /// Two registers holding an IEEE 754 single, high word first.
    Float,
}

impl Encoding {
    /// The registers one value takes.
    pub fn registers(self) -> usize {
        match self {
            Encoding::Unsigned { .. } | Encoding::Signed { .. } => 1,
            Encoding::Float => 2,
        }
    }

    /// `value`'s registers. Values past the range of an integer encoding
    /// are held at its ends.
    pub fn encode(self, value: f64) -> Vec<u16> {
        match self {
            Encoding::Unsigned { scale } => {
                vec![(value * scale).round().clamp(0.0, f64::from(u16::MAX)) as u16]
            }
            Encoding::Signed { scale } => {
                let n = (value * scale)
                    .round()
                    .clamp(f64::from(i16::MIN), f64::from(i16::MAX));
                vec![n as i16 as u16]
            }
            Encoding::Float => {
                let bits = (value as f32).to_bits();
                vec![(bits >> 16) as u16, bits as u16]
            }
        }
    }

    /// The value in `registers`, which must be [`registers`](Self::registers)
    /// long.
    pub fn decode(self, registers: &[u16]) -> Option<f64> {
        match (self, registers) {
            (Encoding::Unsigned { scale }, &[r]) => Some(f64::from(r) / scale),
            (Encoding::Signed { scale }, &[r]) => Some(f64::from(r as i16) / scale),
            (Encoding::Float, &[high, low]) => Some(f64::from(f32::from_bits(
                u32::from(high) << 16 | u32::from(low),
            ))),
            _ => None,
        }
    }
}

/// One Modbus/TCP connection: frames over the byte stream, and the server
/// on top.
pub type Stack = Chain<Framed<Frames<Frame>, Frame>, ModbusServer>;

/// The stack for one connection to `answer`.
pub fn stack(answer: Arc<dyn Answer>) -> Stack {
    Chain::new(Framed::new(Frames::new()), ModbusServer::new(answer))
}

/// The Modbus/TCP server for one connection. It answers each frame with
/// one frame, in order, and ends its side once the client's frames are
/// over. A framing error ends the connection, as a real server closes it.
pub struct ModbusServer {
    answer: Arc<dyn Answer>,
    reply: Option<Owned<Frame>>,
    over: bool,
    end_sent: bool,
}

impl ModbusServer {
    /// A server for `answer`.
    pub fn new(answer: Arc<dyn Answer>) -> ModbusServer {
        ModbusServer {
            answer,
            reply: None,
            over: false,
            end_sent: false,
        }
    }
}

impl Layer for ModbusServer {
    type Lower = Framing<Frames<Frame>, Frame>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = Infallible;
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
                // The reply PDU and its frame.
                let Some(charge) = env.budget().charge(MAX_PDU.saturating_mul(2)) else {
                    self.over = true;
                    return Ok(Admit::Closed(MessageEvent::Message(Ok(frame))));
                };
                let (frame, _held) = frame.into_parts();
                let pdu = self.answer.answer(frame.unit, &frame.pdu);
                self.reply = Some(Owned::new(frame.reply(pdu), charge));
            }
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
        _: &mut Env<'_, Infallible>,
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

    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
}

/// The Modbus/TCP view: a [`ModbusServer`] for an [`Answer`], on port 502
/// unless the station says otherwise.
#[derive(Clone)]
pub struct ModbusView {
    answer: Arc<dyn Answer>,
}

impl ModbusView {
    /// The view of `answer`.
    pub fn new(answer: Arc<dyn Answer>) -> ModbusView {
        ModbusView { answer }
    }
}

impl View for ModbusView {
    fn port(&self) -> u16 {
        modbus::PORT
    }

    fn serve(self: Box<Self>, port: u16, host: Host) -> Host {
        let answer = self.answer;
        host.tcp_stack(port, Discard, move |_| stack(answer.clone()))
    }
}

/// Why a client's exchange did not give a response.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClientError {
    /// The request could not be written.
    Request(modbus::Error),
    /// The reply did not parse.
    Reply(modbus::Error),
    /// The reply's transaction, unit or function did not match the
    /// request.
    Mismatch,
    /// A reply came with no request outstanding.
    Unexpected,
}

/// One client's side of a Modbus/TCP session to one unit, with no I/O:
/// it numbers each request's transaction and checks that the reply
/// answers it. One request is outstanding at a time.
#[derive(Clone, Debug)]
pub struct Client {
    unit: u8,
    transaction: u16,
    outstanding: Option<(u16, u8)>,
}

impl Client {
    /// A session to `unit`.
    pub fn new(unit: u8) -> Client {
        Client {
            unit,
            transaction: 0,
            outstanding: None,
        }
    }

    /// The frame that sends `request`. It replaces any request still
    /// outstanding.
    pub fn send(&mut self, request: &Request) -> Result<Frame, ClientError> {
        let pdu = request.to_pdu().map_err(ClientError::Request)?;
        self.transaction = self.transaction.wrapping_add(1);
        self.outstanding = Some((self.transaction, request.function()));
        Ok(Frame {
            transaction: self.transaction,
            unit: self.unit,
            pdu,
        })
    }

    /// The response `frame` carries to the outstanding request.
    pub fn receive(&mut self, frame: &Frame) -> Result<Response, ClientError> {
        let (transaction, function) = self.outstanding.take().ok_or(ClientError::Unexpected)?;
        if frame.transaction != transaction || frame.unit != self.unit {
            return Err(ClientError::Mismatch);
        }
        let (answered, response) = Response::parse(&frame.pdu).map_err(ClientError::Reply)?;
        if answered & !function::EXCEPTION_FLAG != function {
            return Err(ClientError::Mismatch);
        }
        Ok(response)
    }
}
/// What one value of a register table holds.
#[derive(Clone, Copy)]
pub(super) enum Cell {
    /// An analog value in its encoding.
    Analog(Encoding),
    /// A counter: two registers holding the count, high word first.
    Count,
}

impl Cell {
    pub(super) fn width(self) -> usize {
        match self {
            Cell::Analog(encoding) => encoding.registers(),
            Cell::Count => 2,
        }
    }

    pub(super) fn encode(self, value: Value) -> Vec<u16> {
        match (self, value) {
            (Cell::Analog(encoding), Value::Analog(v)) => encoding.encode(v),
            (Cell::Count, Value::Counter(c)) => vec![(c >> 16) as u16, c as u16],
            (cell, _) => vec![0; cell.width()],
        }
    }
}

/// A register table: each value's first address and cell, in order.
/// Values past address 65535 are left out.
pub(super) fn table(cells: impl Iterator<Item = Cell>) -> Vec<(u16, Cell)> {
    let mut at = 0usize;
    cells
        .map_while(|cell| {
            let start = u16::try_from(at).ok()?;
            at += cell.width();
            Some((start, cell))
        })
        .collect()
}

/// The values `address..address + quantity` cover in `table`: the index of
/// the first and how many. A range that starts or ends inside a value, or
/// runs past the table, is illegal data address.
pub(super) fn span(
    table: &[(u16, Cell)],
    address: u16,
    quantity: usize,
) -> Result<(usize, usize), Exception> {
    let first = table
        .iter()
        .position(|&(start, _)| start == address)
        .ok_or(Exception::IllegalDataAddress)?;
    let mut covered = 0;
    for (n, &(_, cell)) in table[first..].iter().enumerate() {
        if covered == quantity {
            return Ok((first, n));
        }
        covered += cell.width();
    }
    if covered == quantity {
        Ok((first, table.len() - first))
    } else {
        Err(Exception::IllegalDataAddress)
    }
}
