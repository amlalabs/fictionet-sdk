//! A remote terminal unit: field points sampled from the process, with a
//! change event for each point that moves, stamped with the world's clock.
//!
//! An RTU has five kinds of points: binary inputs, analog inputs, counters,
//! binary outputs and analog outputs. Each sample period its [`Field`]
//! wiring reads the inputs from the process. A binary input or counter that
//! changes, or an analog input that moves past its deadband from the value
//! last reported, records a [`Change`] with the time of the sample. Outputs
//! a protocol operates are driven into the process at the next sample, as
//! a controller's output image is.
//!
//! Changes go into an event buffer of the device's size. A full buffer
//! drops its oldest change and remembers that it overflowed, as RTUs
//! report a buffer overflow to their masters. Each change carries a
//! sequence number, so several protocol views can each read the changes
//! they have not yet sent.
//!
//! Times are the run clock's [`Instant`]s. [`Rtu::time_of`] turns one into
//! the calendar time of the world, from the epoch the world gives in
//! [`Config::epoch`], for protocols that send dates.

use std::collections::VecDeque;
use std::time::{Duration, SystemTime};

use fictionet::stdlib::protocols::modbus::Exception;
use fictionet::time::Instant;

use super::identity::{Device, Identity, State};
use super::modbus::{Cell, Encoding, Tables, span, table};
use super::process::Wired;

/// The kinds of point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PointKind {
    /// A two-state input: a switch, a breaker's position.
    BinaryInput,
    /// A measured value.
    AnalogInput,
    /// A running count, such as energy pulses.
    Counter,
    /// A two-state output: a relay contact.
    BinaryOutput,
    /// A set value sent to the field.
    AnalogOutput,
}

/// A point: its kind and its index among points of that kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PointId {
    /// The kind.
    pub kind: PointKind,
    /// The index.
    pub index: u16,
}

/// A point's value.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    /// A binary point's state.
    Binary(bool),
    /// An analog point's value, in engineering units.
    Analog(f64),
    /// A counter's count.
    Counter(u32),
}

/// Whether a point's value can be trusted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Quality {
    /// Sampled from the field.
    Good,
    /// Not sampled yet.
    Invalid,
}

/// A point's last value, its quality and when it last changed.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Point {
    /// The value.
    pub value: Value,
    /// The quality.
    pub quality: Quality,
    /// The time of the sample that last changed it.
    pub changed: Option<Instant>,
}

/// One recorded change.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Change {
    /// Its place in the order of changes, from 1.
    pub sequence: u64,
    /// The point.
    pub point: PointId,
    /// The new value.
    pub value: Value,
    /// The time of the sample that saw it.
    pub at: Instant,
}

/// The inputs a wiring fills each sample, one slot per configured point.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Inputs {
    /// Binary inputs.
    pub binary: Vec<bool>,
    /// Analog inputs, in engineering units.
    pub analog: Vec<f64>,
    /// Counters.
    pub counters: Vec<u32>,
}

/// The outputs a wiring drives into the process each sample.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Outputs {
    /// Binary outputs.
    pub binary: Vec<bool>,
    /// Analog outputs, in engineering units.
    pub analog: Vec<f64>,
}

/// The field wiring between an RTU's points and the process `P`.
pub trait Field<P>: Send + 'static {
    /// Reads the inputs from the process.
    fn sample(&mut self, process: &P, inputs: &mut Inputs);

    /// Drives the outputs into the process.
    fn drive(&mut self, outputs: &Outputs, process: &mut P);
}

/// One analog input's configuration.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Analog {
    /// How far the value must move from the last reported value to record
    /// a change.
    pub deadband: f64,
    /// How the value reads in Modbus input registers.
    pub encoding: Encoding,
}

/// How to build an RTU: everything but its wiring.
#[derive(Clone, Debug)]
pub struct Config {
    /// What it says it is.
    pub identity: Identity,
    /// The number of binary inputs.
    pub binary_inputs: u16,
    /// The analog inputs.
    pub analog_inputs: Vec<Analog>,
    /// The number of counters.
    pub counters: u16,
    /// The number of binary outputs.
    pub binary_outputs: u16,
    /// The analog outputs, each with how it reads and writes in Modbus
    /// holding registers.
    pub analog_outputs: Vec<Encoding>,
    /// The time between samples.
    pub period: Duration,
    /// How many changes the event buffer holds.
    pub events: usize,
    /// The world's calendar time at the start of the run.
    pub epoch: SystemTime,
}

impl Default for Config {
    /// An empty identity, no points, a 100 ms sample period, a buffer of
    /// 100 changes and the Unix epoch.
    fn default() -> Config {
        Config {
            identity: Identity::default(),
            binary_inputs: 0,
            analog_inputs: Vec::new(),
            counters: 0,
            binary_outputs: 0,
            analog_outputs: Vec::new(),
            period: Duration::from_millis(100),
            events: 100,
            epoch: SystemTime::UNIX_EPOCH,
        }
    }
}

/// A remote terminal unit wired to a process of type `P`.
pub struct Rtu<P> {
    config: Config,
    binary_inputs: Vec<Point>,
    analog_inputs: Vec<Point>,
    counters: Vec<Point>,
    inputs: Inputs,
    outputs: Outputs,
    field: Box<dyn Field<P>>,
    next: Option<Instant>,
    changes: VecDeque<Change>,
    sequence: u64,
    overflowed: bool,
}

fn points(count: usize, value: Value) -> Vec<Point> {
    vec![
        Point {
            value,
            quality: Quality::Invalid,
            changed: None,
        };
        count
    ]
}

impl<P: 'static> Rtu<P> {
    /// An RTU built from `config`, sampling the process through `field`.
    pub fn new(config: Config, field: impl Field<P>) -> Rtu<P> {
        let (b, a, c) = (
            usize::from(config.binary_inputs),
            config.analog_inputs.len(),
            usize::from(config.counters),
        );
        Rtu {
            binary_inputs: points(b, Value::Binary(false)),
            analog_inputs: points(a, Value::Analog(0.0)),
            counters: points(c, Value::Counter(0)),
            inputs: Inputs {
                binary: vec![false; b],
                analog: vec![0.0; a],
                counters: vec![0; c],
            },
            outputs: Outputs {
                binary: vec![false; usize::from(config.binary_outputs)],
                analog: vec![0.0; config.analog_outputs.len()],
            },
            field: Box::new(field),
            next: None,
            changes: VecDeque::new(),
            sequence: 0,
            overflowed: false,
            config,
        }
    }

    /// The input point `id`, if it exists.
    pub fn point(&self, id: PointId) -> Option<&Point> {
        let index = usize::from(id.index);
        match id.kind {
            PointKind::BinaryInput => self.binary_inputs.get(index),
            PointKind::AnalogInput => self.analog_inputs.get(index),
            PointKind::Counter => self.counters.get(index),
            PointKind::BinaryOutput | PointKind::AnalogOutput => None,
        }
    }

    /// The outputs as last operated.
    pub fn outputs(&self) -> &Outputs {
        &self.outputs
    }

    /// Operates binary output `index`. It reaches the process at the next
    /// sample. Returns whether the output exists.
    pub fn operate(&mut self, index: u16, on: bool) -> bool {
        self.outputs
            .binary
            .get_mut(usize::from(index))
            .map(|slot| *slot = on)
            .is_some()
    }

    /// Sets analog output `index`. It reaches the process at the next
    /// sample. Returns whether the output exists.
    pub fn set_point(&mut self, index: u16, value: f64) -> bool {
        self.outputs
            .analog
            .get_mut(usize::from(index))
            .map(|slot| *slot = value)
            .is_some()
    }

    /// The changes after sequence number `after`, oldest first. Changes
    /// the buffer dropped are not among them.
    pub fn changes_after(&self, after: u64) -> impl Iterator<Item = &Change> {
        self.changes.iter().filter(move |c| c.sequence > after)
    }

    /// Whether the event buffer has dropped a change.
    pub fn overflowed(&self) -> bool {
        self.overflowed
    }

    /// The world's calendar time at `at`.
    pub fn time_of(&self, at: Instant) -> SystemTime {
        self.config.epoch + at.since_start()
    }

    fn record(&mut self, point: PointId, value: Value, at: Instant) {
        if self.config.events == 0 {
            self.overflowed = true;
            return;
        }
        if self.changes.len() == self.config.events {
            self.changes.pop_front();
            self.overflowed = true;
        }
        self.sequence += 1;
        self.changes.push_back(Change {
            sequence: self.sequence,
            point,
            value,
            at,
        });
    }

    /// Takes the sampled inputs into the points, and records a change for
    /// each point that moved.
    fn update(&mut self, now: Instant) {
        let mut moved = Vec::new();
        let analog = &self.config.analog_inputs;
        let binary = self.inputs.binary.iter().map(|&b| (Value::Binary(b), 0.0));
        settle(
            PointKind::BinaryInput,
            binary,
            &mut self.binary_inputs,
            now,
            &mut moved,
        );
        let values = (self.inputs.analog.iter().zip(analog))
            .map(|(&value, config)| (Value::Analog(value), config.deadband));
        settle(
            PointKind::AnalogInput,
            values,
            &mut self.analog_inputs,
            now,
            &mut moved,
        );
        let counters = self
            .inputs
            .counters
            .iter()
            .map(|&c| (Value::Counter(c), 0.0));
        settle(
            PointKind::Counter,
            counters,
            &mut self.counters,
            now,
            &mut moved,
        );
        for (point, value) in moved {
            self.record(point, value, now);
        }
    }
}

/// Takes each sampled value, with its deadband, into its point. A point
/// not sampled before, a binary or counter value that differs, or an
/// analog value past its deadband from the point's value, changes the
/// point and joins `moved`.
fn settle(
    kind: PointKind,
    sampled: impl Iterator<Item = (Value, f64)>,
    points: &mut [Point],
    now: Instant,
    moved: &mut Vec<(PointId, Value)>,
) {
    for (index, (point, (value, deadband))) in points.iter_mut().zip(sampled).enumerate() {
        let changed = match (point.quality, point.value, value) {
            (Quality::Invalid, _, _) => true,
            (_, Value::Analog(old), Value::Analog(new)) => (new - old).abs() > deadband,
            (_, old, new) => old != new,
        };
        if changed {
            *point = Point {
                value,
                quality: Quality::Good,
                changed: Some(now),
            };
            let index = index as u16;
            moved.push((PointId { kind, index }, value));
        }
    }
}

impl<P: 'static> Wired<P> for Rtu<P> {
    fn scan(&mut self, now: Instant, process: &mut P) {
        if self.next.is_some_and(|next| now < next) {
            return;
        }
        self.next = Some(now + self.config.period);
        self.field.sample(process, &mut self.inputs);
        self.update(now);
        self.field.drive(&self.outputs, process);
    }
}

impl<P: 'static> Device for Rtu<P> {
    fn identity(&self) -> &Identity {
        &self.config.identity
    }

    fn state(&self) -> State {
        State::Running
    }
}

impl<P: 'static> Rtu<P> {
    /// Input registers: the analog inputs, then the counters.
    fn input_table(&self) -> Vec<(u16, Cell)> {
        let analog = self
            .config
            .analog_inputs
            .iter()
            .map(|a| Cell::Analog(a.encoding));
        table(analog.chain(self.counters.iter().map(|_| Cell::Count)))
    }

    /// Holding registers: the analog outputs.
    fn output_table(&self) -> Vec<(u16, Cell)> {
        table(self.config.analog_outputs.iter().map(|&e| Cell::Analog(e)))
    }
}

/// An RTU's Modbus tables: discrete inputs are its binary inputs, coils
/// its binary outputs, input registers its analog inputs (each by its
/// encoding) followed by its counters (each two registers holding the
/// count, high word first), and holding registers its analog outputs. A
/// register range must start and end on a value's boundary.
impl<P: 'static> Tables for Rtu<P> {
    fn identity(&self) -> &Identity {
        &self.config.identity
    }

    fn read_coils(&mut self, address: u16, quantity: u16) -> Result<Vec<bool>, Exception> {
        let start = usize::from(address);
        self.outputs
            .binary
            .get(start..start + usize::from(quantity))
            .map(<[bool]>::to_vec)
            .ok_or(Exception::IllegalDataAddress)
    }

    fn read_discrete_inputs(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<bool>, Exception> {
        let start = usize::from(address);
        let points = self
            .binary_inputs
            .get(start..start + usize::from(quantity))
            .ok_or(Exception::IllegalDataAddress)?;
        Ok(points
            .iter()
            .map(|p| p.value == Value::Binary(true))
            .collect())
    }

    fn read_input_registers(&mut self, address: u16, quantity: u16) -> Result<Vec<u16>, Exception> {
        let table = self.input_table();
        let (first, n) = span(&table, address, usize::from(quantity))?;
        let points = self.analog_inputs.iter().chain(&self.counters);
        Ok(table[first..first + n]
            .iter()
            .zip(points.skip(first))
            .flat_map(|(&(_, cell), point)| cell.encode(point.value))
            .collect())
    }

    fn read_holding_registers(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<u16>, Exception> {
        let table = self.output_table();
        let (first, n) = span(&table, address, usize::from(quantity))?;
        Ok(table[first..first + n]
            .iter()
            .zip(&self.outputs.analog[first..])
            .flat_map(|(&(_, cell), &value)| cell.encode(Value::Analog(value)))
            .collect())
    }

    fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
        let start = usize::from(address);
        let slots = self
            .outputs
            .binary
            .get_mut(start..start + values.len())
            .ok_or(Exception::IllegalDataAddress)?;
        slots.copy_from_slice(values);
        Ok(())
    }

    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
        let table = self.output_table();
        let (first, n) = span(&table, address, values.len())?;
        let mut decoded = Vec::with_capacity(n);
        let mut rest = values;
        for &(_, cell) in &table[first..first + n] {
            let (registers, after) = rest.split_at(cell.width());
            let Cell::Analog(encoding) = cell else {
                return Err(Exception::IllegalDataAddress);
            };
            decoded.push(
                encoding
                    .decode(registers)
                    .ok_or(Exception::IllegalDataValue)?,
            );
            rest = after;
        }
        self.outputs.analog[first..first + n].copy_from_slice(&decoded);
        Ok(())
    }
}
