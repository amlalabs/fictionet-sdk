//! A protection relay (an IED) on a feeder: it measures currents and
//! voltage from the process, and its overcurrent function trips the
//! feeder's breaker.
//!
//! Each protection cycle the relay's [`Feeder`] wiring measures the three
//! phase currents, the voltage, the frequency and the breaker's position.
//! The overcurrent function watches the highest phase current:
//!
//! - At or above the instantaneous setting, it trips in that cycle.
//! - At or above the pickup, it picks up and runs toward a trip along its
//!   time curve: a definite time, or one of the IEC 60255-151 inverse
//!   curves, where a larger current trips sooner. Time at a varying
//!   current adds up as the fraction of the operate time each cycle covers.
//! - Below the pickup it drops out and starts again from zero.
//!
//! A trip opens the breaker and latches (a lockout): the breaker cannot be
//! closed until the trip is reset, by a protocol or by the world. An
//! operator's open, close and reset commands reach the breaker at the next
//! protection cycle.

use std::time::Duration;

use fictionet::stdlib::protocols::modbus::Exception;
use fictionet::time::Instant;

use super::identity::{Device, Identity, State};
use super::modbus::{Cell, Encoding, Tables, span, table};
use super::process::Wired;
use super::rtu::Value;

/// What the relay measures.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Measurements {
    /// The phase currents, in amperes.
    pub currents: [f64; 3],
    /// The line voltage, in volts.
    pub voltage: f64,
    /// The frequency, in hertz.
    pub frequency: f64,
}

/// An overcurrent element's time curve.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Curve {
    /// Trips after this long above pickup, whatever the current.
    DefiniteTime(Duration),
    /// IEC standard inverse: `multiplier * 0.14 / (m^0.02 - 1)` seconds at
    /// `m` times pickup.
    StandardInverse {
        /// The time multiplier.
        multiplier: f64,
    },
    /// IEC very inverse: `multiplier * 13.5 / (m - 1)` seconds.
    VeryInverse {
        /// The time multiplier.
        multiplier: f64,
    },
    /// IEC extremely inverse: `multiplier * 80 / (m^2 - 1)` seconds.
    ExtremelyInverse {
        /// The time multiplier.
        multiplier: f64,
    },
}

impl Curve {
    /// The time to trip at `multiple` times pickup, for `multiple` above 1.
    pub fn operate_time(self, multiple: f64) -> f64 {
        let (multiplier, k, power) = match self {
            Curve::DefiniteTime(time) => return time.as_secs_f64(),
            Curve::StandardInverse { multiplier } => (multiplier, 0.14, multiple.powf(0.02)),
            Curve::VeryInverse { multiplier } => (multiplier, 13.5, multiple),
            Curve::ExtremelyInverse { multiplier } => (multiplier, 80.0, multiple * multiple),
        };
        multiplier * k / (power - 1.0)
    }
}

/// The overcurrent function's settings.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Overcurrent {
    /// The current it picks up at, in amperes.
    pub pickup: f64,
    /// How long it takes to trip above pickup.
    pub curve: Curve,
    /// The current it trips at with no delay, if set.
    pub instantaneous: Option<f64>,
}

/// An operator's command to the relay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Command {
    /// Open the breaker.
    Open,
    /// Close the breaker. Refused while a trip is latched.
    Close,
    /// Reset a latched trip.
    Reset,
}

/// Why the relay refused a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Refused {
    /// A trip is latched; reset it first.
    Lockout,
}

/// The wiring between a relay and the feeder it protects in process `P`.
pub trait Feeder<P>: Send + 'static {
    /// What the relay's instrument transformers see.
    fn measure(&mut self, process: &P) -> Measurements;
    /// Whether the breaker is closed.
    fn closed(&mut self, process: &P) -> bool;
    /// Opens (`false`) or closes (`true`) the breaker.
    fn operate(&mut self, close: bool, process: &mut P);
}

/// How the relay's values read in Modbus input and holding registers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Registers {
    /// Currents, and the current settings.
    pub current: Encoding,
    /// The voltage.
    pub voltage: Encoding,
    /// The frequency.
    pub frequency: Encoding,
}

impl Default for Registers {
    /// Tenths of an ampere, volts, and hundredths of a hertz.
    fn default() -> Registers {
        Registers {
            current: Encoding::Unsigned { scale: 10.0 },
            voltage: Encoding::Unsigned { scale: 1.0 },
            frequency: Encoding::Unsigned { scale: 100.0 },
        }
    }
}

/// How to build a relay: everything but its wiring.
#[derive(Clone, Debug)]
pub struct Config {
    /// What it says it is.
    pub identity: Identity,
    /// The overcurrent settings.
    pub overcurrent: Overcurrent,
    /// The time between protection cycles.
    pub period: Duration,
    /// How its values read in Modbus registers.
    pub registers: Registers,
}

/// A protection relay wired to a feeder of a process of type `P`.
pub struct Relay<P> {
    config: Config,
    feeder: Box<dyn Feeder<P>>,
    measurements: Measurements,
    closed: bool,
    picked_up: bool,
    progress: f64,
    tripped: bool,
    trips: u32,
    pending: Vec<Command>,
    next: Option<Instant>,
    last: Option<Instant>,
}

impl<P: 'static> Relay<P> {
    /// A relay built from `config`, on `feeder`.
    pub fn new(config: Config, feeder: impl Feeder<P>) -> Relay<P> {
        Relay {
            config,
            feeder: Box::new(feeder),
            measurements: Measurements::default(),
            closed: false,
            picked_up: false,
            progress: 0.0,
            tripped: false,
            trips: 0,
            pending: Vec::new(),
            next: None,
            last: None,
        }
    }

    /// The last measurements.
    pub fn measurements(&self) -> Measurements {
        self.measurements
    }

    /// Whether the breaker was closed at the last cycle.
    pub fn breaker_closed(&self) -> bool {
        self.closed
    }

    /// Whether the overcurrent function is picked up.
    pub fn picked_up(&self) -> bool {
        self.picked_up
    }

    /// Whether a trip is latched.
    pub fn tripped(&self) -> bool {
        self.tripped
    }

    /// The trips since the relay started.
    pub fn trips(&self) -> u32 {
        self.trips
    }

    /// The overcurrent settings.
    pub fn overcurrent(&self) -> Overcurrent {
        self.config.overcurrent
    }

    /// Changes the overcurrent settings.
    pub fn set_overcurrent(&mut self, settings: Overcurrent) {
        self.config.overcurrent = settings;
    }

    /// Takes an operator's command, which acts at the next cycle. A reset
    /// clears the latch at once, so a close after it is taken.
    pub fn command(&mut self, command: Command) -> Result<(), Refused> {
        match command {
            Command::Close if self.tripped => return Err(Refused::Lockout),
            Command::Reset => self.tripped = false,
            Command::Open | Command::Close => self.pending.push(command),
        }
        Ok(())
    }

    /// Runs the overcurrent function over `dt` at the measured currents.
    /// Returns whether it trips.
    fn protect(&mut self, dt: Duration) -> bool {
        let settings = self.config.overcurrent;
        let current = self.measurements.currents.into_iter().fold(0.0, f64::max);
        if settings.instantaneous.is_some_and(|at| current >= at) {
            return true;
        }
        if current < settings.pickup || settings.pickup <= 0.0 {
            self.picked_up = false;
            self.progress = 0.0;
            return false;
        }
        self.picked_up = true;
        let time = settings.curve.operate_time(current / settings.pickup);
        self.progress += if time > 0.0 {
            dt.as_secs_f64() / time
        } else {
            1.0
        };
        self.progress >= 1.0
    }
}

impl<P: 'static> Wired<P> for Relay<P> {
    fn scan(&mut self, now: Instant, process: &mut P) {
        if self.next.is_some_and(|next| now < next) {
            return;
        }
        self.next = Some(now + self.config.period);
        let dt = self.last.map_or(Duration::ZERO, |last| {
            now.since_start().saturating_sub(last.since_start())
        });
        self.last = Some(now);
        self.measurements = self.feeder.measure(process);
        for command in std::mem::take(&mut self.pending) {
            match command {
                Command::Open => self.feeder.operate(false, process),
                Command::Close if !self.tripped => self.feeder.operate(true, process),
                Command::Close | Command::Reset => {}
            }
        }
        self.closed = self.feeder.closed(process);
        if self.closed && self.protect(dt) {
            self.feeder.operate(false, process);
            self.closed = self.feeder.closed(process);
            self.tripped = true;
            self.trips += 1;
            self.picked_up = false;
            self.progress = 0.0;
        } else if !self.closed {
            self.picked_up = false;
            self.progress = 0.0;
        }
    }
}

impl<P: 'static> Device for Relay<P> {
    fn identity(&self) -> &Identity {
        &self.config.identity
    }

    fn state(&self) -> State {
        State::Running
    }
}

impl<P: 'static> Relay<P> {
    /// Input registers: the three phase currents, the voltage and the
    /// frequency.
    fn input_table(&self) -> (Vec<(u16, Cell)>, [f64; 5]) {
        let r = self.config.registers;
        let m = self.measurements;
        let cells = [r.current, r.current, r.current, r.voltage, r.frequency];
        let values = [
            m.currents[0],
            m.currents[1],
            m.currents[2],
            m.voltage,
            m.frequency,
        ];
        (table(cells.into_iter().map(Cell::Analog)), values)
    }

    /// Holding registers: the pickup and the instantaneous setting, zero
    /// when it is off.
    fn setting_table(&self) -> (Vec<(u16, Cell)>, [f64; 2]) {
        let current = Cell::Analog(self.config.registers.current);
        let settings = self.config.overcurrent;
        (
            table([current, current].into_iter()),
            [settings.pickup, settings.instantaneous.unwrap_or(0.0)],
        )
    }
}

/// The registers of `values` from `address`, through `table`.
fn read(
    table: &[(u16, Cell)],
    values: &[f64],
    address: u16,
    quantity: u16,
) -> Result<Vec<u16>, Exception> {
    let (first, n) = span(table, address, usize::from(quantity))?;
    Ok(table[first..first + n]
        .iter()
        .zip(&values[first..])
        .flat_map(|(&(_, cell), &value)| cell.encode(Value::Analog(value)))
        .collect())
}

/// A relay's Modbus tables. Discrete inputs: breaker closed, picked up,
/// tripped. Input registers: the phase currents, the voltage and the
/// frequency. Coils: open, close and reset, each acting when written on and
/// reading as off; a close during a lockout is a server device failure.
/// Holding registers: the pickup and the instantaneous setting, zero for
/// off.
impl<P: 'static> Tables for Relay<P> {
    fn identity(&self) -> &Identity {
        &self.config.identity
    }

    fn read_coils(&mut self, address: u16, quantity: u16) -> Result<Vec<bool>, Exception> {
        if u32::from(address) + u32::from(quantity) > 3 {
            return Err(Exception::IllegalDataAddress);
        }
        Ok(vec![false; usize::from(quantity)])
    }

    fn read_discrete_inputs(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<bool>, Exception> {
        let status = [self.closed, self.picked_up, self.tripped];
        let start = usize::from(address);
        status
            .get(start..start + usize::from(quantity))
            .map(<[bool]>::to_vec)
            .ok_or(Exception::IllegalDataAddress)
    }

    fn read_input_registers(&mut self, address: u16, quantity: u16) -> Result<Vec<u16>, Exception> {
        let (table, values) = self.input_table();
        read(&table, &values, address, quantity)
    }

    fn read_holding_registers(
        &mut self,
        address: u16,
        quantity: u16,
    ) -> Result<Vec<u16>, Exception> {
        let (table, values) = self.setting_table();
        read(&table, &values, address, quantity)
    }

    fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
        if usize::from(address) + values.len() > 3 {
            return Err(Exception::IllegalDataAddress);
        }
        let commands: Vec<Command> = [Command::Open, Command::Close, Command::Reset]
            [usize::from(address)..]
            .iter()
            .zip(values)
            .filter_map(|(&command, &on)| on.then_some(command))
            .collect();
        // Refuse the whole write before any of it acts.
        if self.tripped && commands.contains(&Command::Close) {
            return Err(Exception::ServerDeviceFailure);
        }
        for command in commands {
            self.command(command)
                .map_err(|Refused::Lockout| Exception::ServerDeviceFailure)?;
        }
        Ok(())
    }

    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
        let (table, mut settings) = self.setting_table();
        let (first, n) = span(&table, address, values.len())?;
        let mut rest = values;
        for (slot, &(_, cell)) in settings[first..first + n].iter_mut().zip(&table[first..]) {
            let (registers, after) = rest.split_at(cell.width());
            let Cell::Analog(encoding) = cell else {
                return Err(Exception::IllegalDataAddress);
            };
            *slot = encoding
                .decode(registers)
                .ok_or(Exception::IllegalDataValue)?;
            rest = after;
        }
        let [pickup, instantaneous] = settings;
        self.config.overcurrent.pickup = pickup;
        self.config.overcurrent.instantaneous = (instantaneous > 0.0).then_some(instantaneous);
        Ok(())
    }
}
