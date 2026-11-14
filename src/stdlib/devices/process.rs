//! The physical process a plant's devices share, and the schedule that
//! steps it and scans them.
//!
//! A world writes its process as a type that implements [`Process`]: the
//! tank levels, pump states and currents of its plant, moved forward by
//! [`Process::step`]. Devices never keep their own copy of the plant. Each
//! one implements [`Wired`]: at its turn it reads what its field wiring
//! sees in the process and writes what its outputs drive. [`Plant`] owns
//! the process and scans every device at each step, in the order they were
//! added, then steps the process. Two devices wired to the same tank see
//! the same level, and an output one device drives is what the other reads
//! at its next scan.
//!
//! Nothing here reads a clock. [`Plant::advance`] takes the time to run to,
//! and [`Clock`] is a step that passes the world's clock to it. A run runs
//! one in a task, and a world that forks runs one as a proc.

use std::sync::Arc;
use std::task::Poll;
use std::time::Duration;

use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::{Env, Step};
use fictionet_buf::Fork;

/// A physical process: the state of a plant that devices measure and act
/// on. Implement it for the world's own plant model.
pub trait Process: Send + 'static {
    /// Moves the process forward by `dt`, with the actuator states the
    /// devices left in it.
    fn step(&mut self, dt: Duration);
}

/// A device that exchanges signals with a process: it samples its inputs
/// and drives its outputs. [`Plant`] calls it at every step; the device
/// decides whether its own cycle is due at `now`.
pub trait Wired<P>: Send {
    /// Runs the device at `now` against `process`.
    fn scan(&mut self, now: Instant, process: &mut P);
}

/// A device handle shared by the plant, the protocol views and the world.
pub type Shared<T> = Arc<Mutex<T>>;

/// Wraps `device` for sharing.
pub fn shared<T>(device: T) -> Shared<T> {
    Arc::new(Mutex::new(device))
}

/// One process and the devices wired to it.
///
/// Time moves in whole steps of a fixed length. At each step every device
/// is scanned in the order it was added, at the step's start time, and
/// then the process steps once. A device's cycle time is therefore served
/// at the plant's step resolution.
///
/// Locks are taken in one order: the plant, then a device. Protocol views
/// lock only their device, so they never wait on the process.
pub struct Plant<P> {
    process: P,
    devices: Vec<Shared<dyn Wired<P>>>,
    step: Duration,
    at: Instant,
}

impl<P: Process> Plant<P> {
    /// A plant running `process` in steps of `step`, starting at the
    /// beginning of the run. `step` must not be zero.
    pub fn new(process: P, step: Duration) -> Plant<P> {
        assert!(!step.is_zero(), "a plant step must not be zero");
        Plant {
            process,
            devices: Vec::new(),
            step,
            at: Instant::ZERO,
        }
    }

    /// Wires `device` to the process. Devices are scanned in the order
    /// they are added.
    pub fn device(mut self, device: Shared<dyn Wired<P>>) -> Plant<P> {
        self.devices.push(device);
        self
    }

    /// Runs every whole step that ends at or before `to`. An earlier `to`
    /// does nothing.
    pub fn advance(&mut self, to: Instant) {
        while to.since_start() >= self.at.since_start() + self.step {
            for device in &self.devices {
                device.lock().scan(self.at, &mut self.process);
            }
            self.process.step(self.step);
            self.at = self.at + self.step;
        }
    }

    /// The plant time: the end of the last step run.
    pub fn now(&self) -> Instant {
        self.at
    }

    /// The step length.
    pub fn step(&self) -> Duration {
        self.step
    }

    /// The process.
    pub fn process(&self) -> &P {
        &self.process
    }

    /// The process, for a world that disturbs it: a stuck valve, a leak,
    /// a jammed motor.
    pub fn process_mut(&mut self) -> &mut P {
        &mut self.process
    }
}

/// What a [`Clock`] keeps at the world's clock, found through the world's
/// state `S` or held by the clock itself.
pub trait Clocked<S> {
    /// Runs what it keeps up to `to`.
    fn advance(&mut self, state: &mut S, to: Instant);
}

/// A shared plant is held by its clock, and the world's state has no part
/// in it.
impl<S, P: Process> Clocked<S> for Shared<Plant<P>> {
    fn advance(&mut self, _: &mut S, to: Instant) {
        self.lock().advance(to);
    }
}

/// A step that keeps a plant at the world's clock: when it is stepped it
/// advances the plant to the world's time, then waits one period. It never
/// finishes, and runs until it is cancelled, in any world: in a task of a
/// run, with a [`Shared`] plant, or as a proc of a world that forks, with
/// the plant in the world's state and `H` a [`Clocked`] that finds it
/// there.
///
/// A run's task races the clock with the cancel of its region, since a
/// step run in a task does not end on its own when the region is
/// cancelled:
///
/// ```
/// use fictionet::stdlib::devices::process::{Clock, Plant, Tank, shared};
/// use fictionet::time::ms;
///
/// # fictionet::block_on(fictionet::lab(fictionet::Seed::from_u64(1), |fcx| async move {
/// let plant = shared(Plant::new(Tank::default(), ms(10)));
/// let clock = Clock::new(plant.clone(), plant.lock().step());
/// fcx.spawn(move |fcx| async move {
///     let _ = fcx.race(None, fcx.run(clock)).await;
///     Ok(())
/// });
/// fcx.sleep(ms(25)).await?;
/// assert_eq!(plant.lock().now().since_start(), ms(20));
/// fcx.cancel();
/// # Ok(()) }))?;
/// # Ok::<(), fictionet::Error>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub struct Clock<H> {
    plant: H,
    every: Duration,
}

impl<H> Clock<H> {
    /// A clock that advances `plant` every `every`, which must not be
    /// zero, starting when it is first stepped.
    pub fn new(plant: H, every: Duration) -> Clock<H> {
        assert!(!every.is_zero(), "a plant clock's period must not be zero");
        Clock { plant, every }
    }
}

impl<S, P, H: Clocked<S>> Step<S, P> for Clock<H> {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let now = env.now();
        self.plant.advance(env.state(), now);
        env.wake_at(now + self.every)
            .expect("a period is not zero, so the next tick is later than now");
        Poll::Pending
    }
}

/// A small example process: a tank filled through an inflow valve and
/// emptied by a pump, whose motor draws current through a breaker.
///
/// The level rises with the valve's opening and falls while the pump runs.
/// The pump runs when it is commanded on, its breaker is closed and the
/// tank is not empty. A jammed pump draws locked-rotor current, which a
/// protection relay on its feeder sees.
#[derive(Clone, Debug, PartialEq)]
pub struct Tank {
    /// The water level, in metres.
    pub level: f64,
    /// The tank's height, in metres. Water above it spills.
    pub height: f64,
    /// The tank's cross-section, in square metres.
    pub area: f64,
    /// The inflow valve's opening, from 0 (shut) to 1 (open).
    pub valve: f64,
    /// The inflow through the fully open valve, in cubic metres per second.
    pub inflow: f64,
    /// Whether the pump is commanded on.
    pub pump: bool,
    /// The pump's outflow while it runs, in cubic metres per second.
    pub outflow: f64,
    /// Whether the pump motor's breaker is closed.
    pub breaker: bool,
    /// The motor's running current, in amperes.
    pub rated_current: f64,
    /// Whether the pump is jammed, so its motor draws locked-rotor current.
    pub jammed: bool,
}

impl Default for Tank {
    /// A two-metre tank, half full, with the valve shut, the pump off and
    /// its breaker closed.
    fn default() -> Tank {
        Tank {
            level: 1.0,
            height: 2.0,
            area: 1.0,
            valve: 0.0,
            inflow: 0.02,
            pump: false,
            outflow: 0.015,
            breaker: true,
            rated_current: 10.0,
            jammed: false,
        }
    }
}

impl Tank {
    /// Whether the pump turns: commanded on, breaker closed, not jammed,
    /// and water to pump.
    pub fn running(&self) -> bool {
        self.pump && self.breaker && !self.jammed && self.level > 0.0
    }

    /// The motor current: none with the breaker open or the pump off,
    /// locked-rotor current (six times running current) when jammed.
    pub fn motor_current(&self) -> f64 {
        if !(self.pump && self.breaker) {
            0.0
        } else if self.jammed {
            6.0 * self.rated_current
        } else {
            self.rated_current
        }
    }

    /// The high level switch: on above 90% of the height.
    pub fn high(&self) -> bool {
        self.level >= 0.9 * self.height
    }
}

impl Process for Tank {
    fn step(&mut self, dt: Duration) {
        let inflow = self.valve.clamp(0.0, 1.0) * self.inflow;
        let outflow = if self.running() { self.outflow } else { 0.0 };
        let level = self.level + (inflow - outflow) * dt.as_secs_f64() / self.area;
        self.level = level.clamp(0.0, self.height);
    }
}

#[cfg(test)]
mod tests {
    use crate::world::Turn;

    use super::*;
    use fictionet::stdlib::network::{NetState, Network};
    use fictionet::stdlib::{Proc, Procs};
    use fictionet::time::ms;
    use fictionet::world::World;

    /// Notes the time of each scan.
    struct Scans(Shared<Vec<Instant>>);

    impl Wired<Tank> for Scans {
        fn scan(&mut self, now: Instant, _: &mut Tank) {
            self.0.lock().push(now);
        }
    }

    #[test]
    fn a_clock_keeps_a_shared_plant_to_the_clock_of_a_run_until_it_is_cancelled() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let scans = shared(Vec::new());
                let plant = shared(
                    Plant::new(Tank::default(), ms(50)).device(shared(Scans(scans.clone()))),
                );
                let clock = Clock::new(plant.clone(), ms(50));
                fcx.spawn(move |fcx| async move {
                    let _ = fcx.race(None, fcx.run(clock)).await;
                    Ok(())
                });
                fcx.sleep(ms(125)).await?;
                assert_eq!(plant.lock().now(), Instant::ZERO + ms(100));
                assert_eq!(*scans.lock(), [Instant::ZERO, Instant::ZERO + ms(50)]);
                // The lab ends only if the clock's task ends with the cancel.
                fcx.cancel();
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A world's state with the times its plant was advanced to.
    #[derive(Default, Fork)]
    struct Line {
        network: NetState,
        advanced: Vec<Instant>,
    }

    impl Network for Line {
    type Connection = ();
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }

    /// The procs of a world whose own proc is its plant's clock.
    struct Clocks;

    impl Procs for Clocks {
        type Own = Clock<InLine>;
        type Stack = crate::stdlib::NoStack<crate::stdlib::layer::ByteStream>;
        type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
        type Factory = fictionet::stdlib::network::tcp::Native;
        type Segments = crate::stdlib::network::tcp::NoSegments;
        type Wake = ();
        type Socket = crate::stdlib::NoStack<crate::stdlib::layer::Datagrams<std::net::SocketAddr>>;
        type Element = crate::stdlib::network::net::Elem;
        type Machine = crate::stdlib::network::net::NoMachine;
    }

    /// Finds the plant in a [`Line`].
    #[derive(Fork)]
    struct InLine;

    impl Clocked<Line> for InLine {
        fn advance(&mut self, line: &mut Line, to: Instant) {
            line.advanced.push(to);
        }
    }

    #[test]
    fn a_clock_runs_as_a_proc_of_a_world_that_forks() {
        let at = |m| Instant::ZERO + ms(m);
        let mut world: World<Line, Proc<Clocks>> = World::new(Line::default());
        world.spawn(None, Proc::Own(Clock::new(InLine, ms(50))));
        assert_eq!(world.step(at(0)), Ok(Turn::Settled));
        assert_eq!(world.step(at(50)), Ok(Turn::Settled));
        assert_eq!(world.deadline(), Some(at(100)));
        let mut fork = world.fork();
        assert_eq!(world.step(at(100)), Ok(Turn::Settled));
        assert_eq!(fork.step(at(150)), Ok(Turn::Settled));
        assert_eq!(world.state().advanced, [at(0), at(50), at(100)]);
        assert_eq!(fork.state().advanced, [at(0), at(50), at(150)]);
        assert_eq!(fork.deadline(), Some(at(200)));
    }
}
