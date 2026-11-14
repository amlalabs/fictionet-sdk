//! The real loop: a world run on the host's clock, waiting between turns
//! for its deadline or for a device.

use super::{Edge, Step, Turn, World, WorldError};
use crate::time::Instant;

/// One turn of a loop: offers the edge's ingress lanes to the world,
/// steps it at `now`, and pulls its egress into the edge's egress lanes.
/// The lab and the real loop both run on it. It returns how the step
/// ended: a turn [`Turn::Ended`] for a misstep is not settled, and a turn
/// at the same time goes on with it.
pub fn turn<S, P: Step<S, P, Output = ()>>(
    world: &mut World<S, P>,
    edge: &mut Edge,
    now: Instant,
) -> Result<Turn, WorldError> {
    edge.offer(world);
    let turned = world.step(now)?;
    edge.pull(world);
    Ok(turned)
}

/// The host's monotonic clock, counted from when it was made: the time a
/// real loop gives its world.
#[derive(Clone, Copy, Debug)]
pub struct RealClock {
    start: crate::sys::Instant,
}

impl RealClock {
    /// A clock that reads zero now.
    pub fn new() -> RealClock {
        RealClock {
            start: crate::sys::Instant::now(),
        }
    }

    /// The time since the clock was made.
    pub fn now(&self) -> Instant {
        Instant::from_since_start(self.start.elapsed())
    }

    /// Time left until a world deadline, measured at one host instant.
    pub(crate) fn remaining(&self, at: Instant, now: crate::sys::Instant) -> std::time::Duration {
        at.since_start()
            .saturating_sub(now.duration_since(self.start))
    }
}

impl Default for RealClock {
    fn default() -> RealClock {
        RealClock::new()
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub use self::host::{Bell, Real, RealError};

#[cfg(not(target_arch = "wasm32"))]
mod host {
    use std::io;

    use super::super::poll::{Poller, Ringer};
    use super::super::{Edge, Misstep, ProcId, Step, Turn, World, WorldError};
    use super::{RealClock, turn};
    use crate::stdlib::layer::Observe;

    /// What a device side rings to wake the real loop: when it puts a
    /// frame in an empty ingress lane, or takes one from a full egress
    /// lane. Clones ring the same loop. A ring the loop has not seen yet
    /// is kept, so a ring is never lost between the loop's look at the
    /// lanes and its wait.
    #[derive(Clone)]
    pub struct Bell(Ringer);

    impl Bell {
        /// Wakes the loop, or makes its next wait return at once.
        pub fn ring(&self) {
            self.0.ring();
        }
    }

    impl std::fmt::Debug for Bell {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("Bell")
        }
    }

    /// Why [`Real::run`] stopped.
    #[derive(Debug)]
    pub enum RealError {
        /// The world refused a step.
        World(WorldError),
        /// The wait between turns failed.
        Wait(io::Error),
    }

    impl std::fmt::Display for RealError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                RealError::World(error) => write!(f, "world step failed: {error}"),
                RealError::Wait(error) => write!(f, "real loop wait failed: {error}"),
            }
        }
    }

    impl std::error::Error for RealError {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            match self {
                RealError::World(error) => Some(error),
                RealError::Wait(error) => Some(error),
            }
        }
    }

    /// The real loop: a world on the host's clock, with its devices on
    /// their own threads, feeding the loop through lanes.
    ///
    /// Each turn reads the clock once, so every input of the turn is seen
    /// at that turn's time, and a flood still gets a later time each turn,
    /// so timers fire. Between turns the loop waits in `epoll` until the
    /// world's deadline or a ring of its [`Bell`], and does not wait at all
    /// while frames can move.
    pub struct Real {
        clock: RealClock,
        poller: Poller,
    }

    impl Real {
        /// A loop whose clock starts now.
        pub fn new() -> io::Result<Real> {
            Ok(Real {
                clock: RealClock::new(),
                poller: Poller::new()?,
            })
        }

        /// The bell the device sides ring.
        pub fn bell(&self) -> Bell {
            Bell(self.poller.ringer())
        }

        /// The loop's clock.
        pub fn clock(&self) -> RealClock {
            self.clock
        }

        /// One turn at the clock's time now.
        pub fn turn<S, P: Step<S, P, Output = ()>>(
            &mut self,
            world: &mut World<S, P>,
            edge: &mut Edge,
        ) -> Result<Turn, WorldError> {
            turn(world, edge, self.clock.now())
        }

        /// Waits until the world's deadline or a ring of the bell, whichever
        /// comes first. Returns at once if frames can move or the deadline
        /// has come, and waits for a ring alone if the world has no
        /// deadline.
        pub fn wait<S, P>(&mut self, world: &World<S, P>, edge: &Edge) -> io::Result<()> {
            if edge.busy(world) {
                return Ok(());
            }
            let timeout = match world.deadline() {
                None => None,
                Some(at) => {
                    let now = self.clock.now();
                    if at <= now {
                        return Ok(());
                    }
                    Some(at.since_start() - now.since_start())
                }
            };
            self.poller.wait(timeout)
        }

        /// Turns and waits until every proc is done.
        ///
        /// A proc that missteps is ended by the world, and the loop hands
        /// the proc and its misstep to `missteps`, the sink its caller
        /// picks, and goes on with the turn: a live world does not stop
        /// for one proc.
        pub fn run<S, P: Step<S, P, Output = ()>>(
            &mut self,
            world: &mut World<S, P>,
            edge: &mut Edge,
            missteps: &mut impl Observe<(ProcId, Misstep)>,
        ) -> Result<(), RealError> {
            loop {
                match self.turn(world, edge).map_err(RealError::World)? {
                    Turn::Settled => {}
                    Turn::Ended(proc, misstep) => {
                        missteps.observe((proc, misstep));
                        continue;
                    }
                }
                if world.live() == 0 {
                    return Ok(());
                }
                self.wait(world, edge).map_err(RealError::Wait)?;
            }
        }
    }

    impl std::fmt::Debug for Real {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("Real").field("clock", &self.clock).finish()
        }
    }

    #[cfg(test)]
    mod tests {
        use std::task::Poll;
        use std::time::Duration;

        use super::super::super::tests::{logged, note, script, spawn_with};
        use super::super::super::*;
        use crate::Packet;
        use crate::stdlib::layer::Discard;

        #[test]
        fn the_real_loop_hands_on_a_misstep_and_keeps_running() {
            let mut world = logged();
            let stray = world.spawn(
                None,
                // Retires a node that is not under its own.
                script(|env| {
                    env.retire(BudgetId::detached());
                    Poll::Pending
                }),
            );
            // A proc that outlives the misstep and notes when it is done.
            let mut slept = false;
            world.spawn(
                None,
                script(move |env| {
                    if slept {
                        note(env, 1);
                        return Poll::Ready(());
                    }
                    slept = true;
                    env.wake_at(env.now() + Duration::from_millis(10)).unwrap();
                    Poll::Pending
                }),
            );
            let mut seen = Vec::new();
            let mut real = Real::new().unwrap();
            real.run(&mut world, &mut Edge::new(), &mut |event| seen.push(event))
                .unwrap();
            assert_eq!(
                seen,
                [(stray, Misstep::NodeOutsideTree(BudgetId::detached()))]
            );
            assert_eq!(world.state().tags(), [1], "the rest of the world ran on");
        }

        #[test]
        fn the_real_loop_waits_for_the_deadline() {
            let mut world = logged();
            world.spawn(None, sleep(Duration::from_millis(30)));
            let mut real = Real::new().unwrap();
            let started = std::time::Instant::now();
            real.run(&mut world, &mut Edge::new(), &mut Discard)
                .unwrap();
            assert!(started.elapsed() >= Duration::from_millis(30));
            assert!(world.now().since_start() >= Duration::from_millis(30));
        }

        #[test]
        fn a_ring_from_a_device_wakes_the_real_loop() {
            let mut world = logged();
            let payer = world.budget(usize::MAX);
            let attachment = world.attach("sandbox", 1500, payer).unwrap();
            let end = world.end(attachment).unwrap();
            spawn_with(
                &mut world,
                &[end],
                script(move |env| match env.recv(end) {
                    Ok(Some(frame)) => {
                        note(env, u32::from(frame[0]));
                        Poll::Ready(())
                    }
                    Ok(None) => Poll::Pending,
                    Err(Closed) => Poll::Ready(()),
                }),
            );
            let ingress = Lane::default();
            let mut edge = Edge::new();
            edge.add(attachment, ingress.clone(), Lane::default());
            let mut real = Real::new().unwrap();
            let bell = real.bell();
            // The world has no deadline: only the ring ends the wait.
            let device = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(20));
                let pushed = ingress.push(Packet::new([5])).unwrap();
                if pushed.was_empty {
                    bell.ring();
                }
            });
            real.run(&mut world, &mut edge, &mut Discard).unwrap();
            device.join().unwrap();
            assert_eq!(world.state().tags(), [5]);
            assert!(world.now().since_start() >= Duration::from_millis(20));
        }
    }
}
