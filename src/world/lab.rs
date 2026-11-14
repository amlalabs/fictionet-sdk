//! The lab loop: a world run on a clock that jumps to its next deadline.

use super::{Edge, Misstep, ProcId, Step, Turn, World, turn};

/// Why [`lab`] stopped before every proc was done.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LabError {
    /// Procs remain, none of them will ever be woken, and no frame can
    /// move: the world has no deadline, and no lane holds a frame the
    /// world wants.
    Stalled,
    /// A proc misstepped, and the world ended it: a bug in the world's
    /// code, which the lab stops for.
    Misstep(ProcId, Misstep),
}

impl std::fmt::Display for LabError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LabError::Stalled => f.write_str(
                "lab stalled: live procs have nothing to wake them and no frame can move",
            ),
            LabError::Misstep(proc, misstep) => {
                write!(f, "lab stopped: proc {proc:?} was ended: {misstep}")
            }
        }
    }
}

impl std::error::Error for LabError {}

/// Runs `world` on the lab clock until every proc is done.
///
/// Each turn offers the edge's ingress lanes to the world, steps it at
/// the lab's time, and pulls its egress into the edge's egress lanes. A
/// turn after which frames can still move runs again at the same time.
/// Otherwise time jumps to the world's deadline, and the lab stops with
/// [`LabError::Stalled`] if there is none while procs remain. It starts
/// at the world's time and never moves it back.
///
/// A proc that missteps is a bug in the world's code: the world ends it,
/// and the lab stops at once with [`LabError::Misstep`], so a test run
/// on the lab fails there.
///
/// It uses no thread and no system call, so it runs anywhere the world
/// does, a browser included.
pub fn lab<S, P: Step<S, P, Output = ()>>(
    world: &mut World<S, P>,
    edge: &mut Edge,
) -> Result<(), LabError> {
    let mut now = world.now();
    loop {
        match turn(world, edge, now).expect("the lab's clock never moves back") {
            Turn::Settled => {}
            Turn::Ended(proc, misstep) => return Err(LabError::Misstep(proc, misstep)),
        }
        if world.live() == 0 {
            return Ok(());
        }
        if edge.busy(world) {
            continue;
        }
        match world.deadline() {
            Some(at) => now = at,
            None => return Err(LabError::Stalled),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::task::Poll;

    use super::super::tests::{Log, at, logged, note, script, spawn_with};
    use super::super::*;
    use crate::Packet;

    #[test]
    fn the_lab_moves_time_to_each_deadline_until_procs_are_done() {
        let mut world = logged();
        world.spawn(None, sleep(crate::time::ms(10)));
        world.spawn(None, sleep(crate::time::ms(25)));
        lab(&mut world, &mut Edge::new()).unwrap();
        assert_eq!(world.now(), at(25));
        assert_eq!(world.live(), 0);
    }

    #[test]
    fn a_proc_nothing_will_wake_stalls_the_lab() {
        let mut world = logged();
        let (end, _peer) = world.link(None);
        world.spawn(None, sleep(crate::time::ms(5)));
        spawn_with(&mut world, &[end], recv(end));
        assert_eq!(lab(&mut world, &mut Edge::new()), Err(LabError::Stalled));
        // It ran what it could first.
        assert_eq!(world.now(), at(5));
        assert_eq!(world.live(), 1);
    }

    #[test]
    fn a_proc_that_missteps_stops_the_lab() {
        let mut world = logged();
        world.spawn(None, sleep(crate::time::ms(5)));
        let stray = world.spawn(
            None,
            // Retires a node that is not under its own.
            script(|env| {
                env.retire(super::super::BudgetId::detached());
                Poll::Pending
            }),
        );
        assert_eq!(
            lab(&mut world, &mut Edge::new()),
            Err(LabError::Misstep(
                stray,
                Misstep::NodeOutsideTree(super::super::BudgetId::detached())
            ))
        );
        assert!(!world.view().is_live(stray), "the world ended it");
        assert_eq!(world.now(), at(0), "the lab stopped at once");
    }

    #[test]
    fn frames_a_lane_holds_keep_the_lab_going() {
        let mut world = logged();
        let payer = world.budget(usize::MAX);
        let attachment = world.attach("sandbox", 1500, payer).unwrap();
        let end = world.end(attachment).unwrap();
        spawn_with(
            &mut world,
            &[end],
            script(move |env| {
                loop {
                    match env.recv(end) {
                        Ok(Some(frame)) => {
                            note(env, u32::from(frame[0]));
                            if frame[0] == 3 {
                                return Poll::Ready(());
                            }
                        }
                        Ok(None) => return Poll::Pending,
                        Err(Closed) => return Poll::Ready(()),
                    }
                }
            }),
        );
        let ingress = Lane::new(4);
        for tag in 1..=3 {
            ingress.push(Packet::new([tag])).unwrap();
        }
        let mut edge = Edge::new();
        edge.add(attachment, ingress, Lane::default());
        lab(&mut world, &mut edge).unwrap();
        assert_eq!(world.state().tags(), [1, 2, 3]);
    }

    #[test]
    fn a_proc_that_arms_a_past_time_is_told_so() {
        let mut world = logged();
        let mut armed = false;
        world.spawn(
            None,
            script::<Log>(move |env| {
                if !armed {
                    armed = true;
                    env.wake_at(at(10)).unwrap();
                    return Poll::Pending;
                }
                let refused = env.wake_at(at(4)).unwrap_err();
                let now = env.now();
                env.state().0.push((0, refused.at));
                env.state().0.push((1, refused.now));
                env.state().0.push((2, now));
                Poll::Ready(())
            }),
        );
        lab(&mut world, &mut Edge::new()).unwrap();
        assert_eq!(
            world.state().0,
            [(0, at(4)), (1, at(10)), (2, at(10))],
            "the refusal names the time asked for and the time of the step"
        );
    }
}
