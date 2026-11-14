//! The run world's glue for the stdlib's network [`Fabric`]: a fabric
//! started and wired by the run's tasks.
//!
//! A task's end reaches the fabric as a link end that belongs to no proc
//! ([`End::into_link`]), and the fabric learns of it as a [`Change`] rung
//! in ([`Ring`]). Each function here takes those steps in the step of the
//! task being polled, so a task wires an end and sends on its pair in one
//! go, and the fabric applies the change before it takes the packet.

use std::task::Poll;

use super::{AsyncState, RunProc};
use fictionet::world::Step;
use fictionet::{Cx, End};

use crate::stdlib::network::net::{Change, ElementId, Fabric, FabricId, Ring, Role, Start};

/// Starts `fabric` in `fcx`'s run, as a step of the task being polled,
/// and returns its name, for [`wire`]. It is a proc under no task, so it
/// is no task the run waits for: it runs as long as the run. When the
/// tasks that hold the far ends of its wires end, as when their region is
/// cancelled, those ends close, the fabric forgets them, and it holds
/// nothing more.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn start(fcx: &Cx, fabric: Fabric) -> FabricId {
    now(fcx, Start::new(fabric))
}

/// Wires `end`, a task's end in `fcx`'s run, to `element` of fabric
/// `fabric` in `role`, as a step of the task being polled: the fabric
/// applies it before it takes any packet sent after this call. The far end
/// of `end`'s pair stays with the task that holds it. An end the element
/// refuses is closed, as is one wired to a fabric that has ended.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run, and when another task waits to
/// receive at `end`.
pub fn wire(fcx: &Cx, fabric: FabricId, element: ElementId, end: End, role: Role) {
    let end = now(fcx, end.into_link(fcx));
    now(fcx, Ring::new(fabric, Change::Plug { element, end, role }));
}

/// Takes `step`, which is done in one step, as a step of the task being
/// polled in `fcx`'s run, and returns its output.
fn now<T: Step<AsyncState, RunProc>>(fcx: &Cx, mut step: T) -> T::Output {
    match fcx.run.lend.borrow(|env| step.step(env)) {
        Some(Poll::Ready(out)) => out,
        Some(Poll::Pending) => unreachable!("a start, a hand-over and a ring are done in one step"),
        None => panic!("a fabric in a run is started and wired from the run's tasks"),
    }
}
