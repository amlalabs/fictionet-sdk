use crate::Time;

mod demux;
mod over;

pub use demux::{Ascend, At, Demux, Descend, Number, Of, On, Outgoing, Pass, Routed, Routes};
pub use over::{Crossed, Crossing, Downward, Face, Over};

/// An item on its way up, from a lower machine to an upper one.
pub struct Up<T>(pub T);

/// An item on its way down, from an upper machine to a lower one.
pub struct Down<T>(pub T);

/// Whether a step's answer says it did something.
const fn busy(answer: Option<Time>, now: Time) -> bool {
    match answer {
        Some(at) => at.0 == now.0,
        None => false,
    }
}
