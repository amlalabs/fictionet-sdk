//! [`Observe`]: somewhere reports go.

/// Somewhere reports go: what a loop or a layer made of an event, for
/// whoever watches. A store never refuses a report. One that keeps none
/// says so with [`interested`](Self::interested), and its reports are then
/// never built.
pub trait Observe<E> {
    /// Takes one report.
    fn observe(&mut self, event: E);

    /// Whether this store keeps reports at all.
    fn interested(&self) -> bool {
        true
    }
}

impl<E, F: FnMut(E)> Observe<E> for F {
    fn observe(&mut self, event: E) {
        self(event);
    }
}

/// Discards every report, and says so, so that none is built.
#[derive(Clone, Copy, Debug, Default)]
pub struct Discard;

impl<E> Observe<E> for Discard {
    fn observe(&mut self, _: E) {}

    fn interested(&self) -> bool {
        false
    }
}
