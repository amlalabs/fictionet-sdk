use crate::{SM, Source, Time};

mod example;

/// Steps `lower` on `inputs`, then `upper` on what `lower` gives, and
/// repeats until a round in which neither did anything.
///
/// Returns `Some(now)` if any round did something. Otherwise returns the
/// earlier of the two machines' next wakes, or `None` if neither has one.
/// Like a machine's own `step`, it ends only if the two machines stop being
/// busy at `now`.
pub fn settle<I, T, S, L, U>(
    now: Time,
    inputs: &mut S,
    lower: &mut L,
    upper: &mut U,
) -> Option<Time>
where
    S: Source<I>,
    L: SM<I> + Source<T>,
    U: SM<T>,
{
    let first = round(now, inputs, lower, upper);
    if !busy(first, now) {
        return first;
    }
    while busy(round(now, inputs, lower, upper), now) {}
    Some(now)
}

/// One round: `lower` from `inputs`, then `upper` from `lower`. Returns
/// `Some(now)` if either did something, else the earlier wake.
fn round<I, T, S, L, U>(now: Time, inputs: &mut S, lower: &mut L, upper: &mut U) -> Option<Time>
where
    S: Source<I>,
    L: SM<I> + Source<T>,
    U: SM<T>,
{
    let below = lower.step(now, inputs);
    let above = upper.step(now, lower);
    if busy(below, now) {
        return Some(now);
    }
    if busy(above, now) {
        return Some(now);
    }
    earliest(below, above)
}

/// Whether a step's answer says it did something.
fn busy(answer: Option<Time>, now: Time) -> bool {
    match answer {
        Some(at) => at.0 == now.0,
        None => false,
    }
}

/// The earlier of two wakes; `None` is never.
fn earliest(a: Option<Time>, b: Option<Time>) -> Option<Time> {
    let Some(x) = a else {
        return b;
    };
    let Some(y) = b else {
        return a;
    };
    if x.0 <= y.0 { a } else { b }
}
