//! The windows, kept by pair of ports as a timeline: the times at which any
//! window of the pair starts or stops cut the clock into segments, and in a
//! segment the same windows apply, so the same condition holds. What the
//! windows do now between two ports, and when that can next change, is one
//! halving search over the pair's segments; a pair is found by one halving
//! search over the pairs. The timeline is built when a window is added.

use super::setup::{Condition, Window};
use crate::Time;
use crate::sorted::{Below, insert, place_of};
use alloc::vec::Vec;

/// From `start` until the next segment's start: the condition of the first
/// window added that applies then, or `None` when none does.
#[derive(Clone, Copy)]
struct Segment {
    start: u64,
    effect: Option<Condition>,
}

/// The windows from one port to port `to`, as segments in order of
/// start, the first from time 0.
struct Pair {
    to: usize,
    segments: Vec<Segment>,
}

/// A pair's ports and its place among the pairs.
#[derive(Clone, Copy)]
struct Key {
    from: usize,
    to: usize,
    pair: usize,
}

/// What the windows of a pair do now, and the next time any of them starts
/// or stops, if one ever does.
pub(super) struct Phase {
    pub(super) effect: Condition,
    pub(super) until: Option<Time>,
}

/// The windows in the order added, their pairs in the order first seen,
/// and the pairs' keys in order of ports.
pub(super) struct Windows {
    added: Vec<Window>,
    pairs: Vec<Pair>,
    keys: Vec<Key>,
}

/// The ports of a pair, looked for among keys.
struct Ports {
    from: usize,
    to: usize,
}

impl Below<Key> for Ports {
    fn below(&self, key: &Key) -> bool {
        if key.from < self.from {
            return true;
        }
        if key.from > self.from {
            return false;
        }
        key.to < self.to
    }
}

/// The first segment starting at or after `at`.
struct Starting {
    at: u64,
}

impl Below<Segment> for Starting {
    fn below(&self, segment: &Segment) -> bool {
        segment.start < self.at
    }
}

/// The first segment starting after `now`.
struct After {
    now: u64,
}

impl Below<Segment> for After {
    fn below(&self, segment: &Segment) -> bool {
        segment.start <= self.now
    }
}

impl Windows {
    pub(super) const fn new() -> Self {
        Self {
            added: Vec::new(),
            pairs: Vec::new(),
            keys: Vec::new(),
        }
    }

    /// How many pairs of ports have windows.
    pub(super) const fn pairs(&self) -> usize {
        self.pairs.len()
    }

    /// The port packets of `pair` go to.
    pub(super) fn target(&self, pair: usize) -> usize {
        self.pairs[pair].to
    }

    /// The pair of windows from `from` to `to`, if there is one.
    pub(super) fn pair(&self, from: usize, to: usize) -> Option<usize> {
        let at = place_of(&self.keys, &Ports { from, to });
        if at >= self.keys.len() {
            return None;
        }
        let key = self.keys[at];
        if key.from != from {
            return None;
        }
        if key.to != to {
            return None;
        }
        Some(key.pair)
    }

    /// What the windows of `pair` do at `now`, and until when.
    pub(super) fn phase(&self, pair: usize, now: Time) -> Phase {
        let segments = &self.pairs[pair].segments;
        let next = place_of(segments, &After { now: now.0 });
        let effect = match segments[next - 1].effect {
            Some(effect) => effect,
            None => Condition::Open(0),
        };
        let until = if next < segments.len() {
            Some(Time(segments[next].start))
        } else {
            None
        };
        Phase { effect, until }
    }

    /// Adds a window, after every window added before it. Its ports are
    /// attached and its stop, if any, is after its start.
    pub(super) fn add(&mut self, window: Window) {
        self.added.push(window);
        let pair = self.pair_of(window.from, window.to);
        let segments = &mut self.pairs[pair].segments;
        cut(segments, window.start.0);
        if let Some(stop) = window.stop {
            cut(segments, stop.0);
        }
        let mut at = place_of(segments, &Starting { at: window.start.0 });
        while at < segments.len() {
            if let Some(stop) = window.stop {
                if segments[at].start >= stop.0 {
                    return;
                }
            }
            if segments[at].effect.is_none() {
                segments[at].effect = Some(window.effect);
            }
            at += 1;
        }
    }

    /// The pair from `from` to `to`, made if it is new.
    fn pair_of(&mut self, from: usize, to: usize) -> usize {
        let at = place_of(&self.keys, &Ports { from, to });
        if at < self.keys.len() {
            let key = self.keys[at];
            if key.from == from {
                if key.to == to {
                    return key.pair;
                }
            }
        }
        let pair = self.pairs.len();
        let mut segments = Vec::new();
        segments.push(Segment {
            start: 0,
            effect: None,
        });
        self.pairs.push(Pair { to, segments });
        insert(&mut self.keys, at, Key { from, to, pair });
        pair
    }
}

/// Makes `at` the start of a segment, with the condition of the segment it
/// cuts.
fn cut(segments: &mut Vec<Segment>, at: u64) {
    let place = place_of(segments, &Starting { at });
    if place < segments.len() {
        if segments[place].start == at {
            return;
        }
    }
    let effect = segments[place - 1].effect;
    insert(segments, place, Segment { start: at, effect });
}
