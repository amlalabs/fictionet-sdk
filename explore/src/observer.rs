//! Bounded captures through the production passive TCP observer.
//!
//! Every captured segment can overlap, repeat, arrive out of order, carry
//! a FIN or reset either direction. Taking output is a separate choice.
//! Capture may end at every state; afterwards the only choices drain the
//! child to closure. Packet repetitions merge on the real observer state.

use crate::{Bounds, Model, Report, StateKey, Verdict, explore};
use fictionet::stdlib::layer::{
    Admit, Budget, Child, ChildId, Closing, Direction, Discard, Env, Layer, MuxEvent, PacketEvent,
    ScopeSource, Termination, Timetable,
};
use fictionet::stdlib::network::{
    ip,
    observer::{EventKey, Limits, Observer, ObserverKey},
    packet::{Ingress, ObservedIpPacket},
};
use fictionet::{Seed, time::Instant};
use std::collections::BTreeMap;

pub use fictionet::stdlib::network::observer::Control;

/// A finite capture and its observer storage bounds.
#[derive(Clone, Copy, Debug)]
pub struct Capture {
    pub bytes: u8,
    pub segments: usize,
    pub waiting: usize,
    pub control: Control,
}

/// A captured segment or a consumer action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Segment {
        reverse: bool,
        start: u8,
        len: u8,
        fin: bool,
        reset: bool,
    },
    Take,
    Finish,
    Replace,
    Evict,
    CloseAbove,
}

/// Independent properties of the stream observed by the consumer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    Contiguous,
    Bytes,
    EndOnce,
    FinIsReached,
    CutShortIncomplete,
    ClosedAfterEnds,
    NeverSends,
    EventuallyClosed,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Seen {
    cursor: [u64; 2],
    ended: [bool; 2],
    carried: [u64; 2],
    fin: [bool; 2],
    closed: bool,
    above: bool,
    primary: bool,
    incomplete_at_finish: [bool; 2],
}

/// Real observer and the independent capture and consumer history.
pub struct State {
    world: fictionet::stdlib::layer::LayerWorld,
    observer: Observer,
    handles: BTreeMap<ChildId, Child>,
    seen: BTreeMap<ChildId, Seen>,
    primary: Option<ChildId>,
    finished: bool,
    detached: bool,
    clock: u64,
    fault: Option<Violation>,
}

/// No input trace is used as a substitute for the production state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    world: fictionet::stdlib::layer::LayerWorld,
    observer: ObserverKey,
    handles: Vec<ChildId>,
    seen: Vec<(ChildId, Seen)>,
    primary: Option<ChildId>,
    finished: bool,
    detached: bool,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u64;
    fn key(&self) -> Key {
        Key {
            world: fictionet_buf::Fork::fork(&self.world),
            observer: self.observer.state_key(),
            handles: self.handles.keys().copied().collect(),
            seen: self
                .seen
                .iter()
                .map(|(id, seen)| (*id, seen.clone()))
                .collect(),
            primary: self.primary,
            finished: self.finished,
            detached: self.detached,
            fault: self.fault,
        }
    }
    fn clock(&self) -> u64 {
        self.clock
    }
}

fn environment<T>(
    world: &mut fictionet::stdlib::layer::LayerWorld,
    f: impl FnOnce(&mut Env<'_, fictionet::stdlib::network::observer::ObserverReport>) -> T,
) -> T {
    let mut entropy = fictionet::Stream::new(Seed::from_u64(3));
    let budget = Budget::unlimited();
    let mut discard = Discard;
    let mut timers = Timetable::new();
    world.enter(Instant::ZERO, |room| {
        f(&mut Env::new(
            Instant::ZERO,
            &mut entropy,
            &budget,
            &mut discard,
            &mut timers,
            room,
        ))
    })
}

fn packet(
    reverse: bool,
    seq: u32,
    ack: u32,
    flags: u8,
    bytes: &[u8],
    other: bool,
) -> ObservedIpPacket {
    let mut segment = vec![0; 20];
    let ports: [u16; 2] = if reverse { [80, 40000] } else { [40000, 80] };
    segment[..2].copy_from_slice(&ports[0].to_be_bytes());
    segment[2..4].copy_from_slice(&ports[1].to_be_bytes());
    segment[4..8].copy_from_slice(&seq.to_be_bytes());
    segment[8..12].copy_from_slice(&ack.to_be_bytes());
    segment[12] = 0x50;
    segment[13] = flags;
    segment.extend_from_slice(bytes);
    let a = if other { "192.0.2.3" } else { "192.0.2.1" }
        .parse()
        .unwrap();
    let b = "192.0.2.2".parse().unwrap();
    let (src, dst) = if reverse { (b, a) } else { (a, b) };
    ObservedIpPacket::observed(
        ip::packet(src, dst, ip::protocol::TCP, &segment).into_chunk(),
        Ingress::default(),
    )
}

impl State {
    fn feed(&mut self, packet: ObservedIpPacket) {
        environment(&mut self.world, |env| {
            assert!(matches!(
                self.observer.on_event(env, PacketEvent::Packet(packet)),
                Ok(Admit::Taken)
            ));
        });
        self.check_lower();
    }

    fn check_lower(&mut self) {
        environment(&mut self.world, |env| {
            if self.observer.take_command(env).is_some() {
                self.fault = Some(Violation::NeverSends);
            }
        });
    }

    fn accept(&mut self, id: ChildId, event: EventKey, bytes: u8) {
        let Some(seen) = self.seen.get_mut(&id) else {
            panic!("event before child opened")
        };
        let direction = match &event {
            EventKey::Data(d, ..) | EventKey::Gap(d, ..) | EventKey::End(d, ..) => *d,
        };
        let d = usize::from(direction == Direction::Reverse);
        let bad = if seen.closed || seen.ended[d] {
            Some(Violation::EndOnce)
        } else {
            match event {
                EventKey::Data(_, data, sequence, _) => {
                    let end = sequence + data.len() as u64;
                    let violation = if sequence != seen.cursor[d]
                        || data.is_empty()
                        || (seen.primary && end > u64::from(bytes) + 1)
                    {
                        Some(Violation::Contiguous)
                    } else if seen.primary
                        && data
                            .iter()
                            .enumerate()
                            .any(|(i, b)| u64::from(*b) != sequence + i as u64)
                    {
                        Some(Violation::Bytes)
                    } else {
                        None
                    };
                    seen.cursor[d] = end;
                    violation
                }
                EventKey::Gap(_, sequence, missing) => {
                    let missing = missing.unwrap_or(0);
                    let end = sequence + missing;
                    let violation = (sequence != seen.cursor[d]
                        || missing == 0
                        || (seen.primary && end > u64::from(bytes) + 1))
                        .then_some(Violation::Contiguous);
                    seen.cursor[d] = end;
                    violation
                }
                EventKey::End(_, cause) => {
                    let violation = if cause == Termination::Fin
                        && seen.primary
                        && (!seen.fin[d] || seen.cursor[d] != u64::from(bytes) + 1)
                    {
                        Some(Violation::FinIsReached)
                    } else if cause == Termination::Finalized
                        && (seen.incomplete_at_finish[d]
                            || seen.carried[d] > seen.cursor[d]
                            || (seen.fin[d] && seen.cursor[d] < u64::from(bytes) + 1))
                    {
                        Some(Violation::CutShortIncomplete)
                    } else {
                        None
                    };
                    seen.ended[d] = true;
                    violation
                }
            }
        };
        self.fault = self.fault.or(bad);
    }

    fn take(&mut self, capture: &Capture) {
        match environment(&mut self.world, |env| self.observer.take_event(env)) {
            Some(MuxEvent::Opened(handle, _, _)) => {
                let id = handle.id();
                let primary = self.primary.is_none();
                if primary {
                    self.primary = Some(id);
                }
                self.seen.insert(
                    id,
                    Seen {
                        cursor: [1; 2],
                        ended: [false; 2],
                        carried: [1; 2],
                        fin: [false; 2],
                        closed: false,
                        above: false,
                        primary,
                        incomplete_at_finish: [false; 2],
                    },
                );
                environment(&mut self.world, |env| {
                    assert!(matches!(
                        self.observer.on_command(env, handle.grant(1000)),
                        Ok(Admit::Taken)
                    ));
                });
                self.handles.insert(id, handle);
            }
            Some(MuxEvent::Child(id, event)) => {
                self.accept(id, EventKey::from(&event), capture.bytes);
            }
            Some(MuxEvent::Closed(id)) => {
                let seen = self.seen.get_mut(&id).unwrap();
                if seen.closed || (!seen.above && seen.ended != [true; 2]) {
                    self.fault = Some(Violation::ClosedAfterEnds);
                }
                seen.closed = true;
                self.handles.remove(&id);
            }
            Some(MuxEvent::Control(event)) => match event {},
            Some(MuxEvent::Credit(_, _)) => panic!("a passive stream has no commands to credit"),
            None => panic!("only ready events are taken"),
        }
    }
}

impl Model for Capture {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let mut state = State {
            world: fictionet::stdlib::layer::LayerWorld::new(1 << 20),
            observer: Observer::new(
                &ScopeSource::default(),
                Limits {
                    buffered: 8,
                    segments: self.segments,
                    connections: 1,
                    waiting: self.waiting,
                },
            )
            .with_control(self.control),
            handles: BTreeMap::new(),
            seen: BTreeMap::new(),
            primary: None,
            finished: false,
            detached: false,
            clock: 0,
            fault: None,
        };
        state.feed(packet(false, u32::MAX - 1, 0, 2, &[], false));
        state.take(self);
        state.feed(packet(true, u32::MAX - 1, u32::MAX, 0x12, &[], false));
        state
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.observer.event_ready() {
            out.push(Choice::Take);
        }
        if state.finished {
            return;
        }
        out.push(Choice::Finish);
        if !state.detached {
            out.extend([Choice::Replace, Choice::Evict, Choice::CloseAbove]);
        }
        if state.detached {
            return;
        }
        for reverse in [false, true] {
            for start in 0..self.bytes {
                for len in 0..=2.min(self.bytes - start) {
                    for fin in [false, true] {
                        if fin && start + len != self.bytes {
                            continue;
                        }
                        for reset in [false, true] {
                            out.push(Choice::Segment {
                                reverse,
                                start,
                                len,
                                fin,
                                reset,
                            });
                        }
                    }
                }
            }
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        state.clock += 1;
        match choice {
            Choice::Take => state.take(self),
            Choice::Finish => {
                for (id, seen) in &mut state.seen {
                    let mut cursor = seen.cursor;
                    let mut ended = seen.ended;
                    for event in state.observer.pending_events(*id) {
                        let d = usize::from(event.direction() == Direction::Reverse);
                        match event {
                            fictionet::stdlib::layer::ObservedEvent::Data {
                                sequence,
                                bytes,
                                ..
                            } => cursor[d] = *sequence + bytes.len() as u64,
                            fictionet::stdlib::layer::ObservedEvent::Gap {
                                sequence,
                                missing,
                                ..
                            } => cursor[d] = *sequence + missing.unwrap_or(0),
                            fictionet::stdlib::layer::ObservedEvent::End { .. } => ended[d] = true,
                        }
                    }
                    for d in 0..2 {
                        seen.incomplete_at_finish[d] = !ended[d]
                            && (seen.carried[d] > cursor[d]
                                || (seen.fin[d] && cursor[d] < u64::from(self.bytes) + 1));
                    }
                }
                state.finished = true;
                environment(&mut state.world, |env| {
                    assert!(matches!(
                        state.observer.on_event(env, PacketEvent::Ended),
                        Ok(Admit::Taken)
                    ));
                });
            }
            Choice::Segment {
                reverse,
                start,
                len,
                fin,
                reset,
            } => {
                let seen = state.seen.get_mut(&state.primary.unwrap()).unwrap();
                let d = usize::from(reverse);
                if !seen.ended[d] {
                    if len > 0 {
                        seen.carried[d] = seen.carried[d].max(u64::from(start + len) + 1);
                    }
                    seen.fin[d] |= fin;
                }
                let bytes: Vec<u8> = (start + 1..=start + len).collect();
                state.feed(packet(
                    reverse,
                    u32::MAX.wrapping_add(u32::from(start)),
                    0,
                    0x10 | u8::from(fin) | (u8::from(reset) << 2),
                    &bytes,
                    false,
                ));
            }
            Choice::Replace | Choice::Evict => {
                state.detached = true;
                state.feed(packet(false, 10, 0, 2, &[], choice == Choice::Evict));
            }
            Choice::CloseAbove => {
                state.detached = true;
                let id = state.primary.unwrap();
                if let Some(handle) = state.handles.remove(&id) {
                    environment(&mut state.world, |env| {
                        assert!(matches!(
                            state.observer.on_command(env, handle.close(Closing::Done)),
                            Ok(Admit::Taken)
                        ));
                    });
                    let seen = state.seen.get_mut(&id).unwrap();
                    seen.closed = true;
                    seen.above = true;
                }
            }
        }
        state.check_lower();
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        check(state)
    }
    fn settled(&self, state: &State) -> bool {
        !state.finished || state.seen.values().all(|seen| seen.closed)
    }
}

/// Checks the consumed stream and closure after all capture output drains.
pub fn check(state: &State) -> Result<(), Violation> {
    if let Some(fault) = state.fault {
        return Err(fault);
    }
    if state.finished
        && !state.observer.event_ready()
        && state.seen.values().any(|seen| !seen.closed)
    {
        return Err(Violation::EventuallyClosed);
    }
    Ok(())
}

/// An exact expected outcome, including the property a control breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expected {
    Holds,
    Violated(Violation),
}
impl Expected {
    pub fn met_by(self, verdict: &Verdict<Choice, Violation>) -> bool {
        match (self, verdict) {
            (Self::Holds, Verdict::Holds) => true,
            (Self::Violated(expected), Verdict::Violated { violation, .. }) => {
                expected == *violation
            }
            _ => false,
        }
    }
}

/// Runs a bounded capture with an optional production rule disabled.
pub fn run(capture: Capture) -> Report<Choice, Violation> {
    explore(
        &capture,
        Bounds {
            states: 12_000_000,
            depth: 1_000_000,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::replay;

    #[test]
    fn keys_include_buffered_data_and_normalize_packet_age() {
        let capture = Capture {
            bytes: 3,
            segments: 2,
            waiting: 1000,
            control: Control::None,
        };
        let mut state = capture.start();
        let initial = state.observer.state_key();
        state.feed(packet(false, u32::MAX, 0, 0x10, &[], false));
        assert_eq!(initial, state.observer.state_key());
        state.feed(packet(false, 0, 0, 0x10, &[2, 3], false));
        let held = state.observer.state_key();
        assert_ne!(initial, held);
        state.feed(packet(false, 0, 0, 0x10, &[2], false));
        assert_ne!(held, state.observer.state_key());
    }

    #[test]
    fn replaced_tail_and_unbuffered_loss_remain_incomplete() {
        for segments in [0, 2] {
            let capture = Capture {
                bytes: 3,
                segments,
                waiting: 1000,
                control: Control::None,
            };
            let path = [
                Choice::Segment {
                    reverse: false,
                    start: 1,
                    len: 2,
                    fin: false,
                    reset: false,
                },
                Choice::Segment {
                    reverse: false,
                    start: 1,
                    len: 1,
                    fin: false,
                    reset: false,
                },
                Choice::Segment {
                    reverse: false,
                    start: 0,
                    len: 1,
                    fin: false,
                    reset: false,
                },
                Choice::Finish,
            ];
            let mut state = replay(&capture, &path);
            let mut truncated = false;
            while state.observer.event_ready() {
                truncated |= state
                    .observer
                    .pending_events(state.primary.unwrap())
                    .any(|event| {
                        matches!(
                            event,
                            fictionet::stdlib::layer::ObservedEvent::End {
                                direction: Direction::Forward,
                                cause: Termination::Truncated
                            }
                        )
                    });
                state.take(&capture);
            }
            assert!(truncated);
            assert_eq!(capture.check(&state), Ok(()));
        }
    }

    #[test]
    fn bounded_captures_preserve_observed_streams() {
        // `cargo xtask explore observer` also runs four bytes with two held
        // segments, which takes far longer than a test should.
        for (bytes, segments, waiting) in [(3, 1, 1000), (3, 0, 1000), (3, 2, 1000), (3, 1, 0)] {
            let capture = Capture {
                bytes,
                segments,
                waiting,
                control: Control::None,
            };
            let report = run(capture);
            println!("{capture:?}: {report}");
            assert!(Expected::Holds.met_by(&report.verdict), "{report}");
        }
    }

    #[test]
    fn disabled_production_rules_break_the_named_property() {
        for (control, expected) in [
            (
                Control::RepeatData,
                Expected::Violated(Violation::Contiguous),
            ),
            (
                Control::EarlyFin,
                Expected::Violated(Violation::FinIsReached),
            ),
            (
                Control::ForgetHoles,
                Expected::Violated(Violation::CutShortIncomplete),
            ),
            (Control::RepeatEnd, Expected::Violated(Violation::EndOnce)),
            (
                Control::OmitEvictionEnds,
                Expected::Violated(Violation::ClosedAfterEnds),
            ),
            (
                Control::OmitClosed,
                Expected::Violated(Violation::EventuallyClosed),
            ),
            (
                Control::ForgetDroppedHoles,
                Expected::Violated(Violation::CutShortIncomplete),
            ),
            (
                Control::ForgetReplacedHoles,
                Expected::Violated(Violation::CutShortIncomplete),
            ),
            (
                Control::SendCommand,
                Expected::Violated(Violation::NeverSends),
            ),
        ] {
            let capture = Capture {
                bytes: 3,
                segments: if control == Control::ForgetDroppedHoles {
                    0
                } else {
                    2
                },
                waiting: if control == Control::OmitEvictionEnds {
                    0
                } else {
                    1000
                },
                control,
            };
            let report = run(capture);
            println!("{capture:?}: {report}");
            assert!(expected.met_by(&report.verdict), "{report}");
            if let Verdict::Violated { path, violation } = &report.verdict {
                assert_eq!(capture.check(&replay(&capture, path)), Err(*violation));
            }
        }
    }
}
