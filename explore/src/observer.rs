//! Bounded captures through the production passive TCP observer.
//!
//! Every captured segment can overlap, repeat, arrive out of order, carry
//! a FIN or reset either direction. Taking output is a separate choice.
//! A finite capture budget implements the assumption that capture ends;
//! afterwards the only choices drain the child to closure.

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
use fictionet::{Seed, SeededEntropy, time::Instant};
use std::collections::BTreeMap;

/// A wrong event adapter exercising the same observed-stream API.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Control {
    /// The production output is unchanged.
    None,
    /// An adapter delivers payload twice.
    RepeatData,
    /// An adapter treats an incomplete capture end as a FIN.
    EarlyFin,
    /// An adapter discards incomplete termination information.
    ForgetHoles,
    /// An adapter repeats a direction's end.
    RepeatEnd,
    /// An adapter discards eviction ends.
    OmitEvictionEnds,
    /// An adapter discards the child's closure.
    OmitClosed,
}

/// A finite capture and its observer storage bounds.
#[derive(Clone, Copy, Debug)]
pub struct Capture {
    pub bytes: u8,
    pub segments: usize,
    pub packets: u8,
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
    observer: Observer,
    handles: BTreeMap<ChildId, Child>,
    seen: BTreeMap<ChildId, Seen>,
    primary: Option<ChildId>,
    packets: u8,
    finished: bool,
    detached: bool,
    clock: u64,
    fault: Option<Violation>,
}

/// No input trace is used as a substitute for the production state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    observer: ObserverKey,
    handles: Vec<ChildId>,
    seen: Vec<(ChildId, Seen)>,
    primary: Option<ChildId>,
    packets: u8,
    finished: bool,
    detached: bool,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u64;
    fn key(&self) -> Key {
        Key {
            observer: self.observer.state_key(),
            handles: self.handles.keys().copied().collect(),
            seen: self
                .seen
                .iter()
                .map(|(id, seen)| (*id, seen.clone()))
                .collect(),
            primary: self.primary,
            packets: self.packets,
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
    f: impl FnOnce(&mut Env<'_, fictionet::stdlib::network::observer::ObserverReport>) -> T,
) -> T {
    let entropy = SeededEntropy::new(Seed::from_u64(3));
    let budget = Budget::unlimited();
    let mut discard = Discard;
    let mut timers = Timetable::new();
    f(&mut Env::new(
        Instant::ZERO,
        &entropy,
        &budget,
        &mut discard,
        &mut timers,
    ))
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
        environment(|env| {
            assert!(matches!(
                self.observer.on_event(env, PacketEvent::Packet(packet)),
                Ok(Admit::Taken)
            ));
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
        match self.observer.take_event() {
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
                environment(|env| {
                    assert!(matches!(
                        self.observer.on_command(env, handle.grant(1000)),
                        Ok(Admit::Taken)
                    ));
                });
                self.handles.insert(id, handle);
            }
            Some(MuxEvent::Child(id, event)) => {
                let mut event = EventKey::from(&event);
                if let EventKey::End(_, cause) = &mut event {
                    if *cause == Termination::Evicted
                        && capture.control == Control::OmitEvictionEnds
                    {
                        return;
                    }
                    if *cause == Termination::Truncated {
                        match capture.control {
                            Control::EarlyFin => *cause = Termination::Fin,
                            Control::ForgetHoles => *cause = Termination::Finalized,
                            _ => {}
                        }
                    }
                }
                let repeat = matches!(
                    (&event, capture.control),
                    (EventKey::Data(..), Control::RepeatData)
                        | (EventKey::End(..), Control::RepeatEnd)
                );
                self.accept(id, event.clone(), capture.bytes);
                if repeat {
                    self.accept(id, event, capture.bytes);
                }
            }
            Some(MuxEvent::Closed(id)) => {
                if capture.control == Control::OmitClosed {
                    return;
                }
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
            observer: Observer::new(
                &ScopeSource::default(),
                Limits {
                    buffered: 8,
                    segments: self.segments,
                    connections: 1,
                    waiting: self.waiting,
                },
            ),
            handles: BTreeMap::new(),
            seen: BTreeMap::new(),
            primary: None,
            packets: 0,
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
        if state.packets >= self.packets || state.detached {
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
                environment(|env| {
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
                state.packets += 1;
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
                    environment(|env| {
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
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        state.fault.map_or(Ok(()), Err)
    }
    fn settled(&self, state: &State) -> bool {
        state.finished && state.seen.values().all(|seen| seen.closed)
    }
}

/// An exact expected outcome, including the property a control breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expected {
    Holds,
    Violated(Violation),
    Deadlock,
}
impl Expected {
    pub fn met_by(self, verdict: &Verdict<Choice, Violation>) -> bool {
        match (self, verdict) {
            (Self::Holds, Verdict::Holds) | (Self::Deadlock, Verdict::Deadlock { .. }) => true,
            (Self::Violated(expected), Verdict::Violated { violation, .. }) => {
                expected == *violation
            }
            _ => false,
        }
    }
}

/// Runs a bounded positive capture or a wrong public output adapter.
pub fn run(capture: Capture) -> Report<Choice, Violation> {
    explore(
        &capture,
        Bounds {
            states: 500_000,
            depth: 32,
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
            packets: 3,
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
                packets: 3,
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
                match state.observer.take_event().unwrap() {
                    MuxEvent::Child(_, event) => {
                        truncated |= matches!(
                            event,
                            fictionet::stdlib::layer::ObservedEvent::End {
                                direction: Direction::Forward,
                                cause: Termination::Truncated
                            }
                        );
                        state.accept(
                            state.primary.unwrap(),
                            EventKey::from(&event),
                            capture.bytes,
                        );
                    }
                    MuxEvent::Closed(_) => {}
                    _ => panic!("the primary child already opened"),
                }
            }
            assert!(truncated);
            assert_eq!(capture.check(&state), Ok(()));
        }
    }

    #[test]
    fn bounded_captures_preserve_observed_streams() {
        for (bytes, segments, waiting) in [(3, 1, 1000), (3, 0, 1000), (4, 2, 1000), (3, 1, 0)] {
            let capture = Capture {
                bytes,
                segments,
                packets: 2,
                waiting,
                control: Control::None,
            };
            let report = run(capture);
            println!("{capture:?}: {report}");
            assert!(Expected::Holds.met_by(&report.verdict), "{report}");
        }
    }

    #[test]
    fn wrong_output_adapters_break_the_named_property() {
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
            (Control::OmitClosed, Expected::Deadlock),
        ] {
            let capture = Capture {
                bytes: 3,
                segments: 0,
                packets: 2,
                waiting: 1000,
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
