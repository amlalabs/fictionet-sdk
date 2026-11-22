//! A bounded duplex pipe of owned ranges. Each end may finish its send
//! half independently. Queue storage is freed at ownership transfer.

// These explicit matches translate without library axioms.
#![allow(clippy::question_mark, clippy::redundant_pattern_matching)]

use crate::Buffers;
use crate::{Command, Control, Event, Failure, ReceiveEnd};
use fictionet_codec::{Down, Holds, Room, SM, Source, Up, Wake};
use fictionet_core::Time;

struct Way<B, const N: usize> {
    writes: Buffers<B, N>,
    sealed: bool,
    ended: bool,
    finished: bool,
}

impl<B: AsRef<[u8]>, const N: usize> Way<B, N> {
    fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        let Some(writes) = Buffers::new(capacity, segment, backing) else {
            return None;
        };
        Some(Self {
            writes,
            sealed: false,
            ended: false,
            finished: false,
        })
    }

    fn clear(&mut self) {
        while self.writes.pop().is_some() {}
    }
}

/// Which event an endpoint gets next, before anything changes.
#[derive(Clone, Copy)]
enum Give {
    /// No event.
    Nothing,
    /// `Event::Failed` with this cause.
    Failure(Failure),
    /// `Event::WriteFinished`.
    Finish,
    /// `Event::Closed`.
    Close,
    /// `Event::Data` with the oldest range the other end wrote.
    Data,
    /// `Event::Ended(ReceiveEnd::Normal)`.
    End,
}

/// The state of both endpoints. Every rule of the pipe is here; `Pipe`
/// adds the next event of each end, kept where `front` can show it.
struct Ends<B, const N: usize> {
    ways: [Way<B, N>; 2],
    failed: bool,
    failures: [Option<Failure>; 2],
    closing: [bool; 2],
    closed: [bool; 2],
    invalid_input: bool,
}

impl<B: AsRef<[u8]>, const N: usize> Ends<B, N> {
    fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        if (capacity == 0) | (segment == 0) | (N == 0) {
            return None;
        }
        let Some(first) = Way::new(capacity, segment, backing) else {
            return None;
        };
        let Some(second) = Way::new(capacity, segment, backing) else {
            return None;
        };
        Some(Self {
            ways: [first, second],
            failed: false,
            failures: [None, None],
            closing: [false; 2],
            closed: [false; 2],
            invalid_input: false,
        })
    }

    fn charged(&self, end: bool) -> usize {
        self.ways[usize::from(end)].writes.charged()
    }

    fn room(&self, end: bool) -> bool {
        let w = &self.ways[usize::from(end)];
        !self.failed & !w.sealed & w.writes.room()
    }

    fn command_room(&self, end: bool) -> bool {
        self.failed | self.ways[usize::from(end)].sealed | self.room(end)
    }

    fn fail(&mut self, cause: Failure) {
        if !self.failed {
            self.failed = true;
            self.ways[0].clear();
            self.ways[1].clear();
            self.failures[0] = if self.closed[0] { None } else { Some(cause) };
            self.failures[1] = if self.closed[1] { None } else { Some(cause) };
        }
    }

    fn take(&mut self, end: bool, c: Command<B>) -> Result<(), Command<B>> {
        let out = usize::from(end);
        let inn = 1 - out;
        match c {
            Command::Write { span } => {
                if self.closed[inn] {
                    self.fail(Failure { code: 1 });
                    return Err(Command::Write { span });
                }
                let w = &mut self.ways[out];
                if self.failed | w.sealed {
                    return Err(Command::Write { span });
                }
                match w.writes.push(span) {
                    Ok(()) => Ok(()),
                    Err(span) => Err(Command::Write { span }),
                }
            }
            Command::FinishWrite => {
                self.ways[out].sealed = true;
                Ok(())
            }
            Command::Close => {
                self.ways[out].sealed = true;
                self.closing[out] = true;
                Ok(())
            }
            Command::Abort => {
                if self.closed[out] {
                    return Ok(());
                }
                self.closing[out] = true;
                self.fail(Failure { code: 2 });
                self.failures[out] = None;
                Ok(())
            }
        }
    }

    fn control(&mut self, end: bool, c: Control) {
        let command = match c {
            Control::FinishWrite => Command::FinishWrite,
            Control::Close => Command::Close,
            Control::Abort => Command::Abort,
        };
        let _ = self.take(end, command);
    }

    fn holds(&self, end: bool) -> bool {
        let out = usize::from(end);
        let inn = 1 - out;
        if self.closed[out] {
            return false;
        }
        let w = &self.ways[inn];
        let own = &self.ways[out];
        self.failures[out].is_some()
            | (!self.failed
                & ((!w.writes.is_empty())
                    | (w.sealed & !w.ended)
                    | (own.sealed & !own.finished & own.writes.is_empty())))
            | (self.closing[out] & !self.closed[out] & self.ways[out].writes.is_empty())
    }

    /// The event `give(end)` makes, chosen without changing anything. A
    /// failure comes first. Then a closing end, once its writes are taken,
    /// gets `WriteFinished` (unless the pipe failed) and then `Closed`.
    /// Otherwise a finished send half gets `WriteFinished`, and the other
    /// end's writes arrive in order, followed by `Ended` once that end
    /// finished writing.
    fn choose(&self, end: bool) -> Give {
        let out = usize::from(end);
        let inn = 1 - out;
        if self.closed[out] {
            return Give::Nothing;
        }
        let failure = self.failures[out];
        if let Some(f) = failure {
            return Give::Failure(f);
        }
        // Graceful disposal waits for every accepted outgoing byte.
        if self.closing[out] & self.ways[out].writes.is_empty() {
            if !self.failed & !self.ways[out].finished {
                return Give::Finish;
            }
            return Give::Close;
        }
        if !self.failed {
            let own = &self.ways[out];
            if own.sealed & !own.finished & own.writes.is_empty() {
                return Give::Finish;
            }
            let w = &self.ways[inn];
            if !w.writes.is_empty() {
                return Give::Data;
            }
            if w.sealed & !w.ended {
                return Give::End;
            }
        }
        Give::Nothing
    }

    /// Makes the event `g` names for endpoint `end` and records that it
    /// was given.
    fn apply(&mut self, end: bool, g: Give) -> Option<Event<B>> {
        let out = usize::from(end);
        let inn = 1 - out;
        match g {
            Give::Nothing => None,
            Give::Failure(f) => {
                self.failures[out] = None;
                Some(Event::Failed(f))
            }
            Give::Finish => {
                self.ways[out].finished = true;
                Some(Event::WriteFinished)
            }
            Give::Close => {
                self.closed[out] = true;
                // Receive data abandoned at disposal: tell its sender.
                if !self.ways[inn].writes.is_empty() {
                    self.fail(Failure { code: 1 });
                }
                Some(Event::Closed)
            }
            Give::Data => match self.ways[inn].writes.pop() {
                Some(span) => Some(Event::Data { span }),
                None => None,
            },
            Give::End => {
                self.ways[inn].ended = true;
                Some(Event::Ended(ReceiveEnd::Normal))
            }
        }
    }

    fn give(&mut self, end: bool) -> Option<Event<B>> {
        let g = self.choose(end);
        self.apply(end, g)
    }

    /// One batch of commands from the first endpoint.
    fn command_first<I: Source<Down<First<Command<B>>>>>(
        &mut self,
        now: Time,
        input: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        let mut remaining = N;
        // Sealed and failed halves can keep consuming controls or late
        // writes. Bound the batch even when the source never empties.
        while remaining > 0 && self.command_room(false) {
            let Some(Down(First(command))) = input.next() else {
                break;
            };
            // The joint seam contract bounds each span. Violation is a
            // visible failure, never silent success of a lost write.
            if let Err(_) = self.take(false, command) {
                self.invalid_input = true;
                self.fail(Failure { code: 3 });
            }
            did = true;
            remaining -= 1;
        }
        if did { Some(now) } else { None }
    }

    /// One batch of commands from the second endpoint.
    fn command_second<I: Source<Down<Second<Command<B>>>>>(
        &mut self,
        now: Time,
        input: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        let mut remaining = N;
        while remaining > 0 && self.command_room(true) {
            let Some(Down(Second(command))) = input.next() else {
                break;
            };
            if let Err(_) = self.take(true, command) {
                self.invalid_input = true;
                self.fail(Failure { code: 3 });
            }
            did = true;
            remaining -= 1;
        }
        if did { Some(now) } else { None }
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Ends<B, N> {
    /// The event `give(end)` would make, made without changing anything:
    /// a data event holds a second owner of the oldest range.
    fn shown(&self, end: bool) -> Option<Event<B>> {
        let inn = 1 - usize::from(end);
        match self.choose(end) {
            Give::Nothing => None,
            Give::Failure(f) => Some(Event::Failed(f)),
            Give::Finish => Some(Event::WriteFinished),
            Give::Close => Some(Event::Closed),
            Give::Data => match self.ways[inn].writes.front() {
                Some(span) => Some(Event::Data { span: span.clone() }),
                None => None,
            },
            Give::End => Some(Event::Ended(ReceiveEnd::Normal)),
        }
    }
}

/// Two byte-stream endpoints joined in memory.
///
/// The endpoint `false` is `First` and the endpoint `true` is `Second`. What
/// one writes, the other receives as `Event::Data`. Each direction queues at
/// most `N` ranges.
///
/// The pipe keeps the next event of each endpoint, made again after every
/// change, so `front` shows it where it sits and `discard` drops it.
pub struct Pipe<B, const N: usize> {
    ends: Ends<B, N>,
    first: Option<Up<First<Event<B>>>>,
    second: Option<Up<Second<Event<B>>>>,
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Pipe<B, N> {
    /// An open pipe. Each direction holds up to `capacity` visible octets,
    /// takes ranges of at most `segment` octets, and takes a range only if
    /// its backing buffer is at most `backing` bytes. `None` when `capacity`,
    /// `segment` or `N` is zero, or `segment` is larger than `capacity`.
    #[must_use]
    pub fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        let Some(ends) = Ends::new(capacity, segment, backing) else {
            return None;
        };
        let mut pipe = Self {
            ends,
            first: None,
            second: None,
        };
        pipe.refresh();
        Some(pipe)
    }

    /// Makes each endpoint's next event again after a change.
    fn refresh(&mut self) {
        self.first = match self.ends.shown(false) {
            Some(e) => Some(Up(First(e))),
            None => None,
        };
        self.second = match self.ends.shown(true) {
            Some(e) => Some(Up(Second(e))),
            None => None,
        };
    }

    /// Visible bytes still owned by the pipe in this sending direction.
    pub fn charged(&self, end: bool) -> usize {
        self.ends.charged(end)
    }

    /// Capacity for any valid next data command, before pulling it.
    pub fn room(&self, end: bool) -> bool {
        self.ends.room(end)
    }

    /// A terminal sender can still take controls and report late writes
    /// as failures. Data capacity matters only while the send half is open.
    pub fn command_room(&self, end: bool) -> bool {
        self.ends.command_room(end)
    }

    /// Whether a stepped producer violated the shared input contract.
    pub const fn invalid_input(&self) -> bool {
        self.ends.invalid_input
    }

    /// The largest segment accepted by this pipe.
    pub const fn segment_limit(&self) -> usize {
        self.ends.ways[0].writes.segment_limit()
    }

    /// Fails both directions: drops every queued range and gives each end
    /// that has not closed `Event::Failed(cause)`. Does nothing if the pipe
    /// has already failed.
    pub fn fail(&mut self, cause: Failure) {
        self.ends.fail(cause);
        self.refresh();
    }

    /// Applies a command from endpoint `end`.
    ///
    /// A refused write returns its owner; no accepted bytes are lost.
    ///
    /// # Errors
    ///
    /// Only a `Command::Write` is refused, and it comes back unchanged when
    /// the other end has closed (this also fails the pipe with code 1), when
    /// the pipe has failed or `end` has finished writing, or when the queue
    /// refuses the range (see `Buffers::push`).
    pub fn take(&mut self, end: bool, c: Command<B>) -> Result<(), Command<B>> {
        let result = self.ends.take(end, c);
        self.refresh();
        result
    }

    /// Controls use no data slot. Finish orders after accepted writes;
    /// bytes still held by a producer are outside that barrier.
    pub fn control(&mut self, end: bool, c: Control) {
        self.ends.control(end, c);
        self.refresh();
    }

    /// Whether `give(end)` has an event for endpoint `end`.
    pub fn holds(&self, end: bool) -> bool {
        self.ends.holds(end)
    }

    /// The next event for endpoint `end`, or `None` when there is none or
    /// `end` has closed. A failure comes first. Then a closing end, once its
    /// writes are taken, gets `WriteFinished` (unless the pipe failed) and
    /// then `Closed`. Otherwise a
    /// finished send half gets `WriteFinished`, and the other end's writes
    /// arrive in order, followed by `Ended` once that end finished writing.
    pub fn give(&mut self, end: bool) -> Option<Event<B>> {
        let event = self.ends.give(end);
        self.refresh();
        event
    }
}

/// Items for the first endpoint.
pub struct First<T>(pub T);
/// Items for the second endpoint.
pub struct Second<T>(pub T);

impl<B: AsRef<[u8]> + Clone, const N: usize> Wake for Pipe<B, N> {
    fn wake(&self) -> Option<Time> {
        None
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> Room<Down<First<Command<B>>>> for Pipe<B, N> {
    fn room(&self) -> bool {
        self.command_room(false)
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Room<Down<Second<Command<B>>>> for Pipe<B, N> {
    fn room(&self) -> bool {
        self.command_room(true)
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Room<Down<First<Control>>> for Pipe<B, N> {
    fn room(&self) -> bool {
        true
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Room<Down<Second<Control>>> for Pipe<B, N> {
    fn room(&self) -> bool {
        true
    }
}

impl<B: AsRef<[u8]> + Clone, const N: usize> SM<Down<First<Command<B>>>> for Pipe<B, N> {
    fn step<I: Source<Down<First<Command<B>>>>>(
        &mut self,
        now: Time,
        input: &mut I,
    ) -> Option<Time> {
        let woke = self.ends.command_first(now, input);
        self.refresh();
        woke
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> SM<Down<Second<Command<B>>>> for Pipe<B, N> {
    fn step<I: Source<Down<Second<Command<B>>>>>(
        &mut self,
        now: Time,
        input: &mut I,
    ) -> Option<Time> {
        let woke = self.ends.command_second(now, input);
        self.refresh();
        woke
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> SM<Down<First<Control>>> for Pipe<B, N> {
    fn step<I: Source<Down<First<Control>>>>(&mut self, now: Time, input: &mut I) -> Option<Time> {
        if let Some(Down(First(control))) = input.next() {
            self.control(false, control);
            Some(now)
        } else {
            None
        }
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> SM<Down<Second<Control>>> for Pipe<B, N> {
    fn step<I: Source<Down<Second<Control>>>>(&mut self, now: Time, input: &mut I) -> Option<Time> {
        if let Some(Down(Second(control))) = input.next() {
            self.control(true, control);
            Some(now)
        } else {
            None
        }
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Source<Up<First<Event<B>>>> for Pipe<B, N> {
    fn next(&mut self) -> Option<Up<First<Event<B>>>> {
        self.give(false).map(|e| Up(First(e)))
    }

    fn front(&self) -> Option<&Up<First<Event<B>>>> {
        match &self.first {
            Some(event) => Some(event),
            None => None,
        }
    }

    fn discard(&mut self) {
        let _ = self.give(false);
    }

    /// The octets of a data event, from the range it holds.
    fn octets(&self) -> (&[u8], &[u8]) {
        match &self.first {
            Some(Up(First(Event::Data { span }))) => (span.bytes(), &[]),
            _ => (&[], &[]),
        }
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Source<Up<Second<Event<B>>>> for Pipe<B, N> {
    fn next(&mut self) -> Option<Up<Second<Event<B>>>> {
        self.give(true).map(|e| Up(Second(e)))
    }

    fn front(&self) -> Option<&Up<Second<Event<B>>>> {
        match &self.second {
            Some(event) => Some(event),
            None => None,
        }
    }

    fn discard(&mut self) {
        let _ = self.give(true);
    }

    /// The octets of a data event, from the range it holds.
    fn octets(&self) -> (&[u8], &[u8]) {
        match &self.second {
            Some(Up(Second(Event::Data { span }))) => (span.bytes(), &[]),
            _ => (&[], &[]),
        }
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Holds<Up<First<Event<B>>>> for Pipe<B, N> {
    fn holds(&self) -> bool {
        self.holds(false)
    }
}
impl<B: AsRef<[u8]> + Clone, const N: usize> Holds<Up<Second<Event<B>>>> for Pipe<B, N> {
    fn holds(&self) -> bool {
        self.holds(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{rc::Rc, vec, vec::Vec};
    use fictionet_core::byte_stream::octets::Octets;

    #[test]
    fn a_step_returns_when_commands_do_not_fill_the_queue() {
        let mut pipe: Pipe<Rc<[u8]>, 3> = Pipe::new(12, 4, 4).unwrap();
        let mut calls = 0;
        let mut source = fictionet_codec::FromIter(core::iter::from_fn(|| {
            calls += 1;
            assert!(calls <= 3, "a command batch exceeds the descriptor count");
            Some(Down(First(Command::FinishWrite)))
        }));
        assert_eq!(SM::step(&mut pipe, Time(7), &mut source), Some(Time(7)));
        assert_eq!(calls, 3);

        let mut calls = 0;
        let mut source = fictionet_codec::FromIter(core::iter::from_fn(|| {
            calls += 1;
            assert!(calls <= 3, "a command batch exceeds the descriptor count");
            Some(Down(Second(Command::FinishWrite)))
        }));
        assert_eq!(SM::step(&mut pipe, Time(8), &mut source), Some(Time(8)));
        assert_eq!(calls, 3);
    }

    #[test]
    fn a_control_step_returns_with_a_nonempty_source() {
        let mut pipe: Pipe<Rc<[u8]>, 1> = Pipe::new(4, 4, 4).unwrap();
        let mut calls = 0;
        let mut source = fictionet_codec::FromIter(core::iter::from_fn(|| {
            calls += 1;
            assert_eq!(calls, 1, "a control step pulls more than one control");
            Some(Down(First(Control::FinishWrite)))
        }));
        assert_eq!(SM::step(&mut pipe, Time(7), &mut source), Some(Time(7)));
        assert_eq!(calls, 1);

        let mut calls = 0;
        let mut source = fictionet_codec::FromIter(core::iter::from_fn(|| {
            calls += 1;
            assert_eq!(calls, 1, "a control step pulls more than one control");
            Some(Down(Second(Control::FinishWrite)))
        }));
        assert_eq!(SM::step(&mut pipe, Time(8), &mut source), Some(Time(8)));
        assert_eq!(calls, 1);
    }

    #[test]
    fn stepped_input_stays_with_its_source_until_room_returns() {
        let mut pipe: Pipe<Rc<[u8]>, 1> = Pipe::new(4, 4, 4).unwrap();
        let mut source = fictionet_codec::FromIter(
            [
                Down(First(Command::Write {
                    span: Octets::new(Rc::from([1; 4])),
                })),
                Down(First(Command::Write {
                    span: Octets::new(Rc::from([2; 4])),
                })),
            ]
            .into_iter(),
        );
        assert_eq!(SM::step(&mut pipe, Time(7), &mut source), Some(Time(7)));
        assert_eq!(source.0.len(), 1);
        assert_eq!(SM::step(&mut pipe, Time(7), &mut source), None);
        assert_eq!(source.0.len(), 1);
        let Some(Event::Data { span }) = pipe.give(true) else {
            panic!("first range")
        };
        assert_eq!(span.bytes(), &[1; 4]);
        assert_eq!(SM::step(&mut pipe, Time(7), &mut source), Some(Time(7)));
        assert_eq!(source.0.len(), 0);
        let Some(Event::Data { span }) = pipe.give(true) else {
            panic!("second range")
        };
        assert_eq!(span.bytes(), &[2; 4]);
        assert!(!pipe.invalid_input());
    }

    #[test]
    fn control_step_finishes_or_aborts_a_full_queue() {
        for abort in [false, true] {
            let mut pipe: Pipe<Rc<[u8]>, 1> = Pipe::new(4, 4, 4).unwrap();
            assert!(
                pipe.take(
                    false,
                    Command::Write {
                        span: Octets::new(Rc::from([1; 4]))
                    }
                )
                .is_ok()
            );
            assert!(!Room::<Down<First<Command<Rc<[u8]>>>>>::room(&pipe));
            assert!(Room::<Down<First<Control>>>::room(&pipe));
            let c = if abort {
                Control::Abort
            } else {
                Control::FinishWrite
            };
            let mut source = fictionet_codec::FromIter([Down(First(c))].into_iter());
            assert_eq!(SM::step(&mut pipe, Time(9), &mut source), Some(Time(9)));
            if abort {
                assert!(matches!(pipe.give(true), Some(Event::Failed(_))));
                assert!(matches!(pipe.give(false), Some(Event::Closed)));
            } else {
                assert!(pipe.give(false).is_none());
                assert!(matches!(pipe.give(true), Some(Event::Data { .. })));
                assert!(matches!(
                    pipe.give(true),
                    Some(Event::Ended(ReceiveEnd::Normal))
                ));
                assert!(matches!(pipe.give(false), Some(Event::WriteFinished)));
            }
            assert_eq!(pipe.charged(false), 0);
            assert!(!pipe.invalid_input());
        }
    }

    #[test]
    fn close_waits_for_accepted_writes_and_is_terminal() {
        let mut pipe: Pipe<Rc<[u8]>, 1> = Pipe::new(4, 4, 4).unwrap();
        assert!(
            pipe.take(
                false,
                Command::Write {
                    span: Octets::new(Rc::from([9; 4]))
                }
            )
            .is_ok()
        );
        pipe.control(false, Control::Close);
        assert!(pipe.give(false).is_none());
        let Some(Event::Data { span }) = pipe.give(true) else {
            panic!("accepted write")
        };
        assert_eq!(span.bytes(), &[9; 4]);
        assert!(matches!(pipe.give(false), Some(Event::WriteFinished)));
        assert!(matches!(pipe.give(false), Some(Event::Closed)));
        assert!(matches!(
            pipe.give(true),
            Some(Event::Ended(ReceiveEnd::Normal))
        ));
        let late = Octets::new(Rc::from([8; 4]));
        let Err(Command::Write { span: returned }) = pipe.take(true, Command::Write { span: late })
        else {
            panic!("a closed reader must not accept data")
        };
        assert_eq!(returned.bytes(), &[8; 4]);
        assert!(matches!(pipe.give(true), Some(Event::Failed(_))));
        assert!(!pipe.holds(false));
        assert!(pipe.give(false).is_none());
        pipe.control(false, Control::Abort);
        assert!(pipe.give(false).is_none());
        assert_eq!(span.bytes(), &[9; 4]);
    }

    #[test]
    fn closing_with_unread_data_reports_the_abandonment_to_its_sender() {
        let mut pipe: Pipe<Rc<[u8]>, 1> = Pipe::new(4, 4, 4).unwrap();
        assert!(
            pipe.take(
                true,
                Command::Write {
                    span: Octets::new(Rc::from([7; 4]))
                }
            )
            .is_ok()
        );
        pipe.control(false, Control::Close);
        assert!(matches!(pipe.give(false), Some(Event::WriteFinished)));
        assert!(matches!(pipe.give(false), Some(Event::Closed)));
        assert!(matches!(pipe.give(true), Some(Event::Failed(_))));
        assert!(pipe.give(true).is_none());
        assert_eq!(pipe.charged(true), 0);
    }

    fn write(p: &mut Pipe<Rc<[u8]>, 4>, end: bool, bytes: &[u8]) {
        assert!(
            p.take(
                end,
                Command::Write {
                    span: Octets::new(Rc::from(bytes))
                }
            )
            .is_ok()
        );
    }

    #[test]
    fn retained_data_survives_reuse_failure_and_drop() {
        let mut p = Pipe::new(8, 4, 8).unwrap();
        write(&mut p, false, &[1, 2, 3, 4]);
        let Some(Event::Data { span: old }) = p.give(true) else {
            panic!()
        };
        for _ in 0..32 {
            write(&mut p, false, &[5, 6, 7, 8]);
            assert!(matches!(p.give(true), Some(Event::Data { .. })));
        }
        assert!(p.take(false, Command::Abort).is_ok());
        drop(p);
        assert_eq!(old.bytes(), &[1, 2, 3, 4]);
    }

    #[test]
    fn refuses_a_tiny_view_that_pins_a_large_buffer() {
        let mut p: Pipe<Rc<[u8]>, 4> = Pipe::new(8, 4, 8).unwrap();
        let big = Octets::new(Rc::from([7; 1024])).part(0, 1);
        let Err(Command::Write { span: returned }) = p.take(false, Command::Write { span: big })
        else {
            panic!()
        };
        assert_eq!(returned.bytes(), &[7]);
        assert_eq!(p.charged(false), 0);
    }

    #[test]
    fn room_reserves_the_largest_next_item_and_refusal_returns_ownership() {
        let mut p: Pipe<Rc<[u8]>, 4> = Pipe::new(9, 4, 8).unwrap();
        write(&mut p, false, &[1; 4]);
        assert!(p.room(false));
        write(&mut p, false, &[2; 4]);
        assert!(!p.room(false));
        let data = Rc::<[u8]>::from([3; 4]);
        assert!(
            p.take(
                false,
                Command::Write {
                    span: Octets::new(data.clone())
                }
            )
            .is_err()
        );
        assert_eq!(Rc::strong_count(&data), 1);
        assert_eq!(p.charged(false), 8);
        assert!(p.holds(true));
        assert!(matches!(p.give(true), Some(Event::Data { .. })));
        assert!(p.room(false));
    }

    #[test]
    fn send_completion_is_not_starved_by_receive_traffic() {
        for end in [false, true] {
            let mut p = Pipe::new(8, 4, 8).unwrap();
            write(&mut p, end, &[1; 4]);
            assert!(p.take(end, Command::FinishWrite).is_ok());
            assert!(matches!(p.give(!end), Some(Event::Data { .. })));
            write(&mut p, !end, &[2; 4]);

            // The completed send half is independent of peer traffic.
            assert!(matches!(p.give(end), Some(Event::WriteFinished)));
            for _ in 0..64 {
                let Some(Event::Data { span }) = p.give(end) else {
                    panic!("the receive half remains open");
                };
                assert_eq!(span.bytes(), &[2; 4]);
                write(&mut p, !end, &[2; 4]);
            }
            assert!(matches!(p.give(end), Some(Event::Data { .. })));
            assert!(p.give(end).is_none());
        }
    }

    #[test]
    fn send_finish_waits_for_data_and_receive_remains_open() {
        let mut p = Pipe::new(8, 4, 8).unwrap();
        write(&mut p, false, &[1; 4]);
        assert!(p.take(false, Command::FinishWrite).is_ok());
        assert!(!p.holds(false));
        assert!(p.give(false).is_none());
        assert!(matches!(p.give(true), Some(Event::Data { .. })));
        assert!(matches!(
            p.give(true),
            Some(Event::Ended(ReceiveEnd::Normal))
        ));
        assert!(matches!(p.give(false), Some(Event::WriteFinished)));
        write(&mut p, true, &[2; 4]);
        assert!(matches!(p.give(false), Some(Event::Data { .. })));
        assert!(p.take(true, Command::Close).is_ok());
        assert!(matches!(p.give(false), Some(Event::Ended(_))));
        assert!(p.take(false, Command::Close).is_ok());
        while p.holds(false) {
            assert!(p.give(false).is_some());
        }
        while p.holds(true) {
            assert!(p.give(true).is_some());
        }
        assert!(p.give(false).is_none());
        assert!(p.give(true).is_none());
    }

    #[test]
    fn delayed_bidirectional_reads_preserve_every_accepted_byte() {
        for capacity in [1, 3, 4, 7, 16, 65] {
            let segment = capacity.min(4);
            let mut p: Pipe<Rc<[u8]>, 4> = Pipe::new(capacity, segment, 4).unwrap();
            let mut sent = [Vec::new(), Vec::new()];
            let mut read = [Vec::new(), Vec::new()];
            let mut random = 31u32;
            for sequence in 0..4096u32 {
                random = random.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                let side = (random >> 31) as usize;
                if random & 3 != 0 {
                    let bytes = vec![(sequence % 251) as u8; 1 + sequence as usize % segment];
                    let had_room = p.room(side != 0);
                    let result = p.take(
                        side != 0,
                        Command::Write {
                            span: Octets::new(Rc::from(bytes.clone())),
                        },
                    );
                    if result.is_ok() {
                        sent[side].extend(bytes);
                    } else {
                        assert!(!had_room);
                    }
                } else if let Some(Event::Data { span: bytes }) = p.give(side == 0) {
                    read[side].extend_from_slice(bytes.bytes());
                    assert!(sent[side].starts_with(&read[side]));
                }
                assert!(p.charged(false) <= capacity);
                assert!(p.charged(true) <= capacity);
            }
            for side in [false, true] {
                assert!(p.take(side, Command::FinishWrite).is_ok());
            }
            let mut ended = [false; 2];
            let mut finished = [false; 2];
            for _ in 0..16 {
                for side in [0, 1] {
                    let held = p.holds(side != 0);
                    let event = p.give(side != 0);
                    assert_eq!(event.is_some(), held);
                    match event {
                        Some(Event::Data { span: bytes }) => {
                            assert!(!ended[side]);
                            read[1 - side].extend_from_slice(bytes.bytes());
                        }
                        Some(Event::Ended(_)) => {
                            assert_eq!(sent[1 - side], read[1 - side]);
                            ended[side] = true;
                        }
                        Some(Event::WriteFinished) => {
                            assert_eq!(sent[side], read[side]);
                            finished[side] = true;
                        }
                        None => {}
                        _ => panic!("unexpected terminal event"),
                    }
                }
            }
            assert_eq!(read, sent);
            assert_eq!(ended, [true; 2]);
            assert_eq!(finished, [true; 2]);
        }
    }

    type ToSecond = Up<Second<Event<Rc<[u8]>>>>;
    type ToFirst = Up<First<Event<Rc<[u8]>>>>;

    #[test]
    fn front_shows_the_event_next_gives_and_its_octets() {
        let mut p = Pipe::new(8, 4, 8).unwrap();
        write(&mut p, false, &[1, 2, 3]);
        assert!(p.take(false, Command::FinishWrite).is_ok());
        assert!(Source::<ToFirst>::front(&p).is_none());
        assert!(matches!(
            Source::<ToSecond>::front(&p),
            Some(Up(Second(Event::Data { .. })))
        ));
        assert_eq!(Source::<ToSecond>::octets(&p), (&[1, 2, 3][..], &[][..]));
        Source::<ToSecond>::discard(&mut p);
        assert!(matches!(
            Source::<ToSecond>::front(&p),
            Some(Up(Second(Event::Ended(ReceiveEnd::Normal))))
        ));
        assert_eq!(Source::<ToSecond>::octets(&p), (&[][..], &[][..]));
        assert!(matches!(
            Source::<ToFirst>::front(&p),
            Some(Up(First(Event::WriteFinished)))
        ));
        let Some(Up(First(Event::WriteFinished))) = Source::<ToFirst>::next(&mut p) else {
            panic!("the event front showed")
        };
        assert!(Source::<ToFirst>::front(&p).is_none());
        assert_eq!(p.charged(false), 0);
    }
}
