//! The small machines the scenarios are built from.

use std::collections::{BTreeMap, VecDeque};

use fictionet_core::{
    AccountId, Backing, Buffer, Bytes, Cx, Fork, Gave, Gives, Held, In, Input, Machine, Mem, Never,
    Next, NextOf, Out, Output, Rise, Side, Size, Takes, Time, Told, View, frames, keyed, messages,
    stream,
};

use crate::stack::{CAP, FRONT, Note};

fn gives(has: bool) -> Gives {
    if has { Gives::Item } else { Gives::Nothing }
}

fn takes<K>(does: bool) -> Takes<K> {
    if does { Takes::Next } else { Takes::Nothing }
}

/// An echo of frames: every frame it is given, it sends back.
#[derive(Default, Fork)]
pub struct Echo {
    #[fork]
    out: VecDeque<Buffer>,
    /// The frames it was given.
    pub seen: u64,
}

impl Machine for Echo {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, _mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                self.seen += 1;
                self.out.push_back(frame);
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(frame) = self.out.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                below: Side {
                    takes: takes(self.out.len() < CAP),
                    gives: gives(!self.out.is_empty()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// Bytes a machine copied out of what it was lent, kept in its own
/// buffers until the next machine uses them. It waits in the allocator's
/// line when there is no buffer.
#[derive(Default, Fork)]
struct Kept {
    #[fork]
    buffers: VecDeque<Buffer>,
    need: Option<Size>,
    #[fork]
    spare: Option<Buffer>,
}

impl Kept {
    /// Copies lent bytes into a new buffer that starts with `head`.
    /// Returns how many it copied.
    fn copy<B: Backing>(
        &mut self,
        mem: &mut Mem<B>,
        cx: &mut Cx,
        view: View,
        head: &[u8],
    ) -> usize {
        let size = Size::fitting(FRONT + head.len() + view.len()).unwrap_or(Size::Large);
        match self.spare.take().or_else(|| cx.alloc(mem, size)) {
            Some(mut buffer) => {
                mem.leave_front(&mut buffer, FRONT);
                mem.append(&mut buffer, head);
                let used = mem.append_view(&mut buffer, view);
                self.buffers.push_back(buffer);
                used
            }
            None => {
                self.need = Some(size);
                0
            }
        }
    }

    fn retry<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        if let Some(size) = self.need.take() {
            self.spare = cx.alloc(mem, size);
            if self.spare.is_none() {
                self.need = Some(size);
            }
        }
    }

    fn lend(&self) -> Option<Bytes> {
        self.buffers.front().map(|front| Bytes::Lent(front.view()))
    }

    fn lent<B: Backing>(&mut self, mem: &mut Mem<B>, count: usize) {
        if let Some(front) = self.buffers.front_mut() {
            front.skip(count);
            if front.is_empty()
                && let Some(done) = self.buffers.pop_front()
            {
                mem.free(done);
            }
        }
    }

    fn takes<K>(&self) -> Takes<K> {
        takes(self.buffers.len() < CAP && self.need.is_none())
    }

    fn gives(&self) -> Gives {
        gives(!self.buffers.is_empty())
    }
}

/// Frames to a stream and back, in the order the frames arrive. With a
/// tag, every frame starts with that one byte, which is not part of the
/// stream.
#[derive(Default, Fork)]
pub struct Carry {
    tag: Option<u8>,
    #[fork]
    up: VecDeque<Buffer>,
    #[fork]
    down: Kept,
}

impl Carry {
    /// A `Carry` whose frames start with `tag`.
    pub fn tagged(tag: u8) -> Self {
        Carry {
            tag: Some(tag),
            ..Carry::default()
        }
    }
}

impl Machine for Carry {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = stream::Down;
    type ToAbove = stream::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(mut frame)) => {
                frame.skip(usize::from(self.tag.is_some()));
                if frame.is_empty() {
                    mem.free(frame);
                } else {
                    self.up.push_back(frame);
                }
            }
            Input::PullUp(_) => {
                if let Some(front) = self.up.front() {
                    gave = Gave::Up(Rise::Item(Bytes::Lent(front.view())));
                }
            }
            Input::UsedAbove(count) => {
                if let Some(front) = self.up.front_mut() {
                    front.skip(count);
                    if front.is_empty()
                        && let Some(done) = self.up.pop_front()
                    {
                        mem.free(done);
                    }
                }
            }
            Input::Above(Bytes::Lent(view)) => {
                used = self.down.copy(mem, cx, view, self.tag.as_slice());
            }
            Input::Retry => self.down.retry(mem, cx),
            Input::PullDown(_) => {
                if let Some(frame) = self.down.buffers.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            used,
            next: Next {
                below: Side {
                    takes: takes(self.up.len() < CAP),
                    gives: self.down.gives(),
                },
                above: Side {
                    takes: self.down.takes(),
                    gives: gives(!self.up.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// An echo of a stream: every byte it is lent, it sends back.
#[derive(Default, Fork)]
pub struct Mirror {
    #[fork]
    back: Kept,
}

impl Machine for Mirror {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(Bytes::Lent(view))) => {
                used = self.back.copy(mem, cx, view, &[])
            }
            Input::Above(never) => match never {},
            Input::Retry => self.back.retry(mem, cx),
            Input::PullDown(_) => {
                if let Some(bytes) = self.back.lend() {
                    gave = Gave::Down(bytes);
                }
            }
            Input::UsedBelow(count) => self.back.lent(mem, count),
            _ => {}
        }
        Output {
            gave,
            used,
            next: Next {
                below: Side {
                    takes: self.back.takes(),
                    gives: self.back.gives(),
                },
                ..Next::IDLE
            },
        }
    }
}

/// A stream passed along both ways, with one fact told first: the first
/// byte going up. This is the small machine that sits under an `Either`
/// that chooses by the first bytes.
#[derive(Default, Fork)]
pub struct Sniff {
    #[fork]
    up: Kept,
    #[fork]
    down: Kept,
    fact: Option<Note>,
    told: bool,
}

impl Machine for Sniff {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = stream::Down;
    type ToAbove = stream::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(Bytes::Lent(view))) => {
                let first = mem.look(view).first().copied();
                used = self.up.copy(mem, cx, view, &[]);
                if let (false, true, Some(first)) = (self.told, used > 0, first) {
                    self.told = true;
                    self.fact = Some(Note::First(first));
                }
            }
            Input::PullUp(_) => {
                if let Some(fact) = self.fact.take() {
                    gave = Gave::Up(Rise::Fact(fact));
                } else if let Some(bytes) = self.up.lend() {
                    gave = Gave::Up(Rise::Item(bytes));
                }
            }
            Input::UsedAbove(count) => self.up.lent(mem, count),
            Input::Above(Bytes::Lent(view)) => used = self.down.copy(mem, cx, view, &[]),
            Input::PullDown(_) => {
                if let Some(bytes) = self.down.lend() {
                    gave = Gave::Down(bytes);
                }
            }
            Input::UsedBelow(count) => self.down.lent(mem, count),
            Input::Retry => {
                self.up.retry(mem, cx);
                self.down.retry(mem, cx);
            }
            _ => {}
        }
        Output {
            gave,
            used,
            next: Next {
                below: Side {
                    takes: self.up.takes(),
                    gives: self.down.gives(),
                },
                above: Side {
                    takes: self.down.takes(),
                    gives: if self.fact.is_some() {
                        Gives::Fact
                    } else {
                        self.up.gives()
                    },
                },
                ..Next::IDLE
            },
        }
    }
}

/// Reads one line, up to and with its newline, and is then finished. It
/// uses exactly the bytes of the line and no byte after it.
#[derive(Default, Fork)]
pub struct Greeter {
    /// The line so far.
    pub line: Vec<u8>,
    finished: bool,
}

impl Machine for Greeter {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(Bytes::Lent(view))) if !self.finished => {
                let lent = mem.look(view);
                let end = lent.iter().position(|&byte| byte == b'\n');
                used = end.map_or(lent.len(), |end| end + 1);
                self.line.extend_from_slice(lent.get(..used).unwrap_or(&[]));
                self.finished = end.is_some();
            }
            Input::Above(never) => match never {},
            _ => {}
        }
        Output::used(
            used,
            Next {
                done: self.finished,
                below: Side {
                    takes: takes(!self.finished),
                    gives: Gives::Nothing,
                },
                ..Next::IDLE
            },
        )
    }
}

/// A stream end that never takes.
#[derive(Default, Fork)]
pub struct Stall;

impl Machine for Stall {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, _mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Input::Above(never) = input {
            match never {}
        }
        Output::of(Next::IDLE)
    }
}

/// One line of a `Mux`: the frames of one key, and whether the machine
/// above was told the line has something.
#[derive(Default, Fork)]
struct Line {
    #[fork]
    frames: VecDeque<Buffer>,
    said: bool,
}

/// Frames to one line of frames per key, and back. The key is the byte at
/// one place of the frame. A frame stays in its key's line, charged to
/// this machine's account, until the machine above pulls that key.
#[derive(Fork)]
pub struct Mux {
    at: usize,
    room: usize,
    #[fork]
    lines: BTreeMap<u8, Line>,
    news: VecDeque<u8>,
    asks: VecDeque<u8>,
    #[fork]
    down: VecDeque<Buffer>,
}

impl Mux {
    /// A `Mux` that reads the key at byte `at` and keeps up to `room`
    /// frames going down.
    pub fn new(at: usize, room: usize) -> Self {
        Mux {
            at,
            room,
            lines: BTreeMap::new(),
            news: VecDeque::new(),
            asks: VecDeque::new(),
            down: VecDeque::new(),
        }
    }

    /// The frames waiting in a key's line.
    pub fn waiting(&self, key: u8) -> usize {
        self.lines.get(&key).map_or(0, |line| line.frames.len())
    }
}

impl Machine for Mux {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = keyed::Down<u8, frames::Down>;
    type ToAbove = keyed::Up<u8, frames::Up<Note>>;
    type LowerKey = Never;
    type UpperKey = u8;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => match mem.bytes(&frame).get(self.at).copied() {
                Some(key) => {
                    let line = self.lines.entry(key).or_default();
                    line.frames.push_back(frame);
                    if !line.said {
                        line.said = true;
                        self.news.push_back(key);
                    }
                }
                None => mem.free(frame),
            },
            Input::PullUp(None) => {
                if let Some(key) = self.news.pop_front() {
                    gave = Gave::Up(Told::Ready(key));
                }
            }
            Input::PullUp(Some(key)) => {
                let line = self.lines.entry(key).or_default();
                gave = Gave::Up(match line.frames.pop_front() {
                    Some(frame) => Told::Item(key, Rise::Item(frame)),
                    None => {
                        line.said = false;
                        Told::Dry(key)
                    }
                });
            }
            Input::Above(Told::Ready(key)) => {
                if !self.asks.contains(&key) {
                    self.asks.push_back(key);
                }
            }
            Input::Above(Told::Item(key, frame)) => {
                self.down.push_back(frame);
                self.asks.retain(|ask| *ask != key);
                self.asks.push_back(key);
            }
            Input::Above(Told::Dry(key)) => self.asks.retain(|ask| *ask != key),
            Input::PullDown(_) => {
                if let Some(frame) = self.down.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                below: Side {
                    takes: Takes::Next,
                    gives: gives(!self.down.is_empty()),
                },
                above: Side {
                    takes: match self.asks.front() {
                        Some(&key) if self.down.len() < self.room => Takes::Key(key),
                        _ => Takes::Next,
                    },
                    gives: gives(!self.news.is_empty()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// An echo that needs memory: it copies each frame into a buffer of its
/// own before it sends it back. When its account has no room for the copy
/// it keeps the frame, waits in the allocator's line, and takes nothing
/// until it is told to try again.
#[derive(Default, Fork)]
pub struct Worker {
    #[fork]
    held: Option<Buffer>,
    need: Option<Size>,
    #[fork]
    out: VecDeque<Buffer>,
    /// The copies it made.
    pub made: u64,
    /// The times it was stepped.
    pub steps: u64,
}

impl Worker {
    /// True while it waits for memory.
    pub fn waits(&self) -> bool {
        self.need.is_some()
    }

    fn work<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        let Some(frame) = self.held.take() else {
            return;
        };
        let size = Size::fitting(FRONT + frame.len()).unwrap_or(Size::Large);
        match cx.alloc(mem, size) {
            Some(mut copy) => {
                mem.leave_front(&mut copy, FRONT);
                mem.append_view(&mut copy, frame.view());
                mem.free(frame);
                self.out.push_back(copy);
                self.need = None;
                self.made += 1;
            }
            None => {
                self.held = Some(frame);
                self.need = Some(size);
            }
        }
    }
}

impl Machine for Worker {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        self.steps += 1;
        match input {
            Input::Below(Rise::Item(frame)) => {
                self.held = Some(frame);
                self.work(mem, cx);
            }
            Input::Above(never) => match never {},
            Input::Retry => self.work(mem, cx),
            Input::PullDown(_) => {
                if let Some(copy) = self.out.pop_front() {
                    gave = Gave::Down(copy);
                }
            }
            _ => {}
        }
        let room = cx.room(mem) >= Size::Small.bytes();
        Output::gave(
            gave,
            Next {
                below: Side {
                    takes: takes(self.held.is_none() && self.out.len() < 2 && room),
                    gives: gives(!self.out.is_empty()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// What an `Asker` asks the outside.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Question(pub u8);

impl Held for Question {
    fn hand<B: Backing>(&self, _mem: &mut Mem<B>, _to: AccountId) -> bool {
        true
    }
}

/// What the outside answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Answer(pub u8);

impl Held for Answer {
    fn hand<B: Backing>(&self, _mem: &mut Mem<B>, _to: AccountId) -> bool {
        true
    }
}

/// How an `Asker`'s question ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The outside answered in time.
    Answered(Answer),
    /// The time limit came first, at this time.
    TimedOut(Time),
}

/// A machine that asks the outside for something and waits for the answer
/// with a time limit. The question is an output on its upper side, the
/// limit is a field and a returned time.
#[derive(Fork)]
pub struct Asker {
    limit: u64,
    question: Option<Question>,
    deadline: Option<Time>,
    /// How the question ended, once it has.
    pub outcome: Option<Outcome>,
}

impl Asker {
    /// An `Asker` that waits `limit` nanoseconds.
    pub fn new(limit: u64) -> Self {
        Asker {
            limit,
            question: None,
            deadline: None,
            outcome: None,
        }
    }
}

impl Machine for Asker {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Answer>;
    type ToAbove = messages::Up<Question, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                if let Some(&about) = mem.bytes(&frame).first() {
                    self.question = Some(Question(about));
                    self.deadline = Some(Time(cx.now.0.saturating_add(self.limit)));
                }
                mem.free(frame);
            }
            Input::PullUp(_) => {
                if let Some(question) = self.question.take() {
                    gave = Gave::Up(Rise::Item(question));
                }
            }
            Input::Above(answer) => {
                if self.deadline.take().is_some() {
                    self.outcome = Some(Outcome::Answered(answer));
                }
            }
            Input::Time if self.deadline.is_some_and(|deadline| deadline <= cx.now) => {
                self.deadline = None;
                self.outcome = Some(Outcome::TimedOut(cx.now));
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                at: self.deadline,
                below: Side {
                    takes: takes(self.deadline.is_none() && self.outcome.is_none()),
                    gives: Gives::Nothing,
                },
                above: Side {
                    takes: takes(self.deadline.is_some()),
                    gives: gives(self.question.is_some()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// The notes one `Node` keeps for one other, and whether it said so.
#[derive(Clone, Default)]
struct Notes {
    values: VecDeque<u32>,
    said: bool,
}

/// A machine that talks to its siblings. Its upper side is keyed by the
/// sibling. A frame `[me, b'S', to, value]` gives it a note for sibling
/// `to`. It takes notes from siblings only after a frame `[me, b'G']`.
#[derive(Default, Fork)]
pub struct Node {
    notes: BTreeMap<u8, Notes>,
    news: VecDeque<u8>,
    told: VecDeque<u8>,
    open: bool,
    /// The notes it was given, with the sibling each came from.
    pub got: Vec<(u8, u32)>,
}

impl Node {
    /// The notes it still keeps for a sibling.
    pub fn keeps(&self, to: u8) -> usize {
        self.notes.get(&to).map_or(0, |notes| notes.values.len())
    }

    fn next(&self) -> NextOf<Self> {
        Next {
            below: Side {
                takes: Takes::Next,
                gives: Gives::Nothing,
            },
            above: Side {
                takes: match self.told.front() {
                    Some(&from) if self.open => Takes::Key(from),
                    _ => Takes::Next,
                },
                gives: gives(!self.news.is_empty()),
            },
            ..Next::IDLE
        }
    }
}

impl Machine for Node {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = keyed::Down<u8, messages::Down<u32>>;
    type ToAbove = keyed::Up<u8, messages::Up<u32, Note>>;
    type LowerKey = Never;
    type UpperKey = u8;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                match mem.bytes(&frame).get(1..) {
                    Some(&[b'S', to, value]) => {
                        let notes = self.notes.entry(to).or_default();
                        notes.values.push_back(u32::from(value));
                        if !notes.said {
                            notes.said = true;
                            self.news.push_back(to);
                        }
                    }
                    Some(&[b'G']) => self.open = true,
                    _ => {}
                }
                mem.free(frame);
            }
            Input::PullUp(None) => {
                if let Some(to) = self.news.pop_front() {
                    gave = Gave::Up(Told::Ready(to));
                }
            }
            Input::PullUp(Some(to)) => {
                let notes = self.notes.entry(to).or_default();
                gave = Gave::Up(match notes.values.pop_front() {
                    Some(value) => Told::Item(to, Rise::Item(value)),
                    None => {
                        notes.said = false;
                        Told::Dry(to)
                    }
                });
            }
            Input::Above(Told::Ready(from)) => {
                if !self.told.contains(&from) {
                    self.told.push_back(from);
                }
            }
            Input::Above(Told::Item(from, value)) => self.got.push((from, value)),
            Input::Above(Told::Dry(from)) => self.told.retain(|told| *told != from),
            _ => {}
        }
        Output::gave(gave, self.next())
    }
}

/// A machine that holds what it is given and a copy of it, and gives
/// nothing back until a frame `[key, b'F']` tells it to.
#[derive(Default, Fork)]
pub struct Holder {
    #[fork]
    kept: Vec<Buffer>,
    #[fork]
    made: VecDeque<Buffer>,
    flush: bool,
    /// The times it was stepped.
    pub steps: u64,
}

impl Machine for Holder {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        self.steps += 1;
        match input {
            Input::Below(Rise::Item(frame)) => {
                if mem.bytes(&frame).get(1) == Some(&b'F') {
                    self.flush = true;
                    mem.free(frame);
                } else {
                    if let Some(mut copy) = mem.grant(cx.account, Size::Small) {
                        mem.append_view(&mut copy, frame.view());
                        self.made.push_back(copy);
                    }
                    self.kept.push(frame);
                }
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(copy) = self.made.pop_front() {
                    gave = Gave::Down(copy);
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                below: Side {
                    takes: Takes::Next,
                    gives: gives(self.flush && !self.made.is_empty()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// A machine with a line of messages for the machine above, and an
/// acknowledgement going down for every frame it is given.
#[derive(Default, Fork)]
pub struct Source {
    #[fork]
    line: VecDeque<Buffer>,
    #[fork]
    acks: VecDeque<Buffer>,
}

impl Source {
    /// The messages the machine above has not pulled.
    pub fn line(&self) -> usize {
        self.line.len()
    }
}

impl Machine for Source {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Buffer>;
    type ToAbove = messages::Up<Buffer, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                let first = mem.bytes(&frame).first().copied();
                if let (Some(first), Some(mut ack)) = (first, mem.grant(cx.account, Size::Small)) {
                    mem.append(&mut ack, &[b'K', first]);
                    self.acks.push_back(ack);
                }
                self.line.push_back(frame);
            }
            Input::Above(reply) => mem.free(reply),
            Input::PullUp(_) => {
                if let Some(message) = self.line.pop_front() {
                    gave = Gave::Up(Rise::Item(message));
                }
            }
            Input::PullDown(_) => {
                if let Some(ack) = self.acks.pop_front() {
                    gave = Gave::Down(ack);
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                below: Side {
                    takes: Takes::Next,
                    gives: gives(!self.acks.is_empty()),
                },
                above: Side {
                    takes: Takes::Nothing,
                    gives: gives(!self.line.is_empty()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// A counter that takes one message each tick.
#[derive(Fork)]
pub struct Counter {
    period: u64,
    open: bool,
    at: Option<Time>,
    /// The first byte of each message it took, in the order it took them.
    pub order: Vec<u8>,
}

impl Counter {
    /// A counter that takes one message every `period` nanoseconds.
    pub fn new(period: u64) -> Self {
        Counter {
            period,
            open: false,
            at: None,
            order: Vec::new(),
        }
    }
}

impl Machine for Counter {
    type FromBelow = messages::Up<Buffer, Note>;
    type ToBelow = messages::Down<Buffer>;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        match input {
            Input::Below(Rise::Item(message)) => {
                self.order.extend(mem.bytes(&message).first());
                mem.free(message);
                self.open = false;
            }
            Input::Above(never) => match never {},
            Input::Time if self.at.is_none_or(|at| at <= cx.now) => {
                self.open = true;
                self.at = Some(Time(cx.now.0.saturating_add(self.period)));
            }
            _ => {}
        }
        Output::of(Next {
            at: self.at,
            below: Side {
                takes: takes(self.open),
                gives: Gives::Nothing,
            },
            ..Next::IDLE
        })
    }
}

/// A machine that answers one frame and is then finished. It keeps the
/// frame it was given and never gives it back: it has no cleanup code.
#[derive(Default, Fork)]
pub struct Once {
    #[fork]
    kept: Option<Buffer>,
    #[fork]
    answer: Option<Buffer>,
    answered: bool,
}

impl Machine for Once {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                if let Some(mut answer) = mem.grant(cx.account, Size::Small) {
                    mem.append_view(&mut answer, frame.view());
                    self.answer = Some(answer);
                }
                self.kept = Some(frame);
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(answer) = self.answer.take() {
                    gave = Gave::Down(answer);
                    self.answered = true;
                }
            }
            _ => {}
        }
        Output::gave(
            gave,
            Next {
                done: self.answered,
                below: Side {
                    takes: takes(self.kept.is_none()),
                    gives: gives(self.answer.is_some()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// A machine that asks for a time: the time a frame arrives plus the
/// frame's second byte. An eager one, each time it is told the time, asks
/// for that same time again.
#[derive(Fork)]
pub struct Alarm {
    eager: bool,
    at: Option<Time>,
    /// The times it was told the time when its time had come.
    pub rang: u64,
}

impl Alarm {
    pub fn new(eager: bool) -> Self {
        Alarm {
            eager,
            at: None,
            rang: 0,
        }
    }
}

impl Machine for Alarm {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        match input {
            Input::Below(Rise::Item(frame)) => {
                let delay = mem.bytes(&frame).get(1).copied().unwrap_or(0);
                self.at = Some(Time(cx.now.0.saturating_add(u64::from(delay))));
                mem.free(frame);
            }
            Input::Above(never) => match never {},
            Input::Time if self.at.is_some_and(|at| at <= cx.now) => {
                self.rang += 1;
                self.at = self.eager.then_some(cx.now);
            }
            _ => {}
        }
        Output::of(Next {
            at: self.at,
            below: Side {
                takes: Takes::Next,
                gives: Gives::Nothing,
            },
            ..Next::IDLE
        })
    }
}
