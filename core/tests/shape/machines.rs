//! The small machines the scenarios are built from.

use std::collections::VecDeque;

use fictionet_core::{
    Buffer, Bytes, Cx, Fork, Gave, Gives, In, Input, Machine, Mem, Never, Next, Out, Output, Rise,
    Side, Size, Takes, Time, Told, frames, messages, stream,
};

use crate::stack::{CAP, Note, gives, takes};

/// Frames to frames by key and back: the machine under an `Each` of
/// machines that need frames. The key of a frame is its byte at one
/// place.
///
/// Frames may be lost, so it keeps no line per key. It keeps one frame
/// each way, on its own account, and a frame that finds the place taken
/// goes back to the memory. The `Each` above it is lossy and takes the
/// frame of any key.
#[derive(Default, Fork)]
pub struct Tag {
    at: usize,
    #[fork]
    up: Option<(u8, Buffer)>,
    #[fork]
    down: Option<Buffer>,
    /// Frames given back to the memory.
    pub dropped: u64,
}

impl Tag {
    /// A `Tag` that reads the key at byte `at`.
    pub fn at(at: usize) -> Self {
        Tag {
            at,
            ..Tag::default()
        }
    }
}

impl Machine for Tag {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = Told<u8, Buffer>;
    type ToAbove = Told<u8, frames::Up<Note>>;
    type LowerKey = Never;
    type UpperKey = u8;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                let key = mem.bytes(&frame).get(self.at).copied();
                match (key, &self.up) {
                    (Some(key), None) if mem.adopt(&frame, cx.account) => {
                        self.up = Some((key, frame));
                    }
                    _ => {
                        self.dropped += 1;
                        mem.free(frame);
                    }
                }
            }
            Input::PullUp(Takes::Next) => {
                if let Some((key, frame)) = self.up.take() {
                    gave = Gave::Up(Told::Item(key, Rise::Item(frame)));
                }
            }
            Input::PullUp(Takes::Key(key)) => {
                gave = Gave::Up(match self.up.take() {
                    Some((held, frame)) if held == key => Told::Item(key, Rise::Item(frame)),
                    other => {
                        self.up = other;
                        Told::Dry(key)
                    }
                });
            }
            Input::Above(Told::Item(_, frame)) => {
                if self.down.is_none() && mem.adopt(&frame, cx.account) {
                    self.down = Some(frame);
                } else {
                    self.dropped += 1;
                    mem.free(frame);
                }
            }
            Input::PullDown(_) => {
                if let Some(frame) = self.down.take() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: Takes::Next,
                    gives: gives(self.down.is_some()),
                },
                above: Side {
                    takes: takes(self.down.is_none()),
                    gives: gives(self.up.is_some()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// The last byte of a frame that ends the machine it reaches.
pub const LAST: u8 = b'!';

/// An echo of frames: every frame it is given, it takes onto its own
/// account and sends back. After a frame that ends with [`LAST`] it
/// sends what it has and is finished.
#[derive(Default, Fork)]
pub struct Echo {
    #[fork]
    out: VecDeque<Buffer>,
    ending: bool,
    /// The frames it was given.
    pub seen: u64,
    /// The frames its account had no room for.
    pub refused: u64,
    /// How often it was stepped.
    pub steps: u64,
}

impl Machine for Echo {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        self.steps += 1;
        match input {
            Input::Below(Rise::Item(frame)) => {
                if mem.adopt(&frame, cx.account) {
                    self.seen += 1;
                    self.ending |= mem.bytes(&frame).last() == Some(&LAST);
                    self.out.push_back(frame);
                } else {
                    self.refused += 1;
                    mem.free(frame);
                }
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(frame) = self.out.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                done: self.ending && self.out.is_empty(),
                below: Side {
                    takes: takes(self.out.len() < CAP && !self.ending),
                    gives: gives(!self.out.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// A frame end that never takes.
#[derive(Default, Fork)]
pub struct Stall {
    /// The inputs from below it was given all the same.
    pub offered: u64,
}

impl Machine for Stall {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Input::Below(Rise::Item(frame)) = input {
            self.offered += 1;
            mem.free(frame);
        }
        Output::of(Next::IDLE)
    }
}

/// A source of frames, armed by a frame. A frame of key, count and delay
/// arms it: when that many nanoseconds have passed it has `count` frames
/// to send, each its key and the frame's number. It makes each frame
/// when it is pulled.
#[derive(Default, Fork)]
pub struct Burst {
    key: u8,
    at: Option<Time>,
    armed: u32,
    ready: u32,
    /// The frames it has made.
    pub made: u32,
}

impl Burst {
    /// The frames it still has to send.
    pub fn left(&self) -> u32 {
        self.ready
    }
}

impl Machine for Burst {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                if let [key, high, low, delay] = *mem.bytes(&frame) {
                    self.key = key;
                    self.armed = u32::from(u16::from_be_bytes([high, low]));
                    self.at = Some(Time(cx.now.0 + u64::from(delay)));
                }
                mem.free(frame);
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) if self.ready > 0 => {
                if let Ok(mut frame) = cx.alloc(mem, Size::Small) {
                    mem.append(&mut frame, &[self.key]);
                    mem.append(&mut frame, &self.made.to_be_bytes());
                    self.made += 1;
                    self.ready -= 1;
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        if self.at.is_some_and(|at| at <= cx.now) {
            self.ready += self.armed;
            self.at = None;
        }
        Output {
            gave,
            next: Next {
                at: self.at,
                below: Side {
                    takes: Takes::Next,
                    gives: gives(self.ready > 0),
                },
                ..Next::IDLE
            },
        }
    }
}

/// Frames passed along both ways, up to `room` of them kept each way.
#[derive(Fork)]
pub struct Pass {
    room: usize,
    #[fork]
    up: VecDeque<Buffer>,
    #[fork]
    down: VecDeque<Buffer>,
}

impl Pass {
    /// A `Pass` that keeps up to `room` frames each way.
    pub fn new(room: usize) -> Self {
        Pass {
            room,
            up: VecDeque::new(),
            down: VecDeque::new(),
        }
    }

    /// The frames it keeps on the way down.
    pub fn keeps(&self) -> usize {
        self.down.len()
    }
}

impl Machine for Pass {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = frames::Down;
    type ToAbove = frames::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => self.up.push_back(frame),
            Input::Above(frame) => self.down.push_back(frame),
            Input::PullUp(_) => {
                if let Some(frame) = self.up.pop_front() {
                    gave = Gave::Up(Rise::Item(frame));
                }
            }
            Input::PullDown(_) => {
                if let Some(frame) = self.down.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(self.up.len() < self.room),
                    gives: gives(!self.down.is_empty()),
                },
                above: Side {
                    takes: takes(self.down.len() < self.room),
                    gives: gives(!self.up.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// The second byte of a frame that asks a [`Hoard`] for a large buffer.
pub const KEEP: u8 = b'k';

/// An echo of frames that also keeps memory. A frame whose second byte is
/// [`KEEP`] makes it take a large buffer and keep it. When there is none
/// it waits in the allocator's line and takes frames meanwhile. A frame
/// that ends with [`LAST`] makes it give back every buffer it keeps.
#[derive(Default, Fork)]
pub struct Hoard {
    #[fork]
    out: VecDeque<Buffer>,
    #[fork]
    kept: Vec<Buffer>,
    /// The buffers it waits for.
    pub wants: u32,
    /// How often it was told to try again.
    pub retries: u32,
}

impl Hoard {
    /// The buffers it keeps.
    pub fn keeps(&self) -> usize {
        self.kept.len()
    }

    fn keep(&mut self, mem: &mut Mem, cx: &mut Cx) {
        while self.wants > 0 {
            let Ok(buffer) = cx.alloc(mem, Size::Large) else {
                return;
            };
            self.kept.push(buffer);
            self.wants -= 1;
        }
    }
}

impl Machine for Hoard {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => {
                let bytes = mem.bytes(&frame);
                let (keep, release) = (bytes.get(1) == Some(&KEEP), bytes.last() == Some(&LAST));
                mem.adopt(&frame, cx.account);
                self.out.push_back(frame);
                if release {
                    for buffer in self.kept.drain(..) {
                        mem.free(buffer);
                    }
                }
                if keep {
                    self.wants += 1;
                    self.keep(mem, cx);
                }
            }
            Input::Above(never) => match never {},
            Input::Retry => {
                self.retries = self.retries.saturating_add(1);
                self.keep(mem, cx);
            }
            Input::PullDown(_) => {
                if let Some(frame) = self.out.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                wait: self.wants > 0,
                below: Side {
                    takes: takes(self.out.len() < CAP),
                    gives: gives(!self.out.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// A node that talks to its siblings. A message is the key it is for,
/// then the keys it goes on to. The node keeps count of what reached it,
/// takes its own key off the front, and sends the rest on to the next
/// key, if there is one.
#[derive(Default, Fork)]
pub struct Node {
    #[fork]
    out: Option<Buffer>,
    /// True for a node that takes nothing.
    shut: bool,
    /// The messages that reached it.
    pub got: u32,
}

impl Node {
    /// A node that takes nothing.
    pub fn shut() -> Self {
        Node {
            shut: true,
            ..Node::default()
        }
    }
}

impl Machine for Node {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(mut message)) => {
                self.got += 1;
                mem.adopt(&message, cx.account);
                message.skip(1);
                if message.is_empty() {
                    mem.free(message);
                } else if let Some(old) = self.out.replace(message) {
                    mem.free(old);
                }
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(message) = self.out.take() {
                    gave = Gave::Down(message);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(!self.shut && self.out.is_none()),
                    gives: gives(self.out.is_some()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// What children of an `Each` talk to each other through: it sits under
/// the `Each`, takes the next message of any child, and gives it back up
/// for the key in its first byte. It keeps one message, on its own
/// account, and takes no
/// other until the child it is for has taken that one. A frame from
/// outside is a message like any other.
#[derive(Default, Fork)]
pub struct Switch {
    #[fork]
    held: Option<(u8, Buffer)>,
    told: bool,
    /// The messages it has passed on.
    pub passed: u32,
}

impl Switch {
    /// The key the message it keeps is for.
    pub fn holds(&self) -> Option<u8> {
        self.held.as_ref().map(|(key, _)| *key)
    }

    fn hold(&mut self, mem: &mut Mem, cx: &Cx, message: Buffer) {
        match (mem.bytes(&message).first().copied(), &self.held) {
            (Some(key), None) if mem.adopt(&message, cx.account) => {
                self.held = Some((key, message));
                self.told = false;
            }
            _ => mem.free(message),
        }
    }
}

impl Machine for Switch {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = Told<u8, Buffer>;
    type ToAbove = Told<u8, frames::Up<Note>>;
    type LowerKey = Never;
    type UpperKey = u8;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(message)) | Input::Above(Told::Item(_, message)) => {
                self.hold(mem, cx, message);
            }
            Input::PullUp(Takes::Nothing) => {
                if let (Some((key, _)), false) = (&self.held, self.told) {
                    self.told = true;
                    gave = Gave::Up(Told::Ready(*key));
                }
            }
            Input::PullUp(Takes::Key(key)) => {
                gave = Gave::Up(match self.held.take() {
                    Some((held, message)) if held == key => {
                        self.passed += 1;
                        Told::Item(key, Rise::Item(message))
                    }
                    other => {
                        self.held = other;
                        Told::Dry(key)
                    }
                });
            }
            _ => {}
        }
        let free = self.held.is_none();
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(free),
                    gives: Gives::Nothing,
                },
                above: Side {
                    takes: takes(free),
                    gives: match (&self.held, self.told) {
                        (Some(_), false) => Gives::Fact,
                        _ => Gives::Nothing,
                    },
                },
                ..Next::IDLE
            },
        }
    }
}

/// Frames to a stream and back, in the order the frames arrive. Each
/// frame is handed up as it is, and each buffer of the stream goes down
/// as one frame.
#[derive(Default, Fork)]
pub struct Carry {
    #[fork]
    up: VecDeque<Buffer>,
    #[fork]
    down: VecDeque<Buffer>,
}

impl Machine for Carry {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = stream::Down;
    type ToAbove = stream::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(frame)) => self.up.push_back(frame),
            Input::Above(Bytes::Data(data)) => self.down.push_back(data),
            Input::PullUp(_) => {
                if let Some(data) = self.up.pop_front() {
                    gave = Gave::Up(Rise::Item(Bytes::Data(data)));
                }
            }
            Input::PullDown(_) => {
                if let Some(frame) = self.down.pop_front() {
                    gave = Gave::Down(frame);
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(self.up.len() < CAP),
                    gives: gives(!self.down.is_empty()),
                },
                above: Side {
                    takes: takes(self.down.len() < CAP),
                    gives: gives(!self.up.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// An echo of a stream: every buffer it is handed, it hands back.
#[derive(Default, Fork)]
pub struct Mirror {
    #[fork]
    back: VecDeque<Buffer>,
    /// What its maker told it of the stream's first byte.
    pub first: Option<u8>,
    /// The facts it heard.
    pub facts: u32,
}

impl Mirror {
    /// A `Mirror` that starts with bytes it already owns.
    pub fn with(rest: Option<Buffer>) -> Self {
        Mirror {
            back: rest.into_iter().collect(),
            ..Mirror::default()
        }
    }

    /// A `Mirror` told the first byte of its stream.
    pub fn told(first: u8) -> Self {
        Mirror {
            first: Some(first),
            ..Mirror::default()
        }
    }
}

impl Machine for Mirror {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(Bytes::Data(data))) => self.back.push_back(data),
            Input::Below(Rise::Fact(_)) => self.facts += 1,
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(data) = self.back.pop_front() {
                    gave = Gave::Down(Bytes::Data(data));
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(self.back.len() < CAP),
                    gives: gives(!self.back.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

/// A stream end that gives every buffer back to the memory and counts
/// the bytes.
#[derive(Default, Fork)]
pub struct Sink {
    /// What its maker told it of the stream's first byte.
    pub first: Option<u8>,
    /// The bytes it was handed.
    pub bytes: usize,
    /// The facts it heard.
    pub facts: u32,
}

impl Sink {
    /// A `Sink` told the first byte of its stream.
    pub fn told(first: u8) -> Self {
        Sink {
            first: Some(first),
            ..Sink::default()
        }
    }
}

impl Machine for Sink {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        match input {
            Input::Below(Rise::Item(Bytes::Data(data))) => {
                self.bytes += data.len();
                mem.free(data);
            }
            Input::Below(Rise::Fact(_)) => self.facts += 1,
            Input::Above(never) => match never {},
            _ => {}
        }
        Output::of(Next {
            below: Side {
                takes: Takes::Next,
                gives: Gives::Nothing,
            },
            ..Next::IDLE
        })
    }
}

/// A stream passed along both ways, with one fact told first: the first
/// byte going up. This is the small machine that sits under an `Either`
/// that chooses by the first bytes. It keeps the buffers it was handed
/// until the machine above takes them.
#[derive(Default, Fork)]
pub struct Sniff {
    #[fork]
    up: VecDeque<Buffer>,
    #[fork]
    down: VecDeque<Buffer>,
    fact: Option<Note>,
    told: bool,
}

impl Sniff {
    /// The buffers it keeps for the machine above.
    pub fn keeps(&self) -> usize {
        self.up.len()
    }
}

impl Machine for Sniff {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = stream::Down;
    type ToAbove = stream::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(Bytes::Data(data))) => {
                if let (false, Some(first)) = (self.told, mem.bytes(&data).first()) {
                    self.told = true;
                    self.fact = Some(*first);
                }
                self.up.push_back(data);
            }
            Input::PullUp(pick) => {
                if let Some(fact) = self.fact.take() {
                    gave = Gave::Up(Rise::Fact(fact));
                } else if pick == Takes::Next
                    && let Some(data) = self.up.pop_front()
                {
                    gave = Gave::Up(Rise::Item(Bytes::Data(data)));
                }
            }
            Input::Above(Bytes::Data(data)) => self.down.push_back(data),
            Input::PullDown(_) => {
                if let Some(data) = self.down.pop_front() {
                    gave = Gave::Down(Bytes::Data(data));
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(self.up.len() < CAP),
                    gives: gives(!self.down.is_empty()),
                },
                above: Side {
                    takes: takes(self.down.len() < CAP),
                    gives: if self.fact.is_some() {
                        Gives::Fact
                    } else {
                        gives(!self.up.is_empty())
                    },
                },
                ..Next::IDLE
            },
        }
    }
}

/// Reads one line, up to and with its newline, and is then finished. It
/// cuts the buffer the newline is in after the newline, and owns the rest
/// of that buffer until whatever comes after it takes it.
#[derive(Default, Fork)]
pub struct Greeter {
    /// The line so far.
    pub line: Vec<u8>,
    #[fork]
    rest: Option<Buffer>,
    finished: bool,
}

impl Greeter {
    /// The bytes it was handed after the end of its line.
    pub fn rest(self) -> Option<Buffer> {
        self.rest
    }
}

impl Machine for Greeter {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        match input {
            Input::Below(Rise::Item(Bytes::Data(mut data))) if !self.finished => {
                let end = mem.bytes(&data).iter().position(|&byte| byte == b'\n');
                if let Some(end) = end {
                    self.finished = true;
                    match mem.split(&mut data, end + 1) {
                        Some(rest) if rest.is_empty() => mem.free(rest),
                        rest => self.rest = rest,
                    }
                }
                self.line.extend_from_slice(mem.bytes(&data));
                mem.free(data);
            }
            Input::Above(never) => match never {},
            _ => {}
        }
        Output::of(Next {
            done: self.finished,
            below: Side {
                takes: takes(!self.finished),
                gives: Gives::Nothing,
            },
            ..Next::IDLE
        })
    }
}
