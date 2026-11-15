//! The small machines the scenarios are built from.

use std::collections::VecDeque;

use fictionet_core::{
    Buffer, Bytes, Cx, Fork, Gave, Gives, In, Input, Machine, Mem, Never, Next, Out, Output, Rise,
    Side, Takes, frames, messages, stream,
};

use crate::stack::{CAP, Note, gives, takes};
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
