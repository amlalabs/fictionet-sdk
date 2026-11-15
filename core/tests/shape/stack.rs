//! The machines that change the kind of a side. Each names the kind it
//! needs below and the kind it gives above, so they stack in more than one
//! order.
//!
//! | Machine | Needs below | Gives above |
//! |---|---|---|
//! | `Wire` | Frames | Datagrams |
//! | `Reorder` | Datagrams | Stream |
//! | `Tunnel` | Stream | Datagrams |
//! | `Framer` | Stream | Messages |
//! | `Reply` | Messages | nothing |

use std::collections::VecDeque;

use fictionet_core::{
    Backing, Buffer, Bytes, Cx, Datagram, Fork, Gave, Gives, In, Input, Machine, Mem, Never, Next,
    NextOf, Out, Output, Rise, Side, Size, Takes, View, datagrams, frames, messages, stream,
};

/// How many things a machine keeps before it says it takes nothing.
pub const CAP: usize = 8;
/// The room a machine leaves in front of a buffer it makes, for the
/// headers of the machines below.
pub const FRONT: usize = 8;

/// The facts of these worlds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Note {
    /// The first byte of a stream.
    First(u8),
}

fn gives(has: bool) -> Gives {
    if has { Gives::Item } else { Gives::Nothing }
}

fn takes<K>(does: bool) -> Takes<K> {
    if does { Takes::Next } else { Takes::Nothing }
}

/// Frames to datagrams and back. A frame is one address byte and the
/// datagram. It keeps one datagram for the machine above, and gives a
/// frame that arrives while that one is not yet pulled back to the memory.
#[derive(Default, Fork)]
pub struct Wire {
    #[fork]
    up: Option<Datagram<u8>>,
    #[fork]
    down: VecDeque<Buffer>,
    /// Frames and datagrams given back to the memory.
    pub dropped: u64,
}

impl Machine for Wire {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = datagrams::Down<u8>;
    type ToAbove = datagrams::Up<u8, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(mut frame)) => match mem.bytes(&frame).first().copied() {
                Some(addr) if self.up.is_none() => {
                    frame.skip(1);
                    self.up = Some(Datagram { addr, data: frame });
                }
                _ => {
                    self.dropped += 1;
                    mem.free(frame);
                }
            },
            Input::Above(mut datagram) => {
                if mem.prepend(&mut datagram.data, &[datagram.addr]) {
                    self.down.push_back(datagram.data);
                } else {
                    self.dropped += 1;
                    mem.free(datagram.data);
                }
            }
            Input::PullUp(_) => {
                if let Some(datagram) = self.up.take() {
                    gave = Gave::Up(Rise::Item(datagram));
                }
            }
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
                    takes: takes(self.down.len() < CAP),
                    gives: gives(self.up.is_some()),
                },
                ..Next::IDLE
            },
        )
    }
}

/// Datagrams to a stream and back. Going up, each datagram is a number and
/// some bytes: it puts them back in order and gives each byte once,
/// whatever order the datagrams came in and however often. Going down, it
/// cuts the stream into numbered datagrams.
#[derive(Default, Fork)]
pub struct Reorder {
    want: u32,
    #[fork]
    early: VecDeque<(u32, Buffer)>,
    #[fork]
    ready: VecDeque<Buffer>,
    sent: u32,
    #[fork]
    out: VecDeque<Datagram<u8>>,
    peer: u8,
    #[fork]
    spare: Option<Buffer>,
    need: Option<Size>,
    /// Datagrams it had seen before.
    pub repeats: u64,
    /// Datagrams it had no room for or could not read.
    pub dropped: u64,
}

impl Reorder {
    /// The buffers in order and not yet used by the machine above.
    pub fn ready(&self) -> usize {
        self.ready.len()
    }

    fn accept<B: Backing>(&mut self, mem: &mut Mem<B>, mut data: Buffer) {
        data.skip(4);
        self.want = self.want.wrapping_add(1);
        if data.is_empty() {
            mem.free(data);
        } else {
            self.ready.push_back(data);
        }
    }

    fn next(&self) -> NextOf<Self> {
        Next {
            below: Side {
                takes: takes(self.ready.len() < CAP),
                gives: gives(!self.out.is_empty()),
            },
            above: Side {
                takes: takes(self.out.len() < CAP && self.need.is_none()),
                gives: gives(!self.ready.is_empty()),
            },
            ..Next::IDLE
        }
    }
}

impl Machine for Reorder {
    type FromBelow = datagrams::Up<u8, Note>;
    type ToBelow = datagrams::Down<u8>;
    type FromAbove = stream::Down;
    type ToAbove = stream::Up<Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(Datagram { addr, data })) => {
                self.peer = addr;
                let number = mem
                    .bytes(&data)
                    .first_chunk::<4>()
                    .map(|bytes| u32::from_be_bytes(*bytes));
                match number {
                    Some(number) if number == self.want => {
                        self.accept(mem, data);
                        while self
                            .early
                            .front()
                            .is_some_and(|(early, _)| *early == self.want)
                        {
                            if let Some((_, data)) = self.early.pop_front() {
                                self.accept(mem, data);
                            }
                        }
                    }
                    Some(number)
                        if number < self.want
                            || self.early.iter().any(|(early, _)| *early == number) =>
                    {
                        self.repeats += 1;
                        mem.free(data);
                    }
                    Some(number) if self.early.len() < CAP => {
                        let at = self.early.partition_point(|(early, _)| *early < number);
                        self.early.insert(at, (number, data));
                    }
                    _ => {
                        self.dropped += 1;
                        mem.free(data);
                    }
                }
            }
            Input::PullUp(_) => {
                if let Some(front) = self.ready.front() {
                    gave = Gave::Up(Rise::Item(Bytes::Lent(front.view())));
                }
            }
            Input::UsedAbove(count) => {
                if let Some(front) = self.ready.front_mut() {
                    front.skip(count);
                    if front.is_empty()
                        && let Some(done) = self.ready.pop_front()
                    {
                        mem.free(done);
                    }
                }
            }
            Input::Above(Bytes::Lent(view)) => {
                let size = Size::fitting(FRONT + 4 + view.len()).unwrap_or(Size::Large);
                match self.spare.take().or_else(|| cx.alloc(mem, size)) {
                    Some(mut data) => {
                        mem.leave_front(&mut data, FRONT);
                        mem.append(&mut data, &self.sent.to_be_bytes());
                        used = mem.append_view(&mut data, view);
                        self.sent = self.sent.wrapping_add(1);
                        self.out.push_back(Datagram {
                            addr: self.peer,
                            data,
                        });
                    }
                    None => self.need = Some(size),
                }
            }
            Input::Retry => {
                if let Some(size) = self.need.take() {
                    self.spare = cx.alloc(mem, size);
                    if self.spare.is_none() {
                        self.need = Some(size);
                    }
                }
            }
            Input::PullDown(_) => {
                if let Some(datagram) = self.out.pop_front() {
                    gave = Gave::Down(datagram);
                }
            }
            _ => {}
        }
        Output {
            gave,
            used,
            next: self.next(),
        }
    }
}

/// The work `Framer` and `Tunnel` share: a stream of things that each
/// start with a header of `H` bytes whose first two are the length of what
/// follows. Going up it reads them out of whatever pieces the stream is
/// lent in. Going down it writes the header into the room in front of the
/// buffer and lends the whole.
#[derive(Fork)]
pub struct Lengths<const H: usize> {
    head: [u8; H],
    have: usize,
    #[fork]
    body: Option<Buffer>,
    need: Option<Size>,
    #[fork]
    ready: VecDeque<(u8, Buffer)>,
    #[fork]
    down: VecDeque<Buffer>,
    broken: bool,
}

impl<const H: usize> Default for Lengths<H> {
    fn default() -> Self {
        Lengths {
            head: [0; H],
            have: 0,
            body: None,
            need: None,
            ready: VecDeque::new(),
            down: VecDeque::new(),
            broken: false,
        }
    }
}

impl<const H: usize> Lengths<H> {
    fn body<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, size: Size) {
        match cx.alloc(mem, size) {
            Some(mut body) => {
                mem.leave_front(&mut body, FRONT);
                self.body = Some(body);
                self.need = None;
            }
            None => self.need = Some(size),
        }
    }

    /// Reads as much of the lent bytes as it has room for. Returns how
    /// many it used.
    fn feed<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, mut view: View) -> usize {
        let mut used = 0;
        while !self.broken && self.need.is_none() && self.ready.len() < CAP {
            if self.have < H {
                let lent = mem.look(view);
                let count = lent.len().min(H - self.have);
                let (Some(to), Some(from)) = (
                    self.head.get_mut(self.have..self.have + count),
                    lent.get(..count),
                ) else {
                    break;
                };
                to.copy_from_slice(from);
                self.have += count;
                used += count;
                view = view.skip(count);
                if self.have < H {
                    break;
                }
            }
            let Some(length) = self.head.first_chunk::<2>() else {
                break;
            };
            let length = usize::from(u16::from_be_bytes(*length));
            if self.body.is_none() {
                match Size::fitting(FRONT + length) {
                    Some(size) => self.body(mem, cx, size),
                    None => self.broken = true,
                }
            }
            let Some(body) = self.body.as_mut() else {
                break;
            };
            let count = mem.append_view(body, view.first(length.saturating_sub(body.len())));
            used += count;
            view = view.skip(count);
            if body.len() < length {
                break;
            }
            if let Some(body) = self.body.take() {
                let last = self.head.last().copied().unwrap_or(0);
                self.ready.push_back((last, body));
            }
            self.have = 0;
        }
        used
    }

    fn retry<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx) {
        if let Some(size) = self.need {
            self.body(mem, cx, size);
        }
    }

    fn send<B: Backing>(&mut self, mem: &mut Mem<B>, mut buffer: Buffer, header: [u8; H]) {
        if mem.prepend(&mut buffer, &header) {
            self.down.push_back(buffer);
        } else {
            mem.free(buffer);
        }
    }

    fn lend(&self) -> Option<Bytes> {
        self.down.front().map(|front| Bytes::Lent(front.view()))
    }

    fn lent<B: Backing>(&mut self, mem: &mut Mem<B>, count: usize) {
        if let Some(front) = self.down.front_mut() {
            front.skip(count);
            if front.is_empty()
                && let Some(done) = self.down.pop_front()
            {
                mem.free(done);
            }
        }
    }

    fn below(&self) -> Side<Never> {
        Side {
            takes: takes(!self.broken && self.need.is_none() && self.ready.len() < CAP),
            gives: gives(!self.down.is_empty()),
        }
    }

    fn above(&self) -> Side<Never> {
        Side {
            takes: takes(self.down.len() < CAP),
            gives: gives(!self.ready.is_empty()),
        }
    }
}

/// A length-prefixed framer: a stream to whole messages and back. A
/// message on the stream is two bytes of length and then its bytes.
#[derive(Default, Fork)]
pub struct Framer {
    #[fork]
    lengths: Lengths<2>,
}

impl Machine for Framer {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = messages::Down<Buffer>;
    type ToAbove = messages::Up<Buffer, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(Bytes::Lent(view))) => used = self.lengths.feed(mem, cx, view),
            Input::Retry => self.lengths.retry(mem, cx),
            Input::PullUp(_) => {
                if let Some((_, message)) = self.lengths.ready.pop_front() {
                    gave = Gave::Up(Rise::Item(message));
                }
            }
            Input::Above(message) => {
                let length = u16::try_from(message.len()).unwrap_or(u16::MAX);
                self.lengths.send(mem, message, length.to_be_bytes());
            }
            Input::PullDown(_) => {
                if let Some(bytes) = self.lengths.lend() {
                    gave = Gave::Down(bytes);
                }
            }
            Input::UsedBelow(count) => self.lengths.lent(mem, count),
            _ => {}
        }
        Output {
            gave,
            used,
            next: Next {
                below: self.lengths.below(),
                above: self.lengths.above(),
                ..Next::IDLE
            },
        }
    }
}

/// A length-prefixed tunnel: a stream to datagrams and back. A datagram on
/// the stream is two bytes of length, one address byte, and its bytes.
#[derive(Default, Fork)]
pub struct Tunnel {
    #[fork]
    lengths: Lengths<3>,
}

impl Machine for Tunnel {
    type FromBelow = stream::Up<Note>;
    type ToBelow = stream::Down;
    type FromAbove = datagrams::Down<u8>;
    type ToAbove = datagrams::Up<u8, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, mem: &mut Mem<B>, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(Rise::Item(Bytes::Lent(view))) => used = self.lengths.feed(mem, cx, view),
            Input::Retry => self.lengths.retry(mem, cx),
            Input::PullUp(_) => {
                if let Some((addr, data)) = self.lengths.ready.pop_front() {
                    gave = Gave::Up(Rise::Item(Datagram { addr, data }));
                }
            }
            Input::Above(datagram) => {
                let [high, low] = u16::try_from(datagram.data.len())
                    .unwrap_or(u16::MAX)
                    .to_be_bytes();
                self.lengths
                    .send(mem, datagram.data, [high, low, datagram.addr]);
            }
            Input::PullDown(_) => {
                if let Some(bytes) = self.lengths.lend() {
                    gave = Gave::Down(bytes);
                }
            }
            Input::UsedBelow(count) => self.lengths.lent(mem, count),
            _ => {}
        }
        Output {
            gave,
            used,
            next: Next {
                below: self.lengths.below(),
                above: self.lengths.above(),
                ..Next::IDLE
            },
        }
    }
}

/// An echo of whole messages: every message it is given, it sends back.
#[derive(Default, Fork)]
pub struct Reply {
    #[fork]
    out: VecDeque<Buffer>,
    /// The messages it was given.
    pub seen: u64,
}

impl Machine for Reply {
    type FromBelow = messages::Up<Buffer, Note>;
    type ToBelow = messages::Down<Buffer>;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, _mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(message)) => {
                self.seen += 1;
                self.out.push_back(message);
            }
            Input::Above(never) => match never {},
            Input::PullDown(_) => {
                if let Some(message) = self.out.pop_front() {
                    gave = Gave::Down(message);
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
