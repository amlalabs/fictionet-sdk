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
//!
//! Every one of them hands on the buffer it was handed. A header is taken
//! off by trimming the buffer and put on by writing into the room in
//! front of it. The one copy is in `Lengths`, for a body that arrives in
//! more than one buffer of the stream.

use core::convert::Infallible;

use std::collections::VecDeque;

use fictionet_core::{
    Buffer, Bytes, Cx, Fork, Gave, Gives, In, Input, Machine, Mem, Next, NextOf, Out, Output,
    Packet, Rise, Side, Size, Takes,
};

/// How many things a machine keeps before it says it takes nothing.
pub const CAP: usize = 8;
/// The room a machine leaves in front of a buffer it makes, for the
/// headers of the machines below.
pub const FRONT: usize = 16;

/// The facts of these worlds: the first byte of a stream.
pub type Note = u8;

pub fn gives(has: bool) -> Gives {
    if has { Gives::Item } else { Gives::Nothing }
}

pub fn takes<K>(does: bool) -> Takes<K> {
    if does { Takes::Next } else { Takes::Nothing }
}

/// Frames to datagrams and back. A frame is one address byte and the
/// datagram. It keeps one datagram for the machine above, and gives a
/// frame that arrives while that one is not yet pulled back to the memory.
#[derive(Default, Fork)]
pub struct Wire {
    #[fork]
    up: Option<Packet<u8>>,
    #[fork]
    down: VecDeque<Buffer>,
    /// Frames and datagrams given back to the memory.
    pub dropped: u64,
}

impl Machine for Wire {
    type FromBelow = Rise<Buffer, Note>;
    type ToBelow = Buffer;
    type FromAbove = Packet<u8>;
    type ToAbove = Rise<Packet<u8>, Note>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(mut frame)) => match mem.bytes(&frame).first().copied() {
                Some(addr) if self.up.is_none() => {
                    frame.skip(1);
                    let mut packet = Packet::new(addr);
                    match packet.push_back(mem, frame) {
                        Ok(()) => self.up = Some(packet),
                        Err(frame) => {
                            self.dropped = self.dropped.saturating_add(1);
                            mem.free(frame);
                        }
                    }
                }
                _ => {
                    self.dropped += 1;
                    mem.free(frame);
                }
            },
            Input::Above(mut datagram) => {
                let frame = if datagram.count() == 1 {
                    datagram.pop_front().and_then(|mut frame| {
                        if mem.prepend(&mut frame, &[datagram.meta]) {
                            Some(frame)
                        } else {
                            mem.free(frame);
                            None
                        }
                    })
                } else {
                    datagram
                        .len()
                        .checked_add(1)
                        .and_then(Size::fitting)
                        .and_then(|size| mem.grant(_cx.account, size))
                        .map(|mut frame| {
                            mem.append(&mut frame, &[datagram.meta]);
                            for part in datagram.parts() {
                                let mut chunk = [0; 64];
                                let mut offset = 0usize;
                                while let Some(bytes) = mem.bytes(part).get(offset..) {
                                    let count = bytes.len().min(chunk.len());
                                    if count == 0 {
                                        break;
                                    }
                                    if let (Some(to), Some(from)) =
                                        (chunk.get_mut(..count), bytes.get(..count))
                                    {
                                        to.copy_from_slice(from);
                                    }
                                    if let Some(bytes) = chunk.get(..count) {
                                        mem.append(&mut frame, bytes);
                                    }
                                    offset = offset.saturating_add(count);
                                }
                            }
                            frame
                        })
                };
                datagram.free(mem);
                if let Some(frame) = frame {
                    self.down.push_back(frame);
                } else {
                    self.dropped = self.dropped.saturating_add(1);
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
        Output {
            gave,
            next: Next {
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
        }
    }
}

/// Datagrams to a stream and back. Going up, each datagram is a number and
/// some bytes: it puts them back in order and hands each buffer on once,
/// whatever order the datagrams came in and however often. Going down, it
/// numbers each buffer of the stream and sends it as one datagram.
#[derive(Default, Fork)]
pub struct Reorder {
    want: u32,
    #[fork]
    early: VecDeque<(u32, Packet<u8>)>,
    #[fork]
    ready: VecDeque<Buffer>,
    sent: u32,
    #[fork]
    out: VecDeque<Packet<u8>>,
    peer: u8,
    /// Datagrams it had seen before.
    pub repeats: u64,
    /// Datagrams it had no room for or could not read, and stream buffers
    /// with no room in front for a number.
    pub dropped: u64,
}

impl Reorder {
    fn accept(&mut self, mem: &mut Mem, mut packet: Packet<u8>) {
        let mut header = 4usize;
        self.want = self.want.wrapping_add(1);
        while let Some(mut data) = packet.pop_front() {
            let used = header.min(data.len());
            data.skip(used);
            header = header.saturating_sub(used);
            if data.is_empty() {
                mem.free(data);
            } else {
                self.ready.push_back(data);
            }
        }
        packet.free(mem);
    }

    fn next(&self) -> NextOf<Self> {
        Next {
            below: Side {
                takes: takes(self.ready.len() < CAP),
                gives: gives(!self.out.is_empty()),
            },
            above: Side {
                takes: takes(self.out.len() < CAP),
                gives: gives(!self.ready.is_empty()),
            },
            ..Next::IDLE
        }
    }
}

impl Machine for Reorder {
    type FromBelow = Rise<Packet<u8>, Note>;
    type ToBelow = Packet<u8>;
    type FromAbove = Bytes;
    type ToAbove = Rise<Bytes, Note>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(packet)) => {
                self.peer = packet.meta;
                let number = {
                    let mut bytes = packet
                        .parts()
                        .flat_map(|part| mem.bytes(part).iter().copied());
                    bytes
                        .next()
                        .zip(bytes.next())
                        .zip(bytes.next())
                        .zip(bytes.next())
                        .map(|(((a, b), c), d)| u32::from_be_bytes([a, b, c, d]))
                };
                match number {
                    Some(number) if number == self.want => {
                        self.accept(mem, packet);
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
                        packet.free(mem);
                    }
                    Some(number) if self.early.len() < CAP => {
                        let at = self.early.partition_point(|(early, _)| *early < number);
                        self.early.insert(at, (number, packet));
                    }
                    _ => {
                        self.dropped += 1;
                        packet.free(mem);
                    }
                }
            }
            Input::PullUp(_) => {
                if let Some(data) = self.ready.pop_front() {
                    gave = Gave::Up(Rise::Item(Bytes::Data(data)));
                }
            }
            Input::Above(Bytes::Data(mut data)) => {
                if mem.prepend(&mut data, &self.sent.to_be_bytes()) {
                    self.sent = self.sent.wrapping_add(1);
                    let mut packet = Packet::new(self.peer);
                    match packet.push_back(mem, data) {
                        Ok(()) => self.out.push_back(packet),
                        Err(data) => {
                            self.dropped = self.dropped.saturating_add(1);
                            mem.free(data);
                        }
                    }
                } else {
                    self.dropped += 1;
                    mem.free(data);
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
            next: self.next(),
        }
    }
}

/// Moves up to `most` bytes from the front of `from` to the back of `to`.
/// Returns how many it moved.
fn pour(mem: &mut Mem, to: &mut Buffer, from: &mut Buffer, most: usize) -> usize {
    let mut moved = 0;
    while moved < most {
        let mut chunk = [0u8; 64];
        let bytes = mem.bytes(from);
        let count = bytes.len().min(most - moved).min(chunk.len());
        chunk[..count].copy_from_slice(&bytes[..count]);
        let wrote = mem.append(to, &chunk[..count]);
        from.skip(wrote);
        moved += wrote;
        if wrote == 0 {
            break;
        }
    }
    moved
}

/// The work `Framer` and `Tunnel` share: a stream of things that each
/// start with a header of `H` bytes whose first two are the length of what
/// follows.
///
/// Going up it owns the stream buffer it was handed until it has read all
/// of it, and takes no other meanwhile. A body that lies whole in that
/// buffer is cut out of it and handed on, with no copy. A body that
/// arrives in more than one buffer is joined in a buffer of its own: a
/// message is handed up as one buffer, so those bytes are copied once.
///
/// Going down it writes the header into the room in front of the buffer
/// and hands the buffer on.
#[derive(Fork)]
pub struct Lengths<const H: usize> {
    head: [u8; H],
    have: usize,
    /// What it was handed and has not read yet.
    #[fork]
    rest: Option<Buffer>,
    /// A body that is being joined.
    #[fork]
    body: Option<Buffer>,
    need: Option<Size>,
    #[fork]
    ready: VecDeque<(u8, Buffer)>,
    #[fork]
    down: VecDeque<Buffer>,
    broken: bool,
    /// The bodies it had to join.
    pub joined: u64,
}

impl<const H: usize> Default for Lengths<H> {
    fn default() -> Self {
        Lengths {
            head: [0; H],
            have: 0,
            rest: None,
            body: None,
            need: None,
            ready: VecDeque::new(),
            down: VecDeque::new(),
            broken: false,
            joined: 0,
        }
    }
}

impl<const H: usize> Lengths<H> {
    fn done(&mut self, body: Buffer) {
        self.ready.push_back((self.head[H - 1], body));
        self.have = 0;
    }

    /// Reads on in the buffer it owns, as far as it has room.
    fn read(&mut self, mem: &mut Mem, cx: &mut Cx) {
        while !self.broken && self.need.is_none() && self.ready.len() < CAP {
            let Some(mut data) = self.rest.take() else {
                return;
            };
            if self.have < H {
                if data.is_empty() {
                    mem.free(data);
                    return;
                }
                let bytes = mem.bytes(&data);
                let count = bytes.len().min(H - self.have);
                self.head[self.have..self.have + count].copy_from_slice(&bytes[..count]);
                self.have += count;
                data.skip(count);
                self.rest = Some(data);
                continue;
            }
            let length = usize::from(u16::from_be_bytes([self.head[0], self.head[1]]));
            if self.body.is_none() && data.len() >= length {
                self.rest = if data.len() > length {
                    let Some(rest) = mem.split(&mut data, length) else {
                        self.broken = true;
                        mem.free(data);
                        return;
                    };
                    Some(rest)
                } else {
                    None
                };
                self.done(data);
                continue;
            }
            if self.body.is_none() {
                let Some(size) = Size::fitting(FRONT + length) else {
                    self.broken = true;
                    mem.free(data);
                    return;
                };
                self.rest = Some(data);
                self.join(mem, cx, size);
                continue;
            }
            if data.is_empty() {
                mem.free(data);
                return;
            }
            if let Some(mut body) = self.body.take() {
                let missing = length - body.len();
                pour(mem, &mut body, &mut data, missing);
                if body.len() == length {
                    self.done(body);
                } else {
                    self.body = Some(body);
                }
            }
            self.rest = Some(data);
        }
    }

    /// Takes the buffer a body is joined in, or waits for it.
    fn join(&mut self, mem: &mut Mem, cx: &mut Cx, size: Size) {
        match cx.alloc(mem, size) {
            Ok(mut body) => {
                mem.leave_front(&mut body, FRONT);
                self.body = Some(body);
                self.need = None;
                self.joined += 1;
            }
            Err(_) => self.need = Some(size),
        }
    }

    fn feed(&mut self, mem: &mut Mem, cx: &mut Cx, data: Buffer) {
        match self.rest {
            Some(_) => mem.free(data),
            None => self.rest = Some(data),
        }
        self.read(mem, cx);
    }

    fn retry(&mut self, mem: &mut Mem, cx: &mut Cx) {
        if let Some(size) = self.need {
            self.join(mem, cx, size);
            self.read(mem, cx);
        }
    }

    fn pop(&mut self, mem: &mut Mem, cx: &mut Cx) -> Option<(u8, Buffer)> {
        let first = self.ready.pop_front();
        self.read(mem, cx);
        first
    }

    fn send(&mut self, mem: &mut Mem, mut buffer: Buffer, header: [u8; H]) {
        if mem.prepend(&mut buffer, &header) {
            self.down.push_back(buffer);
        } else {
            mem.free(buffer);
        }
    }

    fn below(&self) -> Side<Infallible> {
        Side {
            takes: takes(
                !self.broken
                    && self.need.is_none()
                    && self.rest.is_none()
                    && self.ready.len() < CAP,
            ),
            gives: gives(!self.down.is_empty()),
        }
    }

    fn above(&self) -> Side<Infallible> {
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
    pub lengths: Lengths<2>,
}

impl Machine for Framer {
    type FromBelow = Rise<Bytes, Note>;
    type ToBelow = Bytes;
    type FromAbove = Buffer;
    type ToAbove = Rise<Buffer, Note>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(Bytes::Data(data))) => self.lengths.feed(mem, cx, data),
            Input::Retry => self.lengths.retry(mem, cx),
            Input::PullUp(_) => {
                if let Some((_, message)) = self.lengths.pop(mem, cx) {
                    gave = Gave::Up(Rise::Item(message));
                }
            }
            Input::Above(message) => {
                let length = u16::try_from(message.len()).unwrap_or(u16::MAX);
                self.lengths.send(mem, message, length.to_be_bytes());
            }
            Input::PullDown(_) => {
                if let Some(data) = self.lengths.down.pop_front() {
                    gave = Gave::Down(Bytes::Data(data));
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                wait: self.lengths.need.is_some(),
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
    pub lengths: Lengths<3>,
}

impl Machine for Tunnel {
    type FromBelow = Rise<Bytes, Note>;
    type ToBelow = Bytes;
    type FromAbove = Packet<u8>;
    type ToAbove = Rise<Packet<u8>, Note>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, mem: &mut Mem, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Below(Rise::Item(Bytes::Data(data))) => self.lengths.feed(mem, cx, data),
            Input::Retry => self.lengths.retry(mem, cx),
            Input::PullUp(_) => {
                if let Some((addr, data)) = self.lengths.pop(mem, cx) {
                    let mut packet = Packet::new(addr);
                    match packet.push_back(mem, data) {
                        Ok(()) => gave = Gave::Up(Rise::Item(packet)),
                        Err(data) => mem.free(data),
                    }
                }
            }
            Input::Above(mut packet) => {
                if let Ok(length) = u16::try_from(packet.len()) {
                    let [high, low] = length.to_be_bytes();
                    if let Some(mut data) = packet.pop_front() {
                        if mem.prepend(&mut data, &[high, low, packet.meta]) {
                            self.lengths.down.push_back(data);
                            while let Some(data) = packet.pop_front() {
                                self.lengths.down.push_back(data);
                            }
                        } else {
                            mem.free(data);
                        }
                    }
                }
                packet.free(mem);
            }
            Input::PullDown(_) => {
                if let Some(data) = self.lengths.down.pop_front() {
                    gave = Gave::Down(Bytes::Data(data));
                }
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                wait: self.lengths.need.is_some(),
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
    type FromBelow = Rise<Buffer, Note>;
    type ToBelow = Buffer;
    type FromAbove = Infallible;
    type ToAbove = Rise<Infallible, Note>;
    type LowerKey = Infallible;
    type UpperKey = Infallible;
    type Fact = Note;

    fn step(&mut self, _mem: &mut Mem, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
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
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: takes(self.out.len() < CAP),
                    gives: gives(!self.out.is_empty()),
                },
                ..Next::IDLE
            },
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn addressed_payloads_keep_all_parts_across_every_boundary() -> Result<(), &'static str> {
        use super::*;
        let payload: Vec<u8> = (0..64).collect();
        let numbered: Vec<u8> = 0u32
            .to_be_bytes()
            .into_iter()
            .chain(payload.iter().copied())
            .collect();
        for cut in 0..=numbered.len() {
            let mut mem = Mem::heap(4096);
            let mut cx = Cx {
                now: fictionet_core::Time(0),
                account: mem.root(),
            };
            let mut packet = Packet::new(7u8);
            for bytes in [numbered.get(..cut), numbered.get(cut..)] {
                let bytes = bytes.ok_or("invalid cut")?;
                let mut buffer = mem.grant(cx.account, Size::Small).ok_or("missing buffer")?;
                if mem.append(&mut buffer, bytes) != bytes.len() {
                    return Err("short write");
                }
                packet
                    .push_back(&mut mem, buffer)
                    .map_err(|_| "missing chain storage")?;
            }
            let mut reorder = Reorder::default();
            let mut next = reorder
                .step(&mut mem, &mut cx, Input::Below(Rise::Item(packet)))
                .next;
            let mut received = Vec::new();
            while next.above.gives != Gives::Nothing {
                let output = reorder.step(&mut mem, &mut cx, Input::PullUp(Takes::Next));
                next = output.next;
                let Gave::Up(Rise::Item(Bytes::Data(buffer))) = output.gave else {
                    return Err("missing stream bytes");
                };
                received.extend_from_slice(mem.bytes(&buffer));
                mem.free(buffer);
            }
            assert!(received.iter().eq(payload.iter()));
            assert!(mem.used(cx.account) == 0 && mem.audit().is_ok());
        }
        Ok(())
    }

    #[test]
    fn a_frame_preserves_an_addressed_packets_whole_chain() -> Result<(), &'static str> {
        use super::*;
        let payload: Vec<u8> = (0..64).collect();
        for cut in 0..=payload.len() {
            let mut mem = Mem::heap(4096);
            let mut cx = Cx {
                now: fictionet_core::Time(0),
                account: mem.root(),
            };
            let address = 7u8;
            let mut packet = Packet::new(address);
            for bytes in [payload.get(..cut), payload.get(cut..)] {
                let bytes = bytes.ok_or("invalid cut")?;
                let mut buffer = mem.grant(cx.account, Size::Small).ok_or("missing buffer")?;
                if mem.append(&mut buffer, bytes) != bytes.len() {
                    return Err("short write");
                }
                packet
                    .push_back(&mut mem, buffer)
                    .map_err(|_| "missing chain storage")?;
            }
            let mut wire = Wire::default();
            wire.step(&mut mem, &mut cx, Input::Above(packet));
            let output = wire.step(&mut mem, &mut cx, Input::PullDown(Takes::Next));
            let Gave::Down(frame) = output.gave else {
                return Err("missing frame");
            };
            let (peer, bytes) = mem.bytes(&frame).split_first().ok_or("missing address")?;
            assert!(*peer == address && bytes.iter().eq(payload.iter()));
            mem.free(frame);
            assert!(mem.used(cx.account) == 0 && mem.audit().is_ok());
        }
        Ok(())
    }
}
