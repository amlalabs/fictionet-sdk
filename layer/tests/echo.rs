//! The pattern, whole: two small layers chained into a stack, and a proc
//! of a plain world that owns the stack and runs it.
//!
//! - [`Framer`] turns a byte stream into length-prefixed frames, and back.
//! - [`Echo`] is the top: it sends every frame it gets back down.
//! - [`Server`] is the proc. It owns its [`Blocks`], its stack in a
//!   [`Driver`], and the end of the link its bytes cross. Nothing else in
//!   the world holds any part of the connection.
//!
//! A protocol lane copies this shape: write the layer, name the stack type
//! as a [`Chain`], and let the connection's proc run it.

use std::collections::VecDeque;
use std::task::Poll;

use fictionet_layer::{
    Admit, Blocks, ByteStream, Chain, Driver, Env, Layer, MessageCommand, MessageEvent, Messages,
    Never, Piece, StreamCommand, StreamEvent, Top,
};
use fictionet_world::Packet;
use fictionet_world::time::{Duration, ms};
use fictionet_world::world::{self, BudgetId, Charge, Closed, LinkEnd, Step, TURN, World, lab};

/// Frames over a byte stream: a two-byte length, most significant byte
/// first, then that many bytes.
#[derive(Default)]
struct Framer {
    /// Bytes from below not yet read, and how far into them it has read.
    input: Option<(Piece, usize)>,
    /// The length bytes of the frame being read, and how many it has.
    header: ([u8; 2], usize),
    /// The frame being filled, and how much of it is filled.
    frame: Option<(Piece, usize)>,
    /// Whole frames, and the end, for the layer above.
    up: VecDeque<MessageEvent<Piece>>,
    /// Bytes for the stream below.
    down: VecDeque<StreamCommand>,
    /// How often a take was refused, for the test that parks it.
    refused: u32,
}

impl Framer {
    /// Reads what it can of its input into frames. Stops where a block is
    /// refused, keeping the input from there, and says whether it read
    /// anything.
    fn read(&mut self, env: &mut Env<'_>) -> bool {
        let Some((input, mut at)) = self.input.take() else {
            return false;
        };
        let start = at;
        while at < input.len() {
            let (frame, filled) = match &mut self.frame {
                Some(frame) => frame,
                None => {
                    if self.header.1 < 2 {
                        self.header.0[self.header.1] = env.bytes(&input)[at];
                        self.header.1 += 1;
                        at += 1;
                        continue;
                    }
                    let len = usize::from(u16::from_be_bytes(self.header.0));
                    match env.take(len) {
                        Ok(frame) => self.frame.insert((frame, 0)),
                        Err(_) => {
                            self.refused += 1;
                            break;
                        }
                    }
                }
            };
            let n = (frame.len() - *filled).min(input.len() - at);
            let bytes = env.bytes(&input)[at..at + n].to_vec();
            env.bytes_mut(frame).expect("the frame is its block's only piece")[*filled..*filled + n]
                .copy_from_slice(&bytes);
            *filled += n;
            at += n;
            self.finish();
        }
        // A frame of no bytes is whole once its length is read.
        if self.frame.is_none()
            && self.header.1 == 2
            && self.header.0 == [0, 0]
            && let Ok(frame) = env.take(0)
        {
            self.frame = Some((frame, 0));
            self.finish();
        }
        if at < input.len() {
            self.input = Some((input, at));
        } else {
            env.give(input);
        }
        at > start
    }

    /// Hands the frame up if it is full.
    fn finish(&mut self) {
        if let Some((frame, filled)) = self.frame.take() {
            if filled == frame.len() {
                self.up.push_back(MessageEvent::Message(frame));
                self.header = ([0; 2], 0);
            } else {
                self.frame = Some((frame, filled));
            }
        }
    }
}

impl Layer for Framer {
    type Lower = ByteStream;
    type Upper = Messages<Piece, Piece>;
    type Work = Never;
    type Done = Never;
    type Error = Never;

    fn on_event(
        &mut self,
        env: &mut Env<'_>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Never> {
        if self.input.is_some() {
            return Ok(Admit::Blocked(event));
        }
        match event {
            StreamEvent::Bytes(bytes) => {
                self.input = Some((bytes, 0));
                self.read(env);
            }
            StreamEvent::End | StreamEvent::Reset => self.up.push_back(MessageEvent::End),
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_>,
        command: MessageCommand<Piece>,
    ) -> Result<Admit<MessageCommand<Piece>>, Never> {
        match command {
            MessageCommand::Message(frame) => {
                let len = u16::try_from(frame.len()).expect("a frame this layer read fits");
                let Ok(header) = env.copy_of(&len.to_be_bytes()) else {
                    self.refused += 1;
                    return Ok(Admit::Blocked(MessageCommand::Message(frame)));
                };
                self.down.push_back(StreamCommand::Bytes(header));
                self.down.push_back(StreamCommand::Bytes(frame));
            }
            MessageCommand::End => self.down.push_back(StreamCommand::Shutdown),
        }
        Ok(Admit::Taken)
    }

    fn take_command(&mut self, _: &mut Env<'_>) -> Option<StreamCommand> {
        self.down.pop_front()
    }

    fn take_event(&mut self, _: &mut Env<'_>) -> Option<MessageEvent<Piece>> {
        self.up.pop_front()
    }

    fn advance(&mut self, env: &mut Env<'_>) -> Result<bool, Never> {
        Ok(self.read(env))
    }

    fn retire(self, env: &mut Env<'_>) {
        for (piece, _) in self.input.into_iter().chain(self.frame) {
            env.give(piece);
        }
        for event in self.up {
            if let MessageEvent::Message(frame) = event {
                env.give(frame);
            }
        }
        for command in self.down {
            if let StreamCommand::Bytes(bytes) = command {
                env.give(bytes);
            }
        }
    }
}

/// The top of the stack: every frame goes back down, and the end with it.
#[derive(Default)]
struct Echo {
    back: VecDeque<MessageCommand<Piece>>,
}

impl Layer for Echo {
    type Lower = Messages<Piece, Piece>;
    type Upper = Top;
    type Work = Never;
    type Done = Never;
    type Error = Never;

    fn on_event(
        &mut self,
        _: &mut Env<'_>,
        event: MessageEvent<Piece>,
    ) -> Result<Admit<MessageEvent<Piece>>, Never> {
        self.back.push_back(match event {
            MessageEvent::Message(frame) => MessageCommand::Message(frame),
            MessageEvent::End => MessageCommand::End,
        });
        Ok(Admit::Taken)
    }

    fn on_command(&mut self, _: &mut Env<'_>, command: Never) -> Result<Admit<Never>, Never> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_>) -> Option<MessageCommand<Piece>> {
        self.back.pop_front()
    }

    fn take_event(&mut self, _: &mut Env<'_>) -> Option<Never> {
        None
    }

    fn retire(self, env: &mut Env<'_>) {
        for command in self.back {
            if let MessageCommand::Message(frame) = command {
                env.give(frame);
            }
        }
    }
}

/// The stack this test's server runs.
type Stack = Chain<Framer, Echo>;

/// What the test reads back from the world.
#[derive(Default)]
struct Seen {
    /// The frames the client got back.
    echoed: Vec<Vec<u8>>,
    /// How often the server's framer was refused a block.
    refused: u32,
}

/// One connection, as the proc that owns all of it.
struct Server {
    end: LinkEnd,
    blocks: Blocks,
    stack: Option<Driver<Stack>>,
    /// Bytes read from the link that the blocks have yet to take over.
    arrived: Option<(Box<[u8]>, Charge)>,
    /// A packet the link had no room for.
    ///
    /// The core has a paid receive and no paid send yet, so this packet
    /// is counted by no node while it waits here. A send that moves the
    /// proc's charge to the link in the same call closes that.
    unsent: Option<Packet>,
    /// The peer sends no more.
    ended: bool,
}

impl Server {
    fn new(end: LinkEnd) -> Server {
        Server {
            end,
            blocks: Blocks::new(),
            stack: Some(Driver::new(Chain::new(Framer::default(), Echo::default()))),
            arrived: None,
            unsent: None,
            ended: false,
        }
    }
}

impl Step<Seen, Proc> for Server {
    type Output = ();

    fn step(&mut self, env: &mut world::Env<'_, Seen, Proc>) -> Poll<()> {
        let Some(mut stack) = self.stack.take() else {
            return Poll::Ready(());
        };
        let mut again = false;
        let mut done = false;
        for _ in 0..TURN {
            // In: one packet from the link into the stack, while the
            // stack takes more.
            if stack.ready() && self.arrived.is_none() && !self.ended {
                match env.recv_paid(self.end) {
                    Ok(Some((packet, charge))) => {
                        self.arrived = Some((packet.into_bytes(), charge));
                    }
                    Ok(None) => {}
                    Err(Closed) => self.ended = true,
                }
            }
            let event = match self.arrived.take() {
                Some((bytes, charge)) => {
                    match self.blocks.adopt(&mut env.room(), bytes, charge) {
                        Ok(piece) => Some(StreamEvent::Bytes(piece)),
                        Err(kept) => {
                            self.arrived = Some(kept);
                            None
                        }
                    }
                }
                None if self.ended && stack.ready() => {
                    // Told once: the end closes below when the stack
                    // shuts down.
                    self.ended = false;
                    Some(StreamEvent::End)
                }
                None => None,
            };
            let fed = event.is_some();
            let mut layers = Env::new(&mut self.blocks, env.room());
            if let Some(event) = event {
                let Ok(()) = stack.deliver(&mut layers, event);
            }
            let Ok(more) = stack.run(&mut layers);
            again = more;
            // Out: what the stack gives, onto the link, until the link
            // has no room.
            let mut sent = false;
            while self.unsent.is_none() {
                let Some(command) = stack.take_command(&mut layers) else {
                    break;
                };
                match command {
                    StreamCommand::Bytes(piece) => {
                        let bytes: Box<[u8]> = layers.bytes(&piece).into();
                        layers.give(piece);
                        self.unsent = Some(Packet::new(bytes));
                    }
                    StreamCommand::Shutdown | StreamCommand::Reset => done = true,
                }
                sent = true;
            }
            env.state().refused = stack.layer().lower().refused;
            if let Some(packet) = self.unsent.take()
                && let Err(packet) = env.send(self.end, packet)
            {
                self.unsent = Some(packet);
            }
            if done || !(fed || sent || more) {
                break;
            }
        }
        if done && self.unsent.is_none() {
            let mut layers = Env::new(&mut self.blocks, env.room());
            stack.retire(&mut layers);
            std::mem::take(&mut self.blocks).retire(&mut env.room());
            env.close(self.end);
            return Poll::Ready(());
        }
        if let Some(at) = stack.deadline() {
            let _ = env.wake_at(at);
        }
        if again {
            env.again();
        }
        self.stack = Some(stack);
        Poll::Pending
    }
}

/// The peer: sends its frames as packets cut where the test says, reads
/// what comes back, and closes.
struct Client {
    end: LinkEnd,
    /// The packets to send, first at the front.
    packets: VecDeque<Vec<u8>>,
    /// How many frames it sent, and so how many it reads back.
    frames: usize,
    /// What came back, not yet cut into frames.
    back: Vec<u8>,
    closed: bool,
}

impl Step<Seen, Proc> for Client {
    type Output = ();

    fn step(&mut self, env: &mut world::Env<'_, Seen, Proc>) -> Poll<()> {
        while let Some(packet) = self.packets.pop_front() {
            if let Err(packet) = env.send(self.end, Packet::new(packet)) {
                self.packets.push_front(packet.into_bytes().into_vec());
                return Poll::Pending;
            }
        }
        loop {
            match env.recv(self.end) {
                Ok(Some(packet)) => self.back.extend_from_slice(&packet),
                Ok(None) => break,
                Err(Closed) => return Poll::Ready(()),
            }
        }
        while self.back.len() >= 2 {
            let len = usize::from(u16::from_be_bytes([self.back[0], self.back[1]]));
            if self.back.len() < 2 + len {
                break;
            }
            let frame = self.back.drain(..2 + len).skip(2).collect();
            env.state().echoed.push(frame);
        }
        if env.state().echoed.len() == self.frames && !self.closed {
            env.close(self.end);
            self.closed = true;
            return Poll::Ready(());
        }
        Poll::Pending
    }
}

/// Holds `bytes` of its node for `time`, then gives them back.
struct Holder {
    bytes: usize,
    time: Duration,
    held: Option<Charge>,
}

impl Step<Seen, Proc> for Holder {
    type Output = ();

    fn step(&mut self, env: &mut world::Env<'_, Seen, Proc>) -> Poll<()> {
        match self.held.take() {
            None => {
                self.held = Some(env.charge(self.bytes).expect("the node starts with room"));
                env.wake_at(env.now() + self.time).expect("the time is ahead");
                Poll::Pending
            }
            Some(charge) => {
                env.release(charge);
                Poll::Ready(())
            }
        }
    }
}

/// The procs of the test's world.
enum Proc {
    Server(Box<Server>),
    Client(Client),
    Holder(Holder),
}

impl Step<Seen, Proc> for Proc {
    type Output = ();

    fn step(&mut self, env: &mut world::Env<'_, Seen, Proc>) -> Poll<()> {
        match self {
            Proc::Server(server) => server.step(env),
            Proc::Client(client) => client.step(env),
            Proc::Holder(holder) => holder.step(env),
        }
    }
}

/// A frame of `payload` as the bytes on the stream.
fn framed(payload: &[u8]) -> Vec<u8> {
    let mut bytes = (payload.len() as u16).to_be_bytes().to_vec();
    bytes.extend_from_slice(payload);
    bytes
}

/// A world with a server in a node of `limit` bytes and a client that
/// sends `packets`, expecting `frames` frames back. Returns the node.
fn connected(limit: usize, packets: Vec<Vec<u8>>, frames: usize) -> (World<Seen, Proc>, BudgetId) {
    let mut world = World::new(Seen::default());
    let node = world.budget(limit);
    let (near, far) = world.link(None);
    let server = world.spawn_in(node, Proc::Server(Box::new(Server::new(near))));
    world.give(near, server);
    let client = world.spawn(
        None,
        Proc::Client(Client {
            end: far,
            packets: packets.into(),
            frames,
            back: Vec::new(),
            closed: false,
        }),
    );
    world.give(far, client);
    (world, node)
}

/// What every budget node of `world` holds, summed.
fn held(world: &World<Seen, Proc>) -> usize {
    world.view().nodes().map(|node| node.used).sum()
}

#[test]
fn frames_cut_anywhere_across_packets_come_back_whole() {
    let first = b"hello, world".to_vec();
    let second = vec![7; 300];
    let mut stream = framed(&first);
    stream.extend(framed(&second));
    stream.extend(framed(&[]));
    // Cut inside the first length, inside the first body, and inside the
    // second body.
    let packets = vec![
        stream[..1].to_vec(),
        stream[1..9].to_vec(),
        stream[9..200].to_vec(),
        stream[200..].to_vec(),
    ];
    let (mut world, _) = connected(usize::MAX, packets, 3);
    lab(&mut world, &mut world::Edge::new()).unwrap();
    assert_eq!(world.state().echoed, [first, second, Vec::new()]);
    assert_eq!(world.live(), 0);
    assert_eq!(held(&world), 0);
}

#[test]
fn a_stack_with_no_room_for_a_frame_waits_for_it_and_goes_on() {
    let payload = vec![9; 2000];
    // Room for the packet beside what the holder holds, and for the
    // frame only once the holder has let go.
    let limit = 6000;
    let (mut world, node) = connected(limit, vec![framed(&payload)], 1);
    world.spawn_in(
        node,
        Proc::Holder(Holder {
            bytes: 3000,
            time: ms(50),
            held: None,
        }),
    );
    lab(&mut world, &mut world::Edge::new()).unwrap();
    assert_eq!(world.state().echoed, [payload]);
    assert!(world.state().refused > 0, "the framer was never refused");
    assert!(world.now().since_start() >= ms(50));
    assert_eq!(world.live(), 0);
    assert_eq!(held(&world), 0);
}
