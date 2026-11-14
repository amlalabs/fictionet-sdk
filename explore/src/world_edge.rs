//! Frames between sandboxes and a world: the devices, the lanes, the
//! loop's side of each attachment, and a world that may refuse.
//!
//! Two attachments each send four numbered frames. A device takes a
//! frame from its sandbox and puts it in the attachment's ingress lane;
//! the adapter offers the lanes to the world ([`Edge`], the core's own,
//! run by [`turn`]); a proc in the world reads each frame and sends it
//! back; the adapter pulls the frames for each attachment into its egress
//! lane; and the device takes them out to the sandbox. The budget node
//! that pays for each attachment has room for one frame, so the world
//! refuses a frame while it holds one, either way, and the lanes hold one
//! frame out and two in. Every choice is the environment's: which device
//! takes a frame from its sandbox or hands one back, and when the loop
//! takes a turn. No proc sleeps, so the clock never moves.
//!
//! These properties are checked on every state:
//!
//! - **InOrder.** Each attachment's frames reach the world, and come
//!   back to the sandbox, in the order the sandbox sent them.
//! - **NoLoss.** Every frame a sandbox sent is in its device, a lane, the
//!   adapter, the world or back in the sandbox, once.
//! - **Bounded.** The frames a device took from its sandbox and the world
//!   does not have yet are no more than its ingress lane holds, and the
//!   world holds no more of an attachment's frames than the node that
//!   pays for them has room for.
//!
//! The two controls swap one part: an [`Adapter`] with one queue for both
//! attachments, which puts a refused frame at the back and goes on, must
//! break InOrder; a [`Device`] that takes from its sandbox while the lane
//! is full must break Bounded.

use std::collections::VecDeque;
use std::task::Poll;

use fictionet::time::Instant;
use fictionet::world::{
    AttachId, Basis, Closed, Edge, Env, Frame, Input, Lane, LinkEnd, Rebase, Recv, SendPacket,
    Step, Turn, View, World, recv, send, turn,
};
use fictionet::{PACKET_COST, Packet};
use fictionet_buf::Fork;

use crate::world::Snapshot;
use crate::{Model, StateKey};

/// How many attachments.
const SIDES: usize = 2;

/// How many frames each sandbox sends.
const FRAMES: u8 = 4;

/// How many frames an ingress lane holds.
const IN_LANE: usize = 2;

/// How many frames an egress lane holds.
const OUT_LANE: usize = 1;

/// How many frames the shared queue of [`Adapter::SharedQueue`] holds.
const SHARED: usize = 4;

/// The loop's side of the attachments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    /// The core's [`Edge`]: one lane each way per attachment, and an
    /// attachment whose frame is refused is skipped until the world wants
    /// it again.
    Edge,
    /// The control for InOrder: one queue of every attachment's frames,
    /// filled from the lanes while it has room. A frame the world refuses
    /// goes to the back of the queue, the frames of attachments the world
    /// does not want stay where they are, and the adapter goes on.
    SharedQueue,
}

/// The device side of each attachment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Device {
    /// Takes a frame from its sandbox only while the ingress lane has room.
    Waits,
    /// The control for Bounded: takes frames from its sandbox whether or
    /// not the lane has room, and keeps those the lane cannot take.
    Pulls,
}

/// Two attachments' frames, with one adapter and one kind of device.
pub struct WorldEdge {
    adapter: Adapter,
    device: Device,
}

impl WorldEdge {
    /// The exploration with `adapter` and `device`.
    pub fn new(adapter: Adapter, device: Device) -> WorldEdge {
        WorldEdge { adapter, device }
    }
}

/// What the world's procs saw.
#[derive(Debug, Default, PartialEq, Eq, Hash, Fork)]
pub struct Echoes {
    /// The frames each attachment's proc read, by number, in order.
    pub read: [Vec<u8>; SIDES],
    /// How many it sent back.
    pub sent: [u8; SIDES],
}

/// Reads each frame of one attachment and sends it back, until it has
/// sent all of them.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Echo {
    side: usize,
    end: LinkEnd,
    now: Echoing,
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Echoing {
    Reading(Recv),
    Sending(SendPacket),
}

/// What the procs saw holds no time.
impl Rebase for Echoes {
    fn rebase(&mut self, _: &mut Basis) {}
}

/// An echo waits for no time; it names its end, in itself and in the
/// step it is at.
impl Rebase for Echo {
    fn rebase(&mut self, basis: &mut Basis) {
        self.end.rebase(basis);
        match &mut self.now {
            Echoing::Reading(reading) => reading.rebase(basis),
            Echoing::Sending(sending) => sending.rebase(basis),
        }
    }
}

impl Step<Echoes, Echo> for Echo {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Echoes, Echo>) -> Poll<()> {
        loop {
            match &mut self.now {
                Echoing::Reading(reading) => match reading.step(env) {
                    Poll::Pending => return Poll::Pending,
                    Poll::Ready(Ok(frame)) => {
                        env.state().read[self.side].push(frame[1]);
                        self.now = Echoing::Sending(send(self.end, frame));
                    }
                    Poll::Ready(Err(Closed)) => return Poll::Ready(()),
                },
                Echoing::Sending(sending) => {
                    if sending.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    let sent = &mut env.state().sent[self.side];
                    *sent += 1;
                    if *sent == FRAMES {
                        return Poll::Ready(());
                    }
                    self.now = Echoing::Reading(recv(self.end));
                }
            }
        }
    }
}

/// One attachment's sandbox and device.
struct Side {
    attachment: AttachId,
    /// The number of the next frame the sandbox sends.
    next: u8,
    /// Frames the device took from the sandbox and has not put in the
    /// lane, by number: only [`Device::Pulls`] keeps any.
    hand: VecDeque<u8>,
    ingress: Lane,
    egress: Lane,
    /// The frames that came back to the sandbox, by number, in order.
    back: Vec<u8>,
}

/// The frame `number` of attachment `side`.
fn frame(side: usize, number: u8) -> Frame {
    Packet::new([u8::try_from(side).expect("two sides"), number])
}

/// How many of `side`'s frames `queue` holds.
fn held_for(queue: &VecDeque<(usize, Frame)>, side: usize) -> usize {
    queue.iter().filter(|(of, _)| *of == side).count()
}

/// The adapter's own state.
enum Loop {
    Edge(Edge),
    /// The shared queue: each frame with the side it came from.
    Shared(VecDeque<(usize, Frame)>),
}

/// The sandboxes, devices, lanes, adapter and world between two choices.
pub struct Run {
    world: World<Echoes, Echo>,
    sides: [Side; SIDES],
    adapter: Loop,
}

impl Run {
    /// The world.
    pub fn world(&self) -> &World<Echoes, Echo> {
        &self.world
    }
}

/// What a state means: everything that holds a frame, with the frames it
/// holds, and the adapter's own state, its edge's note of which
/// attachments it skips or its shared queue.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    world: Snapshot<Echoes, Echo>,
    sides: [SideKey; SIDES],
    shared: Option<Vec<(usize, Frame)>>,
}

/// What a state means for one side.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct SideKey {
    next: u8,
    hand: Vec<u8>,
    ingress: Vec<Frame>,
    egress: Vec<Frame>,
    back: Vec<u8>,
    /// Whether the core's edge skips this attachment; `None` for the
    /// shared queue.
    skipped: Option<bool>,
}

impl StateKey for Run {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        Key {
            world: Snapshot::of(&self.world),
            sides: self.sides.each_ref().map(|side| SideKey {
                next: side.next,
                hand: side.hand.iter().copied().collect(),
                ingress: side.ingress.frames(),
                egress: side.egress.frames(),
                back: side.back.clone(),
                skipped: match &self.adapter {
                    Loop::Edge(edge) => edge.skips(side.attachment),
                    Loop::Shared(_) => None,
                },
            }),
            shared: match &self.adapter {
                Loop::Edge(_) => None,
                Loop::Shared(queue) => Some(queue.iter().cloned().collect()),
            },
        }
    }

    fn clock(&self) -> Instant {
        self.world.now()
    }
}

/// What the environment does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// The device of this side takes the sandbox's next frame.
    Give(usize),
    /// The device of this side puts a frame it kept into the lane.
    Push(usize),
    /// The device of this side hands the sandbox a frame from the egress
    /// lane.
    Take(usize),
    /// The loop takes a turn: offers frames, steps the world, pulls
    /// frames out.
    Turn,
}

/// Which property a state breaks, and where.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Broken {
    /// A side's frames reached the world, or came back, out of order.
    InOrder {
        /// The side.
        side: usize,
        /// The frames the world read, by number.
        read: Vec<u8>,
        /// The frames that came back.
        back: Vec<u8>,
    },
    /// A side's frames, counted where each may be, do not add up to those
    /// its sandbox sent.
    NoLoss {
        /// The side.
        side: usize,
        /// The frames its sandbox sent.
        sent: usize,
        /// The frames found.
        found: usize,
    },
    /// A side's device holds more than its lane, or the world more than
    /// the node that pays for it.
    Bounded {
        /// The side.
        side: usize,
        /// Frames taken from the sandbox and not in the world.
        outside: usize,
        /// Bytes of its frames the world holds.
        held: usize,
    },
}

/// The properties a state may break.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// See the module.
    InOrder,
    /// See the module.
    NoLoss,
    /// See the module.
    Bounded,
}

impl Broken {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Broken::InOrder { .. } => Property::InOrder,
            Broken::NoLoss { .. } => Property::NoLoss,
            Broken::Bounded { .. } => Property::Bounded,
        }
    }
}

/// What the world's core counts for one frame.
fn frame_cost() -> usize {
    frame(0, 0).chunk().capacity() + PACKET_COST
}

/// The frames the world holds for `attachment`: sent in and not read,
/// and sent back and not pulled.
fn in_world(view: &View<'_>, attachment: AttachId) -> (usize, usize) {
    view.links()
        .find(|link| link.attachment == Some(attachment))
        .map_or((0, 0), |link| (link.ends[0].queued, link.ends[1].queued))
}

/// Whether `numbers` go up.
fn rising(numbers: &[u8]) -> bool {
    numbers.windows(2).all(|pair| pair[0] < pair[1])
}

impl WorldEdge {
    /// Whether a turn would move a frame or step a proc.
    fn turn_moves(&self, run: &Run) -> bool {
        let view = run.world.view();
        if view.procs().any(|proc| proc.queued) {
            return true;
        }
        match &run.adapter {
            Loop::Edge(edge) => edge.busy(&run.world),
            Loop::Shared(queue) => {
                let fill =
                    queue.len() < SHARED && run.sides.iter().any(|side| !side.ingress.is_empty());
                let offer = queue
                    .iter()
                    .any(|(side, _)| run.world.wants(run.sides[*side].attachment));
                let pull = run
                    .sides
                    .iter()
                    .any(|side| side.egress.has_room() && in_world(&view, side.attachment).1 > 0);
                fill || offer || pull
            }
        }
    }

    /// A turn of the shared queue: fills it from the lanes, offers each
    /// frame once, steps the world, and pulls frames out.
    fn shared_turn(run: &mut Run) {
        let Loop::Shared(queue) = &mut run.adapter else {
            unreachable!("only the shared adapter has a queue");
        };
        for (at, side) in run.sides.iter().enumerate() {
            while queue.len() < SHARED {
                let Some(popped) = side.ingress.pop() else {
                    break;
                };
                queue.push_back((at, popped.frame));
            }
        }
        let mut place = 0;
        for _ in 0..queue.len() {
            let Some((side, _)) = queue.get(place) else {
                break;
            };
            let attachment = run.sides[*side].attachment;
            if !run.world.wants(attachment) {
                place += 1;
                continue;
            }
            let (side, frame) = queue.remove(place).expect("looked at above");
            if let Err(Input::Packet { frame, .. }) =
                run.world.input(Input::Packet { attachment, frame })
            {
                queue.push_back((side, frame));
            }
        }
        let now = run.world.now();
        let turned = run.world.step(now).expect("the clock never moves back");
        assert_eq!(turned, Turn::Settled, "no proc of the run missteps");
        for side in &run.sides {
            while side.egress.has_room() {
                let Some(frame) = run.world.egress(side.attachment) else {
                    break;
                };
                let pushed = side.egress.push(frame);
                assert!(pushed.is_ok(), "the lane had room");
            }
        }
    }
}

impl Model for WorldEdge {
    type State = Run;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> Run {
        let mut world = World::new(Echoes::default());
        let mut edge = Edge::new();
        let sides = std::array::from_fn(|at| {
            let payer = world.budget(frame_cost());
            let attachment = world
                .attach(&format!("sandbox{at}"), 1500, payer)
                .expect("a free name");
            let end = world.end(attachment).expect("just attached");
            let echo = world.spawn(
                None,
                Echo {
                    side: at,
                    end,
                    now: Echoing::Reading(recv(end)),
                },
            );
            world.give(end, echo);
            let (ingress, egress) = (Lane::new(IN_LANE), Lane::new(OUT_LANE));
            edge.add(attachment, ingress.clone(), egress.clone());
            Side {
                attachment,
                next: 0,
                hand: VecDeque::new(),
                ingress,
                egress,
                back: Vec::new(),
            }
        });
        Run {
            world,
            sides,
            adapter: match self.adapter {
                Adapter::Edge => Loop::Edge(edge),
                Adapter::SharedQueue => Loop::Shared(VecDeque::new()),
            },
        }
    }

    fn choices(&self, run: &Run, out: &mut Vec<Choice>) {
        for (at, side) in run.sides.iter().enumerate() {
            let more = side.next < FRAMES;
            match self.device {
                Device::Waits if more && side.ingress.has_room() => out.push(Choice::Give(at)),
                Device::Pulls if more => out.push(Choice::Give(at)),
                Device::Waits | Device::Pulls => {}
            }
            if !side.hand.is_empty() && side.ingress.has_room() {
                out.push(Choice::Push(at));
            }
            if !side.egress.is_empty() {
                out.push(Choice::Take(at));
            }
        }
        if self.turn_moves(run) {
            out.push(Choice::Turn);
        }
    }

    fn apply(&self, run: &mut Run, choice: Choice) {
        match choice {
            Choice::Give(at) => {
                let side = &mut run.sides[at];
                side.hand.push_back(side.next);
                side.next += 1;
                if side.ingress.has_room() {
                    let number = side.hand.pop_front().expect("pushed above");
                    let pushed = side.ingress.push(frame(at, number));
                    assert!(pushed.is_ok(), "the lane had room");
                }
            }
            Choice::Push(at) => {
                let side = &mut run.sides[at];
                let number = side.hand.pop_front().expect("offered with a frame in hand");
                let pushed = side.ingress.push(frame(at, number));
                assert!(pushed.is_ok(), "offered with room in the lane");
            }
            Choice::Take(at) => {
                let side = &mut run.sides[at];
                let popped = side.egress.pop().expect("offered with a frame");
                side.back.push(popped.frame[1]);
            }
            Choice::Turn => match &mut run.adapter {
                Loop::Edge(edge) => {
                    let now = run.world.now();
                    let turned =
                        turn(&mut run.world, edge, now).expect("the clock never moves back");
                    assert_eq!(turned, Turn::Settled, "no proc of the run missteps");
                }
                Loop::Shared(_) => WorldEdge::shared_turn(run),
            },
        }
    }

    fn check(&self, run: &Run) -> Result<(), Broken> {
        let view = run.world.view();
        let echoes = run.world.state();
        for (at, side) in run.sides.iter().enumerate() {
            let read = &echoes.read[at];
            if !rising(read) || !rising(&side.back) {
                return Err(Broken::InOrder {
                    side: at,
                    read: read.clone(),
                    back: side.back.clone(),
                });
            }
            let (sent_in, sent_back) = in_world(&view, side.attachment);
            let shared = match &run.adapter {
                Loop::Edge(_) => 0,
                Loop::Shared(queue) => held_for(queue, at),
            };
            let echoing = read.len() - usize::from(echoes.sent[at]);
            let found = side.hand.len()
                + side.ingress.len()
                + shared
                + sent_in
                + echoing
                + sent_back
                + side.egress.len()
                + side.back.len();
            if found != usize::from(side.next) {
                return Err(Broken::NoLoss {
                    side: at,
                    sent: usize::from(side.next),
                    found,
                });
            }
            let outside = side.hand.len() + side.ingress.len();
            let held = (sent_in + sent_back) * frame_cost();
            if outside > side.ingress.capacity() || held > frame_cost() {
                return Err(Broken::Bounded {
                    side: at,
                    outside,
                    held,
                });
            }
        }
        Ok(())
    }

    /// Every frame came back.
    fn settled(&self, run: &Run) -> bool {
        run.sides
            .iter()
            .all(|side| side.back.len() == usize::from(FRAMES))
    }
}

#[cfg(test)]
mod tests;
