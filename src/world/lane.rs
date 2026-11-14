//! Lanes: bounded rings of whole frames between a device and the loop
//! that runs a world, and the loop's side of every attachment.

use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

use super::{AttachId, Frame, Input, World};
use crate::sync::Mutex;

/// How many frames a lane holds unless it is made with another capacity:
/// as many as today's raw attachment holds each way.
pub const LANE: usize = 64;

/// How much of one kind of work is done in a row before the rest waits
/// its turn: the frames a loop moves in or out of one attachment in one
/// turn, the packets a proc hands on in one step before it calls
/// [`Env::again`](super::Env::again), the rounds a stack runs in one
/// step. One number, with no setting, so a flood at one place cannot hold
/// up the others or stop time, and every part of a world yields alike.
pub const TURN: usize = 64;

/// A bounded ring of whole frames between a device and the loop that runs
/// a world: one carries a sandbox's frames in, another its frames out.
///
/// It is a handle: clones share the ring, so the device side and the loop
/// each keep one. It takes a lock for each call and starts no thread, so
/// it works the same in a lab, under the real loop, and in a browser.
///
/// The side that fills a lane takes from its device only while the lane
/// has room, so a full lane holds the device back. Neither side waits on
/// the lane itself: [`push`](Self::push) and [`pop`](Self::pop) say when
/// the lane went from empty to not empty, or from full to not full, which
/// is when the other side needs to be told.
#[derive(Clone)]
pub struct Lane {
    ring: Arc<Mutex<VecDeque<Frame>>>,
    capacity: usize,
}

/// A frame went into a lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pushed {
    /// The lane was empty before it.
    pub was_empty: bool,
}

/// A frame came out of a lane.
#[derive(Debug)]
pub struct Popped {
    /// The frame.
    pub frame: Frame,
    /// The lane was full before it.
    pub was_full: bool,
}

impl Lane {
    /// An empty lane that holds at most `capacity` frames.
    ///
    /// # Panics
    ///
    /// If `capacity` is zero: such a lane could never carry a frame.
    pub fn new(capacity: usize) -> Lane {
        assert!(capacity > 0, "a lane holds at least one frame");
        Lane {
            ring: Arc::new(Mutex::new(VecDeque::with_capacity(capacity))),
            capacity,
        }
    }

    /// Puts `frame` at the back, or hands it back if the lane is full.
    pub fn push(&self, frame: Frame) -> Result<Pushed, Frame> {
        let mut ring = self.ring.lock();
        if ring.len() >= self.capacity {
            return Err(frame);
        }
        let was_empty = ring.is_empty();
        ring.push_back(frame);
        Ok(Pushed { was_empty })
    }

    /// Takes the frame at the front.
    pub fn pop(&self) -> Option<Popped> {
        let mut ring = self.ring.lock();
        let was_full = ring.len() >= self.capacity;
        let frame = ring.pop_front()?;
        Some(Popped { frame, was_full })
    }

    /// Offers the frame at the front to `take`, and leaves it at the front
    /// if `take` hands it back. True if a frame was taken.
    fn offer(&self, take: impl FnOnce(Frame) -> Result<(), Frame>) -> Offered {
        let mut ring = self.ring.lock();
        let Some(frame) = ring.pop_front() else {
            return Offered::Empty;
        };
        match take(frame) {
            Ok(()) => Offered::Taken,
            Err(frame) => {
                ring.push_front(frame);
                Offered::Refused
            }
        }
    }

    /// How many frames it holds.
    pub fn len(&self) -> usize {
        self.ring.lock().len()
    }

    /// Whether it holds no frame.
    pub fn is_empty(&self) -> bool {
        self.ring.lock().is_empty()
    }

    /// Whether it has room for another frame.
    pub fn has_room(&self) -> bool {
        self.ring.lock().len() < self.capacity
    }

    /// The most frames it holds.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// A copy of the frames it holds, front first, for a checker that
    /// reads the lane from outside, such as the explorer.
    pub fn frames(&self) -> Vec<Frame> {
        self.ring.lock().iter().cloned().collect()
    }
}

impl Default for Lane {
    /// An empty lane of [`LANE`] frames.
    fn default() -> Lane {
        Lane::new(LANE)
    }
}

impl std::fmt::Debug for Lane {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Lane")
            .field("len", &self.len())
            .field("capacity", &self.capacity)
            .finish()
    }
}

/// What offering a lane's front frame came to.
enum Offered {
    Empty,
    Taken,
    Refused,
}

/// The loop's side of one attachment: its two lanes, and whether the
/// world refused its last frame.
struct Port {
    ingress: Lane,
    egress: Lane,
    /// The world refused the frame at the front of `ingress`. The loop
    /// offers this attachment nothing more until the world wants it.
    skipping: bool,
}

/// The loop's side of every attachment of a world: the lanes between each
/// attachment's device and the loop, in attachment order. The lab and the
/// real loop both move frames through it, a turn at a time.
///
/// The owner adds an attachment's lanes with [`add`](Self::add) once
/// [`World::attach`] has made it, and hands the other clones of the two
/// lanes to the device side.
#[derive(Default)]
pub struct Edge {
    ports: BTreeMap<AttachId, Port>,
}

impl Edge {
    /// An edge with no attachments.
    pub fn new() -> Edge {
        Edge::default()
    }

    /// Moves `attachment`'s frames through `ingress`, from its device to
    /// the world, and `egress`, from the world to its device.
    pub fn add(&mut self, attachment: AttachId, ingress: Lane, egress: Lane) {
        self.ports.insert(
            attachment,
            Port {
                ingress,
                egress,
                skipping: false,
            },
        );
    }

    /// Stops moving `attachment`'s frames. Its lanes keep what they hold.
    pub fn remove(&mut self, attachment: AttachId) {
        self.ports.remove(&attachment);
    }

    /// Whether the edge skips `attachment`, since the world refused its
    /// last frame, until [`World::wants`] it again; `None` if the edge does
    /// not move its frames. For a checker that reads the edge from outside.
    pub fn skips(&self, attachment: AttachId) -> Option<bool> {
        Some(self.ports.get(&attachment)?.skipping)
    }

    /// Offers the world each attachment's frames, front first, at most
    /// [`TURN`] from each. A frame the world refuses stays at the front of
    /// its lane, and that attachment is skipped until
    /// [`World::wants`] says the world has room for it, so the
    /// attachment's frames keep their order and the others go on.
    pub fn offer<S, P>(&mut self, world: &mut World<S, P>) {
        for (&attachment, port) in &mut self.ports {
            if port.skipping {
                if !world.wants(attachment) {
                    continue;
                }
                port.skipping = false;
            }
            for _ in 0..TURN {
                let offered = port.ingress.offer(|frame| {
                    world
                        .input(Input::Packet { attachment, frame })
                        .map_err(|Input::Packet { frame, .. }| frame)
                });
                match offered {
                    Offered::Taken => {}
                    Offered::Empty => break,
                    Offered::Refused => {
                        port.skipping = true;
                        break;
                    }
                }
            }
        }
    }

    /// Pulls each attachment's frames out of the world, at most [`TURN`]
    /// from each, and only while its egress lane has room: a frame the
    /// device cannot take yet stays queued in the world.
    pub fn pull<S, P>(&mut self, world: &mut World<S, P>) {
        for (&attachment, port) in &mut self.ports {
            for _ in 0..TURN {
                if !port.egress.has_room() {
                    break;
                }
                let Some(frame) = world.egress(attachment) else {
                    break;
                };
                let pushed = port.egress.push(frame);
                assert!(
                    pushed.is_ok(),
                    "only the loop fills an egress lane, and this one had room"
                );
            }
        }
    }

    /// Whether frames can move now without time moving: a lane holds a
    /// frame for an attachment the world wants frames from, or the world
    /// holds a frame for an attachment whose egress lane has room.
    pub fn busy<S, P>(&self, world: &World<S, P>) -> bool {
        self.ports.iter().any(|(&attachment, port)| {
            let can_offer = !port.ingress.is_empty() && (!port.skipping || world.wants(attachment));
            let can_pull = port.egress.has_room() && world.has_egress(attachment);
            can_offer || can_pull
        })
    }
}

#[cfg(test)]
mod tests;
