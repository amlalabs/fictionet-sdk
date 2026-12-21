//! The test link between the stack under test and its peer: a delay, and
//! loss, duplication and reordering drawn from a seed, plus drops aimed
//! at chosen segments. The same seed gives the same impairments.

use crate::wire::{self, Packet, Transport, flag};

/// Which way a frame goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    /// From the stack under test to the peer.
    Out,
    /// From the peer to the stack under test.
    In,
}

impl Direction {
    /// The other way.
    #[must_use]
    pub const fn reversed(self) -> Self {
        match self {
            Self::Out => Self::In,
            Self::In => Self::Out,
        }
    }
}

/// Which frames an aimed drop takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A SYN without ACK.
    Syn,
    /// A SYN with ACK.
    SynAck,
    /// A TCP segment with data.
    Data,
    /// A TCP segment with FIN.
    Fin,
    /// A TCP segment with no data, SYN, FIN or RST (a pure ACK).
    PureAck,
    /// An ARP or Neighbor Discovery message.
    Resolution,
    /// A UDP datagram.
    Udp,
}

/// Drop the `nth` to `nth + count - 1` frames (from 1) of `kind` going `direction`.
#[derive(Debug, Clone, Copy)]
pub struct Drop {
    /// Which way.
    pub direction: Direction,
    /// Which frames.
    pub kind: Kind,
    /// The first one dropped, counting from 1.
    pub nth: u32,
    /// How many in a row.
    pub count: u32,
}

/// How the link treats frames.
#[derive(Debug, Clone, Default)]
pub struct Impairment {
    /// One-way delay, in microseconds.
    pub delay_us: i64,
    /// Chance a frame is lost, per million.
    pub loss_ppm: u32,
    /// Chance a frame is sent twice, per million.
    pub dup_ppm: u32,
    /// Chance a frame is held back by `reorder_us`, per million.
    pub reorder_ppm: u32,
    /// How long a reordered frame is held.
    pub reorder_us: i64,
    /// Aimed drops.
    pub drops: Vec<Drop>,
    /// Whether random impairments spare frames that are not TCP or UDP
    /// (ARP, ND, ICMP), so resolution stays out of the way.
    pub spare_control: bool,
}

/// A frame on its way.
struct InFlight {
    due_us: i64,
    order: u64,
    frame: Vec<u8>,
}

/// The link: two queues of frames in flight.
pub struct Link {
    impairment: Impairment,
    rng: u64,
    order: u64,
    out: Vec<InFlight>,
    into: Vec<InFlight>,
    seen: Vec<(Direction, Kind, u32)>,
}

fn kinds(frame: &[u8]) -> Vec<Kind> {
    let Some(parsed) = wire::parse(frame) else {
        return Vec::new();
    };
    match parsed.packet {
        Packet::Arp { .. } => vec![Kind::Resolution],
        Packet::Ip(ip) => match ip.transport {
            Transport::Tcp(t) => {
                let mut k = Vec::new();
                if t.has(flag::SYN) {
                    k.push(if t.has(flag::ACK) {
                        Kind::SynAck
                    } else {
                        Kind::Syn
                    });
                }
                if !t.payload.is_empty() {
                    k.push(Kind::Data);
                }
                if t.has(flag::FIN) {
                    k.push(Kind::Fin);
                }
                if t.payload.is_empty() && t.flags & (flag::SYN | flag::FIN | flag::RST) == 0 {
                    k.push(Kind::PureAck);
                }
                k
            }
            Transport::Udp { .. } => vec![Kind::Udp],
            Transport::Icmp {
                kind: 133..=137, ..
            } => vec![Kind::Resolution],
            _ => Vec::new(),
        },
        Packet::Other(_) => Vec::new(),
    }
}

impl Link {
    /// A link with `impairment`, its random draws from `seed`.
    #[must_use]
    pub const fn new(impairment: Impairment, seed: u64) -> Self {
        Self {
            impairment,
            rng: seed | 1,
            order: 0,
            out: Vec::new(),
            into: Vec::new(),
            seen: Vec::new(),
        }
    }

    fn draw(&mut self, ppm: u32) -> bool {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        (self.rng % 1_000_000) < u64::from(ppm)
    }

    fn aimed(&mut self, direction: Direction, frame: &[u8]) -> bool {
        let mut dropped = false;
        for kind in kinds(frame) {
            let seen = self
                .seen
                .iter_mut()
                .find(|(d, k, _)| *d == direction && *k == kind);
            let count = if let Some(entry) = seen {
                entry.2 += 1;
                entry.2
            } else {
                self.seen.push((direction, kind, 1));
                1
            };
            dropped |= self.impairment.drops.iter().any(|d| {
                d.direction == direction
                    && d.kind == kind
                    && count >= d.nth
                    && count < d.nth + d.count
            });
        }
        dropped
    }

    fn spared(&self, frame: &[u8]) -> bool {
        let carried = match wire::parse(frame).map(|f| f.packet) {
            Some(Packet::Ip(ip)) => {
                matches!(ip.transport, Transport::Tcp(_) | Transport::Udp { .. })
            }
            _ => false,
        };
        self.impairment.spare_control && !carried
    }

    fn enqueue(&mut self, direction: Direction, due_us: i64, frame: Vec<u8>) {
        self.order += 1;
        let item = InFlight {
            due_us,
            order: self.order,
            frame,
        };
        match direction {
            Direction::Out => self.out.push(item),
            Direction::In => self.into.push(item),
        }
    }

    /// Puts `frame`, sent at `now_us`, on the link going `direction`.
    /// Gives whether it was dropped.
    pub fn send(&mut self, direction: Direction, now_us: i64, frame: Vec<u8>) -> bool {
        if self.aimed(direction, &frame) {
            return true;
        }
        let random = !self.spared(&frame);
        if random && self.draw(self.impairment.loss_ppm) {
            return true;
        }
        let mut due = now_us + self.impairment.delay_us;
        if random && self.draw(self.impairment.reorder_ppm) {
            due += self.impairment.reorder_us;
        }
        if random && self.draw(self.impairment.dup_ppm) {
            self.enqueue(direction, due + 1, frame.clone());
        }
        self.enqueue(direction, due, frame);
        false
    }

    /// The frames due by `now_us` going `direction`, in order.
    pub fn due(&mut self, direction: Direction, now_us: i64) -> Vec<Vec<u8>> {
        let queue = match direction {
            Direction::Out => &mut self.out,
            Direction::In => &mut self.into,
        };
        queue.sort_by_key(|f| (f.due_us, f.order));
        let n = queue.iter().take_while(|f| f.due_us <= now_us).count();
        queue.drain(..n).map(|f| f.frame).collect()
    }

    /// When the next frame is due, either way.
    #[must_use]
    pub fn next_due(&self) -> Option<i64> {
        self.out.iter().chain(&self.into).map(|f| f.due_us).min()
    }
}
