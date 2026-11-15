//! Random runs of events, each a function of its seed alone, and the
//! harness that plays one into a machine.

use fictionet_core::{Heap, Mem, Time};
use fictionet_quic::recovery::{
    Controller, Error, Gave, Input, Output, Packet, Recovery, Role, Space,
};

/// A small deterministic random stream (xorshift64*).
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A number below `bound`.
    pub fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound.max(1)
    }

    /// True `per_cent` times in a hundred.
    pub fn chance(&mut self, per_cent: u64) -> bool {
        self.below(100) < per_cent
    }
}

/// One thing that happens to a sender.
#[derive(Clone, Debug)]
pub enum Event {
    /// Time passes.
    Wait(u64),
    /// Time passes until the machine's deadline, when it has one, or for
    /// ten seconds when the deadline is further off.
    WaitForDeadline,
    Send(Packet),
    /// An ACK frame: its ranges, in the order they are given.
    Ack {
        space: Space,
        ranges: Vec<(u64, u64)>,
        delay: u64,
        ce: Option<u64>,
    },
    Keys,
    Confirmed,
    MaxAckDelay(u64),
    Blocked(bool),
    Limited(bool),
    Discard(Space),
}

pub fn index(space: Space) -> usize {
    match space {
        Space::Initial => 0,
        Space::Handshake => 1,
        Space::Application => 2,
    }
}

/// A run of `length` events. Acknowledgments name only packets that were
/// sent, and nothing is sent or acknowledged in a discarded space.
pub fn events(seed: u64, length: usize) -> Vec<Event> {
    let mut random = Random::new(seed);
    let mut next = [0u64; 3];
    let mut gone = [false; 3];
    let mut ce = [0u64; 3];
    let mut out = Vec::new();
    // Some runs are handshakes and some are long transfers.
    let transfer = random.chance(50);
    while out.len() < length {
        let roll = random.below(100);
        let space = if transfer && random.chance(90) {
            Space::Application
        } else {
            Space::ALL[random.below(3) as usize]
        };
        let at = index(space);
        match roll {
            0..=39 if !gone[at] => {
                // Packet numbers sometimes skip.
                next[at] += 1 + u64::from(random.chance(3));
                let kind = random.below(20);
                out.push(Event::Send(Packet {
                    space,
                    number: next[at],
                    bytes: 40 + random.below(1400) as u16,
                    // Mostly ack-eliciting. Sometimes only an ACK frame,
                    // sometimes only padding.
                    ack_eliciting: kind > 1,
                    in_flight: kind > 0,
                }));
            }
            40..=64 if !gone[at] && next[at] > 0 => {
                let mut ranges = Vec::new();
                let mut high = next[at] - random.below(next[at].min(4));
                for _ in 0..1 + random.below(3) {
                    let low = high - random.below(high.min(5));
                    ranges.push((low.max(1), high));
                    if low < 3 {
                        break;
                    }
                    high = low - 1 - random.below((low - 1).min(4));
                    if high == 0 {
                        break;
                    }
                }
                if random.chance(30) {
                    ranges.reverse();
                }
                if random.chance(10) {
                    ce[at] += random.below(3);
                }
                out.push(Event::Ack {
                    space,
                    ranges,
                    delay: random.below(30_000_000),
                    ce: random.chance(40).then_some(ce[at]),
                });
            }
            65..=84 => out.push(Event::Wait(random.below(60_000_000))),
            85..=91 => out.push(Event::WaitForDeadline),
            92 => out.push(Event::Keys),
            93 => out.push(Event::Confirmed),
            94 => out.push(Event::MaxAckDelay(random.below(50_000_000))),
            95 => out.push(Event::Blocked(random.chance(50))),
            96..=97 => out.push(Event::Limited(random.chance(50))),
            98 if space != Space::Application && !gone[at] && random.chance(20) => {
                gone[at] = true;
                out.push(Event::Discard(space));
            }
            _ => out.push(Event::Wait(random.below(5_000_000))),
        }
    }
    out
}

/// What became of one packet, or a probe.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Told {
    Acked(usize, u64),
    Lost(usize, u64),
    Probe(usize),
}

/// A machine and the clock it is stepped on.
pub struct Run<C: Controller> {
    pub machine: Recovery<C>,
    pub mem: Mem<Heap>,
    pub now: u64,
    pub last: Option<Output>,
}

impl<C: Controller> Run<C> {
    pub fn new(role: Role, controller: C) -> Self {
        let mem = Mem::heap(usize::MAX);
        let machine = Recovery::new(mem.root(), role, controller);
        Run {
            machine,
            mem,
            now: 1_000_000_000,
            last: None,
        }
    }

    pub fn step(&mut self, input: Input) -> Result<Output, Error> {
        let output = self.machine.step(&mut self.mem, Time(self.now), input)?;
        self.last = Some(output);
        Ok(output)
    }

    pub fn deadline(&self) -> Option<u64> {
        self.last.and_then(|output| output.deadline).map(|at| at.0)
    }

    /// Pulls until nothing is given.
    pub fn drain(&mut self) -> Vec<Told> {
        let mut told = Vec::new();
        loop {
            let output = self.step(Input::Pull).expect("a pull is never refused");
            told.push(match output.gave {
                Gave::Nothing => {
                    assert!(!output.ready, "ready with nothing to give");
                    break;
                }
                Gave::Acked { space, number } => Told::Acked(index(space), number),
                Gave::Lost { space, number } => Told::Lost(index(space), number),
                Gave::Probe(space) => Told::Probe(index(space)),
            });
        }
        told
    }

    /// Gives a whole ACK frame.
    pub fn ack(
        &mut self,
        space: Space,
        ranges: &[(u64, u64)],
        delay: u64,
        ce: Option<u64>,
    ) -> Result<Output, Error> {
        for &(first, last) in ranges {
            self.step(Input::AckRange { space, first, last })?;
        }
        self.step(Input::Ack { space, delay, ce })
    }

    /// Plays one event. The clock moves first, then the input is given.
    /// An event with no input gives the time.
    pub fn play(&mut self, event: &Event) -> Result<Output, Error> {
        match event {
            Event::Wait(nanos) => {
                self.now += nanos;
                self.step(Input::Time)
            }
            Event::WaitForDeadline => {
                // At most ten seconds, so that a timer backed off again
                // and again does not run the clock out of its range.
                if let Some(at) = self.deadline() {
                    self.now = self.now.max(at.min(self.now + 10_000_000_000));
                }
                self.step(Input::Time)
            }
            Event::Send(packet) => self.step(Input::Sent(*packet)),
            Event::Ack {
                space,
                ranges,
                delay,
                ce,
            } => self.ack(*space, ranges, *delay, *ce),
            Event::Keys => self.step(Input::HandshakeKeys),
            Event::Confirmed => self.step(Input::Confirmed),
            Event::MaxAckDelay(delay) => self.step(Input::MaxAckDelay(*delay)),
            Event::Blocked(blocked) => self.step(Input::Blocked(*blocked)),
            Event::Limited(limited) => self.step(Input::Limited(*limited)),
            Event::Discard(space) => self.step(Input::Discard(*space)),
        }
    }
}
