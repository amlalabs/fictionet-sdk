//! Plays a script to a server and writes down what it answers.
//!
//! After each step under encryption the client sends a message of a number
//! that has no meaning. RFC 4253 section 11.4 has the server answer it in its
//! turn, at any time, so whatever comes before that answer belongs to the
//! step. What the channels carry comes when a program gives it, and is kept
//! by channel instead.

use std::collections::BTreeMap;

use super::fields::Writer;
use super::passages::{self as p, Passage};
use super::peer::{Heard, Peer};
use super::script::Script;
use super::step::{Fault, Kind, Login, Step, far};
use super::transcript::{Answer, End, Known, Transcript};
use super::wire::Wire;

/// The number of the message that ends a step's answers.
const PROBE: u8 = 18;

/// What the client gives every channel before it waits for its end.
const PLENTY: u32 = 1 << 21;

/// A channel as the client has it.
pub struct Slot {
    /// The server's number.
    pub recipient: u32,
    pub known: Known,
    /// The most data that the server may put into a packet.
    pub most: u32,
    /// A program runs in it.
    pub runs: bool,
    /// The client has sent its EOF.
    pub ended: bool,
    /// The client has sent its CLOSE.
    pub closed: bool,
}

pub struct Play<'a> {
    peer: &'a mut dyn Peer,
    pub script: &'a Script,
    login: &'a Login,
    pub wire: Wire,
    pub seen: Transcript,
    pub answers: Vec<Answer>,
    pub slots: BTreeMap<u32, Slot>,
    /// The step that each packet number was last used for.
    pub numbers: BTreeMap<u32, usize>,
    /// The number of the probe that waits for its answer.
    pub probe: Option<u32>,
    /// The window and the packet size of the channels the client asked for.
    pub asked: BTreeMap<u32, (u32, u32)>,
    pub logged_in: bool,
    /// The port that the server picked last to be forwarded.
    pub picked: u32,
    /// The connections that the client is making through the server, by
    /// channel.
    pub dialed: BTreeMap<u32, Dialed>,
}

pub struct Dialed {
    pub port: u32,
    /// The server has to answer.
    sure: bool,
}

/// Plays `script`; `secret` is what the client's key exchanges draw on.
pub fn play(script: &Script, peer: &mut dyn Peer, login: &Login, secret: [u8; 32]) -> Transcript {
    let identification = script.identification.as_bytes();
    peer.send(identification);
    let mut play = Play {
        peer,
        script,
        login,
        wire: Wire::new(script.suite, secret, identification),
        seen: Transcript::default(),
        answers: Vec::new(),
        slots: BTreeMap::new(),
        numbers: BTreeMap::new(),
        probe: None,
        asked: BTreeMap::new(),
        logged_in: false,
        // Nobody listens at this one.
        picked: 1,
        dialed: BTreeMap::new(),
    };
    play.steps();
    play.finish();
    play.seen
}

impl Play<'_> {
    pub fn send(&mut self, payload: &[u8]) {
        let packet = self.wire.seal(payload);
        self.peer.send(&packet);
    }

    /// Reads until `done`, or until the connection ends.
    fn until(&mut self, done: impl Fn(&Self) -> bool) {
        while self.seen.end.is_none() && !done(self) {
            match self.wire.open() {
                Ok(Some(payload)) => self.take(&payload),
                Ok(None) => match self.peer.receive() {
                    Heard::Octets(octets) => self.wire.feed(&octets),
                    Heard::Closed => self.seen.end = Some(End::Closed),
                    Heard::Silence => self.seen.end = Some(End::Silence),
                },
                Err(_) if !self.wire.heard() => self.seen.end = Some(End::Text),
                Err(broken) => {
                    self.wrong(p::PACKET, format!("{broken:?}"));
                    self.seen.end = Some(End::Silence);
                }
            }
        }
    }

    /// Notes that the channels of a new connection are there, once both are.
    pub fn connected(&mut self) {
        let there = |channel| self.slots.contains_key(&channel);
        self.dialed
            .retain(|&channel, _| !(there(channel) && there(far(channel))));
    }

    pub fn wrong(&mut self, passage: &'static Passage, what: String) {
        self.seen.wrong.insert((passage, what));
    }

    /// Sends the probe and reads up to its answer. A connection takes its
    /// time, so its channels are waited for too.
    fn settle(&mut self) {
        self.probe = Some(self.wire.sent);
        self.send(&Writer::message(PROBE).0);
        self.until(|play| play.probe.is_none() && !play.dialed.values().any(|dialed| dialed.sure));
    }

    fn steps(&mut self) {
        let mut last = 0;
        for (at, &(step, fault)) in self.script.steps.iter().enumerate() {
            if step == Step::NewKeys && self.wire.awaits {
                self.until(|play| !play.wire.awaits);
            }
            if self.seen.end.is_some() {
                break;
            }
            last = at;
            self.numbers.insert(self.wire.sent, at);
            self.step(step, fault);
            if self.wire.uncounted {
                break;
            }
            // The probe is not to be the packet that the server ignores.
            if !self.wire.keyed || self.wire.skipped {
                continue;
            }
            self.settle();
            // An answer that has not come by now comes no more.
            self.wire.awaits = false;
            let answers = std::mem::take(&mut self.answers);
            if let Step::Run(channel, _) = step
                && answers.contains(&Answer::Request(true))
                && let Some(slot) = self.slots.get_mut(&channel)
            {
                slot.runs = true;
            }
            if let Some(slot) = step.channel().and_then(|channel| self.slots.get(&channel)) {
                self.seen.known[at].closed |= slot.known.closed;
            }
            self.seen.answers.insert(at, answers);
        }
        if !self.wire.keyed || self.wire.uncounted {
            // Without a probe only time tells.
            self.until(|_| false);
            if self.seen.end == Some(End::Silence) {
                self.seen.end = None;
            }
        }
        self.seen.ended_at = self.seen.end.map(|_| last);
        let answers = self.seen.answers.entry(last).or_default();
        answers.append(&mut self.answers);
    }

    fn step(&mut self, step: Step, fault: Fault) {
        let slot = step.channel().and_then(|channel| self.slots.get(&channel));
        let slot = slot.filter(|slot| !slot.closed);
        // No server has so many channels.
        let recipient = slot.map_or(5000, |slot| slot.recipient);
        self.seen
            .known
            .push(slot.map(|slot| slot.known).unwrap_or_default());
        let suite = self.script.suite;
        let mut payload = step.payload(&self.wire, suite, self.login, recipient, self.picked);
        match fault {
            Fault::None => {}
            Fault::Cut(octets) => payload.truncate(payload.len().saturating_sub(octets).max(1)),
            Fault::Longer(octets) => payload.resize(payload.len() + octets, 0),
        }
        if let Step::Open {
            channel,
            kind,
            window,
            most,
        } = step
        {
            self.asked.insert(channel, (window, most));
            if let Kind::Forward(port) = kind {
                let dialed = Dialed {
                    port: port.number(self.picked),
                    sure: self.logged_in && !self.wire.exchanging && fault == Fault::None,
                };
                self.dialed.insert(channel, dialed);
            }
        }
        self.send(&payload);
        if fault == Fault::None {
            self.account(step);
        }
    }

    /// Counts what `step` does to its channel.
    fn account(&mut self, step: Step) {
        let slot = step
            .channel()
            .and_then(|channel| self.slots.get_mut(&channel));
        let Some(slot) = slot.filter(|slot| !slot.closed) else {
            return;
        };
        match step {
            Step::Data { len, .. } | Step::Extended { len, .. } => {
                slot.known.room = slot.known.room.saturating_sub(u64::from(len));
            }
            Step::Adjust(_, octets) => slot.known.granted += u64::from(octets),
            Step::Eof(_) => slot.ended = true,
            Step::Close(_) => slot.closed = true,
            _ => {}
        }
    }

    /// Lets every program end and closes every channel, then the connection.
    fn finish(&mut self) {
        if self.seen.end.is_some() || self.wire.uncounted {
            return;
        }
        if self.wire.keyed && !self.wire.exchanging {
            self.close_channels();
            self.seen.finished = self.seen.end.is_none();
        }
        if self.seen.end.is_none() {
            if self.wire.skipped {
                self.step(Step::Ignore, Fault::None);
            }
            self.step(Step::Disconnect, Fault::None);
            self.peer.end();
            self.until(|_| false);
            if self.seen.end.take() == Some(End::Silence) {
                self.wrong(p::DISCONNECT, "stays open after DISCONNECT".to_owned());
            }
        }
    }

    fn close_channels(&mut self) {
        let live: Vec<u32> = (self.slots.iter())
            .filter(|(_, slot)| !slot.closed)
            .map(|(&channel, _)| channel)
            .collect();
        let running: Vec<u32> = (live.iter().copied())
            .filter(|channel| self.slots[channel].runs)
            .collect();
        // Both ends of a connection have to end before either is closed.
        for &channel in &running {
            if self.slots[&channel].known.granted < u64::from(PLENTY) {
                self.step(Step::Adjust(channel, PLENTY), Fault::None);
            }
            if !self.slots[&channel].ended {
                self.step(Step::Eof(channel), Fault::None);
            }
        }
        for &channel in &running {
            self.until(|play| play.seen.streams[&channel].closed);
        }
        for &channel in &live {
            self.step(Step::Close(channel), Fault::None);
        }
        self.until(|play| play.seen.streams.values().all(|stream| stream.closed));
        self.settle();
    }
}
