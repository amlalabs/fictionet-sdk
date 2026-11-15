//! Loss detection and congestion control, RFC 9002.
//!
//! [`Recovery`] is one machine. It is stepped with a packet that was sent,
//! with the ranges of an ACK frame and then the frame's end, with a fact
//! about the handshake, or with the time. It keeps the sent packets, finds
//! the lost ones, and keeps the loss detection timer. After every step it
//! says when it next wants the time and how many bytes may be in flight.
//! What became of each packet, and which space to probe when the timer
//! ran out, it keeps until its holder pulls them, one at a time.
//!
//! The functions follow the pseudocode of RFC 9002 Appendix A and B, and
//! are named for it in their comments. The window belongs to a
//! [`Controller`], a type parameter: [`NewReno`] is Appendix B itself,
//! [`Cubic`] is RFC 9438, and [`Bbr`] is BBR version 3.
//!
//! Every time is a [`Time`] and every duration is in nanoseconds.

mod bbr;
mod control;
mod cubic;
mod math;
mod new_reno;
mod rtt;
mod sent;

use fictionet_core::{Fork, Time};

pub use bbr::{Bbr, BbrMark, BbrState};
pub use control::{Controller, Flight, Flown};
pub use cubic::Cubic;
pub use new_reno::NewReno;
pub use rtt::{INITIAL_RTT, Rtt};

use math::{after, mul_div, since};
use sent::{Fate, Sent, Slot};

/// kPacketThreshold: a packet is lost once one sent this many packets
/// after it has been acknowledged.
pub const PACKET_THRESHOLD: u64 = 3;

/// kGranularity: the timer's granularity, 1 ms.
pub const GRANULARITY: u64 = 1_000_000;

/// kPersistentCongestionThreshold, in probe timeouts.
pub const PERSISTENT_CONGESTION_THRESHOLD: u64 = 3;

/// A packet number space.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Space {
    /// Initial packets.
    Initial,
    /// Handshake packets.
    Handshake,
    /// 0-RTT and 1-RTT packets.
    Application,
}

impl Space {
    /// The three spaces, in the order the pseudocode visits them.
    pub const ALL: [Space; 3] = [Space::Initial, Space::Handshake, Space::Application];
}

/// Which end of the connection this is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum Role {
    /// The end that opened the connection.
    Client,
    /// The end that accepted it.
    Server,
}

/// A packet that was sent: the parameters of `OnPacketSent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packet {
    /// Its packet number space.
    pub space: Space,
    /// Its packet number, above every number sent in the space before.
    pub number: u64,
    /// Its size, with QUIC's framing and without UDP or IP.
    pub bytes: u16,
    /// True when it holds a frame other than ACK, PADDING, and
    /// CONNECTION_CLOSE.
    pub ack_eliciting: bool,
    /// True when it counts toward bytes in flight: it is ack-eliciting or
    /// holds PADDING.
    pub in_flight: bool,
}

/// One input to the machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// A packet was sent (`OnPacketSent`).
    Sent(Packet),
    /// One range of an ACK frame: the peer acknowledges every packet
    /// numbered `first` to `last`. A frame's ranges come in any order and
    /// are followed by [`Input::Ack`].
    AckRange {
        /// The space the frame came in.
        space: Space,
        /// The lowest number of the range.
        first: u64,
        /// The highest number of the range.
        last: u64,
    },
    /// The end of the ACK frame whose ranges were just given
    /// (`OnAckReceived`).
    Ack {
        /// The space the frame came in.
        space: Space,
        /// The frame's acknowledgment delay, decoded to nanoseconds.
        delay: u64,
        /// The frame's ECN-CE count, when it has ECN counts.
        ce: Option<u64>,
    },
    /// The time has come (`OnLossDetectionTimeout`, when the deadline has
    /// passed).
    Time,
    /// Give what became of one packet, or the space to probe.
    Pull,
    /// Handshake keys are available.
    HandshakeKeys,
    /// The handshake is confirmed.
    Confirmed,
    /// The peer's max_ack_delay transport parameter, in nanoseconds.
    MaxAckDelay(u64),
    /// True when the anti-amplification limit stops a server from sending,
    /// and false when a datagram arrives and lifts it
    /// (`OnDatagramReceived`).
    Blocked(bool),
    /// True while the sender has less to send than the window allows, or
    /// is held by flow control (`IsAppOrFlowControlLimited`).
    Limited(bool),
    /// The keys of a space were dropped (`OnPacketNumberSpaceDiscarded`).
    Discard(Space),
}

/// What a pull gave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gave {
    /// Nothing.
    Nothing,
    /// A packet was acknowledged.
    Acked {
        /// Its space.
        space: Space,
        /// Its packet number.
        number: u64,
    },
    /// A packet was declared lost.
    Lost {
        /// Its space.
        space: Space,
        /// Its packet number.
        number: u64,
    },
    /// The probe timeout ran out: send one or two ack-eliciting packets in
    /// this space, outside the window.
    Probe(Space),
}

/// What a step returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Output {
    /// The answer to a pull.
    pub gave: Gave,
    /// True when a pull would give something.
    pub ready: bool,
    /// The loss detection timer: when to step with [`Input::Time`].
    pub deadline: Option<Time>,
    /// The congestion window.
    pub window: u64,
    /// The bytes in flight.
    pub in_flight: u64,
    /// The rate to send at, in bytes per second, when the controller sets
    /// one.
    pub pace: Option<u64>,
}

/// An input the machine refused. A refused input changes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The packet's number is not above the last one sent in its space.
    Order,
    /// The acknowledgment names a packet that was never sent.
    Unsent,
    /// The range's first number is above its last.
    Range,
    /// The end of an ACK frame with no ranges before it, or a range in one
    /// space while a frame of another space is open.
    Frame,
    /// The space was discarded, or it is the application space and cannot
    /// be.
    Space,
}

/// One value for each packet number space.
#[derive(Clone, Debug, Fork)]
struct Spaces<T> {
    initial: T,
    handshake: T,
    application: T,
}

impl<T> Spaces<T> {
    fn get(&self, space: Space) -> &T {
        match space {
            Space::Initial => &self.initial,
            Space::Handshake => &self.handshake,
            Space::Application => &self.application,
        }
    }

    fn get_mut(&mut self, space: Space) -> &mut T {
        match space {
            Space::Initial => &mut self.initial,
            Space::Handshake => &mut self.handshake,
            Space::Application => &mut self.application,
        }
    }
}

/// The loss detection state of one space.
#[derive(Clone, Debug, Fork)]
struct Numbers<M> {
    /// sent_packets.
    sent: Sent<M>,
    /// The highest packet number sent.
    largest_sent: Option<u64>,
    /// largest_acked_packet. `None` is the pseudocode's infinite.
    largest_acked: Option<u64>,
    /// time_of_last_ack_eliciting_packet.
    last_eliciting: Time,
    /// loss_time. `None` is the pseudocode's zero.
    loss_time: Option<Time>,
    /// The ack-eliciting packets in flight.
    eliciting: u64,
    /// ecn_ce_counters.
    ce: u64,
    /// True once the space is discarded.
    discarded: bool,
}

impl<M> Numbers<M> {
    fn new() -> Self {
        Numbers {
            sent: Sent::new(),
            largest_sent: None,
            largest_acked: None,
            last_eliciting: Time(0),
            loss_time: None,
            eliciting: 0,
            ce: 0,
            discarded: false,
        }
    }
}

/// An ACK frame whose ranges are being given.
#[derive(Clone, Copy, Debug, Fork)]
struct Open {
    space: Space,
    /// The highest number any range named: the frame's largest
    /// acknowledged.
    largest: u64,
    /// The lowest and highest newly acknowledged packet numbers.
    fresh: Option<(u64, u64)>,
    /// When the highest newly acknowledged packet was sent.
    newest_sent: Time,
    /// True when a newly acknowledged packet was ack-eliciting.
    eliciting: bool,
}

/// Loss detection and congestion control for one connection, with the
/// congestion controller `C`.
#[derive(Clone, Debug, Fork)]
pub struct Recovery<C: Controller> {
    role: Role,
    controller: C,
    spaces: Spaces<Numbers<C::Mark>>,
    rtt: Rtt,
    /// loss_detection_timer.
    timer: Option<Time>,
    /// pto_count.
    pto_count: u32,
    /// bytes_in_flight.
    in_flight: u64,
    /// max_ack_delay.
    max_ack_delay: u64,
    handshake_keys: bool,
    confirmed: bool,
    /// True once an ACK frame came in the handshake space.
    handshake_acked: bool,
    blocked: bool,
    limited: bool,
    /// The ACK frame being given, range by range.
    open: Option<Open>,
    /// The space to probe, until it is pulled.
    probe: Option<Space>,
}

impl<C: Controller> Recovery<C> {
    /// A machine for a new connection (Appendix A.4 and B.3).
    pub fn new(role: Role, controller: C) -> Self {
        Recovery {
            role,
            controller,
            spaces: Spaces {
                initial: Numbers::new(),
                handshake: Numbers::new(),
                application: Numbers::new(),
            },
            rtt: Rtt::new(),
            timer: None,
            pto_count: 0,
            in_flight: 0,
            max_ack_delay: 0,
            handshake_keys: false,
            confirmed: false,
            handshake_acked: false,
            blocked: false,
            limited: false,
            open: None,
            probe: None,
        }
    }

    /// The congestion controller.
    pub fn controller(&self) -> &C {
        &self.controller
    }

    /// The round-trip time estimate.
    pub fn rtt(&self) -> &Rtt {
        &self.rtt
    }

    /// pto_count: the probe timeouts since the last acknowledgment.
    pub fn pto_count(&self) -> u32 {
        self.pto_count
    }

    /// Takes one input at the time `now`.
    pub fn step(&mut self, now: Time, input: Input) -> Result<Output, Error> {
        let mut gave = Gave::Nothing;
        match input {
            Input::Sent(packet) => self.sent(now, packet)?,
            Input::AckRange { space, first, last } => self.range(space, first, last)?,
            Input::Ack { space, delay, ce } => self.ack(now, space, delay, ce)?,
            Input::Time => {
                if self.timer.is_some_and(|at| at <= now) {
                    self.timeout(now);
                }
            }
            Input::Pull => gave = self.pull(),
            Input::HandshakeKeys => self.handshake_keys = true,
            Input::Confirmed => {
                self.confirmed = true;
                self.arm(now);
            }
            Input::MaxAckDelay(delay) => self.max_ack_delay = delay,
            Input::Blocked(blocked) => {
                self.blocked = blocked;
                self.arm(now);
            }
            Input::Limited(limited) => self.limited = limited,
            Input::Discard(space) => self.discard(now, space)?,
        }
        Ok(Output {
            gave,
            ready: self.probe.is_some()
                || Space::ALL.iter().any(|&s| self.spaces.get(s).sent.ready()),
            deadline: self.timer,
            window: self.controller.window(),
            in_flight: self.in_flight,
            pace: self.controller.pace(),
        })
    }

    fn flight(&self, sample: Option<u64>) -> Flight {
        Flight {
            in_flight: self.in_flight,
            limited: self.limited,
            rtt: self.rtt,
            sample,
        }
    }

    /// `OnPacketSent`.
    fn sent(&mut self, now: Time, packet: Packet) -> Result<(), Error> {
        let flight = self.flight(None);
        let numbers = self.spaces.get_mut(packet.space);
        if numbers.discarded {
            return Err(Error::Space);
        }
        if numbers
            .largest_sent
            .is_some_and(|last| packet.number <= last)
        {
            return Err(Error::Order);
        }
        numbers.largest_sent = Some(packet.number);
        let bytes = u64::from(packet.bytes);
        let mark = packet
            .in_flight
            .then(|| self.controller.sent(now, bytes, &flight));
        numbers.sent.push(Slot {
            number: packet.number,
            time: now,
            bytes: packet.bytes,
            eliciting: packet.ack_eliciting,
            mark,
            fate: Fate::Out,
        });
        if packet.in_flight {
            if packet.ack_eliciting {
                numbers.last_eliciting = now;
                numbers.eliciting = numbers.eliciting.saturating_add(1);
            }
            // OnPacketSentCC.
            self.in_flight = self.in_flight.saturating_add(bytes);
            self.arm(now);
        }
        Ok(())
    }

    /// One range of an ACK frame: the part of
    /// `DetectAndRemoveAckedPackets` that finds the newly acknowledged.
    fn range(&mut self, space: Space, first: u64, last: u64) -> Result<(), Error> {
        if first > last {
            return Err(Error::Range);
        }
        let numbers = self.spaces.get_mut(space);
        if numbers.discarded {
            return Err(Error::Space);
        }
        if numbers.largest_sent.is_none_or(|sent| last > sent) {
            return Err(Error::Unsent);
        }
        let mut open = match self.open {
            Some(open) if open.space == space => open,
            Some(_) => return Err(Error::Frame),
            None => Open {
                space,
                largest: last,
                fresh: None,
                newest_sent: Time(0),
                eliciting: false,
            },
        };
        open.largest = open.largest.max(last);
        let from = numbers.sent.place(first);
        for (_, slot) in numbers.sent.from(from) {
            if slot.number > last {
                break;
            }
            if slot.fate != Fate::Out {
                continue;
            }
            slot.fate = Fate::Fresh;
            open.eliciting |= slot.eliciting;
            open.fresh = Some(match open.fresh {
                Some((low, high)) => (low.min(slot.number), high.max(slot.number)),
                None => (slot.number, slot.number),
            });
            if open.fresh.is_some_and(|(_, high)| high == slot.number) {
                open.newest_sent = slot.time;
            }
        }
        self.open = Some(open);
        Ok(())
    }

    /// `OnAckReceived`.
    fn ack(&mut self, now: Time, space: Space, delay: u64, ce: Option<u64>) -> Result<(), Error> {
        let open = match self.open {
            Some(open) if open.space == space => open,
            _ => return Err(Error::Frame),
        };
        self.open = None;
        let numbers = self.spaces.get_mut(space);
        numbers.largest_acked = numbers.largest_acked.max(Some(open.largest));
        if space == Space::Handshake {
            self.handshake_acked = true;
        }
        // Nothing to do if there are no newly acked packets.
        let Some((low, high)) = open.fresh else {
            return Ok(());
        };
        // Update the RTT if the largest acknowledged is newly acked and
        // at least one ack-eliciting packet was newly acked.
        let mut sample = None;
        if high == open.largest && open.eliciting {
            let latest = since(now, open.newest_sent);
            let limit = self.confirmed.then_some(self.max_ack_delay);
            self.rtt.update(now, latest, delay, limit);
            sample = Some(latest);
        }
        // ProcessECN. The packet whose send time dates the event is the
        // highest one this frame newly acknowledges.
        if let Some(ce) = ce
            && ce > numbers.ce
        {
            numbers.ce = ce;
            let flight = self.flight(sample);
            self.controller.congestion(now, open.newest_sent, &flight);
        }
        self.detect(now, space, sample);
        self.acked(now, space, low, high, sample);
        // Reset pto_count unless the client is unsure whether the server
        // has validated the client's address.
        if self.validated() {
            self.pto_count = 0;
        }
        self.arm(now);
        Ok(())
    }

    /// `OnPacketsAcked`, over the packets the open frame newly
    /// acknowledged, which lie between the numbers `low` and `high`.
    fn acked(&mut self, now: Time, space: Space, low: u64, high: u64, sample: Option<u64>) {
        let mut flight = self.flight(sample);
        let numbers = self.spaces.get_mut(space);
        let from = numbers.sent.place(low);
        let mut first = None;
        let mut count: usize = 0;
        for (place, slot) in numbers.sent.from(from) {
            if slot.number > high {
                break;
            }
            if slot.fate != Fate::Fresh {
                continue;
            }
            slot.fate = Fate::Acked;
            first = first.or(Some(place));
            count = count.saturating_add(1);
            let Some(mark) = slot.mark else {
                continue;
            };
            let bytes = u64::from(slot.bytes);
            flight.in_flight = flight.in_flight.saturating_sub(bytes);
            if slot.eliciting {
                numbers.eliciting = numbers.eliciting.saturating_sub(1);
            }
            let packet = Flown {
                sent: slot.time,
                bytes,
                mark,
            };
            self.controller.acked(now, &packet, &flight);
        }
        if let Some(first) = first {
            numbers.sent.tell(first, count);
        }
        self.in_flight = flight.in_flight;
        self.controller.ack_end(now, &flight);
    }

    /// `DetectAndRemoveLostPackets`, then `OnPacketsLost` over what it
    /// found.
    fn detect(&mut self, now: Time, space: Space, sample: Option<u64>) {
        let mut flight = self.flight(sample);
        let period = self.persistent_period();
        let first_sample = self.rtt.first;
        let numbers = self.spaces.get_mut(space);
        let Some(largest) = numbers.largest_acked else {
            return;
        };
        numbers.loss_time = None;
        // kTimeThreshold is 9/8.
        let delay = mul_div(self.rtt.latest.max(self.rtt.smoothed), 9, 8).max(GRANULARITY);
        // sent_time_of_last_loss.
        let mut last_loss = None;
        // The send time of the first of a run of lost ack-eliciting
        // packets with no acknowledged packet among them.
        let mut run: Option<Time> = None;
        let mut persistent = false;
        let mut loss_time: Option<Time> = None;
        let mut eliciting = numbers.eliciting;
        let mut first = None;
        let mut count: usize = 0;
        for (place, slot) in numbers.sent.from(0) {
            if slot.number > largest {
                break;
            }
            match slot.fate {
                Fate::Fresh | Fate::Acked | Fate::AckedTold => {
                    run = None;
                    continue;
                }
                Fate::Lost | Fate::LostTold => continue,
                Fate::Out => {}
            }
            let due = after(slot.time, delay);
            let behind = largest >= slot.number.saturating_add(PACKET_THRESHOLD);
            if due > now && !behind {
                loss_time = Some(loss_time.map_or(due, |time| time.min(due)));
                continue;
            }
            slot.fate = Fate::Lost;
            first = first.or(Some(place));
            count = count.saturating_add(1);
            if let Some(mark) = slot.mark {
                let bytes = u64::from(slot.bytes);
                flight.in_flight = flight.in_flight.saturating_sub(bytes);
                last_loss = last_loss.max(Some(slot.time));
                if slot.eliciting {
                    eliciting = eliciting.saturating_sub(1);
                }
                let packet = Flown {
                    sent: slot.time,
                    bytes,
                    mark,
                };
                self.controller.lost(now, &packet, &flight);
            }
            // Persistent congestion counts only ack-eliciting packets sent
            // after the first RTT sample.
            if slot.eliciting && first_sample.is_some_and(|first| slot.time > first) {
                match run {
                    Some(start) => persistent |= since(slot.time, start) > period,
                    None => run = Some(slot.time),
                }
            }
        }
        numbers.loss_time = loss_time;
        numbers.eliciting = eliciting;
        if let Some(first) = first {
            numbers.sent.tell(first, count);
        }
        self.in_flight = flight.in_flight;
        if let Some(sent) = last_loss {
            self.controller.congestion(now, sent, &flight);
        }
        if persistent {
            self.controller.persistent(now, &flight);
        }
    }

    /// The persistent congestion duration, RFC 9002 section 7.6.1.
    fn persistent_period(&self) -> u64 {
        self.rtt
            .smoothed
            .saturating_add(self.rtt.var.saturating_mul(4).max(GRANULARITY))
            .saturating_add(self.max_ack_delay)
            .saturating_mul(PERSISTENT_CONGESTION_THRESHOLD)
    }

    /// Gives what became of one packet, lowest space and number first, and
    /// after those the space to probe.
    fn pull(&mut self) -> Gave {
        for space in Space::ALL {
            if let Some((number, acked)) = self.spaces.get_mut(space).sent.give() {
                return if acked {
                    Gave::Acked { space, number }
                } else {
                    Gave::Lost { space, number }
                };
            }
        }
        match self.probe.take() {
            Some(space) => Gave::Probe(space),
            None => Gave::Nothing,
        }
    }

    /// `PeerCompletedAddressValidation`.
    fn validated(&self) -> bool {
        self.role == Role::Server || self.handshake_acked || self.confirmed
    }

    /// The ack-eliciting packets in flight, in every space.
    fn eliciting(&self) -> u64 {
        Space::ALL.iter().fold(0, |sum: u64, &space| {
            sum.saturating_add(self.spaces.get(space).eliciting)
        })
    }

    /// `GetLossTimeAndSpace`: the earliest loss time that is set, and its
    /// space. Of two equal times, the earlier space.
    fn loss_time(&self) -> Option<(Time, Space)> {
        let mut earliest: Option<(Time, Space)> = None;
        for space in Space::ALL {
            if let Some(time) = self.spaces.get(space).loss_time
                && earliest.is_none_or(|(least, _)| time < least)
            {
                earliest = Some((time, space));
            }
        }
        earliest
    }

    /// `GetPtoTimeAndSpace`. `None` is the pseudocode's infinite.
    fn pto(&self, now: Time) -> (Option<Time>, Space) {
        let backoff = 1u64.checked_shl(self.pto_count).unwrap_or(u64::MAX);
        let mut duration = self
            .rtt
            .smoothed
            .saturating_add(self.rtt.var.saturating_mul(4).max(GRANULARITY))
            .saturating_mul(backoff);
        // Anti-deadlock PTO starts from the current time.
        if self.eliciting() == 0 {
            let space = if self.handshake_keys {
                Space::Handshake
            } else {
                Space::Initial
            };
            return (Some(after(now, duration)), space);
        }
        let mut timeout = None;
        let mut pto_space = Space::Initial;
        for space in Space::ALL {
            let numbers = self.spaces.get(space);
            if numbers.eliciting == 0 {
                continue;
            }
            if space == Space::Application {
                // Skip Application Data until handshake confirmed.
                if !self.confirmed {
                    return (timeout, pto_space);
                }
                // Include max_ack_delay and backoff for Application Data.
                duration = duration.saturating_add(self.max_ack_delay.saturating_mul(backoff));
            }
            let time = after(numbers.last_eliciting, duration);
            if timeout.is_none_or(|least| time < least) {
                timeout = Some(time);
                pto_space = space;
            }
        }
        (timeout, pto_space)
    }

    /// `SetLossDetectionTimer`.
    fn arm(&mut self, now: Time) {
        if let Some((time, _)) = self.loss_time() {
            // Time threshold loss detection.
            self.timer = Some(time);
            return;
        }
        if self.blocked {
            // The server's timer is not set if nothing can be sent.
            self.timer = None;
            return;
        }
        if self.eliciting() == 0 && self.validated() {
            // There is nothing to detect lost, so no timer is set.
            self.timer = None;
            return;
        }
        self.timer = self.pto(now).0;
    }

    /// `OnLossDetectionTimeout`.
    fn timeout(&mut self, now: Time) {
        if let Some((_, space)) = self.loss_time() {
            // Time threshold loss detection.
            self.detect(now, space, None);
            self.arm(now);
            return;
        }
        // With nothing ack-eliciting in flight this is the client's
        // anti-deadlock packet. Otherwise it is a probe.
        self.probe = Some(self.pto(now).1);
        self.pto_count = self.pto_count.saturating_add(1);
        self.arm(now);
    }

    /// `OnPacketNumberSpaceDiscarded`. What became of the space's packets
    /// and was not yet pulled is forgotten with them.
    fn discard(&mut self, now: Time, space: Space) -> Result<(), Error> {
        if space == Space::Application {
            return Err(Error::Space);
        }
        let numbers = self.spaces.get_mut(space);
        if numbers.discarded {
            return Err(Error::Space);
        }
        // RemoveFromBytesInFlight.
        for slot in numbers.sent.iter() {
            if slot.mark.is_some() && matches!(slot.fate, Fate::Out | Fate::Fresh) {
                self.in_flight = self.in_flight.saturating_sub(u64::from(slot.bytes));
            }
        }
        numbers.sent.clear();
        numbers.discarded = true;
        numbers.eliciting = 0;
        // Reset the loss detection and PTO timer.
        numbers.last_eliciting = Time(0);
        numbers.loss_time = None;
        if self.open.is_some_and(|open| open.space == space) {
            self.open = None;
        }
        if self.probe == Some(space) {
            self.probe = None;
        }
        self.pto_count = 0;
        self.arm(now);
        Ok(())
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    fn any_time() -> Time {
        Time(kani::any())
    }

    /// A machine with any timer state and no packets in its tables.
    fn any_timers() -> Recovery<NewReno> {
        let role = if kani::any() {
            Role::Server
        } else {
            Role::Client
        };
        let mut machine = Recovery::new(role, NewReno::new(1200));
        for space in Space::ALL {
            let numbers = machine.spaces.get_mut(space);
            numbers.last_eliciting = any_time();
            numbers.loss_time = kani::any::<bool>().then(any_time);
            numbers.eliciting = kani::any();
        }
        machine.rtt.smoothed = kani::any();
        machine.rtt.var = kani::any();
        machine.pto_count = kani::any();
        machine.max_ack_delay = kani::any();
        machine.handshake_keys = kani::any();
        machine.confirmed = kani::any();
        machine.handshake_acked = kani::any();
        machine.blocked = kani::any();
        machine
    }

    /// `u64::MAX` when `wide` does not fit: every time and duration of the
    /// machine stops at the last moment there is.
    fn stop(wide: u128) -> u128 {
        wide.min(u128::from(u64::MAX))
    }

    /// The probe timeout of `space` as RFC 9002 Appendix A.8 computes it
    /// in `GetPtoTimeAndSpace`, in wide integers: from `from`, the
    /// smoothed RTT plus the larger of four times its variation and the
    /// granularity, with max_ack_delay added for the application space,
    /// all doubled for each timeout so far.
    fn pto_of(machine: &Recovery<NewReno>, space: Space, from: Time) -> u128 {
        // Doubled pto_count times. Past 63 doublings anything but zero
        // is beyond the last moment.
        let backed_off = |nanos: u128| {
            if machine.pto_count < 64 {
                stop(nanos << machine.pto_count)
            } else if nanos == 0 {
                0
            } else {
                u128::from(u64::MAX)
            }
        };
        let base = stop(
            u128::from(machine.rtt.smoothed)
                + stop(4 * u128::from(machine.rtt.var)).max(u128::from(GRANULARITY)),
        );
        let mut duration = backed_off(base);
        if space == Space::Application {
            duration = stop(duration + backed_off(u128::from(machine.max_ack_delay)));
        }
        stop(u128::from(from.0) + duration)
    }

    /// True when `GetPtoTimeAndSpace` considers `space`: it has an
    /// ack-eliciting packet in flight, and it is not the application
    /// space before the handshake is confirmed.
    fn considered(machine: &Recovery<NewReno>, space: Space) -> bool {
        machine.spaces.get(space).eliciting != 0
            && (space != Space::Application || machine.confirmed)
    }

    /// `SetLossDetectionTimer` sets what RFC 9002 Appendix A.8 says, from
    /// any state of the timers, at any time. The pseudocode is written
    /// out here in wide integers.
    #[kani::proof]
    fn the_timer_follows_appendix_a() {
        let mut machine = any_timers();
        let now = any_time();
        machine.arm(now);

        let loss_time = |space| machine.spaces.get(space).loss_time;
        let eliciting = |space| machine.spaces.get(space).eliciting != 0;
        // GetLossTimeAndSpace: the earliest loss time that is set.
        let mut earliest: Option<Time> = None;
        for space in Space::ALL {
            if let Some(time) = loss_time(space) {
                earliest = Some(match earliest {
                    Some(least) if least <= time => least,
                    _ => time,
                });
            }
        }
        if earliest.is_some() {
            assert!(machine.timer == earliest);
            return;
        }
        if machine.blocked {
            assert!(machine.timer.is_none());
            return;
        }
        let any_eliciting = Space::ALL.iter().any(|&space| eliciting(space));
        let validated =
            machine.role == Role::Server || machine.handshake_acked || machine.confirmed;
        if !any_eliciting && validated {
            assert!(machine.timer.is_none());
            return;
        }
        // GetPtoTimeAndSpace.
        let timer = machine.timer.map(|at| u128::from(at.0));
        if !any_eliciting {
            // Anti-deadlock PTO starts from the current time.
            assert!(timer == Some(pto_of(&machine, Space::Initial, now)));
            return;
        }
        let mut timeout: Option<u128> = None;
        for space in Space::ALL {
            if considered(&machine, space) {
                let time = pto_of(&machine, space, machine.spaces.get(space).last_eliciting);
                timeout = Some(match timeout {
                    Some(least) if least <= time => least,
                    _ => time,
                });
            }
        }
        assert!(timer == timeout);
    }

    /// `GetPtoTimeAndSpace` names the space Appendix A.8 names, from any
    /// state of the timers: the space of the client's anti-deadlock
    /// packet when nothing ack-eliciting is in flight, and otherwise the
    /// space whose probe timeout is earliest. `OnLossDetectionTimeout`
    /// probes the space it names.
    #[kani::proof]
    fn the_probe_space_follows_appendix_a() {
        let machine = any_timers();
        let (_, space) = machine.pto(any_time());

        let eliciting = |space| machine.spaces.get(space).eliciting != 0;
        if !Space::ALL.iter().any(|&space| eliciting(space)) {
            // The anti-deadlock packet.
            let expected = if machine.handshake_keys {
                Space::Handshake
            } else {
                Space::Initial
            };
            assert!(space == expected);
            return;
        }
        // With no space to consider the pseudocode names Initial.
        if !Space::ALL.iter().any(|&space| considered(&machine, space)) {
            assert!(space == Space::Initial);
            return;
        }
        // The earliest, and of two equal ones the earlier space.
        assert!(considered(&machine, space));
        let time = |space| pto_of(&machine, space, machine.spaces.get(space).last_eliciting);
        for other in Space::ALL {
            if considered(&machine, other) {
                assert!(time(space) <= time(other));
                if other < space {
                    assert!(time(space) < time(other));
                }
            }
        }
    }
}
