//! The engine's deadline: the earliest moment at which a later clock alone
//! makes the engine do something (`IpSpec.Machine.deadline`,
//! `IpDeadline.lean`).
//!
//! A tick always writes the clock and the two error credits. Besides those
//! it does four things, each at a moment the state names: it releases an
//! Identification one MDL after it was taken, releases a sent packet two
//! MDLs after it was sent, removes a reassembly at its timeout, and queues a
//! Path MTU aging notice at the next multiple of the aging interval after
//! the row's base. `Ip::deadline` is the earliest of those moments. A tick
//! to any moment before it changes nothing else, so a caller that holds the
//! engine need not tick it until then.
//!
//! One more thing waits on time, outside the tick: an ICMPv6 error at the
//! head of the outgoing queue goes only with a whole error of send credit
//! (`Ip::emit_icmp`, RFC 4443 2.4(f)). `Ip::credit_due` is the moment a tick
//! first refills that much.
//!
//! Neither function adds to a time without checking the sum fits: a moment
//! past the last value of the 64-bit clock is reported as never, since no
//! clock reaches it.

use crate::buffer::Buffer;
use crate::engine::{IcmpOutgoing, Ip, Key, PathMtu, Reassembly};

/// The earlier of two moments; `None` is never (`IpSpec.sooner`).
fn sooner(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match a {
        None => b,
        Some(x) => match b {
            None => a,
            Some(y) => {
                if x <= y {
                    a
                } else {
                    b
                }
            }
        },
    }
}

/// The moment `life` after `at`, or `None` when it is past the last value
/// of the clock.
fn after(at: u64, life: u64) -> Option<u64> {
    if life > u64::MAX - at {
        None
    } else {
        Some(at + life)
    }
}

/// The largest of three times.
fn latest(a: u64, b: u64, c: u64) -> u64 {
    let ab = if a > b { a } else { b };
    if ab > c { ab } else { c }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// When the oldest Identification in use is released. The ring holds
    /// them in the order taken, so the oldest is the first to go.
    fn recent_due(&self) -> Option<u64> {
        match self.recent.get(0) {
            Some(e) => after(e.at, self.config.mdl()),
            None => None,
        }
    }

    /// When the oldest sent packet kept is released.
    fn sent_due(&self) -> Option<u64> {
        match self.sent.get(0) {
            Some(p) => after(p.at, self.config.sent_life()),
            None => None,
        }
    }

    /// When the reassembly `r` times out (`IpSpec.due`).
    fn slot_ends(&self, r: &Reassembly<B>) -> Option<u64> {
        let timeout = match r.key {
            Key::V4 { .. } => self.config.timeout4 as u64,
            Key::V6 { .. } => 60000,
        };
        after(r.first, timeout)
    }

    /// `slot_ends` of the reassembly in row `row`.
    fn slot_ends_at(&self, row: usize) -> Option<u64> {
        match self.slots.get(row) {
            Some(r) => self.slot_ends(r),
            None => None,
        }
    }

    /// The row after `row` in the chain of reassemblies.
    fn slot_after(&self, row: usize) -> usize {
        self.slots.next(row)
    }

    /// The row of the first reassembly in the chain.
    fn slot_head(&self) -> usize {
        self.slot_chain.head
    }

    /// How many reassemblies are held.
    fn slot_count(&self) -> usize {
        self.slot_chain.len
    }

    /// When the first reassembly times out.
    fn slots_due(&self) -> Option<u64> {
        let mut first = None;
        let mut row = self.slot_head();
        let mut k = 0;
        while k < self.slot_count() {
            first = sooner(first, self.slot_ends_at(row));
            row = self.slot_after(row);
            k += 1;
        }
        first
    }

    /// When the next aging notice of the Path MTU row `e` is due
    /// (`IpSpec.agingAt`): the next multiple of the aging interval after
    /// the row's base that the clock has not reached. `None` for a row that
    /// does not age (`age_due_from`'s tests).
    fn ages_at(&self, e: &PathMtu) -> Option<u64> {
        let age = match self.config.pmtu_age {
            Some(age) => age as u64,
            None => return None,
        };
        let ipv6 = e.destination.is_v6();
        let enabled = if ipv6 {
            self.config.discover6
        } else {
            self.config.discover4
        };
        let first = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        if !enabled {
            return None;
        }
        if e.mtu >= first {
            return None;
        }
        let probe = self.config.probe_interval as u64;
        let floor = if probe > 300000 { probe } else { 300000 };
        let interval = if age > floor { age } else { floor };
        let error = match e.last_error {
            Some(t) => t,
            None => 0,
        };
        let increase = match e.last_increase {
            Some(t) => t,
            None => 0,
        };
        let probed = match e.last_probe {
            Some(t) => t,
            None => 0,
        };
        let base = latest(error, increase, probed);
        if self.now > base {
            // Part of an interval has run: the rest of it from the clock.
            let run = (self.now - base) % interval;
            after(self.now, interval - run)
        } else {
            after(base, interval)
        }
    }

    /// When the first Path MTU aging notice is due.
    fn aging_due_at(&self) -> Option<u64> {
        let mut first = None;
        let mut i = 0;
        while i < self.paths.len() {
            let (present, e) = self.path_at(i);
            if present {
                first = sooner(first, self.ages_at(&e));
            }
            i += 1;
        }
        first
    }

    /// The earliest moment a tick does more than move the clock and refill
    /// the error credits (`IpSpec.Machine.deadline`): it releases an
    /// Identification or a sent packet, removes a reassembly, or queues a
    /// Path MTU aging notice. `None` when nothing held does any of these at
    /// a moment the clock can reach.
    pub fn deadline(&self) -> Option<u64> {
        sooner(
            self.recent_due(),
            sooner(
                self.sent_due(),
                sooner(self.slots_due(), self.aging_due_at()),
            ),
        )
    }

    /// `credit_due` for the waiting message `o`.
    fn credit_due_of(&self, o: &IcmpOutgoing<B>) -> Option<u64> {
        // RFC 4443 2.1: the ICMPv6 error messages are the types 0 to 127
        // (`IpSpec.IcmpOutgoing.error6`).
        let error6 = o.destination.is_v6() & (o.message.kind < 128);
        if !error6 {
            return None;
        }
        if self.error_send_credit >= 1000 {
            return None;
        }
        // The ticks of the clock whose refill covers what is missing,
        // rounded up.
        let gap = 1000 - self.error_send_credit;
        let rate = self.config.error_rate as u64;
        after(self.now, gap.div_ceil(rate))
    }

    /// The moment the oldest waiting ICMP message stops waiting for error
    /// send credit (`IpSpec.Machine.creditDue`): for an ICMPv6 error with
    /// less than a whole error of credit, the first moment a tick refills
    /// that much. `None` when nothing waits or the oldest message does not
    /// wait for credit.
    pub fn credit_due(&self) -> Option<u64> {
        match self.icmp.get(0) {
            Some(o) => self.credit_due_of(o),
            None => None,
        }
    }
}
