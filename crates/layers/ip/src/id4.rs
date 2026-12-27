//! Identifications for non-atomic IPv4 datagrams, as Linux chooses them
//! (`__ip_select_ident`): a keyed hash of the source, destination and
//! protocol picks one of [`BUCKETS`] counters, and the datagram takes the
//! counter's next value. Nothing waits for an Identification.
//!
//! RFC 6864 section 4.3: "Sources emitting non-atomic datagrams MUST NOT
//! repeat IPv4 ID values within one MDL for a given source
//! address/destination address/protocol tuple." A counter steps by one for
//! each datagram while an Identification it gave may still be alive, so a
//! tuple's Identification repeats within one lifetime only after 65,536
//! datagrams drew from its counter. Linux also adds a random step after
//! each pause, below the pause's length in clock ticks; at 1,000 ticks a
//! second these steps alone can take a counter round within one lifetime.
//! Here a counter starts at a keyed random value only once every
//! Identification it gave has outlived its lifetime, that of an ICMP message
//! reckoned from when it leaves the queue of messages owed. Section 5.2's "MUST
//! rate-limit their output" is not met: past 65,536 datagrams in one
//! lifetime the counter wraps, as in Linux, and the datagram goes at once.

use fictionet_core::endpoints::{ipv4_id_bucket, ipv4_id_start};

/// How many counters.
///
/// Linux sizes its table by memory, at least 2048
/// (`ip_idents_mask` + 1); here it is fixed at 64, 640 octets, so the
/// stack held by value fits a debug build's default thread stack. Fewer
/// counters only make unrelated tuples share one more often.
pub const BUCKETS: usize = 64;

/// The IPv4 fields that pick a counter.
#[derive(Clone, Copy)]
pub struct Tuple {
    pub(crate) source: u32,
    pub(crate) destination: u32,
    pub(crate) protocol: u8,
}

/// The counters, in memory fixed at setup.
#[derive(Clone)]
pub struct Identifications {
    /// The folded secret key of the hash (`Ipv4IdKey`).
    key: (u64, u64),
    /// Each counter's next Identification.
    next: [u16; BUCKETS],
    /// The time from which every Identification a counter gave has
    /// outlived its lifetime; zero for a counter never used.
    until: [u64; BUCKETS],
    /// The time from which every ICMP message that left the queue has
    /// outlived its lifetime.
    left_until: u64,
}

impl Identifications {
    /// The counters of the folded `key`, none used.
    pub(crate) const fn new(key: (u64, u64)) -> Self {
        Self {
            key,
            next: [0; BUCKETS],
            until: [0; BUCKETS],
            left_until: 0,
        }
    }

    /// The counter `tuple` draws from.
    const fn bucket(&self, tuple: Tuple) -> usize {
        (ipv4_id_bucket(self.key, tuple.source, tuple.destination, tuple.protocol) as usize)
            % BUCKETS
    }

    /// The Identification of a non-atomic datagram of `tuple` sent at `now`,
    /// alive for `lifetime` milliseconds. While a message is `waiting` in the
    /// ICMP queue with an Identification of its own, only a counter never
    /// used starts anew.
    pub(crate) const fn take(
        &mut self,
        tuple: Tuple,
        now: u64,
        lifetime: u64,
        waiting: bool,
    ) -> u16 {
        let at = self.bucket(tuple);
        let until = self.until[at];
        let outlived = !waiting & (now >= until) & (now >= self.left_until);
        let id = if (until == 0) | outlived {
            ipv4_id_start(self.key, at as u32, now)
        } else {
            self.next[at]
        };
        self.next[at] = id.wrapping_add(1);
        let end = now.saturating_add(lifetime);
        if end > until {
            self.until[at] = end;
        }
        id
    }

    /// An ICMP message left the queue at `now`, alive for `lifetime`
    /// milliseconds.
    pub(crate) const fn left(&mut self, now: u64, lifetime: u64) {
        let end = now.saturating_add(lifetime);
        if end > self.left_until {
            self.left_until = end;
        }
    }
}
