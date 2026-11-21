//! Identifications for non-atomic datagrams (RFC 6864 4.3; RFC 7739 5;
//! RFC 8200 4.5).
//!
//! RFC 6864 4.3: "The IPv4 ID field MUST NOT be repeated within one MDL for
//! a given source address/destination address/protocol tuple." The tuples
//! hash, under the engine's secret key, to buckets of the caller's memory.
//! Each bucket counts up from an unpredictable start (RFC 7739 5: a counter
//! per destination, initialized at random), so one bucket gives every value
//! once before any twice. The 65536 values are cut into sixteen chunks of
//! 4096; a bucket records when it gave the last value of each chunk, and
//! enters a chunk again only once one MDL has passed since then, so no value
//! it gives repeats within one MDL. A bucket asked faster than that refuses:
//! the rate RFC 6864 4.3 bounds a source to. Nothing is kept per datagram,
//! so a draw costs the same however many datagrams went before.
//!
//! An atomic datagram (Don't Fragment set, not fragmented) carries any
//! value: "the ID field of atomic datagrams is not to be used for any other
//! purpose" (RFC 6864 4.1).

use fictionet_core::net::Address;
use fictionet_core::pool::Packets;

use crate::engine::{Ids, Ip, Memory, address_words, passed};

/// No time: a chunk never ended.
pub const NEVER: u64 = u64::MAX;

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    /// The bucket of a tuple.
    fn id_bucket(&self, source: &Address, destination: &Address, protocol: u8) -> usize {
        let (a, b) = address_words(source);
        let (c, d) = address_words(destination);
        let hash = self.hash([a ^ ((protocol as u64) << 56), b, c, d]);
        let buckets: &[Ids] = self.ids.as_ref();
        (hash as usize) & (buckets.len().wrapping_sub(1))
    }

    /// Whether the tuple's bucket gives an Identification now: it does
    /// unless it would enter a chunk it ended less than one MDL ago.
    pub(crate) fn id_ready(&self, source: &Address, destination: &Address, protocol: u8) -> bool {
        let at = self.id_bucket(source, destination, protocol);
        let buckets: &[Ids] = self.ids.as_ref();
        let Some(bucket) = buckets.get(at) else {
            return false;
        };
        if !bucket.started {
            return true;
        }
        let id = bucket.next;
        if id & 0x0fff != 0 {
            return true;
        }
        let end = bucket.ends[(id >> 12) as usize];
        (end == NEVER) | passed(end, self.config.mdl(), self.now)
    }

    /// An Identification for a non-atomic datagram of the tuple: 16 bits
    /// for IPv4, 32 for an IPv6 Fragment header. None when the tuple's
    /// bucket would enter a chunk it ended less than one MDL ago.
    pub(crate) fn draw_id(
        &mut self,
        source: &Address,
        destination: &Address,
        protocol: u8,
    ) -> Option<u32> {
        let at = self.id_bucket(source, destination, protocol);
        let now = self.now;
        let mdl = self.config.mdl();
        let started = {
            let buckets: &[Ids] = self.ids.as_ref();
            match buckets.get(at) {
                Some(b) => b.started,
                None => return None,
            }
        };
        // The stream is read only when a bucket starts.
        let fresh = if started {
            0
        } else {
            self.ids_stream.random_u32()
        };
        let buckets: &mut [Ids] = self.ids.as_mut();
        let Some(bucket) = buckets.get_mut(at) else {
            return None;
        };
        if !bucket.started {
            bucket.next = fresh as u16;
            bucket.high = (fresh >> 16) as u16;
            bucket.started = true;
        }
        let id = bucket.next;
        let chunk = (id >> 12) as usize;
        if id & 0x0fff == 0 {
            let end = bucket.ends[chunk];
            if (end != NEVER) & !passed(end, mdl, now) {
                return None;
            }
        }
        if id & 0x0fff == 0x0fff {
            bucket.ends[chunk] = now;
        }
        bucket.next = id.wrapping_add(1);
        Some(((bucket.high as u32) << 16) | id as u32)
    }
}
