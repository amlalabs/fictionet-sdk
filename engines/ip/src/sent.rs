//! What IP keeps of the IPv6 packets it sends, to check a Packet Too Big
//! against (RFC 8201 4: "Nodes should appropriately validate the payload of
//! ICMPv6 PTB messages to ensure these are received in response to
//! transmitted traffic (i.e., a reported error condition that corresponds
//! to an IPv6 packet actually sent by the application) per [ICMPv6]").
//!
//! Every IPv6 packet sent, whether or not Path MTU Discovery is on, stamps
//! one slot of a fixed table of the caller's memory with the time: the slot
//! its key hashes to. The key is what a quote of the packet repeats as sent:
//! the source, the Next Header, the Payload Length and the first eight
//! octets after the extension headers a walk passes (every ICMPv6 error
//! quotes "as much of invoking packet as possible without the ICMPv6 packet
//! exceeding the minimum IPv6 MTU", RFC 4443 3.2, so at least those). A
//! report names a packet sent when its quote's key hashes to a slot stamped
//! within the history's life.
//!
//! Sending stores one time and checking reads one, however many packets
//! were sent, and the table never grows. A slot holds the latest time of
//! every key that hashes to it, so a packet sent within the life is never
//! missed: the check can only find a report sent-for that was not (two keys
//! in one slot), and then the estimate is lowered, which RFC 8201 4 allows
//! for any report (`IpHostPaths.TooBigReceived6` keeps the state unchanged
//! only when `sentByThisNode = false`). A quote too short to show its key in
//! full cannot be checked and counts as naming a packet sent.
//!
//! The bound: the life is two MDLs (`Config::sent_life`), the longest a
//! packet and the report about it can take on the way out and back (RFC 791
//! 3.2: "The time to live is an indication of an upper bound on the lifetime
//! of an internet datagram"); a report about a packet sent longer ago than
//! that names nothing.
//!
//! IPv4 needs no history: every Datagram Too Big lowers the path its quote
//! names (`IpHostPaths.TooBigReceived4`), the destination being the last
//! address of a source route the quote still holds (`paths.rs`).

use crate::engine::{Ip, Memory, passed};
use crate::receive::quoted_upper;
use crate::wire::{be16, be128, byte_at};

/// The key of the IPv6 packet `p` as a quote repeats it, in hash words, or
/// none when `p` is too short to show it: the quote of a longer packet.
fn key6(p: &[u8]) -> Option<[u64; 4]> {
    if p.len() < 40 {
        return None;
    }
    let length = be16(p, 4) as usize;
    let whole = p.len() >= 40 + length;
    let Some((_, upper)) = quoted_upper(p, byte_at(p, 6), 40) else {
        return None;
    };
    let mut data = 0u64;
    let mut n = 0usize;
    while (n < 8) & (upper + n < p.len()) {
        data = (data << 8) | byte_at(p, upper + n) as u64;
        n += 1;
    }
    // A cut quote with fewer than eight octets after the headers does not
    // show how many the packet had.
    if (n < 8) & !whole {
        return None;
    }
    let source = be128(p, 8);
    Some([
        source as u64,
        (source >> 64) as u64,
        data,
        ((n as u64) << 32) | ((length as u64) << 8) | byte_at(p, 6) as u64,
    ])
}

impl<M: Memory> Ip<M> {
    /// The slot of the hash words `words`.
    fn sent_slot(&self, words: [u64; 4]) -> usize {
        let stamps: &[u64] = self.sent.as_ref();
        (self.hash(words) as usize) & (stamps.len() - 1)
    }

    /// Stamps the slot of the IPv6 packet `p`, just handed to the link.
    pub(crate) fn keep_sent(&mut self, p: &[u8]) {
        if let Some(words) = key6(p) {
            let slot = self.sent_slot(words);
            // Zero is a slot never stamped: a time is kept one up.
            let stamp = if self.now == u64::MAX {
                self.now
            } else {
                self.now + 1
            };
            let stamps: &mut [u64] = self.sent.as_mut();
            stamps[slot] = stamp;
        }
    }

    /// Whether the quote `q` of a Packet Too Big names an IPv6 packet sent
    /// within the history's life, or is too short to tell.
    pub(crate) fn sent_named6(&self, q: &[u8]) -> bool {
        let Some(words) = key6(q) else {
            return true;
        };
        let slot = self.sent_slot(words);
        let stamps: &[u64] = self.sent.as_ref();
        let stamp = stamps[slot];
        if stamp == 0 {
            return false;
        }
        !passed(stamp - 1, self.config.sent_life(), self.now)
    }
}
