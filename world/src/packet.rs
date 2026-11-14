//! [`Packet`]: one IP packet, as plain bytes.

use std::ops::Deref;

use fictionet_buf::Fork;

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

/// One IPv4 or IPv6 packet, exactly the bytes on the wire.
///
/// The core never parses a packet, so a program can send a broken one on
/// purpose.
///
/// A packet is plain data: one block of bytes that it alone holds, and
/// what a stack verified of them ([`Checksums`]). Nothing pays for it by
/// itself. While it waits in a link, the link's paying node counts it
/// ([`cost`]). The proc that takes it with a paid receive gets its charge
/// with it, and hands both to its [`Blocks`](crate::blocks::Blocks)
/// ([`into_bytes`](Self::into_bytes),
/// [`Blocks::adopt`](crate::blocks::Blocks::adopt)), with no copy.
///
/// Reading is through [`Deref`]. Changing a byte is through
/// [`bytes_mut`](Self::bytes_mut), which clears what was verified. Two
/// packets are equal when their bytes are.
#[derive(Clone)]
pub struct Packet {
    bytes: Box<[u8]>,
    checksums: Checksums,
}

/// What a stack in this process verified of a packet, unchanged since.
///
/// A stack sets a flag right after it computed or checked the sum
/// ([`Packet::verified`]), and every path that can change a byte clears
/// it. A packet from world code or from an attached sandbox carries
/// neither. A receiving stack may skip checking a sum that is flagged, and
/// nothing else changes.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Checksums {
    /// The IPv4 header checksum is right.
    pub ip_header: bool,
    /// The TCP or UDP checksum, over its pseudo-header, is right.
    pub transport: bool,
}

impl Packet {
    /// A packet of `bytes`, with no sum known to be right.
    pub fn new(bytes: impl Into<Box<[u8]>>) -> Packet {
        Packet {
            bytes: bytes.into(),
            checksums: Checksums::default(),
        }
    }

    /// A packet of `bytes` whose sums a stack computed or checked just
    /// now.
    pub fn verified(bytes: Box<[u8]>, checksums: Checksums) -> Packet {
        Packet { bytes, checksums }
    }

    /// The packet's length in bytes.
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Whether the packet has no bytes. An empty packet is still a packet.
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// What a stack verified of the bytes, unchanged since.
    pub fn checksums(&self) -> Checksums {
        self.checksums
    }

    /// The bytes to change. Clears both checksum flags.
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        self.checksums = Checksums::default();
        &mut self.bytes
    }

    /// The bytes to change in the IP header only, as a router lowers the
    /// TTL and mends the header checksum: clears `ip_header` and keeps
    /// `transport`, which the header does not cover.
    pub fn header_mut(&mut self) -> &mut [u8] {
        self.checksums.ip_header = false;
        &mut self.bytes
    }

    /// The block that holds the bytes, keeping nothing else.
    pub fn into_bytes(self) -> Box<[u8]> {
        self.bytes
    }
}

/// What a queued packet counts against a link's limit and its paying
/// node: its bytes and its place in the queue ([`PACKET_COST`]). `None`
/// past what a count can hold, which nothing has room for.
pub fn cost(packet: &Packet) -> Option<usize> {
    packet.len().checked_add(PACKET_COST)
}

/// What a queued packet costs beyond its bytes: its place in the queue,
/// the packet beside the word that says its slot is written and its share
/// of the block of slots it sits in, at most two words. So a flood of
/// tiny packets is bounded by what it keeps alive too.
pub const PACKET_COST: usize = size_of::<Packet>() + 2 * size_of::<usize>();

/// A fork of a packet is a copy of its bytes in a block of its own, with
/// what was verified of them.
impl Fork for Packet {
    fn fork(&self) -> Packet {
        self.clone()
    }
}

/// A packet holds no charge of the old budgets.
impl fictionet_buf::Audit for Packet {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl Deref for Packet {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsRef<[u8]> for Packet {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl std::fmt::Debug for Packet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Packet")
            .field("bytes", &&*self.bytes)
            .field("checksums", &self.checksums)
            .finish()
    }
}

impl PartialEq for Packet {
    /// Equal bytes, whatever was verified of them.
    fn eq(&self, other: &Packet) -> bool {
        **self == **other
    }
}

impl Eq for Packet {}

impl std::hash::Hash for Packet {
    /// The bytes, as equality compares them.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

impl PartialEq<[u8]> for Packet {
    fn eq(&self, other: &[u8]) -> bool {
        **self == *other
    }
}

impl<const N: usize> PartialEq<[u8; N]> for Packet {
    fn eq(&self, other: &[u8; N]) -> bool {
        **self == *other
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verified() -> Packet {
        let all = Checksums {
            ip_header: true,
            transport: true,
        };
        Packet::verified(Box::new([0x45, 0, 0, 20]), all)
    }

    #[test]
    fn a_packet_from_outside_carries_no_flag() {
        assert_eq!(Packet::new(vec![1]).checksums(), Checksums::default());
    }

    #[test]
    fn changing_a_byte_clears_every_flag_in_that_packet_alone() {
        let original = verified();
        let mut copy = original.clone();
        copy.bytes_mut()[0] = 0x46;
        assert_eq!(copy.checksums(), Checksums::default());
        assert!(original.checksums().ip_header && original.checksums().transport);
        assert_ne!(copy, original);
    }

    #[test]
    fn a_header_edit_keeps_the_transport_flag() {
        let mut packet = verified();
        packet.header_mut()[1] = 4;
        assert!(!packet.checksums().ip_header);
        assert!(packet.checksums().transport);
    }

    #[test]
    fn equality_is_on_bytes_only() {
        assert_eq!(verified(), Packet::new(vec![0x45, 0, 0, 20]));
        assert_ne!(verified(), Packet::new(vec![0x45, 0, 0, 21]));
    }

    #[test]
    fn a_packet_counts_its_bytes_and_its_place() {
        let packet = verified();
        assert_eq!(cost(&packet), Some(packet.len() + PACKET_COST));
    }
}

#[cfg(kani)]
#[path = "../../verification/buf/kani/packet.rs"]
mod proofs;

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
#[path = "../../verification/verus/packet.rs"]
mod verus_proofs;
