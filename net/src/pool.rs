//! The packets the stack's engines pass between them: the network's packet
//! pool (`fictionet_packets`), by reference.
//!
//! A packet is a [`fictionet_packets::Handle`]: its slot and the range of
//! the slot it shows. Whoever holds it owns the slot; narrowing it copies
//! nothing, and dropping it gives the slot back. The engines take packets
//! through [`Packets`], a reference to this thread's pools: one of small
//! slots, for every packet that fits in an Ethernet frame with room in
//! front, and one of large slots, for a datagram up to IP's reassembly
//! limit. A packet takes a small slot when it fits one and one is free.
//!
//! The pools are made once for each thread, the first time an interface is
//! made on it, and kept for as long as the thread runs, so every interface
//! and socket set on a thread shares them and a running stack takes every
//! packet from them and allocates nothing.

use fictionet_packets::{Handle, Pool, Slot};

/// A packet of the thread's pools.
pub type Packet = Handle<'static, 'static>;

/// The octets of a small slot: an Ethernet frame of a 1500-octet MTU, with
/// room in front for the headers below.
const SMALL: usize = 2048;
/// How many small slots there are.
const SMALL_SLOTS: usize = 4096;
/// The octets of a large slot: IP's largest datagram (`EMTU_R`), its
/// link's header and room in front.
const LARGE: usize = 66_048;
/// How many large slots there are.
const LARGE_SLOTS: usize = 64;

/// A pool's slots.
type Slots = Box<[Slot<'static>]>;

/// The thread's two pools.
struct Pools {
    small: Pool<'static, Slots>,
    large: Pool<'static, Slots>,
}

/// A pool of `count` slots of `size` octets, on memory kept for the
/// thread's life.
fn pool(count: usize, size: usize) -> Pool<'static, Slots> {
    let memory: &'static mut [u8] = Box::leak(vec![0u8; count * size].into_boxed_slice());
    let slots: Slots = (0..count).map(|_| Slot::empty()).collect();
    Pool::new(slots, memory, size)
}

thread_local! {
    static POOLS: &'static Pools = Box::leak(Box::new(Pools {
        small: pool(SMALL_SLOTS, SMALL),
        large: pool(LARGE_SLOTS, LARGE),
    }));
}

/// The thread's pools, as the engines take packets from them.
#[derive(Clone, Copy)]
pub struct Packets(&'static Pools);

impl Packets {
    /// This thread's pools.
    #[must_use]
    pub fn thread() -> Self {
        Self(POOLS.with(|pools| *pools))
    }

    /// A packet holding a copy of `bytes`, or nothing when no slot that
    /// big is free.
    pub fn copy_of(mut self, bytes: &[u8]) -> Option<Packet> {
        let mut packet = fictionet_core::pool::Packets::take(&mut self, bytes.len())?;
        packet.as_mut().copy_from_slice(bytes);
        Some(packet)
    }
}

impl core::fmt::Debug for Packets {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Packets").finish_non_exhaustive()
    }
}

impl fictionet_core::pool::Packets for Packets {
    type Packet = Packet;

    fn take(&mut self, len: usize) -> Option<Packet> {
        if len <= SMALL
            && let Some(packet) = self.0.small.take(len)
        {
            return Some(packet);
        }
        self.0.large.take(len)
    }
}
