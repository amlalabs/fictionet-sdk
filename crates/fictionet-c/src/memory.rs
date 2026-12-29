//! The memory of one network, cut from the octets the caller hands in.
//!
//! In order: the network ([`Placed`]), its TCP and UDP handle records, and
//! the octets of its sockets. Each part is aligned where it is cut, so the
//! caller's octets need no alignment: [`size`] counts what aligning can take.

use core::mem::MaybeUninit;

use fictionet_block::{Borrowed, Filling, Region};
use fictionet_net::{AcquiringBorrowedNet, Limits as RustLimits};

use crate::error::Code;
use crate::state::{Placed, Record, Records, TcpSlot, UdpSlot};
use crate::types::Limits;

/// A network on the caller's memory, in its place.
type LentNet = Placed<AcquiringBorrowedNet<'static>>;

impl Limits {
    /// The limits in Rust's terms.
    pub(crate) const fn rust(&self) -> RustLimits {
        let mut rust = RustLimits::new();
        if self.tcp_sockets > 0 {
            rust = rust
                .tcp_sockets(self.tcp_sockets)
                .tcp_receive_bytes(self.tcp_receive_bytes)
                .tcp_send_bytes(self.tcp_send_bytes);
        }
        if self.udp_sockets > 0 {
            rust = rust
                .udp_sockets(self.udp_sockets)
                .udp_datagrams(self.udp_datagrams)
                .udp_queue_bytes(self.udp_queue_bytes);
        }
        if self.neighbors > 0 {
            rust = rust.neighbors(self.neighbors);
        }
        if self.packet_bytes > 0 {
            rust = rust.packet_bytes(self.packet_bytes);
        }
        if self.icmp_messages > 0 {
            rust = rust.icmp_messages(self.icmp_messages);
        }
        rust
    }

    /// How many TCP handle records a network has: two for each TCP row, as a
    /// listener waiting for a free row still holds its record.
    pub(crate) fn tcp_records(&self) -> Result<usize, Code> {
        self.tcp_sockets.checked_mul(2).ok_or(Code::Layout)
    }
}

/// How many octets the network's place and its records take.
fn own(limits: &Limits) -> Option<usize> {
    let tcp = limits.tcp_records().ok()?;
    Filling::<LentNet, Borrowed<'_>>::octets_for(1)?
        .checked_add(Filling::<Record<TcpSlot>, Borrowed<'_>>::octets_for(tcp)?)?
        .checked_add(Filling::<Record<UdpSlot>, Borrowed<'_>>::octets_for(
            limits.udp_sockets,
        )?)
}

/// How many octets a caller hands in for `limits`.
pub fn size(limits: &Limits) -> Result<usize, Code> {
    let sockets = limits.rust().try_memory_bytes().ok();
    own(limits)
        .zip(sockets)
        .and_then(|(own, sockets)| own.checked_add(sockets))
        .ok_or(Code::Layout)
}

/// The `size` octets at `memory` in two parts: for the network's place and
/// its records, and all the rest for its sockets. The first is whole when
/// the second is long enough for the sockets.
///
/// # Safety
///
/// `memory` is valid for writes of `size` octets, and nothing else uses
/// them until `fnet_destroy` (or until the call returns, on an error).
pub unsafe fn split(
    memory: *mut u8,
    size: usize,
    limits: &Limits,
) -> (
    &'static mut [MaybeUninit<u8>],
    &'static mut [MaybeUninit<u8>],
) {
    // SAFETY: the caller's contract. `MaybeUninit` asks nothing of what the
    // octets hold.
    let octets = unsafe { core::slice::from_raw_parts_mut(memory.cast(), size) };
    octets.split_at_mut(own(limits).map_or(size, |own| own.min(size)))
}

/// What a network takes of the octets that are not the sockets'.
pub struct Own {
    /// The network's place, aligned for it, with nothing in it yet.
    pub(crate) place: *mut LentNet,
    pub(crate) tcp: Records<TcpSlot>,
    pub(crate) udp: Records<UdpSlot>,
}

impl Own {
    /// Cut from `octets`, for `limits`.
    pub(crate) fn cut(
        octets: &'static mut [MaybeUninit<u8>],
        limits: &Limits,
    ) -> Result<Self, Code> {
        let skip = octets.as_ptr().align_offset(align_of::<LentNet>());
        let (_, octets) = octets.split_at_mut_checked(skip).ok_or(Code::Memory)?;
        let (place, octets) = octets
            .split_at_mut_checked(size_of::<LentNet>())
            .ok_or(Code::Memory)?;
        let mut region = Region::new(octets);
        Ok(Self {
            place: place.as_mut_ptr().cast(),
            tcp: Records::cut(limits.tcp_records()?, &mut region)?,
            udp: Records::cut(limits.udp_sockets, &mut region)?,
        })
    }
}
