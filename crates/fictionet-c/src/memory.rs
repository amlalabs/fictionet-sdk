//! The memory of one network, cut from the octets the caller hands in.
//!
//! In order: the network ([`Placed`]), its TCP and UDP handle records, the
//! groups of its limits as Rust reads them, and the octets of its sockets.
//! Each part is aligned where it is cut, so the caller's octets need no
//! alignment: [`size`] counts what aligning can take.

use core::mem::MaybeUninit;

use fictionet_block::{Block, Borrowed, Filling, Region};
use fictionet_net::socket::tcp::TcpBuffers;
use fictionet_net::socket::udp::UdpBuffers;
use fictionet_net::{AcquiringBorrowedNet, Limits as RustLimits};

use crate::args::{slice, value};
use crate::error::Code;
use crate::state::{Placed, Record, Records, TcpSlot, UdpSlot, tcp_records};
use crate::types::{Limits, TcpGroup, UdpGroup};

/// A network on the caller's memory, in its place.
type LentNet = Placed<AcquiringBorrowedNet<'static>>;

/// Sockets of one size, as [`RustLimits`] takes them.
type Group<B> = (usize, B);

/// What an `fnet_limits_t` says, with its arrays.
#[derive(Clone, Copy)]
pub struct Wanted<'a> {
    tcp: &'a [TcpGroup],
    udp: &'a [UdpGroup],
    tcp_resets: usize,
    neighbors: usize,
    packet_bytes: usize,
    icmp_messages: usize,
}

impl Wanted<'_> {
    /// The limits at `limits`.
    ///
    /// # Safety
    ///
    /// `limits` is null or valid for reads, as is each array it names for its
    /// length, and nothing writes them during the call.
    pub(crate) unsafe fn read(limits: *const Limits) -> Result<Self, Code> {
        // SAFETY: the caller's contract.
        let limits = unsafe { value(limits) }?;
        Ok(Self {
            // SAFETY: the caller's contract.
            tcp: unsafe { slice(limits.tcp, limits.tcp_len) }?,
            // SAFETY: the caller's contract.
            udp: unsafe { slice(limits.udp, limits.udp_len) }?,
            tcp_resets: limits.tcp_resets,
            neighbors: limits.neighbors,
            packet_bytes: limits.packet_bytes,
            icmp_messages: limits.icmp_messages,
        })
    }

    /// These limits in Rust's terms, with the groups `tcp` and `udp`.
    const fn with<'b>(
        &self,
        tcp: &'b [Group<TcpBuffers>],
        udp: &'b [Group<UdpBuffers>],
    ) -> RustLimits<'b> {
        let mut rust = RustLimits::new().tcp(tcp).udp(udp);
        if self.tcp_resets > 0 {
            rust = rust.tcp_resets(self.tcp_resets);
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

    /// How many TCP sockets there are.
    fn tcp_sockets(&self) -> Option<usize> {
        let mut counts = self.tcp.iter().map(|group| group.count);
        counts.try_fold(0, usize::checked_add)
    }

    /// How many UDP sockets there are.
    fn udp_sockets(&self) -> Option<usize> {
        let mut counts = self.udp.iter().map(|group| group.count);
        counts.try_fold(0, usize::checked_add)
    }

    /// How many octets the network's place, its records and its groups take.
    fn own(&self) -> Option<usize> {
        let tcp = tcp_records(self.tcp_sockets()?)?;
        let udp = self.udp_sockets()?;
        Filling::<LentNet, Borrowed<'_>>::octets_for(1)?
            .checked_add(Filling::<Record<TcpSlot>, Borrowed<'_>>::octets_for(tcp)?)?
            .checked_add(Filling::<Record<UdpSlot>, Borrowed<'_>>::octets_for(udp)?)?
            .checked_add(Filling::<Group<TcpBuffers>, Borrowed<'_>>::octets_for(
                self.tcp.len(),
            )?)?
            .checked_add(Filling::<Group<UdpBuffers>, Borrowed<'_>>::octets_for(
                self.udp.len(),
            )?)
    }

    /// How many octets the sockets and the link take:
    /// [`RustLimits::memory_bytes`] of all the groups.
    ///
    /// That wants the groups in one array, and here is no memory for it. So
    /// this counts them with buffers as small as any of their kind, and adds
    /// for each group how much larger its own are.
    fn sockets(&self) -> Option<usize> {
        let least = TcpBuffers::new()
            .receive_bytes(0)
            .send_bytes(0)
            .early_runs(0);
        let datagrams = self.udp.iter().map(|group| group.buffers.datagrams);
        let bytes = self.udp.iter().map(|group| group.buffers.bytes).min();
        let shortest = UdpBuffers::new().bytes(bytes.unwrap_or(65_536));
        let shortest = shortest.datagrams(datagrams.min().unwrap_or(1));
        // The link knows as many neighbors as the longest queue of a socket has
        // datagrams. So one socket with such a queue is in each count.
        let sockets = self.udp.iter().filter(|group| group.count > 0);
        let most = sockets.map(|group| group.buffers.datagrams).max();
        let one = usize::from(most.is_some());
        let longest = shortest.datagrams(most.unwrap_or(1));
        let octets = |tcp, udp| {
            let limits = [udp, (one, longest)];
            self.with(&[tcp], &limits).try_memory_bytes().ok()
        };
        let tcp = (self.tcp_sockets()?, least);
        let mut sum = octets(tcp, (self.udp_sockets()? - one, shortest))?;
        sum -= octets((0, least), (one, longest))? - octets((0, least), (one, shortest))?;
        for group in self.tcp {
            let own = octets((group.count, group.buffers.rust()), (0, shortest))?;
            sum = sum.checked_add(own - octets((group.count, least), (0, shortest))?)?;
        }
        for group in self.udp {
            let own = octets((0, least), (group.count, group.buffers.rust()))?;
            sum = sum.checked_add(own - octets((0, least), (group.count, shortest))?)?;
        }
        Some(sum)
    }

    /// How many octets a caller hands in for these limits.
    pub(crate) fn size(&self) -> Result<usize, Code> {
        self.own()
            .zip(self.sockets())
            .and_then(|(own, sockets)| own.checked_add(sockets))
            .filter(|&size| crate::args::fits::<u8>(size))
            .ok_or(Code::Layout)
    }
}

type Memory = &'static mut [MaybeUninit<u8>];

/// The `size` octets at `memory` in two parts: for the network's place and
/// all that comes with it, and the rest for its sockets. The first is whole when
/// the second is long enough for the sockets.
///
/// # Safety
///
/// `memory` is valid for writes of `size` octets, and nothing else uses
/// them until `fnet_destroy` (or until the call returns, on an error).
pub unsafe fn split(
    memory: *mut u8,
    size: usize,
    limits: &Wanted<'_>,
) -> Result<(Memory, Memory), Code> {
    if !crate::args::fits::<u8>(size) {
        return Err(Code::InvalidCount);
    }
    // SAFETY: the caller's contract. `MaybeUninit` asks nothing of what the
    // octets hold.
    let octets = unsafe { core::slice::from_raw_parts_mut(memory.cast(), size) };
    Ok(octets.split_at_mut(limits.own().map_or(size, |own| own.min(size))))
}

/// What a network takes of the octets that are not the sockets'.
pub struct Own {
    /// The network's place, aligned for it, with nothing in it yet.
    pub(crate) place: *mut LentNet,
    pub(crate) tcp: Records<TcpSlot>,
    pub(crate) udp: Records<UdpSlot>,
    tcp_groups: Block<Group<TcpBuffers>, Borrowed<'static>>,
    udp_groups: Block<Group<UdpBuffers>, Borrowed<'static>>,
}

/// `groups` on memory from `region`.
fn cut_groups<B>(
    groups: impl ExactSizeIterator<Item = Group<B>>,
    region: &mut Region<'static>,
) -> Result<Block<Group<B>, Borrowed<'static>>, Code> {
    let mut rust = Filling::cut(groups.len(), region).ok_or(Code::Memory)?;
    for group in groups {
        rust.push(group).map_err(|_| Code::Memory)?;
    }
    rust.full().map_err(|_| Code::Memory)
}

impl Own {
    /// Cut from `octets`, for `limits`.
    pub(crate) fn cut(
        octets: &'static mut [MaybeUninit<u8>],
        limits: &Wanted<'_>,
    ) -> Result<Self, Code> {
        let tcp = limits.tcp_sockets().and_then(tcp_records);
        let (tcp, udp) = tcp.zip(limits.udp_sockets()).ok_or(Code::Layout)?;
        let skip = octets.as_ptr().align_offset(align_of::<LentNet>());
        let (_, octets) = octets.split_at_mut_checked(skip).ok_or(Code::Memory)?;
        let (place, octets) = octets
            .split_at_mut_checked(size_of::<LentNet>())
            .ok_or(Code::Memory)?;
        let mut region = Region::new(octets);
        Ok(Self {
            place: place.as_mut_ptr().cast(),
            tcp: Records::cut(tcp, &mut region)?,
            udp: Records::cut(udp, &mut region)?,
            tcp_groups: cut_groups(
                limits.tcp.iter().map(|g| (g.count, g.buffers.rust())),
                &mut region,
            )?,
            udp_groups: cut_groups(
                limits.udp.iter().map(|g| (g.count, g.buffers.rust())),
                &mut region,
            )?,
        })
    }

    /// `limits` in Rust's terms, which these octets were cut for.
    pub(crate) fn limits(&self, limits: &Wanted<'_>) -> RustLimits<'_> {
        limits.with(&self.tcp_groups, &self.udp_groups)
    }
}
