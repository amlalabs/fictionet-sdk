//! The memory of one network, cut from the octets the caller hands in.
//!
//! In order: the network ([`Net`]), its TCP and UDP handle records, and
//! the nine arenas of the socket set, each aligned for its type. The
//! caller's octets need no alignment: the plan starts at the first
//! address aligned for every type, and [`size`] counts the slack.

use core::mem::{align_of, size_of};

use fictionet_net::Limits as RustLimits;
use fictionet_net::memory::{
    NO_RESET, SocketArenas, SocketLayout, TcpEntry, TcpOwed, TcpRow, TcpRun, UdpEntry, UdpMeta,
    UdpRow, tcp_row, udp_row,
};

use crate::error::Code;
use crate::state::{Net, Record, Slot, TcpSlot, UdpSlot};
use crate::types::Limits;

/// The largest alignment of any type the memory holds.
const ALIGN: usize = {
    let all = [
        align_of::<Net>(),
        align_of::<Record<TcpSlot>>(),
        align_of::<Record<UdpSlot>>(),
        align_of::<TcpRow<'static>>(),
        align_of::<TcpEntry>(),
        align_of::<TcpRun>(),
        align_of::<TcpOwed>(),
        align_of::<UdpRow<'static>>(),
        align_of::<UdpEntry>(),
        align_of::<UdpMeta>(),
    ];
    let mut max = 1;
    let mut i = 0;
    while i < all.len() {
        if all[i] > max {
            max = all[i];
        }
        i += 1;
    }
    max
};

/// TCP handle records per TCP row: a listener waiting for a free row
/// still holds its record.
const TCP_RECORDS_PER_ROW: usize = 2;

/// Where each part starts, as an offset from an address aligned to
/// [`ALIGN`], and how many elements it holds.
pub struct Plan {
    pub(crate) limits: RustLimits,
    layout: SocketLayout,
    tcp_records: (usize, usize),
    udp_records: (usize, usize),
    tcp_rows: usize,
    tcp_entries: usize,
    tcp_bytes: usize,
    tcp_runs: usize,
    tcp_owed: usize,
    udp_rows: usize,
    udp_entries: usize,
    udp_meta: usize,
    udp_bytes: usize,
    /// The octets from the aligned start to the end.
    end: usize,
}

/// A cursor over the plan: each part after the last, aligned for its type.
struct Cursor(usize);

impl Cursor {
    /// The offset of `n` elements of `T` placed next.
    fn place<T>(&mut self, n: usize) -> Result<usize, Code> {
        let align = align_of::<T>();
        let at = self.0.checked_next_multiple_of(align).ok_or(Code::Layout)?;
        let len = n.checked_mul(size_of::<T>()).ok_or(Code::Layout)?;
        self.0 = at.checked_add(len).ok_or(Code::Layout)?;
        Ok(at)
    }
}

impl Plan {
    /// The plan for `limits`.
    pub fn new(limits: &Limits) -> Result<Self, Code> {
        let mut rust = RustLimits::new();
        if limits.tcp_sockets > 0 {
            rust = rust
                .tcp_sockets(limits.tcp_sockets)
                .tcp_receive_bytes(limits.tcp_receive_bytes)
                .tcp_send_bytes(limits.tcp_send_bytes);
        }
        if limits.udp_sockets > 0 {
            rust = rust
                .udp_sockets(limits.udp_sockets)
                .udp_datagrams(limits.udp_datagrams)
                .udp_queue_bytes(limits.udp_queue_bytes);
        }
        let layout = rust.layout().map_err(|_| Code::Layout)?;
        let tcp_n = limits
            .tcp_sockets
            .checked_mul(TCP_RECORDS_PER_ROW)
            .ok_or(Code::Layout)?;
        let udp_n = limits.udp_sockets;
        let mut c = Cursor(0);
        c.place::<Net>(1)?;
        let tcp_records = (c.place::<Record<TcpSlot>>(tcp_n)?, tcp_n);
        let udp_records = (c.place::<Record<UdpSlot>>(udp_n)?, udp_n);
        Ok(Self {
            limits: rust,
            tcp_records,
            udp_records,
            tcp_rows: c.place::<TcpRow<'static>>(layout.tcp_rows)?,
            tcp_entries: c.place::<TcpEntry>(layout.tcp_entries)?,
            tcp_bytes: c.place::<u8>(layout.tcp_bytes)?,
            tcp_runs: c.place::<TcpRun>(layout.tcp_runs)?,
            tcp_owed: c.place::<TcpOwed>(layout.tcp_owed)?,
            udp_rows: c.place::<UdpRow<'static>>(layout.udp_rows)?,
            udp_entries: c.place::<UdpEntry>(layout.udp_entries)?,
            udp_meta: c.place::<UdpMeta>(layout.udp_meta)?,
            udp_bytes: c.place::<u8>(layout.udp_bytes)?,
            layout,
            end: c.0,
        })
    }

    /// The octets a caller hands in for this plan: the parts and the
    /// slack to align them.
    pub fn size(&self) -> Result<usize, Code> {
        self.end.checked_add(ALIGN - 1).ok_or(Code::Layout)
    }
}

/// The parts of the memory, each written: the network's place, the
/// records and the socket set's arenas.
pub struct Parts {
    pub(crate) net: *mut Net,
    pub(crate) tcp: &'static mut [Record<TcpSlot>],
    pub(crate) udp: &'static mut [Record<UdpSlot>],
    pub(crate) arenas: SocketArenas<'static>,
}

/// `n` elements of `T` at `base + at`, each `value()`.
///
/// # Safety
///
/// `base + at` is aligned for `T`, and the `n` elements there lie inside
/// memory valid for writes that nothing else uses for `'static`, or until
/// what this gives is dropped, whichever comes first.
unsafe fn part<T>(base: *mut u8, at: usize, n: usize, value: impl Fn() -> T) -> &'static mut [T] {
    // SAFETY: by the contract `base + at` lies inside the caller's memory.
    let first = unsafe { base.add(at) }.cast::<T>();
    let mut i = 0;
    while i < n {
        // SAFETY: element `i < n` lies inside the memory, aligned.
        unsafe { first.add(i).write(value()) };
        i += 1;
    }
    // SAFETY: the `n` elements are aligned, written above and used by
    // nothing else for the slice's life, by the contract.
    unsafe { core::slice::from_raw_parts_mut(first, n) }
}

/// Cuts `plan`'s parts from the `size` octets at `memory`, every element
/// written.
///
/// # Safety
///
/// `memory` is valid for writes of `size` octets, and nothing else uses
/// them until `fnet_destroy` (or until the call returns, on an error).
pub unsafe fn cut(memory: *mut u8, size: usize, plan: &Plan) -> Result<Parts, Code> {
    let need = plan.size()?;
    if size < need {
        return Err(Code::Memory);
    }
    let skip = memory.align_offset(ALIGN);
    if skip >= ALIGN {
        return Err(Code::Memory);
    }
    // SAFETY: `skip < ALIGN <= size - end`, so `base` and the `end` octets
    // after it lie inside the caller's memory.
    let base = unsafe { memory.add(skip) };
    let l = &plan.layout;
    #[allow(
        clippy::cast_ptr_alignment,
        reason = "the plan puts the network at `base`, aligned for every type"
    )]
    let net = base.cast::<Net>();
    // SAFETY: every offset comes from the plan's cursor, so each part is
    // aligned for its type, the parts do not overlap, and all lie inside
    // the `end` octets after `base`, which the caller gives to the network
    // alone.
    unsafe {
        Ok(Parts {
            net,
            tcp: part(base, plan.tcp_records.0, plan.tcp_records.1, || Record {
                serial: 0,
                slot: TcpSlot::FREE,
            }),
            udp: part(base, plan.udp_records.0, plan.udp_records.1, || Record {
                serial: 0,
                slot: UdpSlot::FREE,
            }),
            arenas: SocketArenas {
                tcp_rows: part(base, plan.tcp_rows, l.tcp_rows, tcp_row),
                tcp_entries: part(base, plan.tcp_entries, l.tcp_entries, || TcpEntry::EMPTY),
                tcp_bytes: part(base, plan.tcp_bytes, l.tcp_bytes, || 0),
                tcp_runs: part(base, plan.tcp_runs, l.tcp_runs, || TcpRun::EMPTY),
                tcp_owed: part(base, plan.tcp_owed, l.tcp_owed, || NO_RESET),
                udp_rows: part(base, plan.udp_rows, l.udp_rows, udp_row),
                udp_entries: part(base, plan.udp_entries, l.udp_entries, || UdpEntry::EMPTY),
                udp_meta: part(base, plan.udp_meta, l.udp_meta, || UdpMeta::EMPTY),
                udp_bytes: part(base, plan.udp_bytes, l.udp_bytes, || 0),
            },
        })
    }
}
