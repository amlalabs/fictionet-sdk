//! A network as C holds it: the Rust [`Net`](fictionet_net::Net), the
//! record table its C handles name, and the one buffer that may be out.
//!
//! Its memory is the caller's (`fnet_new`) or from the caller's allocator
//! (`fnet_create`). [`Network`] and [`Records`] are over either, and every
//! call works on both.
//!
//! A C handle names a record: the record's place and the serial the record had when the handle was made. A record holds
//! the Rust handle itself (a `TcpListener`, a `TcpStream`, a `UdpSocket`
//! or a `BootstrapSocket`), so every call goes through the Rust API and
//! the Rust handle's own checks. A closed socket frees its record; a new
//! socket in it gets a new serial, so an old copy of a handle is refused
//! and never reaches the new socket.

use core::alloc::Layout;
use core::ops::{Deref, DerefMut};
use core::ptr::NonNull;

use fictionet_block::{Block, Borrowed, Filling, Region, Table};
use fictionet_net::{BootstrapSocket, TcpListener, TcpStream, UdpSocket};

use crate::allocator::CAllocator;
use crate::error::Code;
use crate::network::Network;
use crate::types::Handle;

/// What a TCP record holds.
pub enum TcpSlot {
    /// Nothing.
    Free,
    /// A listener.
    Listener(TcpListener),
    /// A connection.
    Stream(TcpStream),
}

/// What a UDP record holds.
pub enum UdpSlot {
    /// Nothing.
    Free,
    /// A UDP socket.
    Socket(UdpSocket),
    /// A UDP socket acquiring an IPv4 address.
    Bootstrap(BootstrapSocket),
}

/// A record: what it holds and the serial of the handle that names it.
pub struct Record<S> {
    pub(crate) serial: u64,
    pub(crate) slot: S,
}

impl<S: Slot> Record<S> {
    /// A record that no handle names.
    pub(crate) const FREE: Self = Self {
        serial: 0,
        slot: S::FREE,
    };
}

/// How many TCP records a network of `sockets` TCP sockets has: two for each,
/// as a listener that waits for a free socket still holds its record. `None`
/// when they do not fit a `usize`.
pub const fn tcp_records(sockets: usize) -> Option<usize> {
    sockets.checked_mul(2)
}

/// A table of records.
pub enum Records<S: 'static> {
    /// On the caller's memory.
    Lent(Block<Record<S>, Borrowed<'static>>),
    /// On memory from the caller's allocator: it grows.
    Heap(Table<Record<S>, CAllocator>),
}

impl<S: Slot> Records<S> {
    /// Room for `count` records on memory from `allocator`, which gives more
    /// when they are in use.
    pub(crate) fn from_allocator(count: usize, allocator: CAllocator) -> Result<Self, Code> {
        Filling::new(count, allocator)
            .map(|records| Self::Heap(records.into()))
            .map_err(|_| Code::Allocation)
    }

    /// `count` free records on memory from `region`.
    pub(crate) fn cut(count: usize, region: &mut Region<'static>) -> Result<Self, Code> {
        let mut records = Filling::cut(count, region).ok_or(Code::Memory)?;
        while records.push(Record::FREE).is_ok() {}
        // Every place has its record now.
        records.full().map(Self::Lent).map_err(|_| Code::Full)
    }

    /// The place of a free record, a new one when all are in use. `Full` when
    /// there is no memory for it.
    fn free(&mut self) -> Result<u32, Code> {
        if let Some(at) = self.iter().position(|r| r.slot.is_free()) {
            return u32::try_from(at).map_err(|_| Code::Full);
        }
        let Self::Heap(records) = self else {
            return Err(Code::Full);
        };
        let at = u32::try_from(records.len()).map_err(|_| Code::Full)?;
        if records.is_full() {
            let one_more = records.len().saturating_add(1);
            records
                .grow(records.more_places())
                .or_else(|_| records.grow(one_more))
                .map_err(|_| Code::Full)?;
        }
        records.push(Record::FREE).map_err(|_| Code::Full)?;
        Ok(at)
    }
}

impl<S> Deref for Records<S> {
    type Target = [Record<S>];

    fn deref(&self) -> &[Record<S>] {
        match self {
            Self::Lent(records) => records,
            Self::Heap(records) => records.as_ref(),
        }
    }
}

impl<S> DerefMut for Records<S> {
    fn deref_mut(&mut self) -> &mut [Record<S>] {
        match self {
            Self::Lent(records) => records,
            Self::Heap(records) => records.as_mut(),
        }
    }
}

/// Whether a slot holds nothing.
pub trait Slot {
    /// The empty slot.
    const FREE: Self;
    /// Whether it holds nothing.
    fn is_free(&self) -> bool;
}

impl Slot for TcpSlot {
    const FREE: Self = Self::Free;
    fn is_free(&self) -> bool {
        matches!(self, Self::Free)
    }
}

impl Slot for UdpSlot {
    const FREE: Self = Self::Free;
    fn is_free(&self) -> bool {
        matches!(self, Self::Free)
    }
}

/// The buffer out of the network, if any: which call gave it and the
/// handle it is of (record and serial).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Out {
    /// No buffer is out.
    Nothing,
    /// `fnet_tcp_reserve`'s room, until `fnet_tcp_commit` or `fnet_cancel`.
    TcpRoom(u32, u64),
    /// `fnet_tcp_peek`'s octets, until `fnet_tcp_consume` or
    /// `fnet_cancel`.
    TcpData(u32, u64),
    /// `fnet_udp_reserve`'s room, until `fnet_udp_commit` or `fnet_cancel`.
    UdpRoom(u32, u64),
    /// `fnet_udp_peek`'s datagram, until `fnet_udp_consume` or
    /// `fnet_cancel`.
    UdpData(u32, u64),
}

/// The network and its records: what a call works on.
pub struct State {
    /// The Rust network, after the [`Net`] in the same memory ([`Placed`]).
    net: NonNull<dyn Network>,
    /// The serial the next record filled takes; never zero.
    pub(crate) next: u64,
    pub(crate) tcp: Records<TcpSlot>,
    pub(crate) udp: Records<UdpSlot>,
    /// The buffer out, if any.
    pub(crate) out: Out,
}

impl Drop for State {
    fn drop(&mut self) {
        // SAFETY: Placed::put initialized the network beside this state.
        // The state owns it, and no call borrows it during destruction.
        unsafe { self.net.drop_in_place() }
    }
}

impl State {
    /// The Rust network for this call.
    pub fn net(&mut self) -> &mut dyn Network {
        // SAFETY: the network lives until this state is dropped, and is
        // borrowed only through the state.
        unsafe { self.net.as_mut() }
    }

    /// A new network: no record is in use, and no buffer is out.
    const fn new(net: NonNull<dyn Network>, tcp: Records<TcpSlot>, udp: Records<UdpSlot>) -> Self {
        Self {
            net,
            next: 1,
            tcp,
            udp,
            out: Out::Nothing,
        }
    }
}

/// `fnet_net_t`: one network, opaque to C, at the start of the memory
/// `fnet_new` was given or in a block of the allocator `fnet_create` was
/// given.
pub struct Net {
    /// [`MAGIC`] while the network lives.
    pub(crate) magic: u64,
    /// Set while `fnet_poll` runs: a device callback that calls back in
    /// is refused, before anything else of the network is touched.
    pub(crate) polling: bool,
    pub(crate) state: State,
    /// The allocator that gave the block this is in, and the block's layout;
    /// none on the caller's memory.
    pub(crate) block: Option<(CAllocator, Layout)>,
}

/// A network's place in its memory: what C names, then the Rust network.
#[repr(C)]
pub struct Placed<N> {
    net: Net,
    rust: N,
}

impl<N: Network + 'static> Placed<N> {
    /// Puts a new network at `place`: `rust` with the records `tcp` and
    /// `udp`, in a block of `allocator` if there is one.
    ///
    /// # Safety
    ///
    /// `place` is valid for writes of a `Self` and aligned for one, and
    /// nothing else uses it until the network is destroyed.
    pub(crate) unsafe fn put(
        place: *mut Self,
        rust: N,
        tcp: Records<TcpSlot>,
        udp: Records<UdpSlot>,
        allocator: Option<CAllocator>,
    ) -> *mut Net {
        // SAFETY: the caller's contract. The Rust network is written before
        // its address is given to `State`, which owns it until destruction.
        unsafe {
            (&raw mut (*place).rust).write(rust);
            (&raw mut (*place).net).write(Net {
                magic: MAGIC,
                polling: false,
                state: State::new(NonNull::new_unchecked(&raw mut (*place).rust), tcp, udp),
                block: allocator.map(|a| (a, Layout::new::<Self>())),
            });
        }
        // The network is first (`repr(C)`).
        place.cast()
    }
}

/// What `magic` holds while a network lives; `fnet_destroy` clears it.
pub const MAGIC: u64 = 0x666e_6574_5f6e_6574;

/// The record `h` names in `records`, if it is live: in the table, and its
/// serial the handle's.
fn find<S: Slot, H: Handle>(records: &mut [Record<S>], h: H) -> Result<&mut Record<S>, Code> {
    let (index, serial) = h.fields();
    if serial == 0 {
        return Err(Code::InvalidHandle);
    }
    match records.get_mut(index as usize) {
        Some(r) if r.serial == serial && !r.slot.is_free() => Ok(r),
        _ => Err(Code::InvalidHandle),
    }
}

/// Puts `slot` in the free record `at` with a fresh serial: the handle
/// that names it.
fn fill<S, H: Handle>(next: &mut u64, records: &mut [Record<S>], at: u32, slot: S) -> H {
    let serial = *next;
    *next = next.checked_add(1).unwrap_or(1);
    if let Some(r) = records.get_mut(at as usize) {
        r.serial = serial;
        r.slot = slot;
    }
    H::new(at, serial)
}

impl State {
    /// The place of a free TCP record.
    pub fn free_tcp(&mut self) -> Result<u32, Code> {
        self.tcp.free()
    }

    /// The place of a free UDP record.
    pub fn free_udp(&mut self) -> Result<u32, Code> {
        self.udp.free()
    }

    /// Puts `slot` in the free TCP record `at`: its handle.
    pub fn fill_tcp<H: Handle>(&mut self, at: u32, slot: TcpSlot) -> H {
        fill(&mut self.next, &mut self.tcp, at, slot)
    }

    /// Puts `slot` in the free UDP record `at`: its handle.
    pub fn fill_udp<H: Handle>(&mut self, at: u32, slot: UdpSlot) -> H {
        fill(&mut self.next, &mut self.udp, at, slot)
    }

    /// The live TCP record `h` names, with the network.
    pub fn tcp_record<H: Handle>(
        &mut self,
        h: H,
    ) -> Result<(&mut dyn Network, &mut Record<TcpSlot>), Code> {
        let r = find(&mut self.tcp, h)?;
        // SAFETY: as in net(), with only the separate record borrowed.
        Ok((unsafe { self.net.as_mut() }, r))
    }

    /// The live UDP record `h` names, with the network.
    pub fn udp_record<H: Handle>(
        &mut self,
        h: H,
    ) -> Result<(&mut dyn Network, &mut Record<UdpSlot>), Code> {
        let r = find(&mut self.udp, h)?;
        // SAFETY: as in net(), with only the separate record borrowed.
        Ok((unsafe { self.net.as_mut() }, r))
    }

    /// The listener `h` names, with the network.
    pub fn listener(
        &mut self,
        h: crate::types::TcpListener,
    ) -> Result<(&mut dyn Network, &mut TcpListener), Code> {
        match self.tcp_record(h)? {
            (
                net,
                Record {
                    slot: TcpSlot::Listener(l),
                    ..
                },
            ) => Ok((net, l)),
            _ => Err(Code::InvalidHandle),
        }
    }

    /// The connection `h` names, with the network.
    pub fn stream(
        &mut self,
        h: crate::types::TcpStream,
    ) -> Result<(&mut dyn Network, &TcpStream), Code> {
        match self.tcp_record(h)? {
            (
                net,
                Record {
                    slot: TcpSlot::Stream(s),
                    ..
                },
            ) => Ok((net, s)),
            _ => Err(Code::InvalidHandle),
        }
    }

    /// The UDP socket `h` names, with the network.
    pub fn udp_socket(
        &mut self,
        h: crate::types::UdpSocket,
    ) -> Result<(&mut dyn Network, &UdpSocket), Code> {
        match self.udp_record(h)? {
            (
                net,
                Record {
                    slot: UdpSlot::Socket(s),
                    ..
                },
            ) => Ok((net, s)),
            _ => Err(Code::InvalidHandle),
        }
    }

    /// The bootstrap socket `h` names, with the network.
    pub fn bootstrap(
        &mut self,
        h: crate::types::BootstrapSocket,
    ) -> Result<(&mut dyn Network, &BootstrapSocket), Code> {
        match self.udp_record(h)? {
            (
                net,
                Record {
                    slot: UdpSlot::Bootstrap(s),
                    ..
                },
            ) => Ok((net, s)),
            _ => Err(Code::InvalidHandle),
        }
    }

    /// Refuses the call while a buffer is out.
    pub const fn nothing_out(&self) -> Result<(), Code> {
        match self.out {
            Out::Nothing => Ok(()),
            _ => Err(Code::Busy),
        }
    }
}

/// The state of the network at `net`, for a call: refused while the
/// network polls, so a device callback never reaches it.
///
/// # Safety
///
/// `net` is null or a network C made and has the memory of, and no other
/// call on it runs but the `fnet_poll` whose callback this is.
pub unsafe fn enter<'a>(net: *mut Net) -> Result<&'a mut State, Code> {
    if net.is_null() {
        return Err(Code::Null);
    }
    if !net.is_aligned() {
        return Err(Code::Argument);
    }
    // SAFETY: `net` is not null, and by the contract points at memory which
    // holds at least a `Net` (live, or cleared by `fnet_destroy`). Only these two fields are read, never a
    // reference to the whole: a poll running holds `state` alone.
    let (magic, polling) = unsafe {
        (
            (&raw const (*net).magic).read(),
            (&raw const (*net).polling).read(),
        )
    };
    if magic != MAGIC {
        return Err(Code::Argument);
    }
    if polling {
        return Err(Code::Busy);
    }
    // SAFETY: the network is live (its magic is set) and no poll runs, so
    // nothing else borrows `state` during this call.
    Ok(unsafe { &mut (*net).state })
}

/// Runs `f` on the network `entered` gave, and gives its result as C's
/// code.
pub fn run(
    entered: Result<&mut State, Code>,
    f: impl FnOnce(&mut State) -> Result<(), Code>,
) -> i32 {
    crate::error::code(entered.and_then(f))
}
