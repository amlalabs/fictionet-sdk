//! A network as C holds it: the Rust [`Net`](fictionet_net::Net), the
//! record table its C handles name, and the one buffer that may be out.
//!
//! A C handle names a record: the network's identity, the record's place
//! and the serial the record had when the handle was made. A record holds
//! the Rust handle itself (a `TcpListener`, a `TcpStream`, a `UdpSocket`
//! or a `BootstrapSocket`), so every call goes through the Rust API and
//! the Rust handle's own checks. A closed socket frees its record; a new
//! socket in it gets a new serial, so an old copy of a handle is refused
//! and never reaches the new socket.

use fictionet_net::{AcquiringBorrowedNet, BootstrapSocket, TcpListener, TcpStream, UdpSocket};

use crate::error::Code;
use crate::types::Handle;

/// The Rust network, on the caller's memory for as long as the C network
/// lives.
pub type RustNet = AcquiringBorrowedNet<'static>;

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
    /// `fnet_tcp_fill_buf`'s octets, until `fnet_tcp_consume` or
    /// `fnet_cancel`.
    TcpData(u32, u64),
    /// `fnet_udp_reserve`'s room, until `fnet_udp_commit` or `fnet_cancel`.
    UdpRoom(u32, u64),
    /// `fnet_udp_fill_buf`'s datagram, until `fnet_udp_consume` or
    /// `fnet_cancel`.
    UdpData(u32, u64),
}

/// The network and its records: what a call works on.
pub struct State {
    pub(crate) net: RustNet,
    /// The network's identity, as its C handles carry it.
    pub(crate) tag: u32,
    /// The serial the next record filled takes; never zero.
    pub(crate) next: u64,
    pub(crate) tcp: &'static mut [Record<TcpSlot>],
    pub(crate) udp: &'static mut [Record<UdpSlot>],
    /// The buffer out, if any.
    pub(crate) out: Out,
}

/// `fnet_net_t`: one network, opaque to C, at the start of the memory
/// `fnet_new` was given.
pub struct Net {
    /// [`MAGIC`] while the network lives.
    pub(crate) magic: u64,
    /// Set while `fnet_poll` runs: a device callback that calls back in
    /// is refused, before anything else of the network is touched.
    pub(crate) polling: bool,
    pub(crate) state: State,
}

/// What `magic` holds while a network lives; `fnet_destroy` clears it.
pub const MAGIC: u64 = 0x666e_6574_5f6e_6574;

/// The record `h` names in `records`, if it is live: of this network,
/// in the table, and its serial the handle's.
fn find<S: Slot, H: Handle>(
    tag: u32,
    records: &mut [Record<S>],
    h: H,
) -> Result<&mut Record<S>, Code> {
    let (net, index, serial) = h.fields();
    if net != tag || serial == 0 {
        return Err(Code::InvalidHandle);
    }
    match records.get_mut(index as usize) {
        Some(r) if r.serial == serial && !r.slot.is_free() => Ok(r),
        _ => Err(Code::InvalidHandle),
    }
}

/// The place of a free record in `records`.
fn free<S: Slot>(records: &[Record<S>]) -> Result<usize, Code> {
    records
        .iter()
        .position(|r| r.slot.is_free())
        .ok_or(Code::Full)
}

/// Puts `slot` in the free record `at` with a fresh serial: the handle
/// that names it.
fn fill<S, H: Handle>(
    tag: u32,
    next: &mut u64,
    records: &mut [Record<S>],
    at: usize,
    slot: S,
) -> H {
    let serial = *next;
    *next = next.checked_add(1).unwrap_or(1);
    if let Some(r) = records.get_mut(at) {
        r.serial = serial;
        r.slot = slot;
    }
    H::new(tag, at as u32, serial)
}

impl State {
    /// The place of a free TCP record.
    pub fn free_tcp(&self) -> Result<usize, Code> {
        free(self.tcp)
    }

    /// The place of a free UDP record.
    pub fn free_udp(&self) -> Result<usize, Code> {
        free(self.udp)
    }

    /// Puts `slot` in the free TCP record `at`: its handle.
    pub fn fill_tcp<H: Handle>(&mut self, at: usize, slot: TcpSlot) -> H {
        fill(self.tag, &mut self.next, self.tcp, at, slot)
    }

    /// Puts `slot` in the free UDP record `at`: its handle.
    pub fn fill_udp<H: Handle>(&mut self, at: usize, slot: UdpSlot) -> H {
        fill(self.tag, &mut self.next, self.udp, at, slot)
    }

    /// The live TCP record `h` names, with the network.
    pub fn tcp_record<H: Handle>(
        &mut self,
        h: H,
    ) -> Result<(&mut RustNet, &mut Record<TcpSlot>), Code> {
        let r = find(self.tag, self.tcp, h)?;
        Ok((&mut self.net, r))
    }

    /// The live UDP record `h` names, with the network.
    pub fn udp_record<H: Handle>(
        &mut self,
        h: H,
    ) -> Result<(&mut RustNet, &mut Record<UdpSlot>), Code> {
        let r = find(self.tag, self.udp, h)?;
        Ok((&mut self.net, r))
    }

    /// The listener `h` names, with the network.
    pub fn listener(
        &mut self,
        h: crate::types::TcpListener,
    ) -> Result<(&mut RustNet, &mut TcpListener), Code> {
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
    ) -> Result<(&mut RustNet, &TcpStream), Code> {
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
    ) -> Result<(&mut RustNet, &UdpSocket), Code> {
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
    ) -> Result<(&mut RustNet, &BootstrapSocket), Code> {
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
/// `net` is null or what `fnet_new` gave, and no other call on it runs
/// but the `fnet_poll` whose callback this is.
pub unsafe fn enter<'a>(net: *mut Net) -> Result<&'a mut State, Code> {
    if net.is_null() {
        return Err(Code::Null);
    }
    // SAFETY: `net` is not null, and by the contract points at memory
    // `fnet_new` was given, which holds at least a `Net` (live, or cleared
    // by `fnet_destroy`). Only these two fields are read, never a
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
