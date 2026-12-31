//! The socket set: a TCP table and a UDP table, each holding its layer and
//! one entry per row, with typed handles.
//!
//! The set is what the interface polls over: IP hands each
//! record straight to the TCP or UDP layer the set holds, with no borrowed
//! view, no second copy of a layer and no copied queue. The rows live in
//! the caller's memory (`TcpMemory`, `UdpMemory`) for the set's whole life
//! and never move: removing a socket frees its row's entry once the row
//! has settled, and the next socket added there opens the same row again.

mod calls;
pub mod layout;
mod listener;
mod sentences;
mod tcp;
mod tcp_calls;
mod tcp_data;
mod udp;
mod udp_calls;
mod upper;

use core::fmt;

use fictionet_core::{Address, Endpoint};
use fictionet_layer_tcp::{RowMemory, Tcp};
use fictionet_layer_udp::{Addresses as UdpAddresses, QueueSizes, RowMemory as UdpRowMemory, Udp};

pub use calls::{TcpCalls, UdpCalls};
pub use layout::{
    LayoutError, SocketConfig, SocketLayout, TcpBuffers, TcpPlaces, UdpBuffers, queue_sizes,
    socket_layout, tcp_fits,
};
pub use listener::{AcceptError, Listening, OpenError};
pub use tcp::{
    Algorithm, CloseError, ConnectError, ListenError, OptionsError, RecvError, SendError, State,
    TcpOptions, TcpSockets, TcpStatus,
};
pub use udp::{
    BindError, BootstrapError, UdpError, UdpOptions, UdpOptionsError, UdpRecvError, UdpSendError,
    UdpSockets, UdpStatus, UdpTo,
};

/// TCP memory of a socket set: the layer's arenas and one entry per row.
///
/// A program that writes its own keeps to what each item here says: the set
/// relies on it.
pub trait TcpMemory: fictionet_layer_tcp::Memory {
    /// The entries, one per TCP row.
    type Entries: AsRef<[TcpEntry]> + AsMut<[TcpEntry]>;

    /// Whether a row takes its memory when a socket is added on it, and gives
    /// it back when it is free again. If not, each row keeps what it has from
    /// the start.
    ///
    /// In a new set each row has memory ([`Tcp::has_memory`]) exactly when this
    /// is `false`: [`SocketSet::new`] refuses other rows.
    const AT_OPEN: bool = false;

    /// Memory for one row with the places `places`, from what `rows` keep to
    /// grow from; `None` when it is refused. By default there is none.
    ///
    /// Each buffer and each table has exactly the places asked for, and the rows
    /// and their memory stay as they are. With [`AT_OPEN`](Self::AT_OPEN), memory
    /// with no place at all is never refused, and leaves `rows` as they were.
    fn row_memory(
        _rows: &mut Self::Rows,
        _places: &TcpPlaces,
    ) -> Option<RowMemory<Self::Buffer, Self::Runs>> {
        None
    }

    /// Puts one more row, with no memory, after `rows`, and
    /// [`TcpEntry::EMPTY`] after `entries`. `false`, and neither has one more,
    /// when there is no room for it. By default there is none.
    fn grow(_rows: &mut Self::Rows, _entries: &mut Self::Entries) -> bool {
        false
    }
}

/// UDP memory of a socket set: the layer's arenas and one entry per row.
///
/// A program that writes its own keeps to what each item here says: the set
/// relies on it.
pub trait UdpMemory: fictionet_layer_udp::Memory {
    /// The entries, one per UDP row.
    type Entries: AsRef<[UdpEntry]> + AsMut<[UdpEntry]>;

    /// Whether a row takes its queues when a socket is added on it, and gives
    /// them back when it is free again. If not, each row keeps what it has from
    /// the start.
    ///
    /// In a new set each row has queues exactly when this is `false`:
    /// [`SocketSet::new`] refuses other rows.
    const AT_OPEN: bool = false;

    /// Two queues of the size `sizes`, from what `rows` keep to grow from;
    /// `None` when they are refused. By default there are none.
    ///
    /// Each queue has exactly the places and the octets asked for: a socket is
    /// judged by the size its program wrote. The rows and their queues stay as
    /// they are. With [`AT_OPEN`](Self::AT_OPEN), two queues with no place at all
    /// are never refused, and leave `rows` as they were.
    fn row_memory(
        _rows: &mut Self::Rows,
        _sizes: &QueueSizes,
    ) -> Option<UdpRowMemory<Self::Meta, Self::Payload>> {
        None
    }

    /// Puts one more unbound row, with no memory, after `rows`, and
    /// [`UdpEntry::EMPTY`] after `entries`. `false`, and neither has one more,
    /// when there is no room for it. By default there is none.
    fn grow(_rows: &mut Self::Rows, _entries: &mut Self::Entries) -> bool {
        false
    }

    /// Gives `held` the interface's addresses `addresses`.
    fn set_addresses(held: &mut Self::Addresses, addresses: UdpAddresses);
}

/// Where a listener listens: a port, and an address if it is for that one only.
///
/// A port alone, or the pair `(address, port)`, turns into one. A port alone takes IPv4
/// and IPv6 clients.
#[derive(Clone, Copy, Debug)]
pub struct ListenEndpoint {
    /// The address, or none.
    pub address: Option<Address>,
    /// The port.
    pub port: u16,
}

#[allow(
    clippy::derivable_impls,
    reason = "the derived default calls Option's, which Aeneas translates as an axiom"
)]
impl Default for ListenEndpoint {
    fn default() -> Self {
        Self {
            address: None,
            port: 0,
        }
    }
}

/// Whether two optional addresses are the same.
pub(crate) const fn same_address(a: Option<Address>, b: Option<Address>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(Address::V4(x)), Some(Address::V4(y))) => {
            u32::from_be_bytes(x) == u32::from_be_bytes(y)
        }
        (Some(Address::V6(x)), Some(Address::V6(y))) => {
            u128::from_be_bytes(x) == u128::from_be_bytes(y)
        }
        _ => false,
    }
}

impl PartialEq for ListenEndpoint {
    fn eq(&self, other: &Self) -> bool {
        (self.port == other.port) && same_address(self.address, other.address)
    }
}

impl Eq for ListenEndpoint {}

impl From<u16> for ListenEndpoint {
    fn from(port: u16) -> Self {
        Self {
            address: None,
            port,
        }
    }
}

impl From<Endpoint> for ListenEndpoint {
    #[inline]
    fn from(endpoint: Endpoint) -> Self {
        Self {
            address: Some(endpoint.address),
            port: endpoint.port,
        }
    }
}

impl<T: Into<Address>> From<(T, u16)> for ListenEndpoint {
    #[inline]
    fn from((address, port): (T, u16)) -> Self {
        Self {
            address: Some(address.into()),
            port,
        }
    }
}

impl fmt::Display for ListenEndpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.address {
            Some(address) => Endpoint::new(address, self.port).fmt(f),
            None => write!(f, "*:{}", self.port),
        }
    }
}

/// Whether a row's entry is named by a handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Use {
    /// No handle names it; the next `add` may take it.
    Free,
    /// A live handle names it.
    Named,
    /// Its socket was removed or released and the row still owes the
    /// network or the application something; no handle names it.
    Leaving,
}

/// What the set keeps for one TCP row besides the layer's row.
#[derive(Clone, Copy, Debug)]
pub struct TcpEntry {
    /// The tag of the handle naming it, zero when none does.
    pub(crate) tag: u64,
    pub(crate) generation: u32,
    pub(crate) state: Use,
    /// The OPEN count of the row's current connection, for its reports.
    pub(crate) opened: Option<u64>,
    /// The local port and address it listens on, while it does.
    pub(crate) listen: ListenEndpoint,
    pub(crate) icmp: Option<fictionet_interface_datagrams::IcmpMessage>,
    pub(crate) abandoned: u64,
    pub(crate) settings: tcp::Settings,
    /// The room `send_room` last gave, and the poll count it gave it at.
    pub(crate) room: usize,
    pub(crate) room_epoch: u64,
    /// How many of the ready octets `peek_slice` showed and are not taken.
    pub(crate) shown: usize,
    /// The next row of the listener it is one of ([`Listening`]).
    pub(crate) next: Option<TcpHandle>,
}

impl TcpEntry {
    /// An entry no handle has named yet.
    pub const EMPTY: Self = Self {
        tag: 0,
        generation: 0,
        state: Use::Free,
        opened: None,
        listen: ListenEndpoint {
            address: None,
            port: 0,
        },
        icmp: None,
        abandoned: 0,
        settings: tcp::Settings::NEW,
        room: 0,
        room_epoch: 0,
        shown: 0,
        next: None,
    };
}

/// What the set keeps for one UDP row besides the layer's row.
#[derive(Clone, Copy, Debug)]
pub struct UdpEntry {
    /// The tag of the handle naming it, zero when none does.
    pub(crate) tag: u64,
    pub(crate) generation: u32,
    pub(crate) state: Use,
    /// The socket's last error, until read.
    pub(crate) error: Option<UdpError>,
    pub(crate) hop_limit: Option<u8>,
    pub(crate) df_mode: fictionet_interface_datagrams::DfMode,
    /// The datagram `send_room` last placed and the poll count it placed
    /// it at; `len` is `usize::MAX` when none waits.
    pub(crate) pending: udp::Pending,
}

impl UdpEntry {
    /// An entry no handle has named yet.
    pub const EMPTY: Self = Self {
        tag: 0,
        generation: 0,
        state: Use::Free,
        error: None,
        hop_limit: None,
        df_mode: fictionet_interface_datagrams::DfMode::Want,
        pending: udp::Pending::NONE,
    };
}

/// A TCP socket of a set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpHandle {
    /// The set's identity in the high half, the row's generation in the low.
    tag: u64,
    row: u32,
}

/// A UDP socket of a set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpHandle {
    /// The set's identity in the high half, the row's generation in the low.
    tag: u64,
    row: u32,
}

/// The handle's socket was closed. A clone of a handle can outlive its socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidHandle;

/// Every row able to take a socket holds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full;

/// Why a set was not made from its layers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewError {
    /// The TCP entries are not one per TCP row.
    TcpEntries,
    /// The UDP entries are not one per UDP row.
    UdpEntries,
    /// More rows than a handle names.
    TooManyRows,
    /// The TCP layer is in use ([`Tcp::in_use`]): a set starts with no
    /// socket, so nothing would reach what the layer holds.
    TcpInUse,
    /// The UDP layer is in use ([`Udp::in_use`]).
    UdpInUse,
    /// A row has memory where a socket takes it when it is added
    /// ([`TcpMemory::AT_OPEN`], [`UdpMemory::AT_OPEN`]), or has none where each
    /// row keeps its own.
    RowMemory,
}

/// The TCP and UDP sockets of one [`InterfaceOf`](crate::iface::InterfaceOf).
///
/// Give it to that interface alone: moved to a second one, it may keep the
/// addresses of the first, and its datagrams are then refused.
pub struct SocketSet<TM: TcpMemory, UM: UdpMemory> {
    pub(crate) tcp: TcpSockets<TM>,
    pub(crate) udp: UdpSockets<UM>,
    /// The stack configuration generation the set last copied, with
    /// `AUX_GEN_BIT` set while a UDP binding acquires IPv4.
    pub(crate) config_gen: u64,
    /// An arrival, a failed neighbour lookup or a report of UDP's changed a
    /// socket since the last poll's end, or a poll that had no frame could
    /// not tell a change.
    pub(crate) arrived_changed: bool,
    /// At the last pull no UDP send error waited and no socket had a
    /// datagram queued.
    pub(crate) udp_quiet: bool,
}

impl<TM: TcpMemory, UM: UdpMemory> Clone for SocketSet<TM, UM>
where
    TcpSockets<TM>: Clone,
    UdpSockets<UM>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            tcp: self.tcp.clone(),
            udp: self.udp.clone(),
            config_gen: self.config_gen,
            arrived_changed: self.arrived_changed,
            udp_quiet: self.udp_quiet,
        }
    }
}

/// The row `at` with its generation as a handle's fields, or `None` past
/// what a handle names.
const fn row_u32(at: usize) -> Option<u32> {
    if at > u32::MAX as usize {
        None
    } else {
        Some(at as u32)
    }
}

impl<TM: TcpMemory, UM: UdpMemory> SocketSet<TM, UM> {
    /// A set named `id` on the TCP layer `tcp` and the UDP layer `udp`,
    /// with their entries, one per row; every entry starts free. `id`
    /// tells this set's handles from another's: give each set a handle of
    /// which may meet another's a distinct one.
    ///
    /// A layer used before must not be ahead of the times the set is polled
    /// with, else its timers run late by the difference until the polls pass
    /// that time.
    ///
    /// The rows of a layer come with memory or without it, as
    /// [`TcpMemory::AT_OPEN`] and [`UdpMemory::AT_OPEN`] say. Neither this nor the
    /// `new` of a layer looks whether they do: a set on other rows is made too,
    /// and what the stack promises of its sockets does not hold for it.
    ///
    /// # Errors
    ///
    /// When the entries are not one per row, a table has more rows than a
    /// handle names, a layer is in use (the set starts with no socket, so no
    /// handle would reach what the layer holds), or a row has memory or none
    /// against what [`TcpMemory::AT_OPEN`] or [`UdpMemory::AT_OPEN`] says.
    pub fn new(
        id: u32,
        tcp: (Tcp<TM>, TM::Entries),
        udp: (Udp<UM>, UM::Entries),
    ) -> Result<Self, NewError> {
        let (host, tcp_entries) = tcp;
        let (layer, udp_entries) = udp;
        let mut tcp = TcpSockets::new(id, host, tcp_entries);
        let mut udp = UdpSockets::new(id, layer, udp_entries);
        if !tcp.entries_match() {
            return Err(NewError::TcpEntries);
        }
        if !udp.entries_match() {
            return Err(NewError::UdpEntries);
        }
        if row_u32(tcp.rows()).is_none() | row_u32(udp.rows()).is_none() {
            return Err(NewError::TooManyRows);
        }
        if tcp.host.in_use() {
            return Err(NewError::TcpInUse);
        }
        if udp.udp.in_use() {
            return Err(NewError::UdpInUse);
        }
        if !(tcp.memory_matches() && udp.memory_matches()) {
            return Err(NewError::RowMemory);
        }
        Ok(Self {
            tcp,
            udp,
            config_gen: 0,
            arrived_changed: false,
            udp_quiet: false,
        })
    }

    /// Adds a TCP socket with `buffers`, CLOSED. When rows take their memory at
    /// the open, it is on a free row or a new one, with those buffers. When they
    /// keep what they have, it is on the free row with the fewest octets whose
    /// buffers are at least as large, of several the first.
    ///
    /// # Errors
    ///
    /// `Full` when there is no such row, or memory for one is refused.
    pub fn add_tcp(&mut self, buffers: &TcpBuffers) -> Result<TcpHandle, Full> {
        self.tcp.add(buffers)
    }

    /// Adds a UDP socket with `buffers`, unbound, on a row chosen as
    /// [`Self::add_tcp`] chooses one: by its octets, then by its datagrams, then
    /// the first.
    ///
    /// # Errors
    ///
    /// `Full` when there is no such row, or memory for one is refused, or no
    /// socket can have such queues: they hold no datagram, or not one of 1,452
    /// octets. A closed socket's row is not free while it has datagrams to send.
    pub fn add_udp(&mut self, buffers: &UdpBuffers) -> Result<UdpHandle, Full> {
        self.udp.add(buffers)
    }

    /// Removes the TCP socket `h`: its handle names nothing from now on.
    /// An open connection is aborted, so the peer gets the reset (RFC 9293
    /// section 3.10.5). The row is free again once it owes nothing: at
    /// once when the reset fits the layer's ring of resets, else after a
    /// poll sends one from it.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn remove_tcp(&mut self, h: TcpHandle) -> Result<(), InvalidHandle> {
        let at = self.tcp.row_of(h)?;
        self.tcp.remove(at);
        Ok(())
    }

    /// Releases the TCP socket `h`: its handle names nothing from now on,
    /// and its connection closes as `close` closes it, the layer keeping
    /// the row until the connection has closed. A socket with no
    /// connection is removed.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn release_tcp(&mut self, h: TcpHandle) -> Result<(), InvalidHandle> {
        let at = self.tcp.row_of(h)?;
        self.tcp.release(at);
        Ok(())
    }

    /// Closes the UDP socket `h`: its handle names nothing from now on, and
    /// its binding, the datagrams it received, its error and its permission
    /// to acquire IPv4 go with it. The datagrams it queued to send go at the
    /// following polls (one from 0.0.0.0, which only the permission let go,
    /// is refused there), and the row is free again once each has gone or
    /// been refused: at once when there are none. Until then
    /// [`Self::add_udp`] may answer `Full`. A refusal of one of them or an
    /// ICMP error about one is dropped, since no handle can read it.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn remove_udp(&mut self, h: UdpHandle) -> Result<(), InvalidHandle> {
        self.udp.close(h)
    }

    /// The TCP table, to read.
    #[must_use]
    pub const fn tcp(&self) -> &TcpSockets<TM> {
        &self.tcp
    }

    /// The TCP table, to change through its calls.
    pub const fn tcp_mut(&mut self) -> TcpCalls<&mut TcpSockets<TM>> {
        TcpCalls(&mut self.tcp)
    }

    /// The UDP table, to read.
    #[must_use]
    pub const fn udp(&self) -> &UdpSockets<UM> {
        &self.udp
    }

    /// The UDP table, to change through its calls.
    pub const fn udp_mut(&mut self) -> UdpCalls<&mut UdpSockets<UM>> {
        UdpCalls(&mut self.udp)
    }

    /// The handle of the TCP socket in row `at`, if one names it.
    #[must_use]
    pub fn tcp_at(&self, at: usize) -> Option<TcpHandle> {
        self.tcp.handle_at(at)
    }

    /// The handle of the UDP socket in row `at`, if one names it.
    #[must_use]
    pub fn udp_at(&self, at: usize) -> Option<UdpHandle> {
        self.udp.handle_at(at)
    }

    /// Lets the UDP socket `h` acquire an IPv4 address. Bind it to a port
    /// without a local address first. It can then send from 0.0.0.0 to
    /// the limited broadcast address, and receive IPv4 replies addressed to
    /// an address the interface does not yet own on Ethernet. Binding or
    /// closing the socket, or [`Self::end_ipv4_bootstrap`], ends it.
    ///
    /// # Errors
    ///
    /// An invalid handle, or the UDP layer's refusal: an unbound or
    /// address-specific socket, or a port another socket shares.
    pub fn permit_ipv4_bootstrap(&mut self, h: UdpHandle) -> Result<(), BootstrapError> {
        let Ok(at) = self.udp.row_of(h) else {
            return Err(BootstrapError::InvalidHandle);
        };
        match self.udp.udp.permit_bootstrap(at) {
            Ok(()) => {
                self.config_gen = crate::facade::aux_gen_set(self.config_gen, true);
                Ok(())
            }
            Err(why) => Err(BootstrapError::Refused(why)),
        }
    }

    /// Ends IPv4 acquisition on the UDP socket `h`. Its queued datagrams
    /// from 0.0.0.0 are refused before they are sent, even when acquisition
    /// is permitted again.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn end_ipv4_bootstrap(&mut self, h: UdpHandle) -> Result<(), InvalidHandle> {
        let at = self.udp.row_of(h)?;
        self.udp.udp.end_bootstrap(at);
        Ok(())
    }

    /// The TCP socket `h`'s row, when `h` names a live socket of this set.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` otherwise.
    pub fn tcp_row(&self, h: TcpHandle) -> Result<usize, InvalidHandle> {
        self.tcp.row_of(h)
    }

    /// The UDP socket `h`'s row, when `h` names a live socket of this set.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` otherwise.
    pub fn udp_row(&self, h: UdpHandle) -> Result<usize, InvalidHandle> {
        self.udp.row_of(h)
    }
}

/// The tag of the handle naming generation `generation` of a row of set
/// `set`: never zero, since a named generation is at least one.
pub(crate) const fn tag_of(set: u32, generation: u32) -> u64 {
    ((set as u64) << 32) | (generation as u64)
}

#[cfg(test)]
mod tests;
