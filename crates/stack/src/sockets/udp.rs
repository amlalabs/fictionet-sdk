//! The UDP table: the UDP layer, one entry per row, and the calls a UDP
//! socket's user makes on its row's two queues.

use fictionet_core::layer::{Layer, Pulled, Rows, Takes};
use fictionet_core::{Address, Endpoint};
use fictionet_interface_datagrams::{DfMode, IcmpMessage, SendRefusal, SendResult, length};
use fictionet_interface_datagrams_with_ports::{FromUdp, SendRefusal as UdpRefusal};
use fictionet_layer_udp::{Bootstrap, BootstrapRefusal, Config, Udp};

use super::{
    Full, InvalidHandle, ListenEndpoint, UdpEntry, UdpHandle, UdpMemory, Use, row_u32, tag_of,
};

/// The addresses of a datagram: its remote end and, when given, the local
/// address it goes from or came to.
#[derive(Clone, Copy, Debug)]
pub struct UdpTo {
    /// The remote address and port.
    pub remote: Endpoint,
    /// The local address, `None` for the socket's or the interface's.
    pub local: Option<Address>,
}

impl PartialEq for UdpTo {
    fn eq(&self, other: &Self) -> bool {
        (self.remote == other.remote) && super::same_address(self.local, other.local)
    }
}

impl Eq for UdpTo {}

/// Whether a datagram waits in a UDP socket, and how much room there is, at the moment you
/// asked.
#[derive(Clone, Copy, Debug)]
pub struct UdpStatus {
    /// The port and address that the socket is bound to.
    pub endpoint: ListenEndpoint,
    /// Whether the socket is bound.
    pub is_open: bool,
    /// Whether one more datagram can wait to be sent. It may still be too long for the room
    /// that is left.
    pub can_send: bool,
    /// Whether a datagram has arrived. It may be empty.
    pub can_recv: bool,
    /// How many datagrams can wait to be read.
    pub packet_recv_capacity: usize,
    /// How many datagrams can wait to be sent.
    pub packet_send_capacity: usize,
    /// How many bytes can wait to be read.
    pub payload_recv_capacity: usize,
    /// How many bytes can wait to be sent.
    pub payload_send_capacity: usize,
    /// How many bytes wait to be sent.
    pub send_queue: usize,
    /// How many bytes wait to be read.
    pub recv_queue: usize,
}

/// The settings of a UDP socket. Those you leave out keep their default.
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct UdpOptions {
    pub(crate) hop_limit: Option<u8>,
    pub(crate) df_mode: DfMode,
}

impl UdpOptions {
    /// The default of every setting.
    pub const fn new() -> Self {
        Self {
            hop_limit: None,
            df_mode: DfMode::Want,
        }
    }

    /// Through how many routers a datagram may go before it is dropped. `None`, the default,
    /// leaves it to the network.
    ///
    /// Zero is refused by the call that takes these settings.
    pub const fn hop_limit(mut self, hops: Option<u8>) -> Self {
        self.hop_limit = hops;
        self
    }

    /// Whether routers may cut a datagram that is too long for the way. The default is
    /// [`DfMode::Want`].
    pub const fn df_mode(mut self, mode: DfMode) -> Self {
        self.df_mode = mode;
        self
    }

    /// What [`hop_limit`](Self::hop_limit) is set to.
    #[must_use]
    pub const fn get_hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// What [`df_mode`](Self::df_mode) is set to.
    #[must_use]
    pub const fn get_df_mode(&self) -> DfMode {
        self.df_mode
    }
}

impl Default for UdpOptions {
    fn default() -> Self {
        Self::new()
    }
}

/// Why `bind` was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// The socket is bound.
    InvalidState,
    /// Port zero, and no ephemeral port is free.
    Unaddressable,
    /// Another socket holds the port for the address (Linux's
    /// `EADDRINUSE`).
    InUse,
    /// The interface does not hold the address (Linux's
    /// `EADDRNOTAVAIL`).
    NotLocal,
}

/// Why a datagram was not taken to be sent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpSendError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// One of:
    ///
    /// - The port is 0.
    /// - The address names no other machine: the unspecified address, or a loopback one.
    /// - The network has no such address to send from.
    /// - No route leads there.
    Unaddressable,
    /// Too many datagrams wait to be sent. Try again after a later poll.
    WouldBlock,
    /// The datagram is longer than can be sent whole.
    TooLarge,
    /// No place for a datagram is reserved.
    InvalidCount,
}

/// Why a UDP socket gives no datagram.
///
/// `WouldBlock` is not a failure: it means "not now".
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpRecvError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// Nothing has arrived. Try again after a later poll.
    WouldBlock,
    /// The datagram is longer than your buffer. It is still there: read it with a larger
    /// one.
    Truncated,
}

/// Why a UDP socket may not ask for the network's own IPv4 address.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BootstrapError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// The socket or the network is not made for it.
    Refused(BootstrapRefusal),
}

/// Why the settings of a UDP socket were refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpOptionsError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// A hop limit of zero.
    InvalidOption,
}

/// The datagram `send_room` placed and not yet said written: where it
/// goes as the call asked, where it lies, and its length. `send_written`
/// judges it as `send_slice` would at that time.
#[derive(Clone, Copy, Debug)]
pub struct Pending {
    pub(crate) to: UdpTo,
    pub(crate) place: usize,
    pub(crate) len: usize,
}

impl Pending {
    /// None placed.
    pub(crate) const NONE: Self = Self {
        to: UdpTo {
            remote: Endpoint {
                address: Address::V4([0; 4]),
                port: 0,
            },
            local: None,
        },
        place: 0,
        len: usize::MAX,
    };
}

/// The most data octets a UDP datagram carries under IP's `MMS_S`
/// `size` and the Length field's limit `length_max` (RFC 768; RFC 1122
/// section 3.3.3); `0` when `size` is zero (the family is off).
pub const fn payload_max(size: usize, length_max: usize) -> usize {
    let most = if size < length_max { size } else { length_max };
    most.saturating_sub(fictionet_layer_udp::HEADER)
}

/// Why a datagram that you sent did not arrive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UdpError {
    /// A machine on the way, or the other side, sent it back. On IPv6 this also says that the
    /// machine did not answer on the cable (RFC 4861 section 7.2.2).
    Icmp(IcmpMessage),
    /// The network itself did not send it, for example because the route went away after the
    /// send. For [`SendRefusal::TooLarge`], the number counts the 8 bytes of the UDP header.
    /// (Linux: `EMSGSIZE`.)
    Refused(SendRefusal),
}

/// The error a socket reads for IP's refusal `why` of a datagram it queued:
/// for a failed IPv6 neighbour resolution, the ICMP indication RFC 4861
/// section 7.2.2 gives each packet that waited for it.
const fn error_of(why: SendRefusal) -> UdpError {
    match why {
        SendRefusal::AddressUnreachable6 => UdpError::Icmp(IcmpMessage::ADDRESS_UNREACHABLE6),
        _ => UdpError::Refused(why),
    }
}

/// The UDP table.
pub struct UdpSockets<UM: UdpMemory> {
    /// The set's identity, in every handle it gives.
    set: u32,
    /// The UDP layer.
    pub(crate) udp: Udp<UM>,
    pub(crate) entries: UM::Entries,
    /// Rows in use: a handle names them, or they are leaving.
    pub(crate) count: usize,
    pub(crate) queue_entries: usize,
    pub(crate) queue_bytes: usize,
}

impl<UM: UdpMemory> Clone for UdpSockets<UM>
where
    Udp<UM>: Clone,
    UM::Entries: Clone,
{
    fn clone(&self) -> Self {
        Self {
            set: self.set,
            udp: self.udp.clone(),
            entries: self.entries.clone(),
            count: self.count,
            queue_entries: self.queue_entries,
            queue_bytes: self.queue_bytes,
        }
    }
}

impl<UM: UdpMemory> UdpSockets<UM> {
    pub(crate) const fn new(
        set: u32,
        udp: Udp<UM>,
        entries: UM::Entries,
        queue_entries: usize,
        queue_bytes: usize,
    ) -> Self {
        Self {
            set,
            udp,
            entries,
            count: 0,
            queue_entries,
            queue_bytes,
        }
    }

    /// The layer's rows.
    pub(crate) fn rows(&self) -> usize {
        self.udp.rows.count()
    }

    /// Whether there is one entry per row; every entry is made free.
    pub(crate) fn entries_match(&mut self) -> bool {
        let rows = self.rows();
        let entries = self.entries.as_mut();
        if entries.len() != rows {
            return false;
        }
        let mut at = 0;
        while at < rows {
            entries[at] = UdpEntry::EMPTY;
            at += 1;
        }
        true
    }

    /// Names a free row, or a new one when none is free and there is memory for it.
    pub(crate) fn add(&mut self) -> Result<UdpHandle, Full> {
        let rows = self.rows();
        let free = self.add_from(0);
        if free.is_ok() || !self.grow() {
            return free;
        }
        self.add_from(rows)
    }

    /// Names the first free row at `at` or after it. A leaving row whose last
    /// datagram went since is freed here, so that no poll looks for one.
    fn add_from(&mut self, mut at: usize) -> Result<UdpHandle, Full> {
        let set = self.set;
        let rows = self.rows();
        while at < rows {
            self.free_if_settled(at);
            if let Some(e) = self.entries.as_mut().get_mut(at) {
                let state = e.state;
                if matches!(state, Use::Free) && (e.generation < u32::MAX) {
                    let generation = e.generation + 1;
                    *e = UdpEntry::EMPTY;
                    let tag = tag_of(set, generation);
                    e.generation = generation;
                    e.tag = tag;
                    e.state = Use::Named;
                    self.count += 1;
                    if let Some(row) = row_u32(at) {
                        return Ok(UdpHandle { tag, row });
                    }
                }
            }
            at += 1;
        }
        Err(Full)
    }

    /// Makes one more row, free; `false` when there is no memory for it, when a
    /// handle could not name it, or when its queues would be longer than any queue
    /// [`Udp::new`] takes. The other rows stay as they are.
    fn grow(&mut self) -> bool {
        let half = usize::MAX / 2;
        if row_u32(self.rows()).is_none() | (self.queue_entries > half) | (self.queue_bytes > half)
        {
            return false;
        }
        let one = Config {
            sockets: 1,
            entries: self.queue_entries,
            payload_bytes: self.queue_bytes,
        };
        UM::grow(&mut self.udp.rows, &mut self.entries, &one)
    }

    /// The row `h` names, when it names a live socket of this set.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn row_of(&self, h: UdpHandle) -> Result<usize, InvalidHandle> {
        let at = h.row as usize;
        match self.entries.as_ref().get(at) {
            Some(e) if e.tag == h.tag => Ok(at),
            _ => Err(InvalidHandle),
        }
    }

    /// The handle naming row `at`, if one does.
    pub(crate) fn handle_at(&self, at: usize) -> Option<UdpHandle> {
        match self.entries.as_ref().get(at) {
            Some(e) => {
                let state = e.state;
                match (state, row_u32(at)) {
                    (Use::Named, Some(row)) => Some(UdpHandle { tag: e.tag, row }),
                    _ => None,
                }
            }
            None => None,
        }
    }

    /// Closes the socket at `at`: no handle names it, its port is free and
    /// what it received is gone. The row leaves once the datagrams queued to
    /// send have gone or been refused: now, when there are none.
    pub(crate) fn remove(&mut self, at: usize) {
        if let Some(row) = self.udp.rows.row_mut(at) {
            row.close();
        }
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.state = Use::Leaving;
            e.tag = 0;
            e.error = None;
            e.pending = Pending::NONE;
        }
        self.free_if_settled(at);
    }

    /// Whether entry `at` is leaving.
    fn leaving(&self, at: usize) -> bool {
        match self.entries.as_ref().get(at) {
            Some(e) => {
                let state = e.state;
                matches!(state, Use::Leaving)
            }
            None => false,
        }
    }

    /// Frees the leaving entry at `at` when its row has no datagram queued
    /// to send.
    fn free_if_settled(&mut self, at: usize) {
        if !self.leaving(at) || (self.tx_len(at) > 0) {
            return;
        }
        if let Some(row) = self.udp.rows.row_mut(at) {
            row.waiting = 0;
        }
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.state = Use::Free;
        }
        self.count = self.count.saturating_sub(1);
    }

    /// An error for row `at`, the socket's last, kept when a handle names the row: no
    /// one can read a leaving one's.
    #[cold]
    #[inline(never)]
    pub(crate) fn note_error(&mut self, at: usize, error: UdpError) {
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            let state = e.state;
            if matches!(state, Use::Named) {
                e.error = Some(error);
            }
        }
    }

    /// Datagrams queued to send in row `at`.
    fn tx_len(&self, at: usize) -> usize {
        match self.udp.rows.row(at) {
            Some(s) => s.tx.len,
            None => 0,
        }
    }

    /// Whether a row has a datagram queued to send.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn waiting(&self) -> bool {
        if self.count == 0 {
            return false;
        }
        if self.rows() == 1 {
            return self.tx_len(0) > 0;
        }
        self.first_waiting() != usize::MAX
    }

    #[cold]
    #[inline(never)]
    fn first_waiting(&self) -> usize {
        let rows = self.rows();
        let mut at = 0;
        while at < rows {
            if self.tx_len(at) > 0 {
                return at;
            }
            at += 1;
        }
        usize::MAX
    }

    /// Whether a binding acquires IPv4.
    pub(crate) fn acquiring(&self) -> bool {
        let rows = self.rows();
        let mut at = 0;
        while at < rows {
            if let Some(s) = self.udp.rows.row(at) {
                let bootstrap = s.bootstrap;
                if matches!(bootstrap, Bootstrap::Acquiring) {
                    return true;
                }
            }
            at += 1;
        }
        false
    }

    /// Datagrams queued to read, over every row.
    pub(crate) fn rx_total(&self) -> usize {
        let rows = self.rows();
        let mut total = 0usize;
        let mut at = 0;
        while at < rows {
            if let Some(s) = self.udp.rows.row(at) {
                total = total.saturating_add(s.rx.len);
            }
            at += 1;
        }
        total
    }

    /// The error a socket reads for a datagram to `destination` UDP dropped
    /// unsent for `why`: what IP answers the same SEND, with the most octets
    /// that go, zero when the link carries none of the destination's family.
    const fn unsent_error(&self, why: UdpRefusal, destination: &Address) -> UdpError {
        match why {
            UdpRefusal::DoesNotFit => {
                let (size, length_max) = match destination {
                    Address::V4(_) => (self.udp.size4_max, fictionet_layer_udp::LENGTH4_MAX),
                    Address::V6(_) => (self.udp.size6_max, fictionet_layer_udp::LENGTH6_MAX),
                };
                let most = if size < length_max { size } else { length_max };
                UdpError::Refused(SendRefusal::TooLarge(length(most)))
            }
            UdpRefusal::SourceNotLocal
            | UdpRefusal::NoSourceAddress
            | UdpRefusal::FamilyMismatch
            | UdpRefusal::PortNotSenders
            | UdpRefusal::BufferFull
            | UdpRefusal::OptionsUnsupported => UdpError::Refused(SendRefusal::Arguments),
        }
    }

    /// Takes UDP's next report, keeping a refusal of a datagram a socket
    /// queued as that socket's error; whether another pull is needed.
    #[inline]
    pub(crate) fn pull_once(&mut self, now: u64) -> bool {
        match Takes::pull(&mut self.udp, now) {
            Pulled::Nothing => false,
            Pulled::Up(FromUdp::IpResult {
                handle: Some(at),
                result: SendResult::Refused(why),
            }) => {
                self.note_error(at, error_of(why));
                true
            }
            Pulled::Up(FromUdp::Unsent {
                handle,
                why,
                destination,
            }) => {
                let error = self.unsent_error(why, &destination);
                self.note_error(handle, error);
                true
            }
            Pulled::Taken | Pulled::Up(_) => true,
        }
    }

    /// UDP's `pull`, until it answers nothing; whether it handed anything
    /// up: a refusal, of a datagram that so left its socket's queue.
    #[cold]
    #[inline(never)]
    pub(crate) fn pull_all(&mut self, now: u64) -> bool {
        if self.rows() == 1 {
            return self.pull_single(now);
        }
        self.pull_heads(now)
    }

    /// One row: with no refusal or deferral to process, a sendable next
    /// datagram leaves the pull nothing to report or write back.
    fn pull_single(&mut self, now: u64) -> bool {
        if self.udp.send_error.is_none()
            && (self.udp.deferred_at == u64::MAX)
            && let Some(next) = self.udp.first(0)
            && self.udp.queued_is_sendable(next)
        {
            return false;
        }
        let mut handed = false;
        while self.pull_once(now) {
            handed = true;
        }
        handed
    }

    /// Pulls reports and checks the next datagram UDP selects. A silent
    /// source deferral passes the socket's turn, so the next one is
    /// checked too; a deferral that wraps to the same turn has passed every
    /// eligible socket in that round.
    fn pull_heads(&mut self, now: u64) -> bool {
        let mut handed = false;
        loop {
            let turn = self.udp.turn;
            if self.pull_once(now) {
                handed = true;
            } else if self.udp.turn == turn {
                break;
            }
        }
        handed
    }

    /// Clears deferred rows once the layers below may have resolved them.
    #[inline]
    pub(crate) fn unblock(&mut self) {
        if self.udp.deferred_at != u64::MAX {
            self.unblock_cold();
        }
    }

    #[cold]
    #[inline(never)]
    fn unblock_cold(&mut self) {
        Layer::unblocked(&mut self.udp);
    }
}
