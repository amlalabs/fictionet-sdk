//! The UDP table: the UDP layer, one entry per row, and the calls a UDP
//! socket's user makes on its row's two queues.

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Rows, Takes};
use fictionet_interface_datagrams::{DfMode, IcmpMessage, SendRefusal, SendResult, length};
use fictionet_interface_datagrams_with_ports::{FromUdp, SendRefusal as UdpRefusal};
use fictionet_layer_udp::{Bootstrap, BootstrapRefusal, Udp};

use super::{
    Endpoint, Full, InvalidHandle, ListenEndpoint, UdpEntry, UdpHandle, UdpMemory, Use, row_u32,
    tag_of,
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

/// A UDP socket as its user reads it: a copy, made at the call.
#[derive(Clone, Copy, Debug)]
pub struct UdpStatus {
    /// What it is bound to; port zero when unbound.
    pub endpoint: ListenEndpoint,
    /// It is bound.
    pub is_open: bool,
    /// The send queue has room for another datagram's entry.
    pub can_send: bool,
    /// A datagram waits to be read, possibly of no octets.
    pub can_recv: bool,
    /// Datagrams the receive queue holds.
    pub packet_recv_capacity: usize,
    /// Datagrams the send queue holds.
    pub packet_send_capacity: usize,
    /// Octets the receive queue holds.
    pub payload_recv_capacity: usize,
    /// Octets the send queue holds.
    pub payload_send_capacity: usize,
    /// Octets queued to send.
    pub send_queue: usize,
    /// Octets queued to read.
    pub recv_queue: usize,
}

/// A UDP socket's settings, read and written whole.
#[derive(Clone, Copy, Debug)]
pub struct UdpOptions {
    /// The hop limit, `None` for the interface's; never zero.
    pub hop_limit: Option<u8>,
    /// How the Don't Fragment bit is set.
    pub df_mode: DfMode,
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

/// Why a send was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpSendError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// The socket is unbound, an address or port is unspecified, the local
    /// address is of the other family, or the remote is IPv6 on a link whose
    /// MTU is under 1280 (RFC 8200 section 5).
    Unaddressable,
    /// The send queue has no room for the datagram now.
    WouldBlock,
    /// The datagram is larger than the interface sends.
    TooLarge,
    /// No datagram was placed since the last send or close of the socket,
    /// or the queue moved its place since.
    InvalidCount,
}

/// Why a receive was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpRecvError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// No datagram waits.
    WouldBlock,
    /// The datagram is larger than the buffer given: nothing is copied, and
    /// it stays in the queue.
    Truncated,
}

/// Why IPv4 acquisition was not permitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BootstrapError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// The UDP layer's refusal.
    Refused(BootstrapRefusal),
}

/// Why `set_options` was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UdpOptionsError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// A hop limit of zero (RFC 1122 section 3.2.1.7).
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
    /// Whether the place was given for a datagram from 0.0.0.0 under the
    /// socket's bootstrap permission: it is given up when that permission
    /// ends.
    pub(crate) bootstrap: bool,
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
        bootstrap: false,
    };
}

/// The most data octets a UDP datagram carries under IP's `MMS_S`
/// `size` and the Length field's limit `length_max` (RFC 768; RFC 1122
/// section 3.3.3); `0` when `size` is zero (the family is off).
pub const fn payload_max(size: usize, length_max: usize) -> usize {
    let most = if size < length_max { size } else { length_max };
    most.saturating_sub(fictionet_layer_udp::HEADER)
}

/// What a UDP socket's error reads: an ICMP error about a datagram it
/// queued, or IP's refusal of one that never went (Linux's error queue, of
/// ICMP or of local origin).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UdpError {
    /// An ICMP error about a datagram the socket sent (RFC 1122 section
    /// 4.1.3.3), or Address Unreachable for one whose IPv6 next hop did not
    /// answer (RFC 4861 section 7.2.2).
    Icmp(IcmpMessage),
    /// IP refused a datagram the socket queued: `TooLarge` when it is longer
    /// than its path takes, with the most octets that go, the UDP header's
    /// eight among them (Linux's `EMSGSIZE`), and the rest of IP's refusals.
    /// A datagram UDP drops itself reads as IP would answer its SEND:
    /// `Arguments` for a source the host does not hold, `TooLarge` for one
    /// that does not fit.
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
    /// The most data octets a datagram to an IPv4 destination carries.
    pub(crate) payload4_max: usize,
    /// The same to an IPv6 destination.
    pub(crate) payload6_max: usize,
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
            payload4_max: self.payload4_max,
            payload6_max: self.payload6_max,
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
            payload4_max: usize::MAX,
            payload6_max: usize::MAX,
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

    /// Names a free row. A leaving row whose last datagram went since is
    /// freed here, so that no poll looks for one.
    pub(crate) fn add(&mut self) -> Result<UdpHandle, Full> {
        let set = self.set;
        let rows = self.rows();
        let mut at = 0;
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
            row.deferred = false;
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

    /// One row: with no refusal or deferral to process, a sendable head
    /// leaves the pull nothing to report or write back.
    fn pull_single(&mut self, now: u64) -> bool {
        if self.udp.send_error.is_none()
            && (self.udp.deferred_at == u64::MAX)
            && let Some(s) = self.udp.rows.row(0)
            && let Some(head) = s.tx.front()
            && self.udp.queued_is_sendable(head)
        {
            return false;
        }
        let mut handed = false;
        while self.pull_once(now) {
            handed = true;
        }
        handed
    }

    /// Pulls reports and checks the queued head UDP selects. A silent
    /// source deferral passes the socket's turn, so the next head is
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

    /// The largest datagrams IP takes now (`MMS_S`), changed with the
    /// interface's configuration or link MTU. A queued datagram that no
    /// longer fits is refused at its socket's turn (`pull_once`).
    #[cold]
    #[inline(never)]
    pub(crate) const fn set_sizes(&mut self, size4_max: usize, size6_max: usize) {
        self.udp.set_sizes(size4_max, size6_max);
        self.payload4_max = payload_max(size4_max, fictionet_layer_udp::LENGTH4_MAX);
        self.payload6_max = payload_max(size6_max, fictionet_layer_udp::LENGTH6_MAX);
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
