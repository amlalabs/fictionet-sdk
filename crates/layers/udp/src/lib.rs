#![no_std]
#![allow(
    clippy::expl_impl_clone_on_copy,
    reason = "A derived clone of a type with an Option field calls Option's clone, which Aeneas leaves as an axiom."
)]
//! UDP (RFC 768, RFC 1122 section 4.1, RFC 8200 section 8.1) as one layer
//! of Fictionet's combined stack.
//!
//! The layer is the host's datagram sockets. A datagram from IP is checked
//! where it lies (`fictionet_proto_udp::datagram`, which is proved), and
//! its data copied into the receive queue of the socket
//! bound to its port; a datagram from a source no host sends from is
//! dropped, and one for no socket is refused, for IP to answer with Port
//! Unreachable, unless no ICMP error may be sent about it. An ICMP error
//! about a datagram a socket sent goes up as it arrives. A socket's
//! queued datagram goes down written in place behind IP's header, unless
//! UDP may not send it: then it is dropped.
//!
//! UDP takes a datagram of any length its Length field can say, so whoever
//! puts it on another IP layer has to keep datagrams within what that layer
//! and the path take (RFC 1122 section 3.3.3, RFC 1191 section 6.2); in our
//! stack IP does it.

mod connected;
mod memory;

pub use connected::{ConnectedUdp, Peer};

pub use memory::{
    ADDRESSES, AddressList, Addresses, Arenas, Config, HostConfig, Memory, QueueSizes, RowMemory,
    memory_fits, queues_fit,
};

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, Learns, NoUnit, Pulled, Sending, Takes,
};
use fictionet_interface_datagrams::{
    Control, Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, DfMode, Errored,
    IcmpMessage, IpSend, Leading, Options4, PortUnreachable, Query, Reply, SendRefusal, SendResult,
    Specific, TooBig, TransportError, Up, Upward, length, route_end,
};
use fictionet_interface_datagrams_with_ports::{
    BindOutcome, BindRefusal, BindRequest, BootstrapOutcome, Delivered, FromUdp, Held, IpAddrs,
    ReceivePort, RecvError, SendOutcome, SendRefusal as UdpSendRefusal, SendRequest, ToUdp,
};

/// What IP hands UDP: a datagram in the packet it came in, or an ICMP
/// error.
pub type FromIp<'a> = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;

/// UDP's SEND to IP, the datagram written in place behind IP's header: the
/// record carries the datagram's length (RFC 1122 3.4 SEND's `len`), with
/// the IP options in front of it.
pub type ToIp = IpSend<u32, Leading>;

/// What UDP gives the layer above (`crates/interfaces/datagrams-with-ports`),
/// each port named by its row. An ICMP error goes up through the trait as
/// it arrives; the rows' calls carry the rest.
pub type ToUser<'a> = FromUdp<usize, &'a [u8], IcmpMessage>;

/// What the layer above asks of UDP (`crates/interfaces/datagrams-with-ports`),
/// each receive port named by its row, a send carrying its data and IP
/// options: the calls `Udp::call` answers.
pub type FromUser<'a> = ToUdp<usize, &'a [u8]>;

/// What a receive operation gives the application: `FromUdp` with each
/// octets field the number of its octets, copied in field order into the
/// application's buffer.
pub type ToUserCopied = FromUdp<usize, usize, IcmpMessage>;
use fictionet_proto_udp::datagram::{self, Checksum};

/// UDP's header.
pub const HEADER: usize = 8;
/// UDP's protocol number.
pub const PROTOCOL: u8 = 17;
/// The largest UDP datagram IPv4 carries with no options: the Total Length
/// field's 65,535 octets less the 20-octet header (RFC 791 section 3.1).
pub const LENGTH4_MAX: usize = 65_515;
/// The largest UDP datagram IPv6 carries: the Payload Length field's 65,535
/// octets (RFC 8200 section 3).
pub const LENGTH6_MAX: usize = 65_535;
/// First port of the RFC 6056 section 3.2 whole ephemeral range (1024-65535).
pub const EPHEMERAL_MIN: u16 = 1024;
/// Last port of the RFC 6056 section 3.2 whole ephemeral range (1024-65535).
pub const EPHEMERAL_MAX: u16 = 65_535;
/// Count of ports in the RFC 6056 section 3.2 whole ephemeral range
/// (`65535 - 1024 + 1 = 64512`).
pub const EPHEMERAL_COUNT: u32 = 64_512;
/// Minimum per-socket receive and send buffer capacity in octets (`1452`).
///
/// Ensures an empty buffer never drops a mandatory minimum-size datagram:
/// IPv6's 1500-octet reassembly minimum less the 40-octet IPv6 header and
/// 8-octet UDP header (RFC 8200 section 5; strictly larger than IPv4's
/// `548 = 576 - 20 - 8`, RFC 1122 section 3.3.2).
pub const MIN_RECEIVE_BUFFER: usize = 1452;

/// The draw of RFC 6056 Algorithm 1's ephemeral bind number `step`: the
/// first four octets of block `step` of the `ChaCha20` keystream under
/// `key`, the ports' own key.
#[must_use]
pub fn ephemeral_draw(key: &[u8; 32], step: u64) -> u32 {
    use fictionet_core::Generator;
    let block = fictionet_core::ChaCha20.block(key, step);
    u32::from_le_bytes([block[0], block[1], block[2], block[3]])
}

/// Whether a received datagram carried a checksum.
// `Udp.Delivered.checksummed` in `rfc/udp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checksummed {
    /// Its Checksum field was nonzero, and checked.
    Checked,
    /// Its Checksum field was zero: "the transmitter generated no checksum"
    /// (RFC 768).
    Absent,
}

/// What a queue entry holds.
#[derive(Copy, Debug)]
#[repr(C)]
pub enum Entry {
    /// A datagram to send, with what the application's send asked of it
    /// beyond its addresses and data (RFC 768 User Interface; RFC 1122
    /// 4.1.4: "An application-layer program MUST be able to set the TTL and
    /// TOS values as well as IP options for sending a UDP datagram"), its IP
    /// options (`options` octets) in front of its data in the run.
    Outbound {
        /// Its Source Port, as the send named it.
        source_port: u16,
        /// Whether its source, `Meta::local`, was checked to be one of the
        /// host's addresses (RFC 1122 section 3.3.4.2): when it was queued
        /// from a socket's checked bound address or through the layer's
        /// send call, or when it was first in its queue and UDP looked it
        /// up. A datagram whose source is checked goes without looking it
        /// up again.
        source: SourceCheck,
        /// The TOS IP sends it with.
        tos: u8,
        /// The TTL IP sends it with, or IP's default.
        hop_limit: Option<u8>,
        /// The IPv4 Don't Fragment policy (RFC 1122 3.4, 4.1.4).
        df_mode: DfMode,
        /// The octets of IP options in front of the data (RFC 1122 4.1.3.2).
        options: Leading,
    },
    /// A received datagram, its IP options (`options` octets) in front of
    /// its data in the run: what RECV passes up with it (RFC 1122 3.4,
    /// 4.1.3.2, 4.1.3.5).
    Datagram {
        /// The specific destination, `None` when the arrival interface has
        /// no address (RFC 1122 3.2.1.3, 4.1.3.5).
        specific: Option<Address>,
        /// Whether it carried a checksum.
        checksummed: Checksummed,
        /// The octets of IP options in front of the data.
        options: usize,
    },
}

/// The IPv6 neighbour resolution of a queued datagram.
#[derive(Clone, Copy, Debug)]
pub enum WaitV6 {
    /// The datagram has no outstanding neighbour resolution.
    None,
    /// The datagram waits for the address resolution of this next hop.
    Resolving(u128),
    /// Resolution failed and a SEND result is owed to the socket.
    Failed,
}

/// One entry in a queue: the other end, and where its octets lie.
#[derive(Copy, Debug)]
#[repr(C)]
pub struct Meta {
    /// This host's address: the destination in the IP header of a
    /// received datagram, the source of one to send (unspecified, all
    /// zeros, for the interface's first of the family).
    pub local: Address,
    /// The other end's address.
    pub remote: Address,
    /// The other end's port.
    pub port: u16,
    /// Where its octets start in the queue's octets.
    pub offset: usize,
    /// How many octets.
    pub len: usize,
    /// What it holds.
    pub entry: Entry,
    /// The resolution a datagram to send waits for.
    pub wait_v6: WaitV6,
}

impl Meta {
    /// An empty entry.
    pub const EMPTY: Self = Self {
        local: Address::V4([0; 4]),
        remote: Address::V4([0; 4]),
        port: 0,
        offset: 0,
        len: 0,
        entry: Entry::Outbound {
            source_port: 0,
            tos: 0,
            hop_limit: None,
            df_mode: DfMode::Want,
            source: SourceCheck::Unchecked,
            options: Leading::NONE,
        },
        wait_v6: WaitV6::None,
    };

    /// The octets of IP options in front of its data.
    #[must_use]
    pub const fn options(&self) -> usize {
        self.entry.options()
    }
}

impl Entry {
    /// The octets of IP options in front of the data.
    #[must_use]
    pub const fn options(&self) -> usize {
        match *self {
            Self::Datagram { options, .. } => options,
            Self::Outbound { options, .. } => options.octets(),
        }
    }
}

// Clones written out as copies: a derived clone would call `Option`'s
// clone, which Aeneas's library leaves as an axiom.

impl Clone for Entry {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for Meta {
    fn clone(&self) -> Self {
        *self
    }
}

/// A queue of datagrams: their entries in a ring of `M`, their data, each
/// in one run, in a ring of octets `P`.
#[derive(Clone)]
pub struct Queue<M, P> {
    /// The entries.
    pub meta: M,
    /// The data.
    pub payload: P,
    /// Where the first entry lies.
    start: usize,
    /// How many entries.
    pub len: usize,
    /// Where the next datagram's data goes.
    tail: usize,
}

impl<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>> Queue<M, P> {
    /// An empty queue on `meta` and `payload`.
    pub const fn new(meta: M, payload: P) -> Self {
        Self {
            meta,
            payload,
            start: 0,
            len: 0,
            tail: 0,
        }
    }

    /// How many entries and octets it has room for.
    #[inline]
    #[must_use]
    pub fn sizes(&self) -> QueueSizes {
        QueueSizes {
            entries: self.meta.as_ref().len(),
            payload_bytes: self.payload.as_ref().len(),
        }
    }

    /// Where data of `len` octets can go, in one run, or `None` when the
    /// queue has no room for it.
    #[inline]
    #[must_use]
    pub fn place(&self, len: usize) -> Option<usize> {
        let capacity = self.payload.as_ref().len();
        let entries = self.meta.as_ref().len();
        if self.len == entries {
            return None;
        }
        if self.len == 0 {
            return if len <= capacity { Some(0) } else { None };
        }
        let head = self.meta.as_ref()[self.start].offset;
        // `len` is the caller's, and any number: it is compared with the room
        // and never added to the tail. The tail is at most the capacity.
        //
        // Unwrapped when the tail is at or past the oldest run: a tail at
        // the oldest run's offset means every live run is empty.
        if self.tail >= head {
            if len <= capacity - self.tail {
                return Some(self.tail);
            }
            return if len < head { Some(0) } else { None };
        }
        if len < head - self.tail {
            Some(self.tail)
        } else {
            None
        }
    }

    /// Moves the runs of a queue that has not wrapped, all of them from the
    /// oldest one to the tail, to the end of the octets. Before the next run
    /// goes to the front: the octets after the last one would else be of no
    /// use until every run at the back has gone, and a datagram be refused
    /// though twice its octets are free.
    #[cold]
    #[inline(never)]
    fn wrap_runs(&mut self) {
        let gap = self.payload.as_ref().len() - self.tail;
        if gap == 0 {
            return;
        }
        let head = self.meta.as_ref()[self.start].offset;
        self.move_up(head, self.tail, gap);
        self.rebase(0, head, head + gap);
        self.tail += gap;
    }

    /// The octets of the entries from the one with `first` older ones on have
    /// moved, as one run, from `from` to `to`: corrects where they lie.
    fn rebase(&mut self, first: usize, from: usize, to: usize) {
        let entries = self.meta.as_ref().len();
        let mut seen = first;
        while seen < self.len {
            let slot = wrap_slot(self.start + seen, entries);
            let offset = self.meta.as_ref()[slot].offset;
            self.meta.as_mut()[slot].offset = offset + to - from;
            seen += 1;
        }
    }

    /// Moves the octets from `from` to `end` `gap` further on.
    fn move_up(&mut self, from: usize, end: usize, gap: usize) {
        // From the last octet to the first, at most `gap` at a time: no
        // octet is written before it has moved.
        let mut end = end;
        while end > from {
            let left = end - from;
            let n = if left < gap { left } else { gap };
            let (low, high) = self.payload.as_mut().split_at_mut(end);
            high[gap - n..gap].copy_from_slice(&low[end - n..]);
            end -= n;
        }
    }

    /// Moves the octets from `from` to `end` back by `gap`.
    fn move_down(&mut self, from: usize, end: usize, gap: usize) {
        let mut from = from;
        while from < end {
            let left = end - from;
            let n = if left < gap { left } else { gap };
            let (low, high) = self.payload.as_mut().split_at_mut(from);
            low[from - gap..from - gap + n].copy_from_slice(&high[..n]);
            from += n;
        }
    }

    /// Appends a datagram with the IP options `options`, as many as `entry`
    /// counts, and the data `data`. Answers whether there was room, and it was
    /// no longer than a datagram to `remote` can be.
    #[inline]
    pub fn push(
        &mut self,
        local: Address,
        remote: Address,
        port: u16,
        entry: Entry,
        options: &[u8],
        data: &[u8],
    ) -> bool {
        let len = options.len() + data.len();
        let Some(at) = self.reserve(local, remote, port, entry, len) else {
            return false;
        };
        let at = self.put(at, options);
        self.put(at, data);
        true
    }

    /// Appends a datagram of `len` octets whose data is written in place
    /// after: answers where it lies, or `None` when there is no room, or when
    /// it is longer than a datagram to `remote` can be.
    #[allow(clippy::inline_always, reason = "`push` stays one with the send call")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn reserve(
        &mut self,
        local: Address,
        remote: Address,
        port: u16,
        entry: Entry,
        len: usize,
    ) -> Option<usize> {
        if !fits(&remote, len) {
            return None;
        }
        let Some(at) = self.place(len) else {
            return None;
        };
        if at < self.tail {
            self.wrap_runs();
        }
        let entries = self.meta.as_ref().len();
        let slot = wrap_slot(self.start + self.len, entries);
        self.meta.as_mut()[slot] = Meta {
            local,
            remote,
            port,
            offset: at,
            len,
            entry,
            wait_v6: WaitV6::None,
        };
        self.len += 1;
        self.tail = at + len;
        Some(at)
    }

    /// Shortens the last datagram appended to `len` octets, at most its
    /// length.
    pub fn shorten_last(&mut self, len: usize) {
        if self.len == 0 {
            return;
        }
        let entries = self.meta.as_ref().len();
        let slot = wrap_slot(self.start + self.len - 1, entries);
        let m = self.meta.as_ref()[slot];
        if len < m.len {
            self.meta.as_mut()[slot].len = len;
            self.tail = m.offset + len;
        }
    }

    /// The data of the entry `m`: where it lies in the queue's octets,
    /// past its IP options.
    #[inline]
    #[must_use]
    pub fn data(&self, m: &Meta) -> &[u8] {
        let options = m.options();
        if options > m.len {
            return &[];
        }
        &self.payload.as_ref()[m.offset + options..m.offset + m.len]
    }

    /// The octets of IP options the entry `m` holds in front of its data.
    #[must_use]
    pub fn options(&self, m: &Meta) -> &[u8] {
        let options = m.options();
        if options > m.len {
            return &[];
        }
        &self.payload.as_ref()[m.offset..m.offset + options]
    }

    /// The octets of every datagram held.
    #[must_use]
    pub fn octets(&self) -> usize {
        let entries = self.meta.as_ref().len();
        let mut total = 0;
        let mut seen = 0;
        while seen < self.len {
            total += self.meta.as_ref()[wrap_slot(self.start + seen, entries)].len;
            seen += 1;
        }
        total
    }

    /// Appends the entry `m` (its `offset` and `len` set here) whose run is
    /// the octets of the two parts, one after the other. Answers whether
    /// there was room.
    #[allow(
        clippy::inline_always,
        reason = "inlining into Udp::take eliminates the Meta stack copy STLF stall and folds empty slices"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn push_parts(&mut self, m: Meta, first: &[u8], second: &[u8]) -> bool {
        let capacity = self.payload.as_ref().len();
        let Some(len) = total(capacity, first.len(), second.len()) else {
            return false;
        };
        let Some(at) = self.place(len) else {
            return false;
        };
        if at < self.tail {
            self.wrap_runs();
        }
        let mut next = self.put(at, first);
        next = self.put(next, second);
        let entries = self.meta.as_ref().len();
        let slot = wrap_slot(self.start + self.len, entries);
        self.meta.as_mut()[slot] = Meta {
            offset: at,
            len,
            ..m
        };
        self.len += 1;
        self.tail = next;
        true
    }

    /// Copies `part` to `at` in the octets, where `place` found room for
    /// it; answers where the next part goes.
    #[inline]
    fn put(&mut self, at: usize, part: &[u8]) -> usize {
        if part.is_empty() {
            return at;
        }
        let end = at + part.len();
        self.payload.as_mut()[at..end].copy_from_slice(part);
        end
    }

    /// The first datagram's entry.
    #[inline]
    #[must_use]
    pub fn front(&self) -> Option<&Meta> {
        if self.len == 0 {
            return None;
        }
        Some(&self.meta.as_ref()[self.start])
    }

    /// The entry of the datagram with `before` older ones.
    #[inline]
    #[must_use]
    pub fn at(&self, before: usize) -> Option<&Meta> {
        if before >= self.len {
            return None;
        }
        let entries = self.meta.as_ref().len();
        Some(&self.meta.as_ref()[wrap_slot(self.start + before, entries)])
    }

    /// The first datagram's data: its run past any IP options.
    #[inline]
    #[must_use]
    pub fn front_data(&self) -> &[u8] {
        if self.len == 0 {
            return &[];
        }
        let m = self.meta.as_ref()[self.start];
        let options = m.options();
        if options > m.len {
            return &[];
        }
        &self.payload.as_ref()[m.offset + options..m.offset + m.len]
    }

    /// The first entry's whole run: a received datagram's IP options then
    /// its data.
    #[must_use]
    pub fn front_run(&self) -> &[u8] {
        if self.len == 0 {
            return &[];
        }
        let m = self.meta.as_ref()[self.start];
        &self.payload.as_ref()[m.offset..m.offset + m.len]
    }

    /// Drops the first datagram.
    #[inline]
    pub fn pop(&mut self) {
        if self.len != 0 {
            self.pop_front();
        }
    }

    /// Drops the head of a queue known to be nonempty.
    #[inline]
    fn pop_front(&mut self) {
        self.len -= 1;
        if self.len == 0 {
            self.start = 0;
            self.tail = 0;
        } else {
            let entries = self.meta.as_ref().len();
            self.start = wrap_slot(self.start + 1, entries);
        }
    }

    /// Sets the resolution the datagram with `before` older ones waits for.
    fn set_wait(&mut self, before: usize, wait: WaitV6) {
        if before < self.len {
            let entries = self.meta.as_ref().len();
            self.meta.as_mut()[wrap_slot(self.start + before, entries)].wait_v6 = wait;
        }
    }

    /// Marks every datagram that waits for the resolution of `hop` as failed.
    fn fail_v6(&mut self, hop: u128) {
        let entries = self.meta.as_ref().len();
        let mut seen = 0;
        while seen < self.len {
            let slot = wrap_slot(self.start + seen, entries);
            let m = self.meta.as_ref()[slot];
            if let WaitV6::Resolving(waiting) = m.wait_v6
                && waiting == hop
            {
                self.meta.as_mut()[slot].wait_v6 = WaitV6::Failed;
            }
            seen += 1;
        }
    }

    /// How many datagrams are older than the oldest whose lookup failed.
    fn failed_v6(&self) -> Option<usize> {
        let mut before = 0;
        while let Some(m) = self.at(before) {
            if matches!(m.wait_v6, WaitV6::Failed) {
                return Some(before);
            }
            before += 1;
        }
        None
    }

    /// Drops the datagram with `before` older ones, which keep their order.
    #[inline]
    pub fn remove(&mut self, before: usize) {
        if before >= self.len {
            return;
        }
        if before > 0 {
            self.close_run(before);
        }
        self.pop_front();
    }

    /// Closes the run of the datagram with `before` older ones, so that no
    /// octets lie free between two runs, and moves the older entries over
    /// its entry: the first place is the one left over.
    #[cold]
    #[inline(never)]
    fn close_run(&mut self, before: usize) {
        let entries = self.meta.as_ref().len();
        let head = self.meta.as_ref()[self.start].offset;
        let gone = self.meta.as_ref()[wrap_slot(self.start + before, entries)];
        let gap = if before + 1 == self.len {
            // The newest one: the octets after the run before it are free.
            let newest = self.meta.as_ref()[wrap_slot(self.start + before - 1, entries)];
            self.tail = newest.offset + newest.len;
            0
        } else if gone.len == 0 {
            0
        } else if gone.offset >= head {
            self.move_up(head, gone.offset, gone.len);
            gone.len
        } else {
            // The queue has wrapped between the two: the newer runs move.
            let next = gone.offset + gone.len;
            self.move_down(next, self.tail, gone.len);
            self.rebase(before + 1, next, gone.offset);
            self.tail -= gone.len;
            0
        };
        self.move_entries(before, gap);
    }

    /// Moves the `count` oldest entries one place on, over the one after
    /// them; their runs lie `gap` octets further on.
    fn move_entries(&mut self, count: usize, gap: usize) {
        let entries = self.meta.as_ref().len();
        let mut to = count;
        while to > 0 {
            let m = self.meta.as_ref()[wrap_slot(self.start + to - 1, entries)];
            self.meta.as_mut()[wrap_slot(self.start + to, entries)] = Meta {
                offset: m.offset + gap,
                ..m
            };
            to -= 1;
        }
    }

    /// Empties the queue.
    pub const fn clear(&mut self) {
        self.start = 0;
        self.len = 0;
        self.tail = 0;
    }

    /// Marks every datagram queued from 0.0.0.0 on `port` under a bootstrap
    /// permission (`SourceCheck::Unspecified`) as queued under one that has
    /// ended (`SourceCheck::Revoked`).
    pub fn revoke_unspecified(&mut self, port: u16) {
        let entries = self.meta.as_ref().len();
        let mut seen = 0;
        while seen < self.len {
            let slot = wrap_slot(self.start + seen, entries);
            let m = self.meta.as_ref()[slot];
            if let Entry::Outbound {
                source_port,
                tos,
                hop_limit,
                df_mode,
                source: SourceCheck::Unspecified,
                options,
            } = m.entry
                && source_port == port
            {
                self.meta.as_mut()[slot].entry = Entry::Outbound {
                    source_port,
                    tos,
                    hop_limit,
                    df_mode,
                    source: SourceCheck::Revoked,
                    options,
                };
            }
            seen += 1;
        }
    }

    /// Checks the source of every datagram queued to send against the
    /// host's addresses (`Entry::Outbound`'s `source`).
    pub fn check_sources(&mut self, source4: u32, source6: u128, addresses: &impl AddressList) {
        let entries = self.meta.as_ref().len();
        let mut seen = 0;
        while seen < self.len {
            let slot = wrap_slot(self.start + seen, entries);
            let m = self.meta.as_ref()[slot];
            if let Entry::Outbound {
                source_port,
                tos,
                hop_limit,
                df_mode,
                source,
                options,
            } = m.entry
            {
                self.meta.as_mut()[slot].entry = Entry::Outbound {
                    source_port,
                    tos,
                    hop_limit,
                    df_mode,
                    source: if matches!(source, SourceCheck::Unspecified | SourceCheck::Revoked) {
                        source
                    } else if same_family(&m.local, &m.remote) {
                        let checked = check(source4, source6, addresses, &m.local);
                        let was_held = matches!(source, SourceCheck::Held | SourceCheck::Withdrawn);
                        // `group4` and `group6` written out: a call here is
                        // one more step for every queued datagram.
                        let named_unicast = match m.local {
                            Address::V4(a) => {
                                let address = u32::from_be_bytes(a);
                                (address != 0) & ((address >> 28) != 0xe) & (address != u32::MAX)
                            }
                            Address::V6(a) => {
                                let address = u128::from_be_bytes(a);
                                (address != 0) & ((address >> 120) != 0xff)
                            }
                        };
                        if matches!(checked, SourceCheck::Unchecked) & was_held & named_unicast {
                            SourceCheck::Withdrawn
                        } else {
                            checked
                        }
                    } else {
                        SourceCheck::Unchecked
                    },
                    options,
                };
            }
            seen += 1;
        }
    }
}

/// Wraps `at` into `0..entries`, avoiding hardware division for indices
/// below `2 * entries` while matching `at % entries` for every `at`.
#[inline]
const fn wrap_slot(at: usize, entries: usize) -> usize {
    if at < entries {
        at
    } else {
        let wrapped = at - entries;
        if wrapped < entries {
            wrapped
        } else {
            at % entries
        }
    }
}

/// `a + b`, when it is at most `capacity`.
const fn total(capacity: usize, a: usize, b: usize) -> Option<usize> {
    if a > capacity {
        return None;
    }
    if b > capacity - a {
        return None;
    }
    Some(a + b)
}

/// Whether a datagram's source is one of the host's addresses (RFC 1122
/// section 3.3.4.2), as last checked.
///
/// For an unspecified source: whether the interface has an address of its
/// family to send it from. Checked at bind, when the datagram is queued,
/// and whenever the host's addresses change, so a send never looks it up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceCheck {
    /// Not checked, or not one of the host's addresses.
    Unchecked,
    /// It is one of the host's addresses.
    Held,
    /// A queued datagram's only: the unspecified IPv4 address 0.0.0.0, named
    /// by the application on a socket that holds the bootstrap permission
    /// ([`Bootstrap`]). Never one of the host's addresses and never looked
    /// up: the datagram goes from 0.0.0.0, to the limited broadcast
    /// address, while its socket holds the permission, and from no other
    /// address (RFC 1122 section 3.2.1.3 (a)).
    Unspecified,
    /// A queued datagram's only: one queued from 0.0.0.0 under a bootstrap
    /// permission that has since ended. It never goes from 0.0.0.0, even
    /// when the permission is given again: `pull` refuses it
    /// (`SourceNotLocal`).
    Revoked,
    /// A queued datagram's named source was held and is no longer local.
    Withdrawn,
}

/// Whether a socket may send from the unspecified IPv4 address while the
/// host acquires its address.
///
/// RFC 1122 section 3.2.1.3 (a): {0, 0} "MUST NOT be sent, except as a
/// source address as part of an initialization procedure by which the
/// host learns its own IP address"; RFC 2131 section 4.1. Off unless the application turns it on for a binding of
/// its own ([`Udp::permit_bootstrap`]) for as long as an address
/// acquisition lasts; binding and closing turn it off. It names no port:
/// the binding is the application's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bootstrap {
    /// No: every datagram goes from one of the host's addresses.
    Off,
    /// An address acquisition is under way on this binding: a datagram
    /// queued from 0.0.0.0 to the limited broadcast address 255.255.255.255
    /// goes from 0.0.0.0, and a unicast IP took only for the acquisition
    /// (`Specific::Acquiring`) comes to this binding alone.
    Acquiring,
}

/// What a UDP socket or its network lacks to ask for an IPv4 address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootstrapRefusal {
    /// The socket has no port.
    NotBound,
    /// The socket is bound to an address, or to one other side. It needs a port alone.
    NotAnyIpv4,
    /// Another socket has the same port.
    PortShared,
    /// The network was not made for it. In `fictionet-net`, build it with `acquiring`.
    NotAcquiring,
}

/// One socket: the port it is bound to (zero for none), the local address
/// it is bound to (`None` for every one), and its two queues.
pub struct Socket<M, P> {
    /// The local port; zero when not bound.
    pub port: u16,
    /// How many of the oldest datagrams to send wait for the layer below
    /// (for an ARP or ND resolution) until time advances or
    /// `Layer::unblocked` fires; the one behind them is sent next. A sender
    /// keeps a queue "for each neighbor" (RFC 4861 section 7.2.2).
    pub waiting: usize,
    /// The local address it takes datagrams for, or every one.
    pub address: Option<Address>,
    /// Whether a datagram this socket sends to an IPv4 destination from its
    /// bound address, or from the interface's when it is bound to every
    /// one, goes from one of the host's addresses, as last checked.
    pub checked4: SourceCheck,
    /// The same to an IPv6 destination.
    pub checked6: SourceCheck,
    /// The only remote address and port it takes datagrams from, if any
    /// (RFC 8085 5.1).
    pub remote: Option<(Address, u16)>,
    /// Whether it may send from the unspecified address while the host
    /// acquires its address.
    pub bootstrap: Bootstrap,
    /// Datagrams received.
    pub rx: Queue<M, P>,
    /// Datagrams to send.
    pub tx: Queue<M, P>,
}

impl<M: Clone, P: Clone> Clone for Socket<M, P> {
    fn clone(&self) -> Self {
        Self {
            port: self.port,
            waiting: self.waiting,
            address: self.address,
            checked4: self.checked4,
            checked6: self.checked6,
            remote: self.remote,
            bootstrap: self.bootstrap,
            rx: self.rx.clone(),
            tx: self.tx.clone(),
        }
    }
}

impl<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>> Socket<M, P> {
    /// The receive port the socket is: its address (or every one), port,
    /// and the remote it filters on, if any.
    #[must_use]
    pub const fn receive_port(&self) -> ReceivePort {
        ReceivePort {
            address: self.address,
            port: self.port,
            remote: self.remote,
        }
    }

    /// Whether a bind may take the socket: it is bound to nothing, and its
    /// queues have memory.
    fn unbound(&self) -> bool {
        (self.port == 0) && !self.rx.sizes().none()
    }

    /// Makes the socket the receive port `req` asks for (RFC 768 User
    /// Interface: "the creation of new receive ports"; RFC 1122 4.1.5:
    /// "Applic layer can specify Local IP addr", "Applic layer specify wild
    /// Local IP addr"). Refused for port zero (RFC 8085 5.1: "A UDP
    /// receiver SHOULD NOT bind to port zero"; no ephemeral port is
    /// selected). A remote it names is the only one the socket takes
    /// datagrams from (RFC 8085 5.1).
    pub const fn bind(&mut self, req: &BindRequest) -> BindOutcome {
        if req.port == 0 {
            return BindOutcome::Refused(BindRefusal::PortZero);
        }
        self.port = req.port;
        self.address = req.address;
        self.checked4 = SourceCheck::Unchecked;
        self.checked6 = SourceCheck::Unchecked;
        self.remote = req.remote;
        self.bootstrap = Bootstrap::Off;
        BindOutcome::Bound(self.receive_port())
    }

    /// Drops the datagram to send with `before` older ones.
    #[inline]
    fn drop_send(&mut self, before: usize) {
        self.tx.remove(before);
        if before < self.waiting {
            self.waiting -= 1;
        }
    }

    /// Checks the bound local address (the interface's of each family when
    /// bound to every one), and the source of every datagram queued to
    /// send, against the host's addresses: the interface's sources
    /// `source4` and `source6` and `addresses` (RFC 1122 section 3.3.4.2).
    /// Called at bind and whenever the host's addresses change, so a send
    /// never looks them up.
    pub fn check_source(&mut self, source4: u32, source6: u128, addresses: &impl AddressList) {
        let (checked4, checked6) = match self.address {
            Some(a) => match a {
                Address::V4(_) => (
                    check(source4, source6, addresses, &a),
                    SourceCheck::Unchecked,
                ),
                Address::V6(_) => (
                    SourceCheck::Unchecked,
                    check(source4, source6, addresses, &a),
                ),
            },
            None => (
                check(source4, source6, addresses, &Address::V4([0; 4])),
                check(source4, source6, addresses, &Address::V6([0; 16])),
            ),
        };
        self.checked4 = checked4;
        self.checked6 = checked6;
        self.tx.check_sources(source4, source6, addresses);
    }

    /// Whether a datagram this socket queues from `local` goes from its
    /// checked source (`checked4`, `checked6`): its bound address, or the
    /// interface's, `source4` or `source6`, when it is bound to every one.
    #[must_use]
    #[inline]
    pub const fn source_of(&self, local: &Address, source4: u32, source6: u128) -> SourceCheck {
        if matches!(self.bootstrap, Bootstrap::Acquiring)
            && matches!(*local, Address::V4(a) if u32::from_be_bytes(a) == 0)
        {
            return SourceCheck::Unspecified;
        }
        let checked = match self.address {
            Some(_) => bound_to(self.address, local),
            None => interface_source(local, source4, source6),
        };
        if !checked {
            return SourceCheck::Unchecked;
        }
        match *local {
            Address::V4(_) => self.checked4,
            Address::V6(_) => self.checked6,
        }
    }

    /// Closes the receive port: unbinds it, and discards the datagrams it
    /// holds for the application (RFC 768 User Interface). What it was asked
    /// to send stays queued and goes to IP as any other send: each entry
    /// carries its own Source Port.
    // `Step` on `close` in `rfc/udp`.
    pub const fn close(&mut self) {
        self.port = 0;
        self.address = None;
        self.checked4 = SourceCheck::Unchecked;
        self.checked6 = SourceCheck::Unchecked;
        self.remote = None;
        self.bootstrap = Bootstrap::Off;
        self.rx.clear();
    }

    /// A receive operation on the receive port (RFC 768 User Interface:
    /// "receive operations on the receive ports that return the data octets
    /// and an indication of source port and source address"; RFC 1122 3.4
    /// RECV and 4.1.4): the oldest entry it holds, taken, its octets copied
    /// to the front of `out` in the order of the record's fields: the
    /// datagram's data then its IP options (`Held`). Each octets field of
    /// the record is its length.
    /// `handle` names the receive port in the answer. `None`, with nothing
    /// taken, when `out` is too short for the oldest entry.
    pub fn receive(&mut self, handle: usize, out: &mut [u8]) -> Option<ToUserCopied> {
        let Some(m) = self.rx.front() else {
            return Some(FromUdp::Received { handle, held: None });
        };
        if m.len > out.len() {
            return Some(FromUdp::ReceiveTooSmall {
                handle,
                needed: m.len,
            });
        }
        let up = self.copied(handle, m);
        let run = self.rx.front_run();
        let options = m.options();
        if options > run.len() {
            return Some(FromUdp::ReceiveTooSmall {
                handle,
                needed: m.len,
            });
        }
        let data = run.len() - options;
        out[..data].copy_from_slice(&run[options..]);
        out[data..run.len()].copy_from_slice(&run[..options]);
        self.rx.pop();
        Some(up)
    }

    /// The answer a receive operation gives for the entry `m`.
    const fn copied(&self, handle: usize, m: &Meta) -> ToUserCopied {
        let port = self.receive_port();
        match m.entry {
            Entry::Datagram {
                specific,
                checksummed,
                options,
            } => FromUdp::Received {
                handle,
                held: Some(Held {
                    port,
                    datagram: Delivered {
                        src_port: if m.port == 0 { None } else { Some(m.port) },
                        dst_port: self.port,
                        data: m.len - options,
                        addrs: IpAddrs {
                            src: m.remote,
                            dst: m.local,
                        },
                        checksummed: matches!(checksummed, Checksummed::Checked),
                        specific_destination: specific,
                    },
                    options,
                    tos: None,
                }),
            },
            Entry::Outbound { .. } => FromUdp::Received { handle, held: None },
        }
    }
}

/// Whether the datagram to `destination` is for a socket bound to
/// `address`: any address, or the same one. For a datagram to a multicast
/// group or a broadcast address, `destination` is the specific destination
/// IP hands up with it, the host's equivalent address (RFC 1122 section
/// 3.2.1.3; `rfc/udp`'s `ReceivePort.Receives`; see `takes`).
const fn bound_to(address: Option<Address>, destination: &Address) -> bool {
    match (address, destination) {
        (None, _) => true,
        (Some(Address::V4(a)), Address::V4(d)) => {
            (a[0] == d[0]) & (a[1] == d[1]) & (a[2] == d[2]) & (a[3] == d[3])
        }
        (Some(Address::V6(a)), Address::V6(d)) => u128::from_be_bytes(a) == u128::from_be_bytes(*d),
        _ => false,
    }
}

/// A datagram's two addresses as `fictionet_proto_udp` reads them; `None`
/// for two of different families.
const fn udp_addresses(source: &Address, destination: &Address) -> Option<datagram::Addresses> {
    match (*source, *destination) {
        (Address::V4(source), Address::V4(destination)) => Some(datagram::Addresses::V4 {
            source,
            destination,
        }),
        (Address::V6(source), Address::V6(destination)) => Some(datagram::Addresses::V6 {
            source,
            destination,
        }),
        _ => None,
    }
}

// Retains the memory's type without storing or borrowing any memory.
trait BootstrapMarker {
    type Empty;
}
impl<M> BootstrapMarker for M {
    type Empty = ();
}

/// The bootstrap permission available to sockets in a UDP memory.
pub struct BootstrapMode<M> {
    mode: Bootstrap,
    memory: core::marker::PhantomData<<M as BootstrapMarker>::Empty>,
}

impl<M> Clone for BootstrapMode<M> {
    fn clone(&self) -> Self {
        Self {
            mode: self.mode,
            memory: self.memory,
        }
    }
}

impl<M: Memory> BootstrapMode<M> {
    /// Reads the permission from this memory's configuration.
    #[must_use]
    pub const fn configured() -> Self {
        Self {
            mode: M::BOOTSTRAP,
            memory: core::marker::PhantomData,
        }
    }

    #[inline]
    const fn acquiring(&self) -> bool {
        matches!(M::BOOTSTRAP, Bootstrap::Acquiring) && matches!(self.mode, Bootstrap::Acquiring)
    }
}

/// The UDP layer: the sockets, and which one sends first, in the arenas
/// `M` names.
pub struct Udp<M: Memory> {
    /// The sockets.
    pub rows: M::Rows,
    /// The socket a send looks at first.
    pub turn: usize,
    /// The socket `prepare` chose.
    pub chosen: usize,
    /// The source address of an IPv4 datagram queued with none: the
    /// interface's (RFC 1122 section 4.1.3.4: the source is IP's choice
    /// when the application gives none).
    pub source4: u32,
    /// The same for IPv6.
    pub source6: u128,
    /// Every address of the host, any of which a datagram may go from
    /// besides `source4` and `source6` (RFC 1122 section 3.3.4.2).
    pub addresses: M::Addresses,
    /// Pending IP SEND refusal from `unsent`, handed up by `pull`
    /// (RFC 1122 3.4, 4.1.4).
    pub send_error: Option<SendRefusal>,
    /// The socket row whose queued datagram elicited `send_error`.
    send_error_at: usize,
    /// The key of the ephemeral ports' keystream (RFC 6056 section 3.3.1).
    ephemeral_key: [u8; 32],
    /// Number of ephemeral port selections performed so far: the keystream
    /// block the next one reads.
    ephemeral_binds: u64,
    /// When the layer below last had a datagram wait (`Socket::waiting`), or
    /// `u64::MAX` when none does.
    pub deferred_at: u64,
    /// The bootstrap permission captured when this layer was built.
    bootstrap: BootstrapMode<M>,
    /// The path the ICMP error UDP last took reports too small: a
    /// Fragmentation Needed or Packet Too Big about a datagram one of its
    /// sockets sent ([`Learns`]), until the layer below is told.
    too_big: Option<TooBig>,
}

impl<M: Memory> Clone for Udp<M>
where
    M::Rows: Clone,
    M::Addresses: Clone,
{
    fn clone(&self) -> Self {
        Self {
            rows: self.rows.clone(),
            turn: self.turn,
            chosen: self.chosen,
            source4: self.source4,
            source6: self.source6,
            addresses: self.addresses.clone(),
            send_error: self.send_error,
            send_error_at: self.send_error_at,
            ephemeral_key: self.ephemeral_key,
            ephemeral_binds: self.ephemeral_binds,
            deferred_at: self.deferred_at,
            bootstrap: self.bootstrap.clone(),
            too_big: self.too_big,
        }
    }
}

impl<M: Memory> Udp<M> {
    /// The layer for `config` and `host` on the arenas `arenas`; `None` when a
    /// configured host address is a group address, the addresses carry
    /// `any_ip`, there are fewer rows than `config` has sockets, a place below
    /// `count()` holds no socket, or a socket can't have its queues
    /// ([`memory_fits`]).
    /// Clears every socket row and its queues so the returned layer starts
    /// empty with no bound receive ports.
    #[must_use]
    pub fn new(config: &Config, host: &HostConfig, arenas: Arenas<M>) -> Option<Self> {
        if (host.source4 != 0) & group4(host.source4) {
            return None;
        }
        if (host.source6 != 0) & group6(host.source6) {
            return None;
        }
        if any_group(&arenas.addresses) | arenas.addresses.any_ip() {
            return None;
        }
        let count = arenas.rows.count();
        if count < config.sockets {
            return None;
        }
        if !queues_fit(&arenas.rows) {
            return None;
        }
        let Arenas { rows, addresses } = arenas;
        let mut rows = rows;
        let mut at = 0;
        while at < count {
            if let Some(row) = rows.row_mut(at) {
                row.close();
                row.tx.clear();
                row.waiting = 0;
            }
            at += 1;
        }
        Some(Self {
            rows,
            turn: 0,
            chosen: usize::MAX,
            source4: source4_of(host.source4, &addresses),
            source6: host.source6,
            addresses,
            send_error: None,
            send_error_at: 0,
            ephemeral_key: host.ephemeral_key,
            ephemeral_binds: 0,
            deferred_at: u64::MAX,
            bootstrap: BootstrapMode::configured(),
            too_big: None,
        })
    }

    /// The size of each queue of the socket at `at`, if there is one.
    #[must_use]
    pub fn queue_sizes(&self, at: usize) -> Option<QueueSizes> {
        match self.rows.row(at) {
            Some(row) => Some(row.rx.sizes()),
            None => None,
        }
    }

    /// Gives the socket at `at`, bound to nothing and with no datagram to
    /// send, the empty queues of `replacement` in place of its own, which are
    /// dropped. `false` when it is not such a socket or can't have those queues
    /// ([`memory_fits`]): it then keeps its own, and `replacement` is dropped.
    ///
    /// With queues of no place at all a socket has no memory: BIND refuses it
    /// until it is given some.
    #[cold]
    #[inline(never)]
    pub fn refit(&mut self, at: usize, replacement: RowMemory<M::Meta, M::Payload>) -> bool {
        let RowMemory { mut rx, mut tx } = replacement;
        if !memory_fits(&rx, &tx) {
            return false;
        }
        let Some(row) = self.rows.row_mut(at) else {
            return false;
        };
        if (row.port != 0) | (row.tx.len > 0) {
            return false;
        }
        rx.clear();
        tx.clear();
        row.rx = rx;
        row.tx = tx;
        row.waiting = 0;
        true
    }
}

/// `local`, or the interface's address of its family (`source4`,
/// `source6`) when it is unspecified.
const fn resolved(local: Address, source4: u32, source6: u128) -> Address {
    match local {
        Address::V4(a) => {
            if u32::from_be_bytes(a) == 0 {
                Address::v4(source4)
            } else {
                local
            }
        }
        Address::V6(a) => {
            if u128::from_be_bytes(a) == 0 {
                Address::v6(source6)
            } else {
                local
            }
        }
    }
}

/// Whether a datagram's checksum checks: zero is no checksum, which IPv4
/// allows and IPv6 does not (RFC 768, RFC 8200 section 8.1).
fn checksum_ok(source: &Address, destination: &Address, octets: &[u8]) -> bool {
    let field = (u16::from(octets[6]) << 8) | u16::from(octets[7]);
    if field == 0 {
        return matches!(destination, Address::V4(_));
    }
    match udp_addresses(source, destination) {
        Some(a) => datagram::verify(&a, octets),
        None => false,
    }
}

/// Whether an IPv4 address is a group address: multicast, class D (RFC
/// 1122 section 3.2.1.3), or the limited broadcast.
const fn group4(a: u32) -> bool {
    ((a >> 28) == 0xe) | (a == u32::MAX)
}

/// Whether an IPv6 address is multicast (RFC 4291 section 2.7).
const fn group6(a: u128) -> bool {
    (a >> 120) == 0xff
}

/// Whether any of `addresses` is a group address.
fn any_group(addresses: &impl AddressList) -> bool {
    any_group4(addresses.ipv4()) | any_group6(addresses.ipv6())
}

/// Whether any of `addresses` is an IPv4 group address.
const fn any_group4(addresses: &[u32]) -> bool {
    let mut at = 0;
    while at < addresses.len() {
        if group4(addresses[at]) {
            return true;
        }
        at += 1;
    }
    false
}

/// The same for IPv6.
const fn any_group6(addresses: &[u128]) -> bool {
    let mut at = 0;
    while at < addresses.len() {
        if group6(addresses[at]) {
            return true;
        }
        at += 1;
    }
    false
}

/// The interface's IPv4 source address: `source4`, or while that is `0`
/// the first of `addresses` that is not a group address, so a host that
/// holds an IPv4 address never sends as one that does not know its address
/// yet (RFC 1122 section 3.2.1.3 (a)).
fn source4_of(source4: u32, addresses: &impl AddressList) -> u32 {
    if source4 != 0 {
        return source4;
    }
    let v4 = addresses.ipv4();
    let mut at = 0;
    while at < v4.len() {
        let a = v4[at];
        if (a != 0) & !group4(a) {
            return a;
        }
        at += 1;
    }
    0
}

/// Whether `a` is one of `addresses`, `0` never.
#[inline]
const fn held4(addresses: &[u32], a: u32) -> bool {
    let mut at = 0;
    while at < addresses.len() {
        if (a != 0) & (addresses[at] == a) {
            return true;
        }
        at += 1;
    }
    false
}

/// The same for IPv6.
#[inline]
const fn held6(addresses: &[u128], a: u128) -> bool {
    let mut at = 0;
    while at < addresses.len() {
        if (a != 0) & (addresses[at] == a) {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether `a` is one of the host's valid local addresses.
///
/// Such an address is nonzero and not a broadcast or multicast address
/// (RFC 1122 3.2.1.3, 3.3.4.2, 4.1.3.6): the interface's source address
/// `source4` or `source6`, or another of `addresses`. Under `any_ip`
/// (`AddressList::any_ip`) every nonzero unicast address is: IP decides
/// which of them it sends from.
#[must_use]
pub fn holds(source4: u32, source6: u128, addresses: &impl AddressList, a: &Address) -> bool {
    match *a {
        Address::V4(o) => {
            let n = u32::from_be_bytes(o);
            ((source4 != 0) & !group4(source4) & (n == source4))
                | (!group4(n) & held4(addresses.ipv4(), n))
                | (addresses.any_ip() & (n != 0) & !group4(n))
        }
        Address::V6(o) => {
            let n = u128::from_be_bytes(o);
            ((source6 != 0) & !group6(source6) & (n == source6))
                | (!group6(n) & held6(addresses.ipv6(), n))
                | (addresses.any_ip() & (n != 0) & !group6(n))
        }
    }
}

/// Whether `a` is the interface's source of its family, `source4` or `source6`.
const fn interface_source(a: &Address, source4: u32, source6: u128) -> bool {
    match *a {
        Address::V4(o) => u32::from_be_bytes(o) == source4,
        Address::V6(o) => u128::from_be_bytes(o) == source6,
    }
}

/// Whether a datagram from `a` goes from one of the host's addresses
/// (`holds`), or for an unspecified `a`, whether the interface has a valid
/// address of its family, `source4` or `source6`, to send it from (RFC
/// 1122 sections 3.2.1.3, 3.3.4.2, 4.1.3.6).
fn check(source4: u32, source6: u128, addresses: &impl AddressList, a: &Address) -> SourceCheck {
    let held = match *a {
        Address::V4(o) => {
            if u32::from_be_bytes(o) == 0 {
                (source4 != 0) & !group4(source4)
            } else {
                holds(source4, source6, addresses, a)
            }
        }
        Address::V6(o) => {
            if u128::from_be_bytes(o) == 0 {
                (source6 != 0) & !group6(source6)
            } else {
                holds(source4, source6, addresses, a)
            }
        }
    };
    if held {
        SourceCheck::Held
    } else {
        SourceCheck::Unchecked
    }
}

/// Whether a datagram's source is invalid (RFC 1122 sections 4.1.3.6 and
/// 3.2.1.3; RFC 4291 sections 2.5.3 and 2.7): a broadcast or multicast
/// address, an IPv4 directed broadcast (IP's verdict), or a loopback
/// address from outside the host. Such a datagram is dropped.
const fn source_invalid(source: &Address, d: Datagram<&[u8]>) -> bool {
    match *source {
        Address::V4(a) => {
            let n = u32::from_be_bytes(a);
            group4(n)
                | matches!(d.source_class, DatagramSource::Broadcast)
                | (d.from_outside & ((n >> 24) == 127))
        }
        Address::V6(a) => {
            let n = u128::from_be_bytes(a);
            group6(n) | (d.from_outside & (n == 1))
        }
    }
}

/// Whether the source names no single host (RFC 1122 section 3.2.2: "a
/// zero address, a loopback address, a broadcast address, a multicast
/// address, or a Class E address"; RFC 1122 section 3.2.1.3 (b):
/// "{ 0, <Host-number> } ... MUST NOT be sent, except as a source address
/// as part of an initialization procedure"; RFC 4443 section 2.4 (e.6): the
/// unspecified address, a multicast address, or an anycast address).
const fn not_single_host(source: &Address, d: Datagram<&[u8]>) -> bool {
    match *source {
        Address::V4(a) => {
            let n = u32::from_be_bytes(a);
            ((n >> 24) == 0)
                | ((n >> 24) == 127)
                | group4(n)
                | matches!(d.source_class, DatagramSource::Broadcast)
                | ((n >> 28) == 0xf)
        }
        Address::V6(a) => {
            let n = u128::from_be_bytes(a);
            (n == 0) | group6(n) | matches!(d.source_class, DatagramSource::Anycast)
        }
    }
}

/// Whether no ICMP error may be sent about a datagram (RFC 1122 section
/// 3.2.2; RFC 4443 section 2.4 (e)): it went to a broadcast or multicast
/// address, or a directed broadcast, came as a link-layer broadcast or
/// multicast, or came from an address that names no single host.
const fn unanswerable(source: &Address, destination: &Address, d: Datagram<&[u8]>) -> bool {
    let group = match *destination {
        Address::V4(a) => group4(u32::from_be_bytes(a)),
        Address::V6(a) => group6(u128::from_be_bytes(a)),
    };
    let group_delivery = !matches!(d.delivery, DatagramDelivery::Unicast);
    group | group_delivery | not_single_host(source, d)
}

/// Whether a quoted UDP header contains a zero Checksum field (RFC 768;
/// RFC 6936 section 4, item 10). Quotes shorter than 8 octets do not carry
/// the Checksum field and are not treated as zero-checksum on ordinary ports.
const fn zero_checksum(quoted: &[u8]) -> bool {
    if quoted.len() < 8 {
        return false;
    }
    (quoted[6] == 0) & (quoted[7] == 0)
}

/// Whether a datagram carried a checksum: its Checksum field is not zero.
const fn checksummed(octets: &[u8]) -> Checksummed {
    if (octets[6] == 0) & (octets[7] == 0) {
        Checksummed::Absent
    } else {
        Checksummed::Checked
    }
}

/// A datagram's specific destination as IP hands it up (RFC 1122 section
/// 3.2.1.3): its destination for unicast IPv4 and IPv6, and for an IPv4
/// broadcast or multicast destination the host's own IPv4 address on the
/// arrival interface or `None` when that interface has none.
const fn specific(destination: &Address, d: Datagram<&[u8]>) -> Option<Address> {
    if matches!(d.specific, Specific::Destination) {
        return Some(*destination);
    }
    match *destination {
        Address::V4(dst) if group4(u32::from_be_bytes(dst)) | d.directed_broadcast => {
            match d.specific {
                Specific::Destination => Some(*destination),
                Specific::Own4(a) => Some(Address::V4(a)),
                Specific::Unknown | Specific::Acquiring => None,
            }
        }
        _ => Some(*destination),
    }
}

/// Whether a socket bound to `address` takes a datagram whose specific
/// destination is `specific`'s: any address takes every one, a named
/// address only its own.
const fn takes(address: Option<Address>, specific: Option<Address>) -> bool {
    match (address, specific) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(_), Some(d)) => bound_to(address, &d),
    }
}

/// Whether IP took a datagram only because the host acquires its address
/// (`Specific::Acquiring`).
const fn acquiring(specific: Specific) -> bool {
    matches!(specific, Specific::Acquiring)
}

/// Whether a socket that filters on `remote` takes a datagram from
/// `source`, port `source_port`: it names none, or that address and that
/// port, which a datagram with a zero Source Port has not (RFC 768: "If not
/// used, a value of zero is inserted"; `Udp.Host.ReceivePort.FromRemote`).
const fn from_remote(remote: Option<(Address, u16)>, source: &Address, source_port: u16) -> bool {
    match remote {
        None => true,
        Some((a, port)) => (port == source_port) & (source_port != 0) & bound_to(Some(a), source),
    }
}

/// Whether UDP may send a datagram queued from `local` to `remote` from
/// the interface addresses `source4` and `source6`: the two are of one
/// family, and the source (named or the interface's) is the interface's
/// non-group host address (RFC 768; RFC 1122 sections 4.1.3.6 and
/// 3.2.1.3).
#[inline]
const fn source_ok(local: &Address, remote: &Address, source4: u32, source6: u128) -> bool {
    match (*local, *remote) {
        (Address::V4(a), Address::V4(_)) => {
            let n = u32::from_be_bytes(a);
            (source4 != 0) & !group4(source4) & ((n == 0) | (n == source4))
        }
        (Address::V6(a), Address::V6(_)) => {
            let n = u128::from_be_bytes(a);
            (source6 != 0) & !group6(source6) & ((n == 0) | (n == source6))
        }
        _ => false,
    }
}

/// Whether a datagram from `local` to `remote` goes from the unspecified
/// address under the permission `bootstrap`.
///
/// It does while the socket is acquiring, from 0.0.0.0 to the limited
/// broadcast address (RFC 1122 section 3.2.1.3 (a); RFC 2131 section 4.1).
/// Read from the socket when the datagram is queued and at each `prepare`,
/// so one queued while it was acquiring and prepared after does not go from
/// 0.0.0.0.
#[must_use]
pub const fn bootstrap_send(bootstrap: Bootstrap, local: &Address, remote: &Address) -> bool {
    if !matches!(bootstrap, Bootstrap::Acquiring) {
        return false;
    }
    match (*local, *remote) {
        (Address::V4(s), Address::V4(d)) => {
            (u32::from_be_bytes(s) == 0) & (u32::from_be_bytes(d) == u32::MAX)
        }
        _ => false,
    }
}

/// Whether the datagram queued with `m` names the unspecified address under
/// its socket's bootstrap permission, or under one that has since ended
/// (`SourceCheck::Unspecified`, `SourceCheck::Revoked`), in a
/// memory whose sockets may hold it (`Memory::BOOTSTRAP`): in one whose
/// may not, UDP queues no such datagram.
const fn unspecified_source<M: Memory>(m: &Meta, mode: &BootstrapMode<M>) -> bool {
    matches!(
        m.entry,
        Entry::Outbound {
            source: SourceCheck::Unspecified | SourceCheck::Revoked,
            ..
        }
    ) && mode.acquiring()
}

/// Whether the UDP Length field and IP's own length field can say how long a
/// datagram of `len` data octets to `remote` is (RFC 768; RFC 791 section 3.1;
/// RFC 8200 section 3).
const fn fits(remote: &Address, len: usize) -> bool {
    len <= match remote {
        Address::V4(_) => LENGTH4_MAX - HEADER,
        Address::V6(_) => LENGTH6_MAX - HEADER,
    }
}

/// Whether two addresses have the same IP version.
const fn same_family(a: &Address, b: &Address) -> bool {
    matches!(
        (*a, *b),
        (Address::V4(_), Address::V4(_)) | (Address::V6(_), Address::V6(_))
    )
}

/// Whether a socket filtering on `remote` matches an ICMP error's quoted
/// destination `(dest, dst_port)` (`Udp.Host.ReceivePort.Sent`).
const fn matches_remote(remote: Option<(Address, u16)>, dest: &Address, dst_port: u16) -> bool {
    match remote {
        None => true,
        Some((a, port)) => (port == dst_port) & bound_to(Some(a), dest),
    }
}

/// The address that a datagram to `remote` with the IP options `options` arrives at, which its
/// checksum covers: over IPv4 the end of a source route (RFC 791 3.1).
#[cold]
#[inline(never)]
const fn arrives_at(remote: Address, options: &[u8]) -> Address {
    match (remote, route_end(options)) {
        (Address::V4(_), Some(end)) => Address::V4(end),
        (remote, _) => remote,
    }
}

/// Writes the datagram with the entry `m` and the data `data`, from `local` and `port`, behind its
/// IP options `options`.
#[cold]
#[inline(never)]
fn write_behind(options: &[u8], local: &Address, m: &Meta, port: u16, data: &[u8], out: &mut [u8]) {
    let (front, out) = out.split_at_mut(options.len());
    front.copy_from_slice(options);
    let (header, payload) = out.split_at_mut(HEADER);
    payload.copy_from_slice(data);
    if let Some(addresses) = udp_addresses(local, &arrives_at(m.remote, options)) {
        let _ = datagram::write_header(
            &addresses,
            port,
            m.port,
            Checksum::Computed,
            header,
            payload,
        );
    }
}

/// The SEND of a datagram of `len` octets, IP options in front, from `local` to `remote` with
/// the TOS, TTL and DF choice its entry carries, and `initializing` when it
/// goes from the unspecified address as its socket's address acquisition
/// allows (`bootstrap_send`; RFC 1122 3.2.1.3 (a), 3.4, 4.1.4).
const fn send_of(
    local: Address,
    remote: Address,
    entry: Entry,
    len: usize,
    initializing: bool,
) -> ToIp {
    match entry {
        Entry::Outbound {
            tos,
            hop_limit,
            df_mode,
            options,
            ..
        } => IpSend {
            source: local,
            destination: remote,
            protocol: PROTOCOL,
            tos,
            hop_limit,
            df_mode,
            options,
            payload: length(len),
            receiver_limit: None,
            initializing,
        },
        Entry::Datagram { .. } => IpSend {
            source: local,
            destination: remote,
            protocol: PROTOCOL,
            tos: 0,
            hop_limit: None,
            df_mode: DfMode::Want,
            options: Leading::NONE,
            payload: length(len),
            receiver_limit: None,
            initializing: false,
        },
    }
}

impl<M: Memory> Udp<M> {
    /// The socket bound to `port` that takes datagrams whose specific
    /// destination is `specific`'s from `source`, port `source_port`.
    fn find(
        &self,
        port: u16,
        specific: Option<Address>,
        source: &Address,
        source_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port)
                    & (port != 0)
                    & takes(s.address, specific)
                    & from_remote(s.remote, source, source_port)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// The socket acquiring its address on `port` (`Bootstrap::Acquiring`):
    /// the only one a unicast IP took for the acquisition goes to.
    #[cold]
    #[inline(never)]
    fn find_acquiring(&self, port: u16) -> Option<usize> {
        if !self.bootstrap.acquiring() {
            return None;
        }
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port) & (port != 0) & matches!(s.bootstrap, Bootstrap::Acquiring)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// A datagram from IP: checked where it lies in its packet, and its
    /// data queued for the socket bound to its port; refused when there is
    /// none (RFC 1122 4.1.3.1), unless no ICMP error may be sent about it.
    /// The entry keeps its IP options and specific destination (RFC 1122
    /// 4.1.3.2, 4.1.3.5). A unicast IP took only because the host acquires
    /// its address (`Specific::Acquiring`) goes to `take_acquiring`.
    #[inline]
    pub fn take<'a>(
        &mut self,
        d: Datagram<&'a [u8]>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        if acquiring(d.specific) {
            return self.take_acquiring(d);
        }
        let (source, destination) = d.addresses();
        let bytes = d.datagram();
        let Ok(u) = datagram::read(bytes) else {
            return Arrival::Done;
        };
        let length = u.octets.len();
        if !checksum_ok(&source, &destination, &bytes[..length]) {
            return Arrival::Done;
        }
        if source_invalid(&source, d) {
            return Arrival::Done;
        }
        let source_port = u.header.source.get();
        let port = u.header.destination.get();
        let specific = specific(&destination, d);
        let Some(at) = self.find(port, specific, &source, source_port) else {
            if unanswerable(&source, &destination, d) {
                return Arrival::Done;
            }
            return Arrival::Refused(PortUnreachable { datagram: d });
        };
        self.queue_arrival(
            at,
            d,
            &bytes[..length],
            (source, destination),
            source_port,
            specific,
        );
        Arrival::Done
    }

    /// A unicast IP took only because the host acquires its address
    /// (`Specific::Acquiring`), checked as `take` checks every datagram:
    /// queued for the socket acquiring it on its port and for no other;
    /// with none it is dropped, never refused.
    #[cold]
    #[inline(never)]
    fn take_acquiring<'a>(
        &mut self,
        d: Datagram<&'a [u8]>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        let (source, destination) = d.addresses();
        let bytes = d.datagram();
        let Ok(u) = datagram::read(bytes) else {
            return Arrival::Done;
        };
        let length = u.octets.len();
        if !checksum_ok(&source, &destination, &bytes[..length]) {
            return Arrival::Done;
        }
        if source_invalid(&source, d) {
            return Arrival::Done;
        }
        let source_port = u.header.source.get();
        let port = u.header.destination.get();
        if let Some(at) = self.find_acquiring(port) {
            self.queue_arrival(
                at,
                d,
                &bytes[..length],
                (source, destination),
                source_port,
                specific(&destination, d),
            );
        }
        Arrival::Done
    }

    /// Queues the datagram `d`, whose `octets` are its header and data,
    /// from `source_port`, on the socket at `at`, with its IP options and its
    /// specific destination `specific` (RFC 1122 4.1.3.2, 4.1.3.5).
    #[allow(
        clippy::inline_always,
        clippy::too_many_arguments,
        reason = "every datagram taken is queued here, with the parts `take` already read"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn queue_arrival(
        &mut self,
        at: usize,
        d: Datagram<&[u8]>,
        octets: &[u8],
        (source, destination): (Address, Address),
        source_port: u16,
        specific: Option<Address>,
    ) {
        let options = d.datagram_options();
        let entry = Entry::Datagram {
            specific,
            checksummed: checksummed(octets),
            options: options.len(),
        };
        let m = Meta {
            local: destination,
            remote: source,
            port: source_port,
            offset: 0,
            len: 0,
            entry,
            wait_v6: WaitV6::None,
        };
        if let Some(s) = self.rows.row_mut(at) {
            let _ = s.rx.push_parts(m, options, &octets[HEADER..]);
        }
    }

    /// An ICMP error IP handed up about a datagram a socket sent, its
    /// record read in the packet it came in: handed up whole, with the socket
    /// that sent the quoted datagram (RFC 1122 4.1.3.3, 4.1.3.6; RFC 4443
    /// 2.4 (a)). Discarded when it is a Source Quench (RFC 6633 5), when the
    /// quoted source is not one of this host's addresses, when no socket sent
    /// the quoted datagram (checking local address and remote filter), or when
    /// it is an `ICMPv6` error quoting a zero-checksum UDP header, since this
    /// layer never sends zero-checksum IPv6 datagrams (RFC 6936 section 4,
    /// item 10).
    #[cold]
    #[inline(never)]
    pub fn report<'a>(
        &self,
        e: Errored<&'a [u8]>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        if e.protocol != PROTOCOL {
            return Arrival::Done;
        }
        let header = e.header();
        let bytes = e.bytes();
        let original = e.original_header();
        let quoted = e.quoted();
        let v4 = matches!(e.control_endpoints, DatagramEndpoints::V4 { .. });
        if (v4 != matches!(e.quoted_endpoints, DatagramEndpoints::V4 { .. }))
            || (v4 & (e.message().kind == 4))
        {
            return Arrival::Done;
        }
        let (source, destination) = e.quoted_endpoints.addresses();
        if !self.own(&source) {
            return Arrival::Done;
        }
        if quoted.len() < 4 {
            return Arrival::Done;
        }
        if !v4 & zero_checksum(quoted) {
            return Arrival::Done;
        }
        let src_port = (u16::from(quoted[0]) << 8) | u16::from(quoted[1]);
        let dst_port = (u16::from(quoted[2]) << 8) | u16::from(quoted[3]);
        let Some(at) = self.sender(src_port, &source, &destination, dst_port) else {
            return Arrival::Done;
        };
        let Some(s) = self.rows.row(at) else {
            return Arrival::Done;
        };
        let error = TransportError {
            control: Control {
                source: e.source(),
                destination: e.destination(),
                spec_dest: e.specific_destination(),
                header,
                hop_limit: e.hop_limit,
                fragment_header: e.fragment_header,
                bytes,
            },
            original_header: original,
            quoted,
            protocol: e.protocol,
            message: e.message(),
        };
        Arrival::Up(FromUdp::Icmp {
            handle: at,
            port: s.receive_port(),
            e: error,
        })
    }

    /// An ICMP error from IP ([`Udp::report`]): one about a datagram a
    /// socket sent that reports its path too small is also what IP must
    /// be told ([`Learns`]).
    #[cold]
    #[inline(never)]
    fn report_taken<'a>(
        &mut self,
        e: Errored<&'a [u8]>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        match self.report(e) {
            Arrival::Up(notice @ FromUdp::Icmp { .. }) => {
                self.too_big = e.too_big();
                Arrival::Up(notice)
            }
            answer => answer,
        }
    }

    /// The socket that sent a datagram from `source`, port `port`, to
    /// `destination`, port `dst_port` (`Udp.Host.ReceivePort.Sent`).
    fn sender(
        &self,
        port: u16,
        source: &Address,
        destination: &Address,
        dst_port: u16,
    ) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port == port)
                    & (port != 0)
                    & bound_to(s.address, source)
                    & matches_remote(s.remote, destination, dst_port)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Whether `a` is one of this host's valid local addresses (nonzero and
    /// not a broadcast or multicast address; RFC 1122 3.2.1.3, 3.3.4.2,
    /// 4.1.3.6): the interface's source address or another of the host's.
    fn own(&self, a: &Address) -> bool {
        holds(self.source4, self.source6, &self.addresses, a)
    }

    /// Takes the first held IPv4 address as the source while there is none
    /// (`source4_of`) and checks every socket's bound local address against
    /// the host's addresses (`Socket::check_source`): called when they
    /// change.
    #[cold]
    #[inline(never)]
    pub fn check_sources(&mut self) {
        self.source4 = source4_of(self.source4, &self.addresses);
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row_mut(at) {
                s.check_source(self.source4, self.source6, &self.addresses);
            }
            at += 1;
        }
    }

    /// The next socket with a datagram to send that does not wait, from
    /// `turn` on.
    #[inline]
    fn next_sender(&self) -> Option<usize> {
        let count = self.rows.count();
        let mut at = if self.turn < count { self.turn } else { 0 };
        let mut seen = 0;
        while seen < count {
            if let Some(s) = self.rows.row(at)
                && s.tx.len > s.waiting
            {
                return Some(at);
            }
            seen += 1;
            at += 1;
            if at == count {
                at = 0;
            }
        }
        None
    }

    /// Clears all lower-layer deferrals once time advances or an arrival
    /// updates lower-layer state (e.g., ARP/ND resolution via
    /// `Layer::unblocked`).
    #[cold]
    #[inline(never)]
    pub fn clear_deferred(&mut self) {
        self.deferred_at = u64::MAX;
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row_mut(at) {
                s.waiting = 0;
            }
            at += 1;
        }
    }

    /// Lets every datagram that waited be sent again once time has moved
    /// past `deferred_at`.
    #[inline]
    fn retry_at(&mut self, now: u64) {
        if (self.deferred_at != u64::MAX) && (now != self.deferred_at) {
            self.clear_deferred();
        }
    }

    /// Has the datagram `prepare` chose wait at `now` until time advances or
    /// `Layer::unblocked` fires. Every other datagram can still be sent;
    /// `turn` stays, so that the sockets that waited longest go first when
    /// what they wait for is there for only some of them.
    #[cold]
    #[inline(never)]
    fn deferred_chosen(&mut self, now: u64) {
        let at = self.chosen;
        self.chosen = usize::MAX;
        let count = self.rows.count();
        if (at < count) & (now < u64::MAX) {
            self.deferred_at = now;
            if let Some(s) = self.rows.row_mut(at)
                && s.waiting < s.tx.len
            {
                s.waiting += 1;
            }
        }
    }

    /// [`Layer::wake`] when no datagram can be sent now: `u64::MAX - 1`
    /// while some wait (so `Chain::wake` takes the lower layer's own
    /// resolution retry deadline while standalone `Udp` stays
    /// non-quiescent), and `u64::MAX` if all send queues are empty.
    #[cold]
    #[inline(never)]
    fn wake_waiting(&self) -> u64 {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && s.tx.len > 0
            {
                return u64::MAX - 1;
            }
            at += 1;
        }
        u64::MAX
    }

    /// The entry of the datagram the socket at `at` sends next: the first
    /// that does not wait.
    #[inline]
    #[must_use]
    pub fn first(&self, at: usize) -> Option<&Meta> {
        let Some(s) = self.rows.row(at) else {
            return None;
        };
        s.tx.at(s.waiting)
    }

    /// The same datagram's entry, copied out of the queue.
    fn first_copy(&self, at: usize) -> Option<Meta> {
        match self.first(at) {
            Some(m) => Some(*m),
            None => None,
        }
    }

    /// Whether UDP may send the datagram queued with `m`: its source was
    /// checked when it was queued (`Entry::Outbound`'s `source`, RFC 1122
    /// section 3.3.4.2), or it names the unspecified address and goes from
    /// there as its socket's permission now allows (`boot`,
    /// `SourceCheck::Unspecified`), or its addresses are the interface's
    /// (`source_ok`).
    #[allow(
        clippy::inline_always,
        reason = "checked on every datagram prepare chooses"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    const fn sendable(&self, m: &Meta) -> bool {
        let checked = matches!(
            m.entry,
            Entry::Outbound {
                source: SourceCheck::Held,
                ..
            }
        );
        checked || source_ok(&m.local, &m.remote, self.source4, self.source6)
    }

    /// Whether the queued datagram is immediately sendable without acquiring
    /// an unspecified source or changing the queue.
    #[must_use]
    #[inline]
    pub const fn queued_is_sendable(&self, m: &Meta) -> bool {
        !unspecified_source(m, &self.bootstrap) && self.sendable(m)
    }

    /// `prepare` for the datagram queued with `m` on the socket at `at`,
    /// which names the unspecified address under its socket's bootstrap
    /// permission: from 0.0.0.0, its SEND marked as part of the host's
    /// address initialization (RFC 1122 section 3.2.1.3 (a)), when UDP may
    /// send it (`boots`); else nothing, for `pull`.
    #[cold]
    #[inline(never)]
    fn prepare_unspecified(&mut self, at: usize, m: &Meta) -> Option<Header<ToIp>> {
        if !self.boots(m) {
            self.chosen = usize::MAX;
            return None;
        }
        self.chosen = at;
        Some(Header {
            len: HEADER + m.len,
            requested: send_of(m.local, m.remote, m.entry, HEADER + m.len, true),
            least: 0,
        })
    }

    /// Whether the datagram queued with `m` goes from the unspecified
    /// address: it names 0.0.0.0 under a bootstrap permission that has not
    /// ended (`SourceCheck::Unspecified`, not `Revoked`), it goes to the
    /// limited broadcast address (`bootstrap_send`), and the socket bound to
    /// the port it was queued from holds the permission now
    /// (`find_acquiring`). Read at each `prepare`, so a datagram queued under
    /// the permission goes from 0.0.0.0 only while its port's binding still
    /// holds it.
    #[allow(
        clippy::inline_always,
        reason = "checked on every datagram prepare chooses"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn boots(&self, m: &Meta) -> bool {
        if !unspecified_source(m, &self.bootstrap) {
            return false;
        }
        let Entry::Outbound {
            source_port: port,
            source: SourceCheck::Unspecified,
            ..
        } = m.entry
        else {
            return false;
        };
        bootstrap_send(Bootstrap::Acquiring, &m.local, &m.remote)
            && self.find_acquiring(port).is_some()
    }

    /// Whether the datagram the socket at `at` sends next goes from the
    /// unspecified address (`boots`).
    #[allow(clippy::inline_always, reason = "read on every datagram emit writes")]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn first_boots(&self, at: usize) -> bool {
        match self.first(at) {
            Some(m) => self.boots(m),
            None => false,
        }
    }

    /// Whether the datagram queued with `m`, which UDP may not send as it
    /// stands (`sendable`), goes from one of the host's addresses
    /// (RFC 1122 section 3.3.4.2): its source looked up once.
    fn held_source(&self, m: &Meta) -> bool {
        same_family(&m.local, &m.remote)
            & matches!(
                check(self.source4, self.source6, &self.addresses, &m.local),
                SourceCheck::Held
            )
    }

    /// The datagram next on the socket at `at`, which UDP may not send as
    /// it stands: when its source is one of the host's addresses, it goes at
    /// the next `prepare`; otherwise it is dropped and refused
    /// (`SourceNotLocal`): the host does not hold the source it names (RFC
    /// 1122 section 3.3.4.2), or it left its source to an interface with no
    /// address of its family, or its bootstrap permission ended. The
    /// socket's sources are checked again (`Socket::check_source`), this
    /// datagram's among them, so the next send from a checked one never
    /// looks it up.
    #[cold]
    #[inline(never)]
    fn unsendable<'a>(&mut self, at: usize) -> Pulled<ToUser<'a>> {
        let Some(m) = self.first_copy(at) else {
            return Pulled::Nothing;
        };
        let held = !unspecified_source(&m, &self.bootstrap) && self.held_source(&m);
        if !held {
            self.refuse(at);
        }
        if let Some(s) = self.rows.row_mut(at) {
            s.check_source(self.source4, self.source6, &self.addresses);
        }
        if held {
            Pulled::Nothing
        } else {
            Pulled::Up(FromUdp::Unsent {
                handle: at,
                why: UdpSendRefusal::SourceNotLocal,
                destination: m.remote,
            })
        }
    }

    /// Drops the datagram the socket at `at` sends next.
    #[cold]
    #[inline(never)]
    fn refuse(&mut self, at: usize) {
        if let Some(s) = self.rows.row_mut(at) {
            s.drop_send(s.waiting);
        }
    }

    /// Queues one failed datagram's SEND result when the report slot is free.
    #[cold]
    fn queue_failed_v6(&mut self) {
        if self.send_error.is_some() {
            return;
        }
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && let Some(before) = s.tx.failed_v6()
            {
                if let Some(s) = self.rows.row_mut(at) {
                    s.drop_send(before);
                }
                self.send_error = Some(SendRefusal::AddressUnreachable6);
                self.send_error_at = at;
                return;
            }
            at += 1;
        }
    }

    /// The application's calls (`ToUdp`, RFC 768 User Interface; RFC 1122
    /// 4.1.4 and 3.4), each answered synchronously at the call: creating a
    /// receive port (`bind`), closing one (`close`), a send queued to go to IP
    /// when IP next takes a datagram (`send`), the IP/transport queries
    /// (`query`), and a receive operation whose datagram is copied to the
    /// front of `out` (`Socket::receive`). Calls that cannot be carried out
    /// are answered with their refusal (`TableFull`, `NoEphemeralPort`,
    /// `BufferFull`, `OptionsUnsupported`, `ReceiveTooSmall`).
    pub fn call(&mut self, _now: u64, q: FromUser<'_>, out: &mut [u8]) -> Option<ToUserCopied> {
        match q {
            ToUdp::Bind(req) => Some(self.bind(&req)),
            ToUdp::Close(handle) => {
                if let Some(s) = self.rows.row_mut(handle) {
                    s.close();
                }
                Some(FromUdp::Closed(handle))
            }
            ToUdp::Send(req) => Some(self.send(req)),
            ToUdp::Query(q) => Some(FromUdp::Reply(self.query(&q))),
            ToUdp::Receive(handle) => match self.rows.row_mut(handle) {
                Some(s) => s.receive(handle, out),
                None => Some(FromUdp::Received { handle, held: None }),
            },
            ToUdp::PermitBootstrap(handle) => Some(FromUdp::Bootstrap {
                handle,
                outcome: match self.permit_bootstrap(handle) {
                    Ok(()) => BootstrapOutcome::Permitted,
                    Err(_) => BootstrapOutcome::Refused,
                },
            }),
            ToUdp::EndBootstrap(handle) => {
                self.end_bootstrap(handle);
                Some(FromUdp::Bootstrap {
                    handle,
                    outcome: BootstrapOutcome::Ended,
                })
            }
        }
    }

    /// Whether any bound socket overlaps `req`.
    fn port_overlaps(&self, req: &BindRequest) -> bool {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && (s.port != 0)
                && overlaps(&s.receive_port(), req)
            {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The first unbound socket row with memory, if any.
    fn find_free_row(&self) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && s.unbound()
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Selects an ephemeral port in `1024..=65535` by RFC 6056 section 3.3.1
    /// (Algorithm 1), starting at `1024 + (rand % 64512)` and returning the
    /// first port whose five-tuples are unique among bound sockets.
    fn select_ephemeral(
        &self,
        address: Option<Address>,
        remote: Option<(Address, u16)>,
        rand: u32,
    ) -> Option<u16> {
        let start = (rand % EPHEMERAL_COUNT) as u16;
        let mut port = EPHEMERAL_MIN + start;
        let mut remaining = EPHEMERAL_COUNT;
        while remaining > 0 {
            let candidate = BindRequest {
                address,
                port,
                remote,
            };
            if !self.port_overlaps(&candidate) {
                return Some(port);
            }
            if port == EPHEMERAL_MAX {
                port = EPHEMERAL_MIN;
            } else {
                port += 1;
            }
            remaining -= 1;
        }
        None
    }

    /// Binds an ephemeral receive port (`req.port == 0`) via RFC 6056 section
    /// 3.3.1 (Algorithm 1) over the whole range `1024..=65535`.
    fn bind_ephemeral(&mut self, req: &BindRequest) -> ToUserCopied {
        let Some(free) = self.find_free_row() else {
            return FromUdp::Bound {
                outcome: BindOutcome::Refused(BindRefusal::TableFull),
                handle: None,
            };
        };
        let rand = ephemeral_draw(&self.ephemeral_key, self.ephemeral_binds);
        self.ephemeral_binds = self.ephemeral_binds.wrapping_add(1);
        let Some(port) = self.select_ephemeral(req.address, req.remote, rand) else {
            return FromUdp::Bound {
                outcome: BindOutcome::Refused(BindRefusal::NoEphemeralPort),
                handle: None,
            };
        };
        let chosen_req = BindRequest {
            address: req.address,
            port,
            remote: req.remote,
        };
        let Some(s) = self.rows.row_mut(free) else {
            return FromUdp::Bound {
                outcome: BindOutcome::Refused(BindRefusal::TableFull),
                handle: None,
            };
        };
        let outcome = s.bind(&chosen_req);
        s.check_source(self.source4, self.source6, &self.addresses);
        FromUdp::Bound {
            outcome,
            handle: Some(free),
        }
    }

    /// Creates the receive port `req` asks for on the first socket that is
    /// none (RFC 768 User Interface: "the creation of new receive ports").
    /// When `req.port == 0`, selects an ephemeral port via RFC 6056 section
    /// 3.3.1 (Algorithm 1) over the whole range `1024..=65535` (RFC 6056
    /// section 3.2, 3.5), refusing with `BindRefusal::NoEphemeralPort` if none
    /// is suitable. Refused for remote port zero (RFC 8085 5.1), for a
    /// non-local address (RFC 1122 4.1.5), for mixed local/remote IP families,
    /// when an existing receive port overlaps (`BindRefusal::InUse`), and when
    /// every socket row with memory is already bound (`BindRefusal::TableFull`).
    fn bind(&mut self, req: &BindRequest) -> ToUserCopied {
        if let Some((_, 0)) = req.remote {
            return FromUdp::Bound {
                outcome: BindOutcome::Refused(BindRefusal::PortZero),
                handle: None,
            };
        }
        if let Some(a) = req.address {
            if !self.own(&a) {
                return FromUdp::Bound {
                    outcome: BindOutcome::Refused(BindRefusal::NotLocal),
                    handle: None,
                };
            }
            if let Some((ra, _)) = req.remote
                && !same_family(&a, &ra)
            {
                return FromUdp::Bound {
                    outcome: BindOutcome::Refused(BindRefusal::FamilyMismatch),
                    handle: None,
                };
            }
        }
        if req.port == 0 {
            return self.bind_ephemeral(req);
        }
        let count = self.rows.count();
        let mut free = usize::MAX;
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at) {
                if s.port == 0 {
                    if (free == usize::MAX) && s.unbound() {
                        free = at;
                    }
                } else if overlaps(&s.receive_port(), req) {
                    return FromUdp::Bound {
                        outcome: BindOutcome::Refused(BindRefusal::InUse),
                        handle: None,
                    };
                }
            }
            at += 1;
        }
        let Some(s) = self.rows.row_mut(free) else {
            return FromUdp::Bound {
                outcome: BindOutcome::Refused(BindRefusal::TableFull),
                handle: None,
            };
        };
        let outcome = s.bind(req);
        s.check_source(self.source4, self.source6, &self.addresses);
        FromUdp::Bound {
            outcome,
            handle: Some(free),
        }
    }

    /// Why `req` can be no receive port of this host, whatever is bound:
    /// remote port zero (RFC 8085 5.1), a non-local address (RFC 1122
    /// 4.1.5), or local and remote addresses of two families.
    fn bind_invalid(&self, req: &BindRequest) -> Option<BindRefusal> {
        if let Some((_, 0)) = req.remote {
            return Some(BindRefusal::PortZero);
        }
        if let Some(a) = req.address {
            if !self.own(&a) {
                return Some(BindRefusal::NotLocal);
            }
            if let Some((ra, _)) = req.remote
                && !same_family(&a, &ra)
            {
                return Some(BindRefusal::FamilyMismatch);
            }
        }
        None
    }

    /// Makes the socket at `at` the receive port `req` and checks its
    /// source (`Socket::bind`, `Socket::check_source`).
    fn bind_row(&mut self, at: usize, req: &BindRequest) -> BindOutcome {
        let Some(s) = self.rows.row_mut(at) else {
            return BindOutcome::Refused(BindRefusal::TableFull);
        };
        let outcome = s.bind(req);
        s.check_source(self.source4, self.source6, &self.addresses);
        outcome
    }

    /// Creates the receive port `req` asks for on the unbound socket at
    /// `at` (RFC 768 User Interface: "the creation of new receive ports").
    /// When `req.port == 0`, selects an ephemeral port via RFC 6056 section
    /// 3.3.1 (Algorithm 1) over the whole range `1024..=65535` (RFC 6056
    /// section 3.2, 3.5), refusing with `BindRefusal::NoEphemeralPort` if none
    /// is suitable. Refused for remote port zero (RFC 8085 5.1), for a
    /// non-local address (RFC 1122 4.1.5), for mixed local/remote IP families
    /// (`bind_invalid`), when there is no unbound socket with memory at `at`
    /// (`BindRefusal::TableFull`), and when an existing receive port overlaps
    /// (`BindRefusal::InUse`).
    pub fn bind_at(&mut self, at: usize, req: &BindRequest) -> BindOutcome {
        if let Some(why) = self.bind_invalid(req) {
            return BindOutcome::Refused(why);
        }
        let Some(s) = self.rows.row(at) else {
            return BindOutcome::Refused(BindRefusal::TableFull);
        };
        if !s.unbound() {
            return BindOutcome::Refused(BindRefusal::TableFull);
        }
        if req.port == 0 {
            let rand = ephemeral_draw(&self.ephemeral_key, self.ephemeral_binds);
            self.ephemeral_binds = self.ephemeral_binds.wrapping_add(1);
            return match self.select_ephemeral(req.address, req.remote, rand) {
                Some(port) => self.bind_row(
                    at,
                    &BindRequest {
                        address: req.address,
                        port,
                        remote: req.remote,
                    },
                ),
                None => BindOutcome::Refused(BindRefusal::NoEphemeralPort),
            };
        }
        if self.port_overlaps(req) {
            return BindOutcome::Refused(BindRefusal::InUse);
        }
        self.bind_row(at, req)
    }

    /// Resolves and validates the source address for a send request
    /// (RFC 1122 3.2.1.3, 3.3.4.3, 4.1.3.5, 4.1.3.6).
    fn choose_source(
        &self,
        source: Option<Address>,
        destination: &Address,
    ) -> Result<Address, UdpSendRefusal> {
        match source {
            Some(a) => {
                if !self.own(&a) {
                    return Err(UdpSendRefusal::SourceNotLocal);
                }
                if !same_family(&a, destination) {
                    return Err(UdpSendRefusal::FamilyMismatch);
                }
                Ok(a)
            }
            None => match *destination {
                Address::V4(_) => {
                    if (self.source4 == 0) | group4(self.source4) {
                        return Err(UdpSendRefusal::NoSourceAddress);
                    }
                    Ok(Address::v4(self.source4))
                }
                Address::V6(_) => {
                    if (self.source6 == 0) | group6(self.source6) {
                        return Err(UdpSendRefusal::NoSourceAddress);
                    }
                    Ok(Address::v6(self.source6))
                }
            },
        }
    }

    /// Whether the layer holds anything of a socket: a bound port, a
    /// datagram queued to send, or a refusal by IP no one was told of. A new
    /// layer, its set up calls included, holds nothing.
    #[must_use]
    pub fn in_use(&self) -> bool {
        if self.send_error.is_some() {
            return true;
        }
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row(at)
                && ((s.port != 0) | (s.tx.len > 0))
            {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Queues a datagram with the IP options `options` on the first socket with room for it.
    fn queue_anywhere(
        &mut self,
        local: Address,
        remote: Address,
        port: u16,
        entry: Entry,
        options: &[u8],
        data: &[u8],
    ) -> bool {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row_mut(at)
                && s.tx.push(local, remote, port, entry, options, data)
            {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Queues the datagram of `req` with the IP options `options` on the socket at `at`.
    fn queue_at(
        &mut self,
        at: usize,
        local: Address,
        req: &SendRequest<&[u8]>,
        entry: Entry,
        options: &[u8],
    ) -> bool {
        match self.rows.row_mut(at) {
            Some(s) => s.tx.push(
                local,
                req.destination,
                req.dst_port,
                entry,
                options,
                req.data,
            ),
            None => false,
        }
    }

    /// The socket bound to `port` that is acquiring its address, when a
    /// send from it names the source `local` and goes to `remote` as such
    /// a socket's may (`bootstrap_send`: from 0.0.0.0 to 255.255.255.255).
    fn acquiring_sender(&self, port: u16, local: &Address, remote: &Address) -> Option<usize> {
        if !bootstrap_send(Bootstrap::Acquiring, local, remote) {
            return None;
        }
        self.find_acquiring(port)
    }

    /// The socket a send names as its source, when the send is one under the
    /// bootstrap permission (`acquiring_sender`); none for a send that names
    /// no source.
    fn acquiring_of(
        &self,
        source: Option<Address>,
        port: u16,
        destination: &Address,
    ) -> Option<usize> {
        match source {
            Some(a) => self.acquiring_sender(port, &a, destination),
            None => None,
        }
    }

    /// Turns on the socket at `at`'s permission to send from the
    /// unspecified address while the host acquires its address
    /// ([`Bootstrap`]). Refused unless the layer's memory lets a socket hold
    /// it (`Memory::BOOTSTRAP`), the socket is bound, to no address and no
    /// remote, and no other socket holds its port: the permission is that
    /// binding's alone. A new permission is not an old one: what was queued
    /// from 0.0.0.0 on its port under one that has ended never goes
    /// (`revoke_ended`).
    ///
    /// # Errors
    ///
    /// The [`BootstrapRefusal`] that says which of those does not hold.
    pub fn permit_bootstrap(&mut self, at: usize) -> Result<(), BootstrapRefusal> {
        if !self.bootstrap.acquiring() {
            return Err(BootstrapRefusal::NotAcquiring);
        }
        let Some(s) = self.rows.row(at) else {
            return Err(BootstrapRefusal::NotBound);
        };
        let held = matches!(s.bootstrap, Bootstrap::Acquiring);
        let port = s.port;
        if port == 0 {
            return Err(BootstrapRefusal::NotBound);
        }
        if s.address.is_some() | s.remote.is_some() {
            return Err(BootstrapRefusal::NotAnyIpv4);
        }
        if self.port_shared(at, port) {
            return Err(BootstrapRefusal::PortShared);
        }
        if !held {
            self.revoke_ended(port);
        }
        if let Some(s) = self.rows.row_mut(at) {
            s.bootstrap = Bootstrap::Acquiring;
        }
        Ok(())
    }

    /// Whether a socket other than the one at `at` is bound to `port`.
    fn port_shared(&self, at: usize, port: u16) -> bool {
        let count = self.rows.count();
        let mut other = 0;
        while other < count {
            if let Some(o) = self.rows.row(other)
                && (other != at) & (o.port == port)
            {
                return true;
            }
            other += 1;
        }
        false
    }

    /// Marks every datagram any socket queued from 0.0.0.0 on `port` under
    /// a bootstrap permission (`SourceCheck::Unspecified`), before a new
    /// one is given on that port: the permission it was queued under has
    /// ended (its end, close or a new bind), and it never goes from 0.0.0.0
    /// (`SourceCheck::Revoked`).
    #[cold]
    #[inline(never)]
    fn revoke_ended(&mut self, port: u16) {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row_mut(at) {
                s.tx.revoke_unspecified(port);
            }
            at += 1;
        }
    }

    /// Turns the socket at `at`'s permission off: its address acquisition
    /// has ended. What it queued from 0.0.0.0 no longer goes, even when the
    /// permission is given again: `pull` refuses it (`SourceNotLocal`).
    pub fn end_bootstrap(&mut self, at: usize) {
        if let Some(s) = self.rows.row_mut(at) {
            s.bootstrap = Bootstrap::Off;
        }
    }

    /// Validates and queues the application's send on the first socket with
    /// room for it. Invalid sends and full queues are refused synchronously
    /// with the refusal reason (`SendOutcome::Refused`). Accepted sends return
    /// the SEND UDP will give IP and the chosen source (`reported_source`, RFC
    /// 1122 4.1.3.5).
    fn send(&mut self, req: SendRequest<&[u8]>) -> ToUserCopied {
        // IPv6 has extension headers, and none of the options of RFC 791.
        let unsupported = match req.destination {
            Address::V4(_) => false,
            Address::V6(_) => !req.options.is_empty(),
        };
        if unsupported {
            return FromUdp::Sent(SendOutcome::Refused(UdpSendRefusal::OptionsUnsupported));
        }
        let Some((options, count)) = Options4::padded(req.options) else {
            return FromUdp::Sent(SendOutcome::Refused(UdpSendRefusal::DoesNotFit));
        };
        let octets = count.octets().saturating_add(req.data.len());
        if !fits(&req.destination, octets) {
            return FromUdp::Sent(SendOutcome::Refused(UdpSendRefusal::DoesNotFit));
        }
        let acquiring = self.acquiring_of(req.source, req.src_port, &req.destination);
        let (local, initializing) = match acquiring {
            Some(_) => (Address::v4(0), true),
            None => match self.choose_source(req.source, &req.destination) {
                Ok(a) => (a, false),
                Err(why) => return FromUdp::Sent(SendOutcome::Refused(why)),
            },
        };
        let tos = match req.tos {
            Some(t) => t,
            None => 0,
        };
        let df_mode = if req.dont_fragment {
            DfMode::Do
        } else {
            DfMode::Dont
        };
        let entry = Entry::Outbound {
            source_port: req.src_port,
            tos,
            hop_limit: req.ttl,
            df_mode,
            source: match acquiring {
                Some(_) => SourceCheck::Unspecified,
                None => check(self.source4, self.source6, &self.addresses, &local),
            },
            options: count,
        };
        let front = options.bytes();
        let queued = match acquiring {
            Some(at) => self.queue_at(at, local, &req, entry, front),
            None => {
                self.queue_anywhere(local, req.destination, req.dst_port, entry, front, req.data)
            }
        };
        if !queued {
            return FromUdp::Sent(SendOutcome::Refused(UdpSendRefusal::BufferFull));
        }
        FromUdp::Sent(SendOutcome::Sent {
            o: IpSend {
                source: local,
                destination: req.destination,
                protocol: PROTOCOL,
                tos,
                hop_limit: req.ttl,
                df_mode,
                options,
                payload: (),
                receiver_limit: None,
                initializing,
            },
            reported_source: Some(local),
        })
    }

    /// IP's answers to the IP/transport queries (RFC 1122 3.4, 4.1.4), for
    /// the interface's addresses and sizes: `GET_SRCADDR` gives the
    /// interface's address of the remote's family, if it has one;
    /// `GET_MAXSIZES` gives the largest UDP datagram IP carries for the
    /// family (`MMS_R`) and `MMS_S`; `ADVISE_DELIVPROB` is answered with the
    /// advice as given.
    const fn query(&self, q: &Query<Address>) -> Reply<Address> {
        match *q {
            Query::SrcAddr { remote, .. } => Reply::SrcAddr {
                local_address: match remote {
                    Address::V4(_) => {
                        if (self.source4 == 0) | group4(self.source4) {
                            None
                        } else {
                            Some(Address::v4(self.source4))
                        }
                    }
                    Address::V6(_) => {
                        if (self.source6 == 0) | group6(self.source6) {
                            None
                        } else {
                            Some(Address::v6(self.source6))
                        }
                    }
                },
            },
            Query::Advise {
                positive,
                local_address,
                remote,
                tos,
            } => Reply::Advise {
                positive,
                local_address,
                remote,
                tos,
            },
        }
    }
}

/// The IP address family a receive port constrains datagrams to, if any
/// (`Udp.Host.ReceivePort.family`).
const fn port_family(address: Option<Address>, remote: Option<(Address, u16)>) -> Option<bool> {
    match (address, remote) {
        (Some(Address::V4(_)), _) | (None, Some((Address::V4(_), _))) => Some(true),
        (Some(Address::V6(_)), _) | (None, Some((Address::V6(_), _))) => Some(false),
        (None, None) => None,
    }
}

/// Whether two receive ports overlap: the same port, an address both
/// cover, a remote both accept, and compatible IP address families
/// (`Udp.Host.ReceivePort.Overlaps`).
const fn overlaps(port: &ReceivePort, req: &BindRequest) -> bool {
    let address = match (port.address, req.address) {
        (None, _) | (_, None) => true,
        (Some(mine), Some(asked)) => bound_to(Some(mine), &asked),
    };
    let remote = match (port.remote, req.remote) {
        (None, _) | (_, None) => true,
        (Some((mine, mine_port)), Some((asked, asked_port))) => {
            (mine_port == asked_port) & bound_to(Some(mine), &asked)
        }
    };
    let family = match (
        port_family(port.address, port.remote),
        port_family(req.address, req.remote),
    ) {
        (Some(a), Some(b)) => a == b,
        _ => true,
    };
    (port.port == req.port) & address & remote & family
}

impl<'a, M: Memory> Takes<'a> for Udp<M> {
    type Below = FromIp<'a>;
    type Above = ToUser<'a>;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = RecvError;

    #[allow(
        clippy::inline_always,
        reason = "a transport's arrival is one body with IP's: out of line it costs a call and spills every poll"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive(
        &mut self,
        _now: u64,
        below: FromIp<'a>,
    ) -> Arrival<ToUser<'a>, PortUnreachable<Datagram<&'a [u8]>>> {
        match below {
            Up::Upward(Upward::Transport { d, .. }) => self.take(d),
            Up::Upward(Upward::Error { e, .. }) => self.report_taken(e),
            Up::ProbeDue { .. } => Arrival::Done,
        }
    }

    fn refused(&mut self, _now: u64, _why: RecvError) {}

    fn held(&'a self) -> Option<ToUser<'a>> {
        None
    }

    fn held_refused(&self, _why: RecvError) {}

    /// Hands up any pending IP SEND refusal from `unsent` (RFC 1122 3.4,
    /// 4.1.4), or refuses a queued datagram UDP may not send (`sendable`),
    /// with its socket and destination (`Unsent`), unless its
    /// source, looked up, is one of the host's (`unsendable`); otherwise
    /// nothing.
    #[allow(
        clippy::inline_always,
        reason = "asked before every prepare: fast check on an option"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) -> Pulled<ToUser<'a>> {
        if let Some(why) = self.send_error {
            self.send_error = None;
            let at = self.send_error_at;
            self.queue_failed_v6();
            return Pulled::Up(FromUdp::IpResult {
                handle: Some(at),
                result: SendResult::Refused(why),
            });
        }
        self.retry_at(now);
        match self.next_sender() {
            Some(at) => match self.first(at) {
                Some(m) => {
                    let sendable = if unspecified_source(m, &self.bootstrap) {
                        self.boots(m)
                    } else {
                        self.sendable(m)
                    };
                    if sendable {
                        Pulled::Nothing
                    } else {
                        self.unsendable(at)
                    }
                }
                None => Pulled::Nothing,
            },
            None => Pulled::Nothing,
        }
    }
}

/// A Fragmentation Needed or Packet Too Big about a datagram one of UDP's
/// sockets sent: the path IP must lower (RFC 1191 section 3, RFC 8201
/// section 4). Asking clears it.
impl<M: Memory> Learns for Udp<M> {
    type Lesson = TooBig;

    #[inline]
    fn learned(&mut self) -> Option<TooBig> {
        let too_big = self.too_big;
        self.too_big = None;
        too_big
    }
}

impl<M: Memory> Layer for Udp<M> {
    type Request = NoUnit;
    type Requested = ToIp;
    type Unsendable = SendRefusal;

    /// No layer above sends a unit through UDP: there is no request.
    fn header(&mut self, _request: &NoUnit) -> Sending<ToIp, SendRefusal> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    /// The next datagram a socket queued that UDP may send. Returns `None`
    /// while a SEND error awaits `pull`, when every queued datagram
    /// waits, or when UDP may not send the next queued datagram
    /// as it stands (`sendable`) and it awaits `pull`, which lets it go
    /// once its source is looked up or reports why it is refused
    /// (`unsendable`).
    #[allow(
        clippy::inline_always,
        reason = "straight-line check keeps prepare inlined in the fused pass"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn prepare(&mut self, now: u64) -> Option<Header<ToIp>> {
        let None = self.send_error else {
            self.chosen = usize::MAX;
            return None;
        };
        self.retry_at(now);
        let Some(at) = self.next_sender() else {
            self.chosen = usize::MAX;
            return None;
        };
        let Some(m) = self.first(at) else {
            self.chosen = usize::MAX;
            return None;
        };
        if unspecified_source(m, &self.bootstrap) {
            let m = *m;
            return self.prepare_unspecified(at, &m);
        }
        if !self.sendable(m) {
            self.chosen = usize::MAX;
            return None;
        }
        let local = resolved(m.local, self.source4, self.source6);
        let header = Header {
            len: HEADER + m.len,
            requested: send_of(local, m.remote, m.entry, HEADER + m.len, false),
            least: 0,
        };
        self.chosen = at;
        Some(header)
    }

    #[allow(
        clippy::inline_always,
        reason = "inlining emit into emit_udp_ip / emit_udp_eth avoids an out-of-line call on every datagram"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn emit(&mut self, _now: u64, out: &mut [u8]) {
        let at = self.chosen;
        self.chosen = usize::MAX;
        let source4 = self.source4;
        let source6 = self.source6;
        let boots = self.first_boots(at);
        let Some(s) = self.rows.row_mut(at) else {
            return;
        };
        let Some(m) = s.tx.at(s.waiting) else {
            return;
        };
        let length = HEADER + m.len;
        if out.len() != length {
            return;
        }
        let port = match m.entry {
            Entry::Outbound { source_port, .. } => source_port,
            Entry::Datagram { .. } => s.port,
        };
        let local = if boots {
            m.local
        } else {
            resolved(m.local, source4, source6)
        };
        let data = s.tx.data(m);
        if m.options() != 0 {
            write_behind(s.tx.options(m), &local, m, port, data, out);
            s.tx.remove(s.waiting);
            self.turn = at + 1;
            return;
        }
        let addresses = match (local, m.remote) {
            (Address::V4(source), Address::V4(destination)) => Some(datagram::Addresses::V4 {
                source,
                destination,
            }),
            (Address::V6(source), Address::V6(destination)) => Some(datagram::Addresses::V6 {
                source,
                destination,
            }),
            _ => None,
        };
        if let Some(addresses) = addresses {
            let mut sum = datagram::begin(&addresses, port, m.port, length);
            let _ = sum.copy(data, &mut out[HEADER..]);
            datagram::seal(port, m.port, length as u16, Checksum::Computed, &sum, out);
        } else {
            out[HEADER..].copy_from_slice(data);
        }
        s.tx.remove(s.waiting);
        self.turn = at + 1;
    }

    /// The datagram `prepare` chose can never go: IP answered its SEND with
    /// an error (RFC 1122 3.4, 4.1.4). Drop the queued datagram, advance
    /// `turn`, and hold the error for `pull` to pass up to the application.
    fn unsent(&mut self, _now: u64, why: SendRefusal) {
        let at = self.chosen;
        self.chosen = usize::MAX;
        // What goes on its way holds the IP options too.
        let options = match self.first_copy(at) {
            Some(m) => m.options(),
            None => 0,
        };
        self.refuse(at);
        self.turn = at + 1;
        self.send_error = Some(match why {
            SendRefusal::TooLarge(most) => {
                SendRefusal::TooLarge(most.saturating_sub(options as u32))
            }
            why => why,
        });
        self.send_error_at = at;
    }

    #[cold]
    #[inline(never)]
    fn deferred(&mut self, now: u64) {
        self.deferred_chosen(now);
    }

    #[cold]
    fn waiting_for_v6(&mut self, hop: u128) {
        if let Some(s) = self.rows.row_mut(self.chosen) {
            s.tx.set_wait(s.waiting, WaitV6::Resolving(hop));
        }
    }

    #[cold]
    fn failed_v6(&mut self, _now: u64, hop: u128) {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(s) = self.rows.row_mut(at) {
                s.tx.fail_v6(hop);
            }
            at += 1;
        }
        self.queue_failed_v6();
    }

    #[inline]
    fn unblocked(&mut self) {
        if self.deferred_at != u64::MAX {
            self.clear_deferred();
        }
    }

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    #[inline]
    fn wake(&self) -> u64 {
        match self.next_sender() {
            Some(_) => 0,
            None if self.deferred_at == u64::MAX => u64::MAX,
            None => self.wake_waiting(),
        }
    }
}

impl<M: Memory> Holds for Udp<M> {
    /// UDP holds no unit of its own.
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}
