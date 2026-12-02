#![no_std]
//! Fictionet's Aeneas-translatable fused TCP/IP/UDP/link stack core.
//!
//! Owns the lower chain (`Link<LinkArrays>` + `Ip<IpArena>`), configuration,
//! source address selection, secret-key and ephemeral-port helpers, the single
//! monotonic millisecond clock watermark (`last_now`), fused frame delivery,
//! and right-associated transmit planning and emission in pure safe Rust
//! without closures or heap allocation.

pub mod facade;
mod tx;

use fictionet_core::layer::{Arrival, Holds, Layer, Pulled, Takes};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{AddressReport, AddressRequest};
use fictionet_layer_ip::{
    Above as IpAbove, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_ROUTE4,
    NO_ROUTE6, Refusal as IpRefusal, Route4, Route6, Slot,
};
use fictionet_layer_link::{
    Arenas as LinkArenas, Arrays as LinkArrays, Config as LinkConfig, Link, Medium as LinkMedium,
    Memory as LinkMemory,
};
use fictionet_layer_udp::{ADDRESSES as UDP_ADDRESSES, Addresses as UdpAddresses};

pub use tx::{
    EthPlan, IpOnlyPlan, IpPlan, IpStep, LinkPlan, TcpEthStep, TcpIpStep, UdpEthPlan, UdpEthStep,
    UdpIpPlan, UdpIpStep,
};

/// High bit reserved on generation stamps so a facade can flag auxiliary
/// (DNS / `DHCPv4`) sockets and detect both config changes and auxiliary
/// sockets in a single comparison.
pub const AUX_GEN_BIT: u64 = 1 << 63;

/// The default data capacity of an inline reassembly arena.
///
/// That is `EMTU_R` less the header: a full 1500-octet Ethernet frame's
/// datagram, and the 1500-octet IPv6 packet a node must reassemble (RFC
/// 8200 section 5); RFC 1122 section 3.3.2 asks at least 576 octets.
pub const REASSEMBLY_DATA: usize = 1504;

/// Storage supplied by the default inline stack, before caller limits are applied.
pub const INLINE_IP_LAYOUT: fictionet_layer_ip::Layout = fictionet_layer_ip::layout(
    &IpLimits::new(fictionet_layer_ip::MESSAGE_MAX, REASSEMBLY_DATA),
);

/// The IP layer's reassembly slots: one per page, so the memory the
/// fragments hold bounds reassembly, not the count of datagrams.
pub const REASSEMBLY_SLOTS: usize = INLINE_IP_LAYOUT.slots;

/// Fixed byte capacity of the IP layer's reassembly arena.
pub const REASSEMBLY_BYTES: usize = INLINE_IP_LAYOUT.reassembly_bytes;

/// Fixed byte capacity of the IP layer's queued ICMP message arena.
pub const MESSAGE_BYTES: usize = INLINE_IP_LAYOUT.messages_bytes;

/// Combined IPv4 and IPv6 address capacity of the inline IP layer.
pub const IFACE_MAX_ADDR_COUNT: usize = INLINE_IP_LAYOUT.addresses4 + INLINE_IP_LAYOUT.addresses6;

/// The IP layer's memory in a [`Stack`]: fixed-size arrays for every table
/// and byte arena, requiring no heap allocation.
pub struct IpArena;

impl IpMemory for IpArena {
    type Addresses4 = [Cidr4; INLINE_IP_LAYOUT.addresses4];
    type Addresses6 = [Cidr6; INLINE_IP_LAYOUT.addresses6];
    type Routes4 = [Route4; INLINE_IP_LAYOUT.routes4];
    type Routes6 = [Route6; INLINE_IP_LAYOUT.routes6];
    type Slots = [Slot; REASSEMBLY_SLOTS];
    type Reassembly = [u8; REASSEMBLY_BYTES];
    type Messages = [Message; INLINE_IP_LAYOUT.messages];
    type MessageBytes = [u8; MESSAGE_BYTES];
    type PathMtu4 = [fictionet_layer_ip::PathMtu4; INLINE_IP_LAYOUT.path_mtu_entries.0];
    type PathMtu6 = [fictionet_layer_ip::Pmtu6; INLINE_IP_LAYOUT.path_mtu_entries.1];
    type Groups4 = [u32; INLINE_IP_LAYOUT.multicast_groups.0];
    type Groups6 = [u128; INLINE_IP_LAYOUT.multicast_groups.1];
    type Peers = [fictionet_layer_ip::Peer; INLINE_IP_LAYOUT.peers];
}

/// An ephemeral port for an active open that names none (RFC 6056 section
/// 3.3.1), drawn from the interface's port stream `random`.
pub fn ephemeral_port(random: &mut fictionet_core::Stream) -> u16 {
    fictionet_layer_tcp::ephemeral_port(random.random_u32())
}

/// Selects the IPv4 source address for `destination`: the first configured
/// IPv4 address in the same subnet, else the first configured IPv4 address.
#[must_use]
pub const fn select_source4(addrs: &[Cidr4], len: usize, destination: u32) -> Option<u32> {
    let limit = if len < addrs.len() { len } else { addrs.len() };
    let mut has_first = false;
    let mut first = 0u32;
    let mut has_match = false;
    let mut matched = 0u32;
    let mut at = 0;
    while at < limit {
        let cidr = addrs[at];
        if !has_first {
            has_first = true;
            first = cidr.address;
        }
        if (!has_match) & (cidr.prefix <= 32) {
            let mask = fictionet_layer_ip::mask4(cidr.prefix);
            if (cidr.address & mask) == (destination & mask) {
                has_match = true;
                matched = cidr.address;
            }
        }
        at += 1;
    }
    if has_match {
        Some(matched)
    } else if has_first {
        Some(first)
    } else {
        None
    }
}

/// Selects the best IPv6 source address for `destination` using RFC 6724
/// Rules 1, 2, and 8.
#[must_use]
pub const fn select_source6(addrs: &[Cidr6], len: usize, destination: u128) -> Option<u128> {
    fictionet_layer_ip::select_source6(addrs, len, destination)
}

/// Left-rotates `x` by `bits` (`0 < bits < 64`).
#[allow(
    clippy::manual_rotate,
    reason = "pure shift-and-or avoids Aeneas rotate_left intrinsic"
)]
const fn rotl64(x: u64, bits: u32) -> u64 {
    (x << bits) | (x >> (64 - bits))
}

/// Computes the non-zero configuration generation stamp with [`AUX_GEN_BIT`]
/// cleared.
#[must_use]
pub const fn config_gen_hash(v4: u32, v6: u128, s4: usize, s6: usize) -> u64 {
    (((v4 as u64)
        ^ rotl64(s4 as u64, 32)
        ^ (v6 as u64)
        ^ rotl64((v6 >> 64) as u64, 17)
        ^ rotl64(s6 as u64, 49))
        | 1)
        & !AUX_GEN_BIT
}

/// Mixes every address of `addresses` into one word, so a change of any
/// address changes the configuration generation stamp.
fn addresses_hash(v4: &[Cidr4], v6: &[Cidr6]) -> u64 {
    let mut h = 0u64;
    let mut at = 0;
    while at < v4.len().max(v6.len()).max(UDP_ADDRESSES) {
        let a = if at < v4.len() { v4[at].address } else { 0 };
        let b = if at < v6.len() { v6[at].address } else { 0 };
        h = rotl64(h, 13) ^ u64::from(a) ^ rotl64(b as u64, 29) ^ rotl64((b >> 64) as u64, 47);
        at += 1;
    }
    h
}

/// Builds the stack's link layer on arrays of the default sizes.
fn link_layer(
    medium: LinkMedium,
    address: [u8; 6],
    mtu: u32,
    sources: fictionet_layer_link::Sources,
) -> Option<Link<LinkArrays>> {
    Link::new_with_mtu(
        &LinkConfig::DEFAULT,
        LinkArenas::arrays(),
        medium,
        address,
        sources,
        mtu,
    )
}

/// Builds the stack's IP layer on fixed-size arrays with zero heap allocation.
fn ip_layer(mtu: usize, limits: &IpLimits) -> Option<Ip<IpArena>> {
    let arenas = IpArenas {
        addresses4: [NO_CIDR4; INLINE_IP_LAYOUT.addresses4],
        addresses6: [NO_CIDR6; INLINE_IP_LAYOUT.addresses6],
        routes4: [NO_ROUTE4; INLINE_IP_LAYOUT.routes4],
        routes6: [NO_ROUTE6; INLINE_IP_LAYOUT.routes6],
        slots: [FREE; REASSEMBLY_SLOTS],
        reassembly: [0; REASSEMBLY_BYTES],
        messages: [NO_MESSAGE; INLINE_IP_LAYOUT.messages],
        message_bytes: [0; MESSAGE_BYTES],
        path_mtu4: [fictionet_layer_ip::NO_PMTU4; INLINE_IP_LAYOUT.path_mtu_entries.0],
        path_mtu6: [fictionet_layer_ip::NO_PMTU6; INLINE_IP_LAYOUT.path_mtu_entries.1],
        groups4: [fictionet_layer_ip::NO_GROUP4; INLINE_IP_LAYOUT.multicast_groups.0],
        groups6: [fictionet_layer_ip::NO_GROUP6; INLINE_IP_LAYOUT.multicast_groups.1],
        peers: [fictionet_layer_ip::NO_PEER; INLINE_IP_LAYOUT.peers],
    };
    Ip::new(IpConfig::new(mtu), limits, arenas)
}

/// Returns whether `address` appears in `addrs6[..len]`.
const fn contains_addr6(addrs6: &[Cidr6], len: usize, address: u128) -> bool {
    let limit = if len < addrs6.len() {
        len
    } else {
        addrs6.len()
    };
    let mut found = false;
    let mut at = 0;
    while at < limit {
        if addrs6[at].address == address {
            found = true;
        }
        at += 1;
    }
    found
}

/// The Aeneas-translatable core of a Fictionet network interface: link, IP,
/// address/route configuration, fused RX/TX operations, and the single
/// monotonic millisecond clock watermark.
pub struct Stack<A: IpMemory = IpArena, L: LinkMemory = LinkArrays> {
    /// Single monotonic millisecond clock watermark: every time entry clamps
    /// incoming timestamps to `max(raw_now_ms, last_now)`.
    last_now: u64,
    /// Cached earliest link timer (`min(link.due, link.arp_due)`), refreshed
    /// whenever a cold link operation may update ND or ARP timers.
    link_due: u64,
    /// Generation stamp updated whenever `sources` or `sizes` change.
    config_gen: u64,
    /// The link's count of IPv6 address and router changes IP last took.
    generation: u64,
    /// The first assigned address of each family.
    sources: (u32, u128),
    /// IP's `MMS_S` to an IPv4 and an IPv6 destination (RFC 1122 section 3.3.3).
    sizes: (usize, usize),
    addrs6: A::Addresses6,
    addrs6_len: usize,
    gateway6: u128,
    link: Link<L>,
    ip: Ip<A>,
    /// Count of RFC 9293 §3.8.3 (b) / RFC 1122 §3.4 `ADVISE_DELIVPROB` negative
    /// delivery-problem notices consumed from TCP.
    negative_advice_count: u64,
    link_failed: bool,
    udp_fragment_id: u32,
}

const fn link_notice_is_unreachable(record: &fictionet_interface_packets::ToIp<&[u8]>) -> bool {
    matches!(record, fictionet_interface_packets::ToIp::Unreachable(_))
}

/// Delivers one upward link notice to `ip` and returns whether IP handled it
/// directly (`Arrival::Done`).
fn deliver_link_up_notice<A: IpMemory>(
    ip: &mut Ip<A>,
    now: u64,
    record: fictionet_interface_packets::ToIp<&[u8]>,
) -> bool {
    match ip.arrive(now, record) {
        Arrival::Done => true,
        Arrival::Up(_) | Arrival::Held | Arrival::Refused(_) => false,
    }
}

impl Stack {
    /// Creates a new stack for `medium`, hardware `address`, IP `mtu`,
    /// the link's entropy sources `sources`, and initial millisecond
    /// clock `initial_now_ms`.
    ///
    /// Returns `None` if the underlying link or IP constructor rejects the
    /// parameters.
    #[must_use]
    pub fn new(
        medium: LinkMedium,
        address: [u8; 6],
        mtu: usize,
        sources: fictionet_layer_link::Sources,
        initial_now_ms: u64,
    ) -> Option<Self> {
        Self::new_with_reassembly_limit(
            medium,
            address,
            mtu,
            sources,
            initial_now_ms,
            REASSEMBLY_DATA,
        )
    }

    /// Creates a stack using its inline arena and the requested reassembly
    /// limit. Returns `None` if the requested limit exceeds the arena.
    #[must_use]
    pub fn new_with_reassembly_limit(
        medium: LinkMedium,
        address: [u8; 6],
        mtu: usize,
        sources: fictionet_layer_link::Sources,
        initial_now_ms: u64,
        data_max: usize,
    ) -> Option<Self> {
        if data_max > INLINE_IP_LAYOUT.data_max {
            return None;
        }
        let limits = IpLimits::new(mtu.min(INLINE_IP_LAYOUT.message_bytes), data_max);
        Self::new_with_ip_limits(medium, address, mtu, sources, initial_now_ms, &limits)
    }

    /// Creates a stack with the requested IP limits and inline storage.
    /// Returns `None` if the settings exceed the inline arenas.
    #[must_use]
    pub fn new_with_ip_limits(
        medium: LinkMedium,
        address: [u8; 6],
        mtu: usize,
        sources: fictionet_layer_link::Sources,
        initial_now_ms: u64,
        limits: &IpLimits,
    ) -> Option<Self> {
        Self::with_ip(
            medium,
            address,
            sources,
            initial_now_ms,
            ip_layer(mtu, limits)?,
        )
    }
}

impl<A: IpMemory> Stack<A> {
    /// Creates a stack with an already configured IP layer and its arenas.
    /// The link uses the IP layer's device MTU.
    #[must_use]
    pub fn with_ip(
        medium: LinkMedium,
        address: [u8; 6],
        sources: fictionet_layer_link::Sources,
        initial_now_ms: u64,
        ip: Ip<A>,
    ) -> Option<Self>
    where
        A::Addresses6: Clone,
    {
        let mtu = u32::try_from(ip.host.config.mtu).ok()?;
        let link = link_layer(medium, address, mtu, sources)?;
        let addrs6 = ip.host.v6.clone();
        Self::with_layers(link, ip, addrs6, initial_now_ms)
    }
}

impl<A: IpMemory, L: LinkMemory> Stack<A, L> {
    /// Creates a stack from caller-provisioned link and IP layers.
    /// The IPv6 configuration arena holds addresses during duplicate address
    /// detection, before they can enter the IP layer's assigned list.
    #[must_use]
    pub fn with_layers(
        link: Link<L>,
        ip: Ip<A>,
        addrs6: A::Addresses6,
        initial_now_ms: u64,
    ) -> Option<Self> {
        let v6_capacity = link.nd.own_capacity().min(ip.host.address_limits().1);
        if addrs6.as_ref().len() < v6_capacity {
            return None;
        }
        let mut stack = Self {
            last_now: initial_now_ms,
            link_due: u64::MAX,
            config_gen: 1,
            generation: 0,
            negative_advice_count: 0,
            link_failed: false,
            udp_fragment_id: 0,
            sources: (0, 0),
            sizes: (0, 0),
            addrs6,
            addrs6_len: 0,
            gateway6: 0,
            link,
            ip,
        };
        stack.link.advance(initial_now_ms);
        stack.configure(&[], 0, &[], 0, 0, 0);
        Some(stack)
    }

    /// The maximum receive length, including any link header and excluding
    /// the Ethernet FCS.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.link.receive_limit()
    }

    /// Sets the receive limit independently of the device's transmit MTU.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.link.set_receive_limit(limit);
    }

    /// Sets the token budget for ICMP errors, separately applied to each
    /// IP family.
    pub const fn set_icmp_error_rate(&mut self, rate: fictionet_layer_ip::ErrorRate) {
        self.ip.host.set_icmp_error_rate(rate);
    }

    /// The latest millisecond timestamp accepted by the stack.
    #[must_use]
    #[inline]
    pub const fn last_now(&self) -> u64 {
        self.last_now
    }

    /// Number of negative delivery-problem notices (`ADVISE_DELIVPROB`, RFC
    /// 9293 §3.8.3 (b)) consumed from TCP.
    #[must_use]
    #[inline]
    pub const fn negative_advice_count(&self) -> u64 {
        self.negative_advice_count
    }

    /// Returns `max(raw_now_ms, self.last_now)` without mutating the clock.
    #[must_use]
    #[inline]
    pub const fn clamped_now(&self, raw_now_ms: u64) -> u64 {
        if raw_now_ms < self.last_now {
            self.last_now
        } else {
            raw_now_ms
        }
    }

    /// Single-point monotonic clock clamp: advances `last_now` to
    /// `max(raw_now_ms, self.last_now)` and returns it.
    #[allow(
        clippy::inline_always,
        reason = "single-point clock clamp stays inline in poll entry points"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn advance_clock(&mut self, raw_now_ms: u64) -> u64 {
        let now = self.clamped_now(raw_now_ms);
        self.last_now = now;
        self.ip.host.path_mtu_clock(now);
        now
    }

    /// Advances the link layer's internal clock to `self.last_now`.
    #[inline]
    pub const fn advance_link_now(&mut self) {
        self.link.advance(self.last_now);
    }

    /// The link medium (`Ethernet` or `Ip`).
    #[must_use]
    #[inline]
    pub const fn medium(&self) -> LinkMedium {
        self.link.medium
    }

    /// Whether the stack runs over a bare IP medium (no Ethernet header).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path medium dispatch in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn is_ip_medium(&self) -> bool {
        let medium = self.link.medium;
        matches!(medium, LinkMedium::Ip)
    }

    /// The first configured IPv4 and IPv6 addresses.
    #[must_use]
    #[inline]
    pub const fn sources(&self) -> (u32, u128) {
        self.sources
    }

    /// The inline UDP address snapshot, with zero in empty places.
    /// Use `addresses4` and `addresses6` for the complete assigned lists.
    #[must_use]
    #[inline]
    pub fn addresses(&self) -> UdpAddresses {
        let mut addresses = UdpAddresses::NONE;
        let v4 = self.addresses4();
        let v6 = self.addresses6();
        let mut at = 0;
        while at < UDP_ADDRESSES {
            if at < v4.len() {
                addresses.v4[at] = v4[at].address;
            }
            if at < v6.len() {
                addresses.v6[at] = v6[at].address;
            }
            at += 1;
        }
        addresses
    }

    /// The assigned IPv4 addresses and prefixes.
    #[must_use]
    pub fn addresses4(&self) -> &[Cidr4] {
        &self.ip.host.v4.as_ref()[..self.ip.host.v4_len]
    }

    /// The assigned IPv6 addresses and prefixes.
    #[must_use]
    pub fn addresses6(&self) -> &[Cidr6] {
        &self.ip.host.v6.as_ref()[..self.ip.host.v6_len]
    }

    /// Maximum IPv4 and IPv6 transport payload sizes (`MMS_S`).
    #[must_use]
    #[inline]
    pub const fn sizes(&self) -> (usize, usize) {
        self.sizes
    }

    /// IP's link MTU for each family, IPv4 then IPv6: the most IP sends to
    /// a destination on the link, its header included.
    #[must_use]
    pub const fn link_mtu(&self) -> (u32, u32) {
        let (v4, v6) = self.ip.host.payload_max;
        (
            v4 + fictionet_layer_ip::HEADER4 as u32,
            v6 + fictionet_layer_ip::HEADER6 as u32,
        )
    }

    /// IP's path MTU to `destination`: the most IP sends there, its header
    /// included, the link's or less when an ICMP Fragmentation Needed or
    /// Packet Too Big lowered the path (RFC 1191 section 3, RFC 8201
    /// section 4; RFC 1122 section 3.4 `GET_MAXSIZES`: `MMS_S` is this less
    /// the IP header).
    #[must_use]
    #[cold]
    #[inline(never)]
    pub fn path_mtu(&self, destination: &fictionet_core::Address) -> u32 {
        match destination {
            fictionet_core::Address::V4(d) => {
                self.ip.host.payload_max4(u32::from_be_bytes(*d))
                    + fictionet_layer_ip::HEADER4 as u32
            }
            fictionet_core::Address::V6(d) => {
                self.ip.host.payload_max6(u128::from_be_bytes(*d))
                    + fictionet_layer_ip::HEADER6 as u32
            }
        }
    }

    /// The current configuration generation stamp (with [`AUX_GEN_BIT`] clear).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "checked once per poll to skip slow socket synchronization"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn config_gen(&self) -> u64 {
        self.config_gen
    }

    /// The packet reassembly timeout in milliseconds.
    #[must_use]
    pub const fn reassembly_timeout_ms(&self) -> u64 {
        self.ip.host.config.reassembly_timeout_ms
    }

    /// Gives IP's ICMP error limit its own entropy source
    /// ([`Ip::set_icmp_source`]).
    pub fn set_icmp_source(&mut self, source: fictionet_core::IcmpSource) {
        self.ip.set_icmp_source(source);
    }

    /// Sets whether the link is a loopback, where alone a datagram from
    /// one of this host's addresses arrives.
    pub const fn set_loopback(&mut self, loopback: bool) {
        self.ip.host.config.loopback = loopback;
    }

    /// Sets the packet reassembly timeout in milliseconds.
    pub const fn set_reassembly_timeout_ms(&mut self, timeout_ms: u64) {
        self.ip.host.config.reassembly_timeout_ms = timeout_ms;
    }

    /// Updates the Ethernet hardware address; returns `false` if the stack's
    /// medium is not Ethernet.
    pub const fn set_ethernet_addr(&mut self, address: [u8; 6]) -> bool {
        let medium = self.link.medium;
        if matches!(medium, LinkMedium::Ethernet) {
            self.link.address = address;
            true
        } else {
            false
        }
    }

    /// Applies IPv4/IPv6 interface addresses and default gateways to the link
    /// and IP layers at the stack's current monotonic clock (`last_now`).
    #[cold]
    #[inline(never)]
    pub fn configure(
        &mut self,
        addrs4: &[Cidr4],
        addrs4_len: usize,
        addrs6: &[Cidr6],
        addrs6_len: usize,
        gateway4: u32,
        gateway6: u128,
    ) {
        let now = self.last_now;
        let (limit4, limit6) = self.ip.host.address_limits();
        let len4 = addrs4_len
            .min(addrs4.len())
            .min(limit4)
            .min(self.link.addresses.as_ref().len());
        let len6 = addrs6_len
            .min(addrs6.len())
            .min(self.link.nd.own_capacity())
            .min(limit6)
            .min(self.addrs6.as_ref().len());
        self.addrs6.as_mut()[..len6].copy_from_slice(&addrs6[..len6]);
        self.addrs6_len = len6;
        self.gateway6 = gateway6;

        let host = &mut self.ip.host;
        host.v4_len = 0;
        let link = &mut self.link;
        while link.addresses_len > 0 {
            let held = link.addresses.as_ref()[0];
            link.address4(fictionet_interface_packets::Address4Request::Withdraw(held));
        }
        link.clear_ipv4_broadcasts();
        let mut i = 0;
        while i < len4 {
            let cidr = addrs4[i];
            if host.add4(cidr) {
                link.address4(fictionet_interface_packets::Address4Request::Install(
                    cidr.address,
                ));
                if cidr.prefix < 31 {
                    link.add_ipv4_broadcast(cidr.address | !fictionet_layer_ip::mask4(cidr.prefix));
                }
            }
            i += 1;
        }

        let mut j = 0;
        while j < len6 {
            link.request(
                now,
                AddressRequest::Install {
                    address: addrs6[j].address,
                    anycast: false,
                    preferred_lifetime: None,
                    valid_lifetime: None,
                },
            );
            j += 1;
        }

        let mut at = 0;
        while at < link.nd.own_len {
            let held = link.nd.own.as_ref()[at].address;
            if contains_addr6(addrs6, len6, held) {
                at += 1;
            } else {
                link.request(now, AddressRequest::Withdraw(held));
            }
        }
        host.config.gateway4 = gateway4;
        self.ip.configured();
        self.configure6();
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
    }

    /// Refreshes `self.link_due` from `min(self.link.due, self.link.arp_due)`.
    #[inline]
    pub(crate) const fn sync_link_due(&mut self) {
        let a = self.link.due;
        let b = self.link.arp_due;
        self.link_due = if a < b { a } else { b };
    }

    /// Gives IP the IPv6 addresses the link reports assigned (RFC 4862
    /// section 5.4) and the default router (RFC 4861 section 6.3.6).
    #[cold]
    #[inline(never)]
    fn configure6(&mut self) {
        let link = &self.link;
        let host = &mut self.ip.host;
        host.v6_len = 0;
        let mut i = 0;
        while i < self.addrs6_len {
            let cidr = self.addrs6.as_ref()[i];
            let assigned = matches!(link.report(cidr.address), Some(AddressReport::Assigned(_)));
            if assigned {
                let _ = host.add6(cidr);
            }
            i += 1;
        }
        host.config.gateway6 = if self.gateway6 != 0 {
            self.gateway6
        } else {
            link.nd.default_router()
        };
        host.last6 = (0, 0, None);
        host.last6_until = u64::MAX;
        if host.icmp.len != 0 {
            host.revalidate_owed6(self.last_now);
        }
        self.generation = link.nd.generation;
        self.sources = self.first_addresses();
        let mtu = self.ip.host.config.mtu;
        self.sizes = (
            mtu.saturating_sub(fictionet_layer_ip::HEADER4),
            mtu.saturating_sub(fictionet_layer_ip::HEADER6),
        );
        let (v4, v6) = self.sources;
        let (s4, s6) = self.sizes;
        let base = config_gen_hash(v4, v6, s4, s6);
        let gw4 = u64::from(self.ip.host.config.gateway4);
        let gw6 = self.ip.host.config.gateway6;
        let extra = rotl64(gw4, 11)
            ^ rotl64(gw6 as u64, 23)
            ^ rotl64((gw6 >> 64) as u64, 41)
            ^ rotl64(self.generation, 7)
            ^ addresses_hash(self.addresses4(), self.addresses6());
        self.config_gen = ((base ^ extra) | 1) & !AUX_GEN_BIT;
    }

    /// Syncs link-layer IPv6 address and router changes to IP; returns
    /// whether anything changed.
    #[allow(
        clippy::inline_always,
        reason = "generation check runs at the end of egress_loop and stays a single compare"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn sync6(&mut self) -> bool {
        if self.link.nd.generation == self.generation {
            return false;
        }
        self.configure6();
        true
    }

    /// Whether a binding acquires the host's IPv4 address, and IP so takes
    /// a unicast UDP datagram for it to an address the host does not hold
    /// (`fictionet_layer_ip::Acquiring`, RFC 2131 section 4.1). Only on a
    /// link that addresses its frames: on a bare IP medium a frame says
    /// nothing of whom it is for, and the acquisition takes broadcasts
    /// alone.
    #[cold]
    #[inline(never)]
    pub const fn set_acquiring4(&mut self, acquiring: bool) {
        self.ip
            .set_acquiring4(acquiring & matches!(self.link.medium, LinkMedium::Ethernet));
    }

    /// Learns that the IPv4 neighbour `address` is at the link address
    /// `link` (RFC 826's merge, as for an ARP packet from it), so a
    /// datagram to it goes there with no ARP request: a DHCP server's reply
    /// to the address it gives a client that cannot answer ARP for it yet
    /// (RFC 2131 section 4.1: "the server unicasts DHCPOFFER and DHCPACK
    /// messages to the client's hardware address and 'yiaddr' address").
    #[cold]
    #[inline(never)]
    pub fn learn_neighbour4(&mut self, address: u32, link: [u8; 6]) {
        let _ = self.link.learn(
            address,
            link,
            self.last_now,
            fictionet_layer_link::Insert::Yes,
        );
    }

    /// Joins an IPv4 multicast group and queues an `IGMPv2` Membership Report.
    #[cold]
    #[inline(never)]
    pub fn join_group4(&mut self, group: u32) -> bool {
        if self.ip.host.join_group4(group) {
            let _ = self.ip.host.emit_igmp_report(group);
            true
        } else {
            false
        }
    }

    /// Joins an IPv6 multicast group and queues an `MLDv2` Report.
    #[cold]
    #[inline(never)]
    pub fn join_group6(&mut self, group: u128) -> bool {
        if self.ip.host.join_group6(group) {
            let _ = self.ip.host.emit_mld_report(group, true);
            true
        } else {
            false
        }
    }

    /// Leaves an IPv4 multicast group and queues an `IGMPv2` Leave Group.
    #[cold]
    #[inline(never)]
    pub fn leave_group4(&mut self, group: u32) -> bool {
        if self.ip.host.leave_group4(group) {
            let _ = self.ip.host.emit_igmp_leave(group);
            true
        } else {
            false
        }
    }

    /// Leaves an IPv6 multicast group and queues an `MLDv2` Leave Report.
    #[cold]
    #[inline(never)]
    pub fn leave_group6(&mut self, group: u128) -> bool {
        if self.ip.host.leave_group6(group) {
            let _ = self.ip.host.emit_mld_report(group, false);
            true
        } else {
            false
        }
    }

    /// Whether `group` is in IP's dynamic IPv4 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn has_group4(&self, group: u32) -> bool {
        self.ip.host.has_group4(group)
    }

    /// Whether `group` is in IP's dynamic IPv6 multicast group table.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn has_group6(&self, group: u128) -> bool {
        self.ip.host.has_group6(group)
    }

    /// The first assigned IPv4 and IPv6 addresses.
    fn first_addresses(&self) -> (u32, u128) {
        let host = &self.ip.host;
        let v4 = if host.v4_len > 0 {
            host.v4.as_ref()[0].address
        } else {
            0
        };
        let v6 = if host.v6_len > 0 {
            host.v6.as_ref()[0].address
        } else {
            0
        };
        (v4, v6)
    }

    /// The IP size response for a UDP query. Both counts include the UDP header.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn udp_max_sizes(
        &self,
        local: fictionet_core::Address,
        remote: fictionet_core::Address,
        tos: u8,
    ) -> (usize, usize) {
        use fictionet_core::Address;

        match remote {
            Address::V4(bytes) => {
                let source = match local {
                    Address::V4(bytes) => u32::from_be_bytes(bytes),
                    Address::V6(_) => 0,
                };
                let (receive, send) = self
                    .ip
                    .max_sizes4(self.last_now, (source, u32::from_be_bytes(bytes), tos));
                (receive as usize, send as usize)
            }
            Address::V6(bytes) => {
                let (receive, send) = self.ip.max_sizes6(u128::from_be_bytes(bytes));
                (receive as usize, send as usize)
            }
        }
    }

    /// Drains pending upward notices from the link layer (RFC 4861/4862
    /// address reports, link parameters, and unreachable next-hop records)
    /// into IP so `link.owed_up_len` never leaves `lower_wake` pinned at `0`.
    #[cold]
    #[inline(never)]
    pub fn drain_link_up(&mut self) {
        let now = self.last_now;
        let mut done = false;
        while !done {
            match self.link.pull(now) {
                Pulled::Up(record) => {
                    self.link_failed |= link_notice_is_unreachable(&record);
                    let is_done = deliver_link_up_notice(&mut self.ip, now, record);
                    debug_assert!(is_done);
                }
                Pulled::Nothing | Pulled::Taken => done = true,
            }
        }
        self.sync_link_due();
    }

    /// Whether a link failure may have unblocked deferred Ethernet datagrams.
    #[must_use]
    pub const fn link_failed(&self) -> bool {
        self.link_failed
    }

    /// Runs bounded maintenance at the current clamped clock (`self.last_now`):
    /// expires timed-out IP reassembly slots, drains link-up timers/notices,
    /// and syncs IPv6 link state.
    #[inline]
    pub fn poll_maintenance_now(&mut self) {
        let now = self.last_now;
        if self.ip.reasm.wake() <= now {
            self.ip.expire(now);
        }
        if (self.link.owed_up_len > 0) | (now >= self.link.due) {
            self.drain_link_up();
        }
        let _ = self.sync6();
    }

    /// Runs bounded maintenance at `raw_now_ms`: clamps the clock, expires
    /// timed-out IP reassembly slots, syncs IPv6 link state, and returns the
    /// clamped millisecond timestamp.
    #[inline]
    pub fn poll_maintenance(&mut self, raw_now_ms: u64) -> u64 {
        let now = self.advance_clock(raw_now_ms);
        self.poll_maintenance_now();
        now
    }

    /// Earliest millisecond deadline at which the lower stack (link or IP) has
    /// scheduled work, or `u64::MAX` for never. An ICMP message that waits on
    /// the link ([`Self::ip_head_waits_on_link`]) is due at the link's
    /// deadline, not at once; IP's own reassembly and route timers still
    /// count.
    #[must_use]
    pub fn lower_wake(&self) -> u64 {
        let a = self.link.wake();
        let mut b = self.ip.wake();
        if (b == 0) && self.ip_head_waits_on_link() {
            let rw = self.ip.reasm.wake();
            let ww = self.ip.host.want_wake;
            b = if ww < rw { ww } else { rw };
        }
        if a < b { a } else { b }
    }

    /// Next millisecond deadline at which the stack or its transports need a
    /// poll, clamped to `max(raw_now_ms, self.last_now)`, or `None` for never.
    #[must_use]
    pub fn next_poll_ms(&self, raw_now_ms: u64, transport_wake: u64) -> Option<u64> {
        let now = self.clamped_now(raw_now_ms);
        let a = self.lower_wake();
        let at = if a < transport_wake {
            a
        } else {
            transport_wake
        };
        if at == u64::MAX {
            None
        } else if at < now {
            Some(now)
        } else {
            Some(at)
        }
    }

    /// Milliseconds until the next poll relative to the clamped clock
    /// `max(raw_now_ms, self.last_now)`, or `None` for never.
    #[must_use]
    pub fn poll_delay_ms(&self, raw_now_ms: u64, transport_wake: u64) -> Option<u64> {
        let now = self.clamped_now(raw_now_ms);
        match self.next_poll_ms(raw_now_ms, transport_wake) {
            Some(at) => Some(at.saturating_sub(now)),
            None => None,
        }
    }
}

/// Upper transport consumer above [`Stack`]'s link and IP layers.
///
/// Implemented by transport dispatchers (such as `fictionet-net`'s
/// `SocketSet` and `DirectSockets`, or a concrete TCP+UDP pair).
pub trait Upper {
    /// Takes one IP-delivered datagram or ICMP error at `now`; returns
    /// `Some(refusal)` if no transport or port accepts it.
    fn arrive<'a>(&mut self, now: u64, above: IpAbove<'a>) -> Option<IpRefusal<'a>>;

    /// Notifies upper transports that a link-layer frame (such as an ARP reply
    /// or Neighbor Advertisement) may have resolved a previously deferred send.
    fn link_resolved(&mut self) {}

    /// What a transport took of the ICMP error last handed to it: the path
    /// a Fragmentation Needed or Packet Too Big about a packet it sent
    /// reports (TCP: quoting a sequence number in SND.UNA up to SND.MAX;
    /// UDP: from one of its sockets), so IP lowers the path MTU (Linux
    /// `tcp_v4_err` before `tcp_v4_mtu_reduced`). Asking clears it. Upper
    /// layers that take no such error answer `None`, and IP learns no path
    /// from them.
    fn too_big_taken(&mut self) -> Option<fictionet_interface_datagrams::TooBig> {
        None
    }
}

/// Whether `record` is an ICMP error for a transport.
const fn is_error(record: &IpAbove<'_>) -> bool {
    matches!(
        record,
        fictionet_interface_datagrams::Up::Upward(
            fictionet_interface_datagrams::Upward::Error { .. }
        )
    )
}

/// Delivers a held IP reassembly datagram to `upper` and releases the slot.
#[cold]
#[inline(never)]
fn deliver_ip_held<U: Upper, A: IpMemory>(ip: &mut Ip<A>, upper: &mut U, now: u64) {
    let refused = match ip.held() {
        Some(record) => match upper.arrive(now, record) {
            Some(why) => Some(ip.held_refused(why)),
            None => None,
        },
        None => None,
    };
    if refused.is_none() {
        error_taken(ip, upper, now);
    }
    ip.release(now, refused);
}

/// `upper` took a record IP handed up: if it was an ICMP error reporting a
/// path that a transport took as about a packet it sent, IP learns that
/// path. Asking clears what the transport said.
#[cold]
#[inline(never)]
fn error_taken<U: Upper, A: IpMemory>(ip: &mut Ip<A>, upper: &mut U, now: u64) {
    if let Some(t) = upper.too_big_taken() {
        ip.path_too_big(now, t);
    }
}

/// Delivers one IP packet from the link layer through `ip` and `upper`.
#[allow(
    clippy::inline_always,
    reason = "keeps IP and transport arrival fused into one pass per frame"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
fn deliver_ip_packet<U: Upper, A: IpMemory>(
    ip: &mut Ip<A>,
    upper: &mut U,
    now: u64,
    packet: fictionet_interface_packets::ToIp<&[u8]>,
) -> Option<fictionet_interface_packets::Taken> {
    match ip.arrive(now, packet) {
        Arrival::Up(handed) => {
            let error = is_error(&handed);
            if let Some(why) = upper.arrive(now, handed) {
                ip.refused(now, why);
            } else if error {
                error_taken(ip, upper, now);
            }
            None
        }
        Arrival::Held => {
            deliver_ip_held(ip, upper, now);
            None
        }
        Arrival::Refused(why) => Some(why),
        Arrival::Done => None,
    }
}

/// Reads any packet held by `link`, delivers it through `ip` and `upper`,
/// and records any refusal before the shared borrow of `link` ends.
fn take_link_held<U: Upper, A: IpMemory, L: LinkMemory>(
    link: &Link<L>,
    ip: &mut Ip<A>,
    upper: &mut U,
    now: u64,
) -> Option<()> {
    match Takes::held(link) {
        Some(packet) => match deliver_ip_packet(ip, upper, now, packet) {
            Some(why) => {
                link.held_refused(why);
                Some(())
            }
            None => None,
        },
        None => None,
    }
}

/// Returns whether `frame` (`frame.len() < MIN_FRAME`) is a complete Ethernet
/// II frame emitted without physical-wire zero-padding by a virtual device
/// (such as Linux `virtio-net`, `veth`, `tap`, or `smoltcp`), verified strictly
/// against its inner protocol length so truncated or runt frames are never
/// padded into synthetic validity.
#[cold]
#[inline(never)]
const fn is_complete_short_eth(frame: &[u8]) -> bool {
    let len = frame.len();
    if (len < fictionet_layer_link::HEADER) | (len >= fictionet_layer_link::MIN_FRAME) {
        return false;
    }
    let outer = ((frame[12] as u16) << 8) | (frame[13] as u16);
    let (etype, start) = if outer == 0x8100 {
        if len < 18 {
            return false;
        }
        (((frame[16] as u16) << 8) | (frame[17] as u16), 18)
    } else {
        (outer, 14)
    };
    if etype == 0x0806 {
        if len < start + 8 {
            return false;
        }
        let hlen = frame[start + 4] as usize;
        let plen = frame[start + 5] as usize;
        (hlen > 0) & (plen > 0) & (len >= start + 8 + 2 * hlen + 2 * plen)
    } else if etype == 0x0800 {
        if len < start + 20 {
            return false;
        }
        let total = (((frame[start + 2] as u16) << 8) | (frame[start + 3] as u16)) as usize;
        (total >= 20) & (len >= start + total)
    } else if etype == 0x86dd {
        if len < start + 40 {
            return false;
        }
        let payload = (((frame[start + 4] as u16) << 8) | (frame[start + 5] as u16)) as usize;
        ((payload > 0) | (frame[start + 6] == 59)) & (len >= start + 40 + payload)
    } else {
        false
    }
}

impl<A: IpMemory, L: LinkMemory> Stack<A, L> {
    /// Delivers a held link-layer frame out-of-line so the common direct RX
    /// path stays small and inlined.
    #[cold]
    #[inline(never)]
    fn deliver_held<U: Upper>(link: &mut Link<L>, ip: &mut Ip<A>, upper: &mut U, now: u64) {
        let refused = take_link_held(link, ip, upper, now);
        link.release(now, refused);
    }

    /// Zero-pads a verified complete short Ethernet II frame from a virtual
    /// device to IEEE 802.3's 60-octet wire minimum before entering `Link`.
    #[cold]
    #[inline(never)]
    fn deliver_short_eth<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let mut padded = [0u8; fictionet_layer_link::MIN_FRAME];
        let mut i = 0;
        while (i < frame.len()) & (i < fictionet_layer_link::MIN_FRAME) {
            padded[i] = frame[i];
            i += 1;
        }
        let now = self.last_now;
        let link = &mut self.link;
        let ip = &mut self.ip;
        match link.arrive_padded_ethernet(now, &padded, frame.len()) {
            Arrival::Up(packet) => {
                if let Some(why) = deliver_ip_packet(ip, upper, now, packet) {
                    link.refused(now, why);
                }
            }
            Arrival::Held => Self::deliver_held(link, ip, upper, now),
            Arrival::Refused(_) => {}
            Arrival::Done => upper.link_resolved(),
        }
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
    }

    /// Delivers one received frame up through link, IP, and `upper` in a
    /// right-associated pass at the stack's current clamped clock (`last_now`).
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll keeps RX fused across link, IP, and transports"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        if frame.len() > self.receive_limit() {
            return;
        }
        if matches!(self.link.medium, LinkMedium::Ethernet) && is_complete_short_eth(frame) {
            self.deliver_short_eth(upper, frame);
            return;
        }
        let now = self.last_now;
        let link = &mut self.link;
        let ip = &mut self.ip;
        match link.arrive(now, Wire { bytes: frame }) {
            Arrival::Up(packet) => {
                if let Some(why) = deliver_ip_packet(ip, upper, now, packet) {
                    link.refused(now, why);
                }
            }
            Arrival::Held => Self::deliver_held(link, ip, upper, now),
            Arrival::Refused(_) => {}
            Arrival::Done => upper.link_resolved(),
        }
        if self.link.owed_up_len > 0 {
            self.drain_link_up();
        }
        self.sync_link_due();
    }

    /// Out-of-line fallback for non-unicast-IPv4 frames (ARP, IPv6, broadcast,
    /// multicast, or short frames).
    #[cold]
    #[inline(never)]
    fn deliver_frame_slow<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        self.deliver_frame(upper, frame);
    }

    /// Delivers one received frame on a bare IP medium, keeping the IPv4 hot
    /// path free of Ethernet and IPv6 framing code.
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll_medium<true> keeps bare-IP RX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame_ip<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        if !frame.is_empty() && frame.len() <= self.receive_limit() {
            let ver = frame[0] >> 4;
            if ver == 4 {
                let packet = fictionet_interface_packets::ToIp::Packet(
                    fictionet_interface_packets::IpInput::Ipv4 {
                        bytes: frame,
                        link: fictionet_interface_packets::LinkCast::Unicast,
                    },
                );
                if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                    self.link.refused(now, why);
                }
            } else if ver == 6 {
                self.deliver_frame_slow(upper, frame);
            }
        }
    }

    /// Delivers one received frame on an Ethernet medium, taking a fast path
    /// for unicast IPv4 frames addressed to this interface and falling back to
    /// [`Self::deliver_frame`] for ARP, IPv6, broadcast, multicast, or short
    /// frames.
    #[allow(
        clippy::inline_always,
        reason = "inlining into poll_medium<false> keeps Ethernet unicast IPv4 RX fused"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn deliver_frame_eth<U: Upper>(&mut self, upper: &mut U, frame: &[u8]) {
        let now = self.last_now;
        let addr = self.link.address;
        if (frame.len() >= fictionet_layer_link::HEADER)
            && (frame.len() <= self.receive_limit())
            && ((frame[12] == 0x08)
                & (frame[13] == 0x00)
                & ((frame[0] & 1) == 0)
                & (frame[0] == addr[0])
                & (frame[1] == addr[1])
                & (frame[2] == addr[2])
                & (frame[3] == addr[3])
                & (frame[4] == addr[4])
                & (frame[5] == addr[5]))
        {
            let packet = fictionet_interface_packets::ToIp::Packet(
                fictionet_interface_packets::IpInput::Ipv4 {
                    bytes: &frame[fictionet_layer_link::HEADER..],
                    link: fictionet_interface_packets::LinkCast::Unicast,
                },
            );
            if let Some(why) = deliver_ip_packet(&mut self.ip, upper, now, packet) {
                self.link.refused(now, why);
            }
        } else {
            self.deliver_frame_slow(upper, frame);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_stack_honors_address_and_route_limits() {
        let limits = IpLimits {
            addresses4: 1,
            addresses6: 1,
            routes4: 1,
            routes6: 0,
            ..IpLimits::new(1500, REASSEMBLY_DATA)
        };
        let mut stack = Stack::new_with_ip_limits(
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
            &limits,
        )
        .unwrap();
        let ipv4 = [
            Cidr4 {
                address: 0x0a00_0001,
                prefix: 24,
            },
            Cidr4 {
                address: 0x0a00_0101,
                prefix: 24,
            },
        ];
        let ipv6 = [
            Cidr6 {
                address: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
                prefix: 64,
            },
            Cidr6 {
                address: 0xfe80_0000_0000_0000_0000_0000_0000_0002,
                prefix: 64,
            },
        ];
        stack.configure(&ipv4, ipv4.len(), &ipv6, ipv6.len(), 0, 0);

        assert_eq!(stack.addresses4(), &ipv4[..1]);
        assert_eq!(stack.addresses6(), &ipv6[..1]);
        assert_eq!(stack.link.nd.owned().len(), 1);
        assert!(stack.ip.host.add_route4(NO_ROUTE4));
        assert!(!stack.ip.host.add_route4(NO_ROUTE4));
        assert!(!stack.ip.host.add_route6(NO_ROUTE6));
        stack.ip.host.clear_routes4();
        assert!(stack.ip.host.add_route4(NO_ROUTE4));
    }

    #[test]
    fn ipv6_sync_preserves_ipv4_redirect() {
        let mut stack = Stack::new(
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
        .unwrap();
        let host = &mut stack.ip.host;
        host.redirect4_set = true;
        host.redirect4_src = 0x0a00_0001;
        host.redirect4_dst = 0x0a00_0101;
        host.redirect4_gw = 0x0a00_0002;
        host.last6 = (1, 2, Some(3));
        host.last6_until = 1000;
        stack.link.nd.generation = stack.generation.wrapping_add(1);

        assert!(stack.sync6());
        assert!(stack.ip.host.redirect4_set);
        assert_eq!(stack.ip.host.redirect4_gw, 0x0a00_0002);
        assert_eq!(stack.ip.host.last6, (0, 0, None));
        assert_eq!(stack.ip.host.last6_until, u64::MAX);

        stack.configure(&[], 0, &[], 0, 0, 0);
        assert!(!stack.ip.host.redirect4_set);
    }

    #[test]
    fn ipv6_sync_removes_an_owed_packet_from_a_withdrawn_source() {
        let source = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
        let ipv4_group = 0xef00_0001;
        let mut stack = Stack::new(
            LinkMedium::Ip,
            [0; 6],
            1500,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([1; 32]),
                dad: fictionet_core::DadSource::new([2; 32]),
            },
            0,
        )
        .unwrap();
        let mut addresses4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        addresses4[0] = Cidr4 {
            address: 0x0a00_0001,
            prefix: 24,
        };
        let mut addresses6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        addresses6[0] = Cidr6 {
            address: source,
            prefix: 64,
        };
        stack.configure(&addresses4, 1, &addresses6, 1, 0, 0);
        assert!(stack.ip.host.holds6(source));

        assert!(
            stack
                .ip
                .host
                .emit_mld_report(0xff02_0000_0000_0000_0000_0000_0000_0003, true)
        );
        assert!(stack.ip.host.emit_igmp_report(ipv4_group));
        stack.link.request(0, AddressRequest::Withdraw(source));

        assert!(stack.sync6());
        assert!(!stack.ip.host.holds6(source));
        assert_eq!(stack.ip.host.icmp.len, 1);
        let remaining = stack.ip.host.icmp.front().unwrap();
        assert_eq!(
            remaining.requested.next_hop,
            fictionet_core::Address::v4(ipv4_group)
        );
    }
}
