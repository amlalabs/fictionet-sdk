//! Values of `LinkEngineSpec`, with bounded ordered runtime lists.

pub use crate::neighbor::Nud;
use crate::ordered::Rows;
use alloc::vec::Vec;

/// An Ethernet address, in wire order.
pub type Mac = [u8; 6];
/// An IPv4 address, in wire order.
pub type Ip4 = [u8; 4];
/// An IPv6 address, in wire order.
pub type Ip6 = [u8; 16];
/// Infinite or finite absolute millisecond expiry (`Expiry`).
pub type Expiry = Option<u128>;
/// RFC 8200 section 3 and RFC 4861 section 4.6 option count bound.
pub const ND_OPTIONS: usize = 8191;
/// `ipv4Mtu` and `Link.Nd.maxEthernetMtu`: "the maximum length of an IP
/// datagram sent over an Ethernet is 1500 octets" (RFC 894), and "The
/// default MTU size for IPv6 packets on an Ethernet is 1500 octets" (RFC
/// 2464 section 2). It is also the client data of a basic frame (IEEE 802.3
/// clause 3.2.7).
pub const ETHERNET_MTU: usize = 1500;

/// RFC 4861 section 4.6.2 semantic lifetime, including infinity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lifetime {
    Seconds(u64),
    Infinity,
}

/// `PrefixInfo`: RFC 4861 section 4.6.2, retaining semantic lifetimes.
#[derive(Clone, Copy, Debug)]
pub struct PrefixInfo {
    pub prefix_length: u64,
    pub on_link: bool,
    pub autonomous: bool,
    pub valid_lifetime: Lifetime,
    pub preferred_lifetime: Lifetime,
    pub prefix_addr: Ip6,
}

/// `Link.Nd.Body`: fixed fields of a semantic ND message (RFC 4861 section 4).
#[derive(Clone, Copy, Debug)]
pub enum NdBody {
    Rs,
    Ra {
        hop: Option<u8>,
        managed: bool,
        other: bool,
        lifetime: u64,
        reachable: Option<u64>,
        retrans: Option<u64>,
    },
    Ns(Ip6),
    Na {
        router: bool,
        solicited: bool,
        override_: bool,
        target: Ip6,
    },
    Redirect {
        target: Ip6,
        destination: Ip6,
    },
}

/// Recognized semantic options (`Link.Nd.Option'`, RFC 4861 section 4.6).
#[derive(Clone, Copy, Debug)]
pub enum NdOption {
    SourceLinkAddr(Mac),
    TargetLinkAddr(Mac),
    PrefixInfo(PrefixInfo),
    Mtu(u32),
}

/// Fixed fields and ordered options, retaining the original received buffer.
#[derive(Clone, Debug)]
pub struct NdMessage<B = Vec<u8>> {
    pub body: NdBody,
    pub options: NdOptions<B>,
}

/// Host messages need at most two link address options. Received options are
/// decoded from their validated frame as they are consumed, without a table.
#[derive(Debug)]
pub enum NdOptions<B> {
    Inline(Rows<NdOption, 2>),
    Received {
        frame: B,
        start: usize,
        end: usize,
        body: NdBody,
        configured_mtu: Option<u16>,
    },
}

impl<B> NdMessage<B> {
    /// A host message without options.
    pub fn new(body: NdBody) -> Self {
        Self {
            body,
            options: NdOptions::Inline(Rows::new()),
        }
    }
}

impl<B> NdOptions<B> {
    /// Append an option to a host message.
    pub fn push(&mut self, option: NdOption) -> Result<(), NdOption> {
        match self {
            Self::Inline(options) => options.push(option),
            Self::Received { .. } => Err(option),
        }
    }

    /// Replace an option in a host message.
    pub fn set(&mut self, index: usize, option: NdOption) -> bool {
        match self {
            Self::Inline(options) => options.set(index, option),
            Self::Received { .. } => false,
        }
    }
}

impl<B: AsRef<[u8]>> NdOptions<B> {
    /// Consume the next recognized option. The cursor starts at zero and
    /// advances in received order, including across ignored wire options.
    pub fn next(&self, cursor: &mut usize) -> Option<NdOption> {
        match self {
            Self::Inline(options) => {
                let at = *cursor;
                *cursor += 1;
                let Some(option) = options.get(at) else {
                    return None;
                };
                Some(*option)
            }
            Self::Received {
                frame,
                start,
                end,
                body,
                configured_mtu,
            } => crate::layer::next_nd_option(
                &frame.as_ref()[*start..*end],
                *body,
                *configured_mtu,
                cursor,
            ),
        }
    }

    /// Number of recognized options, including duplicates.
    pub fn len(&self) -> usize {
        let mut cursor = 0;
        let mut count = 0;
        while self.next(&mut cursor).is_some() {
            count += 1;
        }
        count
    }

    /// Whether the message has no recognized options.
    pub fn is_empty(&self) -> bool {
        let mut cursor = 0;
        self.next(&mut cursor).is_none()
    }

    /// An option by its recognized index. Sequential consumers use a cursor.
    pub fn get(&self, index: usize) -> Option<NdOption> {
        let mut cursor = 0;
        let mut at = 0;
        loop {
            let option = self.next(&mut cursor);
            if at == index || option.is_none() {
                return option;
            }
            at += 1;
        }
    }
}

/// `IpFields` for the default IPv6 layer, without extensions or security.
#[derive(Clone, Copy, Debug)]
pub struct IpFields {
    pub src: Ip6,
    pub dst: Ip6,
    pub hop_limit: u8,
}

/// RFC 826 Ethernet/IPv4 packet after the optional length checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArpPacket {
    pub hrd: u16,
    pub pro: u16,
    pub op: u16,
    pub sha: Mac,
    pub spa: Ip4,
    pub tha: Mac,
    pub tpa: Ip4,
}

/// IP's frame shape: header octets followed by the caller's body buffer.
#[derive(Clone, Debug)]
pub struct Datagram<B> {
    pub head: [u8; 72],
    pub head_len: u8,
    pub body: B,
}

impl<B: AsRef<[u8]>> Datagram<B> {
    /// Number of octets in the datagram.
    pub fn len(&self) -> usize {
        usize::from(self.head_len) + self.body.as_ref().len()
    }
    /// Whether it contains any octets.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Octet at an index, or zero after the end (`Link.byteAt`).
    pub fn byte_at(&self, at: usize) -> u8 {
        let n = usize::from(self.head_len);
        if at < n {
            return self.head[at];
        }
        let body = self.body.as_ref();
        if at - n < body.len() { body[at - n] } else { 0 }
    }
}

/// `Packet4`: source and IP-selected on-link next hop (RFC 1122 section 2.3.2.2).
#[derive(Clone, Debug)]
pub struct Packet4<B> {
    pub source: Ip4,
    pub destination: Ip4,
    pub datagram: Datagram<B>,
}
/// `Content`: IPv6 data or a pending ND control message (RFC 4861 section 7.2.4).
#[derive(Clone, Debug)]
pub enum Content<B> {
    Data(Datagram<B>),
    Nd(NdMessage<B>),
}
/// `Packet6`: IPv6 source, destination, content and optional IP-selected hop.
#[derive(Debug)]
pub struct Packet6<B> {
    pub source: Ip6,
    pub destination: Ip6,
    pub content: Content<B>,
    pub next_hop: Option<Ip6>,
}

/// `Config`: RFC 1122 section 2.3.2.1, RFC 4861 section 6.3.2 and RFC 4862 section 5.1.
#[derive(Debug)]
pub struct Config {
    pub mac: Mac,
    pub ipv4: Vec<Ip4>,
    pub arp_timeout: u64,
    pub arp_aging: crate::ArpAging,
    pub arp_request_interval: u64,
    pub arp_poll_interval: u64,
    pub arp_queue_capacity: u64,
    pub arp_request_hardware: Mac,
    pub interface_id: [u8; 8],
    pub hardware_derived_id: bool,
    pub dup_addr_detect_transmits: u64,
    pub multicast_loopback: bool,
    pub autoconfigure: bool,
    pub default_hop_limit: u8,
    pub queue_capacity: u64,
    pub rs_limit: u64,
    pub router_capacity: u64,
    pub prefix_capacity: u64,
    pub slaac_capacity: u64,
    pub work_capacity: u64,
    pub output_capacity: u64,
    pub manual_mtu: Option<u16>,
    pub idle_retention: u64,
    pub seed: [u8; 32],
}

impl Default for Config {
    fn default() -> Self {
        Self {
            mac: [2, 0, 0, 0, 0, 1],
            ipv4: Vec::new(),
            arp_timeout: 60000,
            arp_aging: crate::ArpAging::Timeout,
            arp_request_interval: 1000,
            arp_poll_interval: 1000,
            arp_queue_capacity: 1,
            arp_request_hardware: [0; 6],
            interface_id: [0, 0, 0, 0xff, 0xfe, 0, 0, 1],
            hardware_derived_id: true,
            dup_addr_detect_transmits: 1,
            multicast_loopback: false,
            autoconfigure: true,
            default_hop_limit: 64,
            queue_capacity: 3,
            rs_limit: 3,
            router_capacity: 16,
            prefix_capacity: 32,
            slaac_capacity: 16,
            work_capacity: 256,
            output_capacity: 65536,
            manual_mtu: None,
            idle_retention: 600000,
            seed: [0; 32],
        }
    }
}

impl Config {
    /// Copies configuration while the caller retains its IPv4 addresses.
    pub(crate) fn without_ipv4(&self) -> Self {
        Self {
            mac: self.mac,
            ipv4: Vec::new(),
            arp_timeout: self.arp_timeout,
            arp_aging: self.arp_aging,
            arp_request_interval: self.arp_request_interval,
            arp_poll_interval: self.arp_poll_interval,
            arp_queue_capacity: self.arp_queue_capacity,
            arp_request_hardware: self.arp_request_hardware,
            interface_id: self.interface_id,
            hardware_derived_id: self.hardware_derived_id,
            dup_addr_detect_transmits: self.dup_addr_detect_transmits,
            multicast_loopback: self.multicast_loopback,
            autoconfigure: self.autoconfigure,
            default_hop_limit: self.default_hop_limit,
            queue_capacity: self.queue_capacity,
            rs_limit: self.rs_limit,
            router_capacity: self.router_capacity,
            prefix_capacity: self.prefix_capacity,
            slaac_capacity: self.slaac_capacity,
            work_capacity: self.work_capacity,
            output_capacity: self.output_capacity,
            manual_mtu: self.manual_mtu,
            idle_retention: self.idle_retention,
            seed: self.seed,
        }
    }

    /// `Config.Valid`: RFC 1122 section 2.3.2.1 and RFC 4861 section 5.3.
    pub fn valid(&self) -> bool {
        let arp_aging = self.arp_aging;
        let manual_mtu = self.manual_mtu;
        let aging = match arp_aging {
            crate::ArpAging::Poll(n) => n > 0,
            _ => true,
        };
        let mtu = match manual_mtu {
            Some(n) => n >= 1280 && n <= 1500,
            None => true,
        };
        self.arp_timeout > 0
            && self.arp_request_interval >= 1000
            && self.arp_poll_interval >= self.arp_request_interval
            && self.arp_queue_capacity > 0
            && aging
            && self.queue_capacity > 0
            && self.rs_limit >= 1
            && self.rs_limit <= 3
            && self.router_capacity >= 2
            && self.prefix_capacity > 0
            && self.slaac_capacity > 0
            && self.work_capacity >= 11
            && self.reserve() <= u128::from(self.output_capacity)
            && mtu
            && self.mac[0].is_multiple_of(2)
            && self.idle_retention > 0
    }
    /// `Config.IdentifierDerived`: an identifier said to be derived from
    /// the hardware address is the RFC 2464 section 4 identifier of `mac`.
    pub fn identifier_derived(&self) -> bool {
        !self.hardware_derived_id || self.interface_id == crate::interface_identifier(self.mac)
    }
    /// `LinkMachine.reserve`: RFC 4861 section 4.6 and RFC 8200 section 3.
    pub fn reserve(&self) -> u128 {
        // Two u64 capacities and the option burst sum to less than 2^66.
        u128::from(self.work_capacity) + 4 * 8191 + u128::from(self.queue_capacity) + 5
    }
}

/// `ArpEntry`: RFC 1122 section 2.3.2.1 cached translation and validation polls.
#[derive(Clone, Debug)]
pub struct ArpEntry {
    pub spa: Ip4,
    pub sha: Mac,
    pub expires: u128,
    pub polls: u64,
}
/// `Neighbor`: RFC 4861 section 5.1 shared cache row and its retained packets.
#[derive(Debug)]
pub struct Neighbor<B, const Q: usize> {
    pub address: Ip6,
    pub mac: Option<Mac>,
    pub is_router: bool,
    pub nud: Nud,
    pub due: u128,
    pub probes: u8,
    pub source: Ip6,
    pub queue: Rows<Packet6<B>, Q>,
    pub last_used: Option<u128>,
    pub confirmed_at: u128,
}
impl<B, const Q: usize> Neighbor<B, Q> {
    /// The default INCOMPLETE row (`Neighbor`, RFC 4861 section 5.1).
    pub fn new(address: Ip6, source: Ip6, now: u64) -> Self {
        Self {
            address,
            source,
            mac: None,
            is_router: false,
            nud: Nud::Incomplete,
            due: u128::from(now),
            probes: 0,
            queue: Rows::new(),
            last_used: None,
            confirmed_at: 0,
        }
    }
}
/// `Prefix`: RFC 4861 section 5.1 on-link prefix expiry.
#[derive(Clone, Copy, Debug)]
pub struct Prefix {
    pub address: Ip6,
    pub length: u64,
    pub expires: Expiry,
}
/// `Router`: RFC 4861 sections 5.1 and 6.3.4.
#[derive(Clone, Copy, Debug)]
pub struct Router {
    pub address: Ip6,
    pub expires: u128,
}
/// `Destination`: RFC 4861 sections 5.1 and 8.3.
#[derive(Clone, Copy, Debug)]
pub struct Destination {
    pub address: Ip6,
    pub next_hop: Ip6,
    pub last_used: u128,
}
/// `AddressStatus`: RFC 4862 sections 2 and 5.4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressStatus {
    Tentative,
    Preferred,
    Deprecated,
}
/// `LocalAddress`: RFC 4862 sections 5.4 and 5.5.3.
#[derive(Clone, Copy, Debug)]
pub struct LocalAddress {
    pub address: Ip6,
    pub status: AddressStatus,
    pub anycast: bool,
    pub autoconfigured: bool,
    pub hardware_derived: bool,
    pub prefix_length: u64,
    pub valid_until: Expiry,
    pub preferred_until: Expiry,
    pub dad_sent: u64,
    pub dad_received: u64,
    pub dad_due: u128,
    pub joined: bool,
}
impl LocalAddress {
    /// The tentative address with infinite lifetimes (`LocalAddress`).
    pub const fn new(address: Ip6) -> Self {
        Self {
            address,
            status: AddressStatus::Tentative,
            anycast: false,
            autoconfigured: false,
            hardware_derived: false,
            prefix_length: 128,
            valid_until: None,
            preferred_until: None,
            dad_sent: 0,
            dad_received: 0,
            dad_due: 0,
            joined: false,
        }
    }
}
/// `Delayed`: RFC 4861 section 7.2.7 anycast response.
#[derive(Clone, Debug)]
pub struct Delayed<B> {
    pub due: u128,
    pub packet: Packet6<B>,
}
/// `Announcement`: RFC 4861 section 7.2.6 bounded unsolicited series.
#[derive(Clone, Copy, Debug)]
pub struct Announcement {
    pub target: Ip6,
    pub override_: bool,
    pub sent: u8,
    pub limit: u8,
    pub due: u128,
}

/// `Output`: ordered requests of RFC 826, RFC 4861 and RFC 4862.
#[derive(Clone, Debug)]
pub enum Output<B> {
    Arp(Mac, ArpPacket),
    Ipv4(Mac, Packet4<B>),
    Ipv6(Mac, Packet6<B>),
    AddressUnreachable(Packet6<B>, u8),
    Unresolved4(Packet4<B>),
    NoRoute(Packet6<B>),
    InvalidSource(Packet6<B>),
    PacketTooLarge(bool, usize, usize),
    Listen(Ip6),
    Join(Ip6),
    Leave(Ip6),
    Assigned(Ip6),
    Preferred(Ip6),
    Deprecated(Ip6),
    Invalidated(Ip6),
    Duplicate(Ip6),
    Ipv6Disabled,
    Parameters(u8, u16, u128, u128),
    ConfigurationFlags(bool, bool),
    NoRouters,
    Busy,
    Blocked,
    Full,
}
impl<B> Output<B> {
    /// `Interface.Output.onWire`: RFC 826, RFC 894 and RFC 2464 section 3.
    pub const fn on_wire(&self) -> bool {
        matches!(self, Self::Arp(..) | Self::Ipv4(..) | Self::Ipv6(..))
    }
    /// `Output.isNd`: RFC 4861 pending control cancellation.
    pub const fn is_nd(&self) -> bool {
        match self {
            Self::Ipv6(_, p) => {
                let content = &p.content;
                matches!(content, Content::Nd(_))
            }
            _ => false,
        }
    }
    /// `Output.controlUsesAddress`: RFC 4862 sections 5.4 and 5.5.4.
    pub fn control_uses_address(&self, address: Ip6) -> bool {
        if let Self::Ipv6(_, p) = self
            && let Content::Nd(m) = &p.content
        {
            if p.source == address {
                return true;
            }
            let body = m.body;
            if let NdBody::Ns(target) = body {
                return p.source == unspecified() && target == address;
            }
        }
        false
    }
    /// `Output.obsoleteOnAssignment`: RFC 4861 section 4.1 and RFC 4862 section 5.4.
    pub fn obsolete_on_assignment(&self, address: Ip6) -> bool {
        if let Self::Ipv6(_, p) = self
            && let Content::Nd(m) = &p.content
        {
            let body = m.body;
            return p.source == unspecified()
                && match body {
                    NdBody::Ns(t) => t == address,
                    NdBody::Rs => true,
                    _ => false,
                };
        }
        false
    }
}

/// `Action`: RFC 4861 sections 5 through 8 external requests.
#[derive(Clone, Debug)]
pub enum Action<B> {
    Tick,
    Send4(Packet4<B>),
    Arp(ArpPacket),
    Send6(Packet6<B>),
    Nd(IpFields, NdMessage<B>, bool),
    Install(LocalAddress),
    Withdraw(Ip6),
    Progress(Ip6),
    LinkFailure(Ip6),
    CollectNeighbor(Ip6),
    CollectDestination(Ip6),
    ArpFailure(Ip4),
    Reinitialize,
    LinkAddressChanged(Mac),
    Drain,
}
impl<B> Action<B> {
    /// `Action.trusted`: RFC 826 reception and RFC 4861 sections 6 and 7.
    pub const fn trusted(&self) -> bool {
        !matches!(self, Self::Arp(_) | Self::Nd(..) | Self::Tick)
    }
}

/// `unspecified`: RFC 4861 sections 4.1 and 4.3.
pub const fn unspecified() -> Ip6 {
    [0; 16]
}
/// RFC 4861 section 7.2.1 all-nodes group.
pub const fn all_nodes() -> Ip6 {
    fictionet_proto_link::ndp::ALL_NODES.to_be_bytes()
}
/// RFC 4861 section 6.3.7 all-routers group.
pub const fn all_routers() -> Ip6 {
    fictionet_proto_link::ndp::ALL_ROUTERS.to_be_bytes()
}
/// RFC 4291 section 2.7 multicast recognition.
pub const fn is_multicast(a: Ip6) -> bool {
    a[0] == 255
}
/// RFC 4291 section 2.5.6 link-local scope.
pub const fn is_link_local(a: Ip6) -> bool {
    a[0] == 254 && a[1] & 192 == 128
}
/// RFC 2464 section 7 IPv6 multicast mapping.
pub const fn multicast_mac(a: Ip6) -> Mac {
    [0x33, 0x33, a[12], a[13], a[14], a[15]]
}
/// `maskPrefix`: RFC 4861 section 4.6.2 prefix bits.
pub fn mask_prefix(mut a: Ip6, len: u64) -> Ip6 {
    let mut i = 0;
    while i < 16 {
        let first = (i * 8) as u64;
        if len <= first {
            a[i] = 0;
        } else if len < first + 8 {
            a[i] &= 255u8 << (8 - (len - first));
        }
        i += 1;
    }
    a
}
/// `matchesPrefix`: RFC 4861 section 5.2.
pub fn matches_prefix(a: Ip6, p: Ip6, len: u64) -> bool {
    mask_prefix(a, len) == mask_prefix(p, len)
}
/// `expiration`: RFC 4861 sections 4.6.2 and 6.3.5.
pub fn expiration(now: u64, lifetime: Lifetime) -> Expiry {
    match lifetime {
        Lifetime::Infinity => None,
        Lifetime::Seconds(n) => {
            // now + 1000 * seconds < 2^75 for u64 clocks and semantic lifetimes.
            Some(u128::from(now) + 1000 * u128::from(n))
        }
    }
}
/// `alive`: RFC 4861 section 6.3.5, with the deadline included in expiry.
pub fn alive(now: u64, expiry: Expiry) -> bool {
    match expiry {
        None => true,
        Some(t) => u128::from(now) < t,
    }
}
/// `remaining`: RFC 4862 section 5.5.3, saturating natural subtraction.
pub fn remaining(now: u64, expiry: Expiry) -> Option<u128> {
    match expiry {
        None => None,
        Some(t) => Some(t.saturating_sub(u128::from(now))),
    }
}
/// `lifetimeLe`: RFC 4862 section 5.5.3, infinity greater than finite.
pub const fn lifetime_le(a: Lifetime, b: Lifetime) -> bool {
    match (a, b) {
        (_, Lifetime::Infinity) => true,
        (Lifetime::Infinity, _) => false,
        (Lifetime::Seconds(x), Lifetime::Seconds(y)) => x <= y,
    }
}

/// Euclidean greatest common divisor for the router cursor modulus.
pub const fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let next = a % b;
        a = b;
        b = next;
    }
    a
}
/// `routerCursor` modulus. Each length at most R divides this LCM, hence
/// reducing after every increment preserves every `cursor % length` read.
pub const fn router_modulus(r: usize) -> Option<u128> {
    let mut n = 1;
    let mut m = 1u128;
    while n <= r {
        let factor = n as u128 / gcd(m, n as u128);
        match m.checked_mul(factor) {
            Some(next) => m = next,
            None => return None,
        }
        n += 1;
    }
    Some(m)
}

/// Scalar representation of `routerCursor % lcm(1, ..., R)`.
/// Every observed router count divides the modulus, preserving its remainder.
#[derive(Clone, Debug)]
pub struct RouterCursor<const R: usize> {
    value: u64,
}

impl<const R: usize> RouterCursor<R> {
    /// Whether the modulus fits the scalar representation.
    pub const fn fits() -> bool {
        match router_modulus(R) {
            Some(modulus) => modulus <= u64::MAX as u128,
            None => false,
        }
    }

    /// The initial cursor, zero, for a representable router capacity.
    pub const fn new() -> Self {
        assert!(Self::fits(), "router cursor modulus must fit u64");
        Self { value: 0 }
    }

    /// The exact remainder for a positive router count no larger than R.
    pub const fn remainder(&self, len: usize) -> usize {
        assert!(len > 0 && len <= R);
        (self.value % len as u64) as usize
    }

    /// Increment once and reduce by the LCM, without an action-count bound.
    pub fn advance(&mut self) {
        let modulus = match router_modulus(R) {
            Some(modulus) => modulus as u64,
            None => panic!("router cursor modulus must fit u64"),
        };
        if self.value == modulus - 1 {
            self.value = 0;
        } else {
            self.value += 1;
        }
    }
}

impl<const R: usize> Default for RouterCursor<R> {
    fn default() -> Self {
        Self::new()
    }
}

/// Written out: the derived `Clone` uses `Option::clone`, an axiom in
/// Aeneas's library.
impl<B: Clone> Clone for Packet6<B> {
    fn clone(&self) -> Self {
        Self {
            source: self.source,
            destination: self.destination,
            content: self.content.clone(),
            next_hop: self.next_hop,
        }
    }
}

/// Written out: the derived `Clone` uses `Option::clone`.
impl Clone for Config {
    fn clone(&self) -> Self {
        let mut copy = self.without_ipv4();
        copy.ipv4 = self.ipv4.clone();
        copy
    }
}

/// Written out: the derived `Clone` uses `Option::clone`.
impl<B: Clone, const Q: usize> Clone for Neighbor<B, Q> {
    fn clone(&self) -> Self {
        Self {
            address: self.address,
            mac: self.mac,
            is_router: self.is_router,
            nud: self.nud,
            due: self.due,
            probes: self.probes,
            source: self.source,
            queue: self.queue.clone(),
            last_used: self.last_used,
            confirmed_at: self.confirmed_at,
        }
    }
}

/// Written out: the derived `Clone` uses `Option::clone`.
impl<B: Clone> Clone for NdOptions<B> {
    fn clone(&self) -> Self {
        match self {
            Self::Inline(options) => Self::Inline(options.clone()),
            Self::Received {
                frame,
                start,
                end,
                body,
                configured_mtu,
            } => Self::Received {
                frame: frame.clone(),
                start: *start,
                end: *end,
                body: *body,
                configured_mtu: *configured_mtu,
            },
        }
    }
}
