//! What the caller chooses for one interface: its address, its timers and
//! the limits on its tables (RFC 1122 2.3.2.1, RFC 4861 6.3.2 and 10, RFC
//! 4862 5.1).

/// An Ethernet address, six octets in the order they are sent.
pub type Mac = [u8; 6];

/// How the ARP cache flushes out-of-date entries.
///
/// RFC 1122 2.3.2.1 lists the mechanisms: "(1) Timeout -- Periodically time out cache entries,
/// even if they are in use", "(3) Unicast Poll -- Actively poll the remote
/// host by periodically sending a point-to-point ARP Request to it, and
/// delete the entry if no ARP Reply is received from N successive polls",
/// "(4) Higher-layer Advice -- Provide a call from the Internet layer to the
/// link layer to indicate a delivery problem". Advice is always taken; the
/// first two are chosen here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArpAging {
    /// An entry is deleted when its timeout passes.
    Timeout,
    /// When its timeout passes, an entry is polled with unicast requests,
    /// this many, `arp_poll_interval_ms` apart, and deleted when none is
    /// answered.
    Poll(u8),
    /// Entries are deleted only on IP's advice, or when idle.
    Advice,
}

/// Where the interface identifier comes from (RFC 4862 5.4.5: a duplicate
/// of a link-local address formed from a hardware-derived identifier
/// disables IP on the interface).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Identifier {
    /// The RFC 2464 section 4 identifier of `mac`.
    Hardware,
    /// Any other identifier.
    Other,
}

/// Whether the interface hears its own multicast transmissions (RFC 4862
/// 5.4.3: a node that receives its own DAD solicitation looped back must
/// not take it for another node's).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Loopback {
    /// Multicast sent comes back.
    On,
    /// It does not.
    Off,
}

/// Whether the host forms addresses from Router Advertisement prefixes
/// (RFC 4862 5.5: "autoconfiguration ... enabled by default").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Autoconfigure {
    /// It does.
    On,
    /// It does not.
    Off,
}

/// The configuration of one interface.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// The station's Ethernet address. An individual address: its group
    /// bit is clear (IEEE 802.3 clause 3.2.3).
    pub mac: Mac,
    /// RFC 1122 2.3.2.1's "configurable" timeout of an ARP entry.
    pub arp_timeout_ms: u64,
    /// How ARP entries go out of date.
    pub arp_aging: ArpAging,
    /// The least time between two ARP requests for one address. RFC 1122
    /// 2.3.2.1: "The recommended maximum rate is 1 per second per
    /// destination", so at least 1000.
    pub arp_request_interval_ms: u64,
    /// The time between two polls of one entry, at least the request
    /// interval.
    pub arp_poll_interval_ms: u64,
    /// The target hardware field of an ARP request (RFC 826 leaves it to
    /// the sender; zero is usual).
    pub arp_request_hardware: Mac,
    /// The packets kept for one address being resolved, at least one: RFC
    /// 1122 2.3.2.2 "at least one (the latest)", RFC 4861 7.2.2 "a small
    /// queue of packets".
    pub queue_packets_max: u16,
    /// The interface identifier (RFC 4862 5.3; RFC 2464 section 4).
    pub interface_id: [u8; 8],
    /// Where `interface_id` came from.
    pub identifier: Identifier,
    /// `DupAddrDetectTransmits` (RFC 4862 5.1); zero turns DAD off.
    pub dad_transmits: u8,
    /// Whether multicast sent loops back.
    pub loopback: Loopback,
    /// Whether to form addresses from prefixes.
    pub autoconfigure: Autoconfigure,
    /// `CurHopLimit` until a Router Advertisement sets it (RFC 4861 6.3.2).
    pub hop_limit: u8,
    /// `MAX_RTR_SOLICITATIONS` sent at most, 1 to 3 (RFC 4861 6.3.7, 10).
    pub router_solicitations_max: u8,
    /// The Default Router List's size, at least two (RFC 4861 6.3.4: "MUST
    /// retain at least two router addresses").
    pub routers_max: u16,
    /// The Prefix List's size, at least one.
    pub prefixes_max: u16,
    /// Addresses formed from prefixes, at least one.
    pub autoconfigured_max: u16,
    /// A link MTU set by hand: 1280 to 1500 (RFC 8200 5; RFC 2464 2).
    pub mtu_max: Option<u16>,
    /// How long a cache entry is kept unused before it is collected (RFC
    /// 4861 5.3: "entries that have not been used in some time").
    pub idle_retention_ms: u64,
    /// The seed of the interface's random choices.
    pub seed: [u8; 32],
}

impl Default for Config {
    fn default() -> Self {
        Self {
            mac: [2, 0, 0, 0, 0, 1],
            arp_timeout_ms: 60_000,
            arp_aging: ArpAging::Timeout,
            arp_request_interval_ms: 1000,
            arp_poll_interval_ms: 1000,
            arp_request_hardware: [0; 6],
            queue_packets_max: 3,
            interface_id: crate::interface_identifier([2, 0, 0, 0, 0, 1]),
            identifier: Identifier::Hardware,
            dad_transmits: 1,
            loopback: Loopback::Off,
            autoconfigure: Autoconfigure::On,
            hop_limit: 64,
            router_solicitations_max: 3,
            routers_max: 16,
            prefixes_max: 32,
            autoconfigured_max: 16,
            mtu_max: None,
            idle_retention_ms: 600_000,
            seed: [0; 32],
        }
    }
}

impl Config {
    /// Whether the configuration can be run: the limits above hold.
    #[must_use]
    pub const fn valid(&self) -> bool {
        let mtu = match self.mtu_max {
            Some(n) => n >= 1280 && n <= 1500,
            None => true,
        };
        let aging = match self.arp_aging {
            ArpAging::Poll(n) => n > 0,
            ArpAging::Timeout | ArpAging::Advice => true,
        };
        let identifier = match self.identifier {
            Identifier::Hardware => {
                let derived = crate::interface_identifier(self.mac);
                let mut same = true;
                let mut at = 0;
                while at < 8 {
                    same = same && derived[at] == self.interface_id[at];
                    at += 1;
                }
                same
            }
            Identifier::Other => true,
        };
        mtu && aging
            && identifier
            && self.mac[0] & 1 == 0
            && self.arp_timeout_ms > 0
            && self.arp_request_interval_ms >= 1000
            && self.arp_poll_interval_ms >= self.arp_request_interval_ms
            && self.queue_packets_max > 0
            && self.router_solicitations_max >= 1
            && self.router_solicitations_max <= 3
            && self.routers_max >= 2
            && self.prefixes_max > 0
            && self.autoconfigured_max > 0
            && self.idle_retention_ms > 0
    }

    /// The link MTU before a Router Advertisement lowers it (RFC 2464 2).
    #[must_use]
    pub const fn mtu(&self) -> u16 {
        match self.mtu_max {
            Some(n) => n,
            None => 1500,
        }
    }
}
