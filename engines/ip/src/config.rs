//! The host's configuration (`IpSpec.Config`) and its validity check
//! (`IpSpec.Config.Valid`).

/// How many addresses of one kind a configuration lists.
pub const ADDRESSES: usize = 8;

/// A host IPv4 address with its address mask (RFC 1122 3.2.1.3, 3.3.1.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Local4 {
    pub address: u32,
    pub mask: u32,
}

/// An on-link IPv6 prefix found by Neighbor Discovery (RFC 4861 5.2, 6.3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix6 {
    pub prefix: u128,
    /// Leading bits that must match, at most 128.
    pub bits: u8,
}

/// The first `len` of `items` are listed, in order; at most `ADDRESSES`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct List<T> {
    pub items: [T; ADDRESSES],
    pub len: usize,
}

impl<T: Copy> List<T> {
    /// How many items are listed.
    pub fn count(&self) -> usize {
        if self.len < ADDRESSES {
            self.len
        } else {
            ADDRESSES
        }
    }
}

impl List<u32> {
    pub const EMPTY: Self = Self {
        items: [0; ADDRESSES],
        len: 0,
    };

    pub fn has(&self, a: u32) -> bool {
        let n = self.count();
        let mut i = 0;
        while i < n {
            if self.items[i] == a {
                return true;
            }
            i += 1;
        }
        false
    }
}

impl List<u128> {
    pub const EMPTY: Self = Self {
        items: [0; ADDRESSES],
        len: 0,
    };

    pub fn has(&self, a: u128) -> bool {
        let n = self.count();
        let mut i = 0;
        while i < n {
            if self.items[i] == a {
                return true;
            }
            i += 1;
        }
        false
    }
}

impl List<Local4> {
    pub const EMPTY: Self = Self {
        items: [Local4 {
            address: 0,
            mask: 0,
        }; ADDRESSES],
        len: 0,
    };
}

impl List<Prefix6> {
    pub const EMPTY: Self = Self {
        items: [Prefix6 { prefix: 0, bits: 0 }; ADDRESSES],
        len: 0,
    };
}

/// 256 flags, one per protocol number or option type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Set256 {
    pub words: [u64; 4],
}

impl Set256 {
    pub const EMPTY: Self = Self { words: [0; 4] };

    pub fn has(&self, value: u8) -> bool {
        let word = self.words[(value >> 6) as usize];
        (word >> (value & 63)) & 1 == 1
    }

    pub fn with(self, value: u8) -> Self {
        let mut words = self.words;
        words[(value >> 6) as usize] |= 1u64 << (value & 63);
        Self { words }
    }
}

/// The host's addresses, services and limits.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub local4: List<Local4>,
    /// Directed and subnet broadcast addresses of the connected networks.
    pub broadcast4: List<u32>,
    pub groups4: List<u32>,
    pub own6: List<u128>,
    pub anycast6: List<u128>,
    /// Joined IPv6 groups besides all-nodes and the solicited-node groups of
    /// the host's own addresses, which every host joins (RFC 4291 2.8).
    pub groups6: List<u128>,
    pub on_link6: List<Prefix6>,
    /// Default gateways in preference order (RFC 1122 3.3.1.2, 3.3.1.6).
    pub gateways4: List<u32>,
    pub gateways6: List<u128>,
    /// Transport protocols above IPv4 besides ICMP.
    pub upper4: Set256,
    /// Upper-layer protocols above IPv6 besides ICMPv6.
    pub upper6: Set256,
    /// IPv6 option types recognised besides Pad1 and PadN (RFC 8200 4.2).
    pub known_option6: Set256,
    pub mtu4: u32,
    pub mtu6: u32,
    pub emtu4: u32,
    pub emtu6: u32,
    /// The IPv4 reassembly timeout in milliseconds, from 60000 to 120000
    /// (RFC 1122 3.3.2).
    pub timeout4: u32,
    /// How many datagrams may be in reassembly at once; the engine holds
    /// at most its own capacity.
    pub slots: u32,
    /// The maximum datagram lifetime in milliseconds beyond one minute: the
    /// MDL is `60000 + mdl_beyond_minute` (RFC 6864 1, 4.3).
    pub mdl_beyond_minute: u32,
    pub default_ttl: u8,
    pub default_hop_limit: u8,
    /// RFC 4443 2.4(f) token bucket: errors per second and whole errors.
    pub error_rate: u32,
    pub error_burst: u32,
    pub probe_interval: u32,
    pub unreachable6: bool,
    pub discover4: bool,
    pub discover6: bool,
    /// Path MTU aging in milliseconds; none is never.
    pub pmtu_age: Option<u32>,
    /// Engine storage budget, counting retained records and octets.
    pub state_budget: u64,
    /// The seed of the stream the engine draws the Identification of each
    /// non-atomic IPv4 datagram from, so that it is unpredictable (RFC 7739
    /// 5; RFC 6864 4.3 asks only that it not repeat). The stack draws it
    /// from its own entropy source, a fresh seed for each engine.
    pub id_seed: [u8; 32],
}

impl Config {
    /// The MDL in milliseconds.
    pub fn mdl(&self) -> u64 {
        60000 + self.mdl_beyond_minute as u64
    }

    /// How long a sent packet is kept for Path MTU reports: two MDLs.
    pub fn sent_life(&self) -> u64 {
        2 * self.mdl()
    }
}

/// The loopback address ::1.
pub(crate) const LOOPBACK6: u128 = 1;

/// Whether a listed IPv4 address is one a host may own (`Config.Valid.local4`):
/// not {0, ..}, not loopback, below the multicast range, and not a listed
/// broadcast address.
fn local4_valid(broadcast4: &List<u32>, address: u32) -> bool {
    let first = address >> 24;
    if first == 0 {
        return false;
    }
    if first == 127 {
        return false;
    }
    if first >= 224 {
        return false;
    }
    !broadcast4.has(address)
}

fn locals4_valid(host: &Config) -> bool {
    let n = host.local4.count();
    let mut i = 0;
    while i < n {
        if !local4_valid(&host.broadcast4, host.local4.items[i].address) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether every listed own IPv6 address is a unicast address (`Config.Valid.own6`).
fn own6_valid(host: &Config) -> bool {
    let n = host.own6.count();
    let mut i = 0;
    while i < n {
        let a = host.own6.items[i];
        if a >> 120 == 0xff {
            return false;
        }
        if a == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// An own IPv6 address that is not multicast, anycast, unspecified or loopback.
pub(crate) fn usable_source6(anycast6: &List<u128>, a: u128) -> bool {
    if a >> 120 == 0xff {
        return false;
    }
    if a == 0 {
        return false;
    }
    if a == LOOPBACK6 {
        return false;
    }
    !anycast6.has(a)
}

/// The first own IPv6 address that can be a source (`Config.Valid.source6`).
pub(crate) fn first_source6(host: &Config) -> Option<u128> {
    let n = host.own6.count();
    let mut i = 0;
    while i < n {
        let a = host.own6.items[i];
        if usable_source6(&host.anycast6, a) {
            return Some(a);
        }
        i += 1;
    }
    None
}

/// RFC 1191 6.3: an aging interval, when there is one, is at least five
/// minutes.
fn age_valid(age: Option<u32>) -> bool {
    match age {
        Some(age) => age >= 300000,
        None => true,
    }
}

/// The table checks of `IpSpec.Config.Valid` (`rows`, `fragments`, `recent`,
/// `routes`, `paths`, `history`): every queue has a row (RFC 1122 3.2.2.3),
/// the fragment table has one (RFC 1122 3.2.1.4), and so do the tables of
/// `history` rows: recent Identifications (RFC 6864 4.3), routes and failed
/// gateways (RFC 1122 3.3.1.2, 3.3.1.4), paths and the sent history (RFC
/// 1191 3, RFC 8201 4).
fn tables_valid(rows: usize, fragments: usize, history: usize) -> bool {
    (rows != 0) & (fragments >= MIN_FRAGMENT_ROWS) & (history != 0)
}

/// RFC 1122 3.3.2: the reassembly timeout "SHOULD be a fixed value", and
/// "It is recommended that the value lie between 60 seconds and 120
/// seconds" (`IpSpec.Config.Valid.timeout4`). In milliseconds.
pub const MIN_TIMEOUT4: u32 = 60000;

/// The upper end of the RFC 1122 3.3.2 range, in milliseconds.
pub const MAX_TIMEOUT4: u32 = 120000;

/// RFC 791 3.2 and RFC 1122 3.3.2: every host reassembles a 576-octet
/// datagram; its 556 octets after a 20-octet header can come in 8-octet
/// fragments, ceil(556 / 8) of them (`IpSpec.Config.Valid.fragments`).
pub const MIN_FRAGMENT_ROWS: usize = 70;

/// RFC 791 3.2 and RFC 1122 3.3.2: the state budget holds one 576-octet
/// datagram from its first fragment to its delivery, which is kept twice
/// (handed up and outstanding): 2 * (1 + 4 + 4 + 4 + 576 + 576), for the
/// row, the two addresses, the specific destination, header and payload,
/// and the invoking datagram (`IpSpec.datagramBudget`).
pub const MIN_STATE_BUDGET: u64 = 2330;

/// `IpSpec.Config.Valid` for the configuration this value describes, with
/// `capacity` reassemblies at most (the engine holds `min(slots, capacity)`),
/// queues of `rows` rows, `fragments` fragment rows and `history` rows in
/// each of the history tables. Every check is made, and they are joined with
/// `&`: one test with no early return.
pub fn valid(
    host: &Config,
    capacity: usize,
    rows: usize,
    fragments: usize,
    history: usize,
) -> bool {
    let sizes = (host.mtu4 >= 68)
        & (host.mtu6 >= 1280)
        & (host.emtu4 >= 576)
        & (host.emtu4 >= host.mtu4)
        & (host.emtu6 >= 1500)
        & (host.emtu6 >= host.mtu6);
    let times = (host.timeout4 >= MIN_TIMEOUT4)
        & (host.timeout4 <= MAX_TIMEOUT4)
        & (host.slots != 0)
        & (capacity != 0)
        & (host.timeout4 as u64 <= host.mdl())
        & (host.default_ttl != 0)
        & (host.error_rate != 0)
        & (host.error_burst != 0)
        & (host.probe_interval >= 60000)
        & (host.state_budget >= MIN_STATE_BUDGET);
    let age = age_valid(host.pmtu_age);
    let locals = locals4_valid(host);
    let owns = own6_valid(host);
    let source = first_source6(host).is_some();
    let tables = tables_valid(rows, fragments, history);
    sizes & times & age & locals & owns & source & tables
}
