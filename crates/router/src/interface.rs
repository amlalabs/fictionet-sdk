//! A port: its link and its addresses.

use core::fmt;

use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_core::{Address, Cidr, DadSource, NdSource};
use fictionet_interface_packets::{
    Address4Request, AddressRequest, LinkCall, ToIp, UnreachableReason,
};
use fictionet_layer_ip::{
    Cidr4, Cidr6, GivenAddrs, IFACE_MAX_ADDR_COUNT, Limit, mask4, select_source4, select_source6,
};
use fictionet_layer_link::{Arenas, Config, Link, Medium, RouterLink, Sources};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, Medium as DeviceMedium};

use crate::kinds::{anycast_of, is_broadcast_of, is_link_local, is_v4, may_hold, same};
use crate::message::Neighbor;
use crate::places;
use crate::{Counts, Error, Origin};

/// Two random values that a [`Port`] needs, so that others can't guess when it sends and
/// what it puts in some messages.
///
/// Draw 32 bytes for each from a secure random source, new at every start:
///
/// ```
/// use fictionet_router::LinkSecrets;
///
/// fn secrets() -> Result<LinkSecrets, getrandom::Error> {
///     let random = || {
///         let mut bytes = [0; 32];
///         getrandom::fill(&mut bytes).map(|()| bytes)
///     };
///     Ok(LinkSecrets {
///         neighbor_times: random()?,
///         duplicate_address_nonces: random()?,
///     })
/// }
/// # secrets()?;
/// # Ok::<(), getrandom::Error>(())
/// ```
///
/// Never use the same value for two fields or two ports.
pub struct LinkSecrets {
    /// Picks the random waits of IPv6 neighbor discovery (RFC 4861).
    pub neighbor_times: [u8; 32],
    /// Makes the marks by which the port knows its own test for an IPv6 address already in use
    /// (RFC 7527).
    pub duplicate_address_nonces: [u8; 32],
}

impl LinkSecrets {
    const fn into_sources(self) -> Sources {
        Sources {
            nd: NdSource::new(self.neighbor_times),
            dad: DadSource::new(self.duplicate_address_nonces),
        }
    }
}

/// Shows none of the octets.
impl fmt::Debug for LinkSecrets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LinkSecrets").finish_non_exhaustive()
    }
}

/// A place for one network on a [`Router`](crate::Router): a device, and the router's addresses there.
///
/// All ports of a router have devices of one type. If yours are of different types, make an
/// enum of them and implement [`Device`] for it, as the example
/// [without a heap](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/router/examples/src/no_heap.rs)
/// does.
pub struct Port<D> {
    pub(crate) used: Option<Used<D>>,
}

impl<D: Clone> Clone for Port<D> {
    fn clone(&self) -> Self {
        let used = match &self.used {
            Some(used) => Some(used.clone()),
            None => None,
        };
        Self { used }
    }
}

/// Shows the device, or `None` for a port that is not in use.
impl<D: fmt::Debug> fmt::Debug for Port<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Port")
            .field("device", &self.used.as_ref().map(|used| &used.device))
            .finish_non_exhaustive()
    }
}

/// A port in use.
#[derive(Clone)]
pub struct Used<D> {
    pub device: D,
    pub link: Link<RouterLink>,
    device_mtu: usize,
    own: GivenAddrs,
    /// The rate of the router's errors about what comes in here.
    pub limit: Limit,
    pub counts: Counts,
    /// How many packets that came in here wait.
    pub waiting: usize,
    /// When to poll for the packets that wait to leave here, in milliseconds;
    /// `u64::MAX` when only a frame can change that.
    pub wake: u64,
    /// Whether the device took no more in this poll.
    pub is_blocked: bool,
    /// Whether the device may have more frames than one poll took.
    pub has_more: bool,
}

/// Whether `address` is one of the router's own for a packet from `from`. A
/// link-local address is that only on its own port.
pub fn owns<D>(ports: &[Port<D>], from: Origin, address: Address) -> bool {
    if is_link_local(address) {
        return match from {
            Origin::Host => false,
            Origin::Port(port) => holds(ports, port, address),
        };
    }
    let mut port = 0;
    while port < ports.len() {
        if holds(ports, port, address) {
            return true;
        }
        port += 1;
    }
    false
}

/// Whether `address` is a port's, and no anycast address.
pub fn has_unicast<D>(ports: &[Port<D>], address: Address) -> bool {
    let mut port = 0;
    while port < ports.len() {
        if let Some(used) = at(ports, port)
            && used.own.holds(address)
        {
            return true;
        }
        port += 1;
    }
    false
}

/// Whether `address` is one of those of `port`, or the anycast address of one
/// of its networks.
fn holds<D>(ports: &[Port<D>], port: usize, address: Address) -> bool {
    match at(ports, port) {
        Some(used) => used.own.holds(address) || lists_anycast(used.own.as_slice(), address),
        None => false,
    }
}

/// The length of the longest of the networks of `port` that has `address`.
pub fn network_of<D>(ports: &[Port<D>], port: usize, address: Address) -> Option<u8> {
    match at(ports, port) {
        Some(used) => used.network_of(address),
        None => None,
    }
}

/// Whether `address` is the broadcast address of a network of `port`.
pub fn broadcasts<D>(ports: &[Port<D>], port: usize, address: Address) -> bool {
    match at(ports, port) {
        Some(used) => used.broadcasts(address),
        None => false,
    }
}

/// The address of `port` that a message to `to` comes from.
pub fn source_for<D>(ports: &[Port<D>], port: usize, to: Address) -> Option<Address> {
    match at(ports, port) {
        Some(used) => used.source_for(to),
        None => None,
    }
}

/// How many packets that came in at `port` wait.
pub const fn waiting<D>(ports: &[Port<D>], port: usize) -> usize {
    match at(ports, port) {
        Some(used) => used.waiting,
        None => 0,
    }
}

/// The port of this number, if it is in use.
pub const fn at<D>(ports: &[Port<D>], port: usize) -> Option<&Used<D>> {
    if port >= ports.len() {
        return None;
    }
    match &ports[port].used {
        Some(used) => Some(used),
        None => None,
    }
}

/// The port of this number, if it is in use, to change.
pub const fn at_mut<D>(ports: &mut [Port<D>], port: usize) -> Option<&mut Used<D>> {
    if port >= ports.len() {
        return None;
    }
    match &mut ports[port].used {
        Some(used) => Some(used),
        None => None,
    }
}

/// Whether `list` holds `address`.
const fn listed(list: &[Cidr], address: Address) -> bool {
    let mut at = 0;
    while at < list.len() {
        if same(list[at].address(), address) {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether `address` is the anycast address of one of the networks of `list`.
const fn lists_anycast(list: &[Cidr], address: Address) -> bool {
    let mut at = 0;
    while at < list.len() {
        if let Some(anycast) = anycast_of(list[at])
            && same(anycast, address)
        {
            return true;
        }
        at += 1;
    }
    false
}

/// A port's addresses, split as its link and the choice of a source take
/// them.
type Split = (
    [Cidr4; IFACE_MAX_ADDR_COUNT],
    usize,
    [Cidr6; IFACE_MAX_ADDR_COUNT],
    usize,
);

impl<D> Port<D> {
    /// A port with no network, for a place that [`Router::set_port`](crate::Router::set_port)
    /// can fill later.
    pub const UNUSED: Self = Self { used: None };
}

impl<D: Device> Port<D> {
    /// A port on `device`. Each of `ip_addrs` is an address of the router there, with the length
    /// of the prefix that all machines on this network share.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let device = Loopback::new(Medium::Ip);
    /// // The router is 10.0.1.1, and all of 10.0.1.* is on this network.
    /// let network = Cidr::new(Address::V4([10, 0, 1, 1]), 24)?;
    /// let port = Port::new(device, HardwareAddress::Ip, secrets()?, &[network])?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// `hardware_addr` is the card's address for a device that carries Ethernet packets, and
    /// [`HardwareAddress::Ip`] for one that carries bare IP packets. On an Ethernet
    /// network with IPv6, add a link-local address too, such as `fe80::1/64`: from it the
    /// router tells a machine of a shorter way.
    ///
    /// # Errors
    ///
    /// - [`Error::HardwareAddress`]: the hardware address is of another kind than the device's
    ///   packets, or not one that a single machine can have.
    /// - [`Error::Device`]: the device takes less than 68 bytes, or more than `u32::MAX` bytes.
    /// - [`Error::Address`]: an address is not one that a router can have, or there are more
    ///   than four IPv4 or four IPv6 addresses.
    pub fn new(
        device: D,
        hardware_addr: HardwareAddress,
        secrets: LinkSecrets,
        ip_addrs: &[Cidr],
    ) -> Result<Self, Error> {
        let of_device = device.capabilities();
        let (medium, station) = match (of_device.medium, hardware_addr) {
            (DeviceMedium::Ethernet, HardwareAddress::Ethernet(a)) => (Medium::Ethernet, a.0),
            (DeviceMedium::Ip, HardwareAddress::Ip) => (Medium::Ip, [0; 6]),
            _ => return Err(Error::HardwareAddress),
        };
        if !fictionet_layer_link::station_allowed(medium, station) {
            return Err(Error::HardwareAddress);
        }
        let device_mtu = of_device.ip_mtu();
        let Ok(mtu) = u32::try_from(device_mtu) else {
            return Err(Error::Device);
        };
        let link = Link::new(
            &places::CONFIG,
            Arenas::router(),
            medium,
            station,
            secrets.into_sources(),
            mtu,
        );
        let Some(link) = link else {
            return Err(Error::Device);
        };
        let mut used = Used {
            device,
            link,
            device_mtu,
            own: GivenAddrs::NONE,
            limit: Limit::new(),
            counts: Counts::NONE,
            waiting: 0,
            wake: u64::MAX,
            is_blocked: false,
            has_more: false,
        };
        if !used.set_ip_addrs(0, ip_addrs) {
            return Err(Error::Address);
        }
        Ok(Self { used: Some(used) })
    }
}

impl<D> Used<D> {
    /// When there is something to do, in milliseconds; `u64::MAX` when only a
    /// frame can change that.
    pub fn next_poll(&self) -> u64 {
        if self.has_more {
            return 0;
        }
        self.wake.min(self.link.wake())
    }

    /// Replaces the addresses. `false`, with nothing changed, for a list a
    /// router may not hold.
    pub fn set_ip_addrs(&mut self, now: u64, cidrs: &[Cidr]) -> bool {
        let Some(own) = GivenAddrs::of(cidrs) else {
            return false;
        };
        let (v4, n4, v6, n6) = own.split();
        if (n4 > Config::DEFAULT.addresses)
            | (n6 > Config::DEFAULT.addresses6)
            | ((n6 > 0) & self.link.ipv6_disabled())
            || !may_hold(&v4[..n4], &v6[..n6])
        {
            return false;
        }
        self.replace(now, &own);
        self.answer_broadcasts(&v4[..n4]);
        true
    }

    /// Puts `own` on the link in the place of what it holds, with the anycast
    /// addresses of its networks. An address held before stays as it is, its
    /// test not started over.
    fn replace(&mut self, now: u64, own: &GivenAddrs) {
        let old = self.own;
        let old = old.as_slice();
        let new = own.as_slice();
        let mut at = 0;
        while at < old.len() {
            let address = old[at].address();
            if !listed(new, address) {
                self.withdraw(now, address);
            }
            if let Some(anycast) = anycast_of(old[at])
                && !listed(old, anycast)
                && !lists_anycast(new, anycast)
            {
                self.withdraw(now, anycast);
            }
            at += 1;
        }
        let mut at = 0;
        while at < new.len() {
            let address = new[at].address();
            if !listed(old, address) & !listed(&new[..at], address) {
                self.install(now, address, false);
            }
            if let Some(anycast) = anycast_of(new[at])
                && !listed(new, anycast)
            {
                self.install(now, anycast, true);
            }
            at += 1;
        }
        self.own = *own;
    }

    fn withdraw(&mut self, now: u64, address: Address) {
        let call = match address {
            Address::V4(a) => LinkCall::Address4(Address4Request::Withdraw(u32::from_be_bytes(a))),
            Address::V6(a) => LinkCall::Address(AddressRequest::Withdraw(u128::from_be_bytes(a))),
        };
        let _ = self.link.call(now, call);
    }

    fn install(&mut self, now: u64, address: Address, anycast: bool) {
        let call = match address {
            Address::V4(a) => LinkCall::Address4(Address4Request::Install(u32::from_be_bytes(a))),
            Address::V6(a) => LinkCall::Address(AddressRequest::Install {
                address: u128::from_be_bytes(a),
                anycast,
                preferred_lifetime: None,
                valid_lifetime: None,
            }),
        };
        let _ = self.link.call(now, call);
    }

    /// Tells the link the broadcast addresses of the networks `v4`.
    fn answer_broadcasts(&mut self, v4: &[Cidr4]) {
        let mut broadcasts = [0; Config::DEFAULT.addresses];
        let mut count = 0;
        let mut at = 0;
        while (at < v4.len()) & (count < broadcasts.len()) {
            if v4[at].prefix < 31 {
                broadcasts[count] = v4[at].address | !mask4(v4[at].prefix);
                count += 1;
            }
            at += 1;
        }
        self.link.set_ipv4_broadcasts(&broadcasts[..count]);
    }

    /// The length of the longest of the port's networks that has `address`.
    pub fn network_of(&self, address: Address) -> Option<u8> {
        let own = self.own.as_slice();
        let mut longest = None;
        let mut at = 0;
        while at < own.len() {
            let length = own[at].length();
            if own[at].contains(address) {
                longest = match longest {
                    Some(other) if other >= length => Some(other),
                    _ => Some(length),
                };
            }
            at += 1;
        }
        longest
    }

    /// Whether one of the port's networks has both `a` and `b`.
    pub fn is_shared(&self, a: Address, b: Address) -> bool {
        let own = self.own.as_slice();
        let mut at = 0;
        while at < own.len() {
            if own[at].contains(a) & own[at].contains(b) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Whether `address` is the broadcast address of one of the port's
    /// networks.
    pub fn broadcasts(&self, address: Address) -> bool {
        let own = self.own.as_slice();
        let mut at = 0;
        while at < own.len() {
            if is_broadcast_of(own[at], address) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The port's addresses, with the lengths of their prefixes.
    pub fn own(&self) -> &[Cidr] {
        self.own.as_slice()
    }

    /// The port's address that a message to `to` comes from.
    pub fn source_for(&self, to: Address) -> Option<Address> {
        let (v4, n4, v6, n6): Split = self.own.split();
        match to {
            Address::V4(a) => match select_source4(&v4, n4, u32::from_be_bytes(a)) {
                Some(own) => Some(Address::v4(own)),
                None => None,
            },
            Address::V6(a) => match select_source6(&v6, n6, u128::from_be_bytes(a)) {
                Some(own) => Some(Address::v6(own)),
                None => None,
            },
        }
    }

    /// The port's IPv6 link-local address.
    pub fn link_local(&self) -> Option<Address> {
        let own = self.own.as_slice();
        let mut at = 0;
        while at < own.len() {
            let address = own[at].address();
            if !is_v4(address) & is_link_local(address) {
                return Some(address);
            }
            at += 1;
        }
        None
    }

    /// The neighbor `address`, with its hardware address if the link knows it
    /// and it is an IPv6 one.
    pub fn neighbor(&self, address: Address) -> Neighbor {
        let hardware = match address {
            Address::V6(a) => self.link.nd.resolved(u128::from_be_bytes(a)),
            Address::V4(_) => None,
        };
        Neighbor { address, hardware }
    }

    /// The most octets of a packet to `hop` its link takes.
    pub const fn mtu(&self, hop: Address) -> u32 {
        self.link.mtu_for(&hop)
    }

    /// The most octets of an IP packet of its device.
    pub const fn device_mtu(&self) -> usize {
        self.device_mtu
    }

    /// Whether the port has an address to ask for the next hop `hop` from.
    pub fn may_ask(&self, hop: Address) -> bool {
        match hop {
            Address::V4(_) => self.source_for(hop).is_some(),
            Address::V6(_) => self.link.nd.assigned_source() != 0,
        }
    }

    /// Whether the port has neither a usable nor a tentative IPv6 source.
    pub fn no_source6(&self) -> bool {
        (self.link.nd.assigned_source() == 0) & !self.link.nd.has_tentative()
    }

    /// The resolved IPv6 neighbor addresses currently in the port's cache.
    pub fn known6(&self) -> [u128; 8] {
        let mut out = [0; 8];
        let cache = self.link.nd.cache.as_ref();
        let mut i = 0;
        while (i < cache.len()) & (i < 8) {
            let n = cache[i];
            if !n.failed & !matches!(n.entry.reach, fictionet_layer_link::nd::Reach::Incomplete) {
                out[i] = n.address;
            }
            i += 1;
        }
        out
    }

    /// Runs the link's timers that are due, and gives the next hop of a lookup
    /// that ended, with why it ended, if there is one more.
    pub fn unanswered(&mut self, now: u64) -> Option<(Address, UnreachableReason)> {
        while let Pulled::Up(report) = self.link.pull(now) {
            if let ToIp::Unreachable(lost) = report {
                return Some((lost.next_hop, lost.reason));
            }
        }
        None
    }
}
