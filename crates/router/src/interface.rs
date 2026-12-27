//! A port: its link and its addresses.

use core::fmt;

use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_core::{Address, DadSource, NdSource};
use fictionet_interface_packets::{Address4Request, AddressRequest, LinkCall, ToIp};
use fictionet_layer_ip::{
    Cidr4, Cidr6, GivenAddrs, GivenCidr, IFACE_MAX_ADDR_COUNT, Limit, NO_GIVEN_CIDR, mask4,
    select_source4, select_source6,
};
use fictionet_layer_link::{Config, Link, Medium, Sources};
use fictionet_net::phy::{Device, Medium as DeviceMedium};
use fictionet_net::wire::{HardwareAddress, IpCidr};

use crate::kinds::{anycast_of, covers, is_broadcast_of, is_link_local, is_v4, may_hold, same};
use crate::message::Neighbor;
use crate::places::{self, Places};
use crate::{Counts, Error, Origin};

/// The secrets of a [`Port`]. Each field needs its own 32 fresh random
/// octets, which the program draws from its platform's secure randomness.
pub struct LinkSecrets {
    /// Picks Neighbor Discovery's random times (RFC 4861).
    pub neighbor_times: [u8; 32],
    /// Makes the nonces of duplicate address detection (RFC 7527).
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

/// One port of a router: a device, with the router's addresses on its link.
///
/// The device lives in its port, so no frame of one link can be taken for
/// another's. All ports of a router have devices of one type `D`: where they
/// differ, an enum of them that is a [`Device`].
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

/// A port in use.
#[derive(Clone)]
pub struct Used<D> {
    pub device: D,
    pub link: Link<Places>,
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
const fn listed(list: &[GivenCidr], address: Address) -> bool {
    let mut at = 0;
    while at < list.len() {
        if same(list[at].address, address) {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether `address` is the anycast address of one of the networks of `list`.
const fn lists_anycast(list: &[GivenCidr], address: Address) -> bool {
    let mut at = 0;
    while at < list.len() {
        if let Some(anycast) = anycast_of(list[at].address, list[at].prefix_len)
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
    /// A port that is not in use.
    pub const UNUSED: Self = Self { used: None };
}

impl<D: Device> Port<D> {
    /// The port on `device`, with `secrets` the program drew. `hardware_addr`
    /// and `ip_addrs` are as for a `Net`; each address's prefix is a network on this link.
    ///
    /// # Errors
    ///
    /// `Device`, `HardwareAddress` or `Address`, for one it may not have.
    pub fn new(
        device: D,
        hardware_addr: HardwareAddress,
        secrets: LinkSecrets,
        ip_addrs: &[IpCidr],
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
        let mtu = of_device.ip_mtu() as u32;
        let link = Link::new(
            &places::CONFIG,
            places::empty(),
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
            device_mtu: of_device.ip_mtu(),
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
    pub fn set_ip_addrs(&mut self, now: u64, cidrs: &[IpCidr]) -> bool {
        let mut list = [NO_GIVEN_CIDR; IFACE_MAX_ADDR_COUNT];
        if cidrs.len() > list.len() {
            return false;
        }
        let mut at = 0;
        while at < cidrs.len() {
            list[at] = GivenCidr {
                address: Address::from(cidrs[at].address()),
                prefix_len: cidrs[at].prefix_len(),
            };
            at += 1;
        }
        let Some(own) = GivenAddrs::of(&list[..cidrs.len()]) else {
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
            let GivenCidr {
                address,
                prefix_len,
            } = old[at];
            if !listed(new, address) {
                self.withdraw(now, address);
            }
            if let Some(anycast) = anycast_of(address, prefix_len)
                && !listed(old, anycast)
                && !lists_anycast(new, anycast)
            {
                self.withdraw(now, anycast);
            }
            at += 1;
        }
        let mut at = 0;
        while at < new.len() {
            let GivenCidr {
                address,
                prefix_len,
            } = new[at];
            if !listed(old, address) & !listed(&new[..at], address) {
                self.install(now, address, false);
            }
            if let Some(anycast) = anycast_of(address, prefix_len)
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
            let length = own[at].prefix_len;
            if covers(own[at].address, length, address) {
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
            let GivenCidr {
                address,
                prefix_len,
            } = own[at];
            if covers(address, prefix_len, a) & covers(address, prefix_len, b) {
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
            if is_broadcast_of(own[at].address, own[at].prefix_len, address) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The port's addresses, with the lengths of their prefixes.
    pub fn own(&self) -> &[GivenCidr] {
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
            let address = own[at].address;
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

    /// Runs the link's timers that are due, and gives the next hop of a lookup
    /// that got no answer, if there is one more.
    pub fn unanswered(&mut self, now: u64) -> Option<Address> {
        while let Pulled::Up(report) = self.link.pull(now) {
            if let ToIp::Unreachable(lost) = report {
                return Some(lost.next_hop);
            }
        }
        None
    }
}
