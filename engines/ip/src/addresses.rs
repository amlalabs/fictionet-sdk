//! The host's IPv6 addresses (RFC 4862 5.4, 5.5.4).
//!
//! IP holds the list and passes each change down: an address given to the
//! host is installed on the link (`StackBoundary.AddressRequest.install`),
//! one taken away is withdrawn. The link tests a new unicast address and
//! reports it assigned or a duplicate (`StackBoundary.AddressReport`). IP
//! treats an address as its own only once the link reports it assigned
//! (`IpHostRules.OwnOnlyAssigned`): "A tentative address is not considered
//! "assigned to an interface" in the traditional sense" (RFC 4862 5.4), and
//! a duplicate "MUST NOT be assigned to an interface" (RFC 4862 5.4.5).

use fictionet_core::net::Address;
use fictionet_core::pool::Packets;
use fictionet_interface_packets::{AddressReport, AddressRequest, FromIp, Membership};

use crate::config::{ADDRESSES, LOOPBACK6};
use crate::engine::{Ip, Memory, multicast6};

/// Where an address stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Standing {
    /// Installed and under test: not the host's yet.
    Tentative,
    /// Assigned and preferred: "an address assigned to an interface whose
    /// use by upper-layer protocols is unrestricted" (RFC 4862 2).
    Preferred,
    /// Assigned and deprecated: it "SHOULD NOT be used to initiate new
    /// communications if an alternate (non-deprecated) address of sufficient
    /// scope can easily be used instead" (RFC 4862 5.5.4).
    Deprecated,
}

/// One address of the list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Own {
    /// The address.
    pub address: u128,
    /// It is an anycast address.
    pub anycast: bool,
    /// Where it stands.
    pub standing: Standing,
}

/// The host's IPv6 addresses.
#[derive(Clone, Copy, Debug)]
pub struct Addresses {
    /// How many rows, from the first, hold an address.
    len: usize,
    rows: [Own; ADDRESSES],
}

/// A row that holds no address.
const NO_OWN: Own = Own {
    address: 0,
    anycast: false,
    standing: Standing::Tentative,
};

impl Addresses {
    /// No address.
    pub const EMPTY: Self = Self {
        len: 0,
        rows: [NO_OWN; ADDRESSES],
    };

    /// The row holding `a`, or `ADDRESSES`.
    fn row_of(&self, a: u128) -> usize {
        let mut i = 0;
        while (i < self.len) & (i < ADDRESSES) {
            if self.rows[i].address == a {
                return i;
            }
            i += 1;
        }
        ADDRESSES
    }

    /// The address `a`, if the list holds it.
    pub fn get(&self, a: u128) -> Option<Own> {
        let row = self.row_of(a);
        if row < ADDRESSES {
            Some(self.rows[row])
        } else {
            None
        }
    }

    /// Whether `a` is assigned: the host's own.
    pub fn own(&self, a: u128) -> bool {
        match self.get(a) {
            Some(o) => !matches!(o.standing, Standing::Tentative),
            None => false,
        }
    }

    /// Whether `a` is one of the host's assigned anycast addresses.
    pub fn anycast(&self, a: u128) -> bool {
        match self.get(a) {
            Some(o) => o.anycast & !matches!(o.standing, Standing::Tentative),
            None => false,
        }
    }

    /// Whether some listed address, tentative included, has the low 24
    /// bits of `a`: `a` is then its solicited-node group when it has that
    /// group's prefix. RFC 4862 5.4.2: the node joins the solicited-node
    /// group of a tentative address before it sends a Neighbor Solicitation.
    fn solicited(&self, a: u128) -> bool {
        let mut i = 0;
        while (i < self.len) & (i < ADDRESSES) {
            if self.rows[i].address & 0xff_ffff == a & 0xff_ffff {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether `a` may be the source of a packet the host sends: assigned,
    /// unicast, not anycast, unspecified or loopback (RFC 4291 2.5.2,
    /// 2.5.3, 2.6).
    pub fn source(&self, a: u128) -> bool {
        match self.get(a) {
            Some(o) => {
                !matches!(o.standing, Standing::Tentative)
                    & !o.anycast
                    & !multicast6(a)
                    & (a != 0)
                    & (a != LOOPBACK6)
            }
            None => false,
        }
    }

    /// A source for a new communication (RFC 1122 3.3.4.2; RFC 4862 5.5.4):
    /// the first preferred address that may be a source, else the first
    /// deprecated one.
    pub fn first_source(&self) -> Option<u128> {
        let mut i = 0;
        let mut found = false;
        let mut first = 0;
        while (i < self.len) & (i < ADDRESSES) {
            let o = self.rows[i];
            if self.source(o.address) {
                if matches!(o.standing, Standing::Preferred) {
                    return Some(o.address);
                }
                if !found {
                    found = true;
                    first = o.address;
                }
            }
            i += 1;
        }
        if found { Some(first) } else { None }
    }

    /// Adds `a` as `standing`; false when the list has no room.
    fn add(&mut self, a: u128, anycast: bool, standing: Standing) -> bool {
        let at = self.len;
        if at >= ADDRESSES {
            return false;
        }
        self.rows[at] = Own {
            address: a,
            anycast,
            standing,
        };
        self.len = at + 1;
        true
    }

    /// Takes `a` off the list.
    fn remove(&mut self, a: u128) {
        let row = self.row_of(a);
        if (row < ADDRESSES) & (self.len > 0) {
            // The last row moves into the hole: the rows held stay first.
            let last = self.len - 1;
            self.rows[row] = self.rows[last];
            self.rows[last] = NO_OWN;
            self.len = last;
        }
    }

    /// Sets where `a` stands, if the list holds it and it is assigned.
    fn restand(&mut self, a: u128, standing: Standing) {
        let row = self.row_of(a);
        if row < ADDRESSES {
            let o = self.rows[row];
            if !matches!(o.standing, Standing::Tentative) {
                self.rows[row].standing = standing;
            }
        }
    }

    /// The link reports `a` assigned: tentative, it becomes preferred.
    fn assigned(&mut self, a: u128) {
        let row = self.row_of(a);
        if row < ADDRESSES {
            let o = self.rows[row];
            if matches!(o.standing, Standing::Tentative) {
                self.rows[row].standing = Standing::Preferred;
            }
        }
    }
}

/// The joined groups: all-nodes (ff01::1, ff02::1), the solicited-node
/// group of each listed address (ff02::1:ffXX:XXXX), and the configured
/// groups (RFC 4291 2.8).
pub(crate) fn joined6(held: &Addresses, groups: &crate::config::List<u128>, a: u128) -> bool {
    if a == 0xff01_0000_0000_0000_0000_0000_0000_0001 {
        return true;
    }
    if a == 0xff02_0000_0000_0000_0000_0000_0000_0001 {
        return true;
    }
    if a >> 24 == 0x00ff_0200_0000_0000_0000_0000_01ff {
        if held.solicited(a) {
            return true;
        }
    }
    groups.has(a)
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    /// Installs each configured address, the anycast ones marked so.
    pub(crate) fn install_configured(&mut self) {
        let n = self.config.own6.count();
        let mut i = 0;
        while i < n {
            let a = self.config.own6.items[i];
            let anycast = self.config.anycast6.has(a);
            self.install(a, anycast, None, None);
            i += 1;
        }
    }

    /// Asks the link to deliver each configured group (RFC 1112 7.3
    /// `JoinLocalGroup`; RFC 4291 2.8). The link joins Neighbor Discovery's
    /// own groups itself (RFC 4861 7.2.1).
    pub(crate) fn join_configured(&mut self) {
        let n = self.config.groups4.count();
        let mut i = 0;
        while i < n {
            let g = self.config.groups4.items[i];
            self.hand_down(FromIp::Membership(Membership::Join(Address::V4(g))));
            i += 1;
        }
        let n = self.config.groups6.count();
        let mut i = 0;
        while i < n {
            let g = self.config.groups6.items[i];
            self.hand_down(FromIp::Membership(Membership::Join(Address::V6(g))));
            i += 1;
        }
    }

    /// Gives the host `a`: tentative until the link reports it assigned,
    /// and installed on the link with its lifetimes, in seconds, `None` for
    /// infinity (RFC 4862 5.5.4). An address the list holds already, or one
    /// with no room, changes nothing.
    pub(crate) fn install(
        &mut self,
        a: u128,
        anycast: bool,
        preferred_lifetime: Option<u32>,
        valid_lifetime: Option<u32>,
    ) {
        if self.addresses.get(a).is_some() {
            return;
        }
        if self.down.free() == 0 {
            return;
        }
        if self.addresses.add(a, anycast, Standing::Tentative) {
            self.hand_down(FromIp::Address(AddressRequest::Install {
                address: a,
                anycast,
                preferred_lifetime,
                valid_lifetime,
            }));
        }
    }

    /// Takes `a` from the host and withdraws it from the link.
    pub(crate) fn withdraw(&mut self, a: u128) {
        if self.addresses.get(a).is_none() {
            return;
        }
        if self.down.free() == 0 {
            return;
        }
        self.addresses.remove(a);
        self.hand_down(FromIp::Address(AddressRequest::Withdraw(a)));
    }

    /// What the link reports about an address IP installed.
    pub(crate) fn address_report(&mut self, report: AddressReport) {
        match report {
            AddressReport::Assigned(a) => self.addresses.assigned(a),
            // RFC 4862 5.4.5: a duplicate is never assigned; RFC 4862 2: an
            // invalid address is not assigned to any interface.
            AddressReport::Duplicate {
                address,
                ipv6_disabled,
            } => {
                self.addresses.remove(address);
                // RFC 4862 5.4.5: "IP operation on the interface SHOULD be
                // disabled" for a duplicate link-local address formed from
                // the hardware address; the link says when it did.
                if ipv6_disabled {
                    self.ipv6_disabled = true;
                }
            }
            AddressReport::Invalid(a) => self.addresses.remove(a),
            AddressReport::Deprecated(a) => self.addresses.restand(a, Standing::Deprecated),
            AddressReport::Preferred(a) => self.addresses.restand(a, Standing::Preferred),
        }
    }

    /// The link's IPv6 link MTU and `CurHopLimit` (RFC 4861 6.3.2, 6.3.4):
    /// IP takes them as its current values (`IpHostRules.LinkParametersReceived`).
    pub(crate) fn link_parameters(&mut self, l: fictionet_interface_packets::LinkParameters) {
        self.config.mtu6 = l.link_mtu;
        self.hop_limit = l.cur_hop_limit;
    }

    /// The host's IPv6 addresses.
    pub const fn addresses(&self) -> &Addresses {
        &self.addresses
    }
}
