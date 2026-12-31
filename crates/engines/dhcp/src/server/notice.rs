//! The messages that ask for no address: DHCPDECLINE (RFC 2131 section
//! 4.3.3), DHCPRELEASE (section 4.3.4) and DHCPINFORM (sections 3.4 and
//! 4.3.5).

use core::net::Ipv4Addr;

use super::config::{Config, leased, own_address, pool_of};
use super::places::Mark;
use super::receive::{net_of, parameters_only};
use super::request::{Address, Request};
use super::table::{self, binding_for, same_key};
use super::{KEY_BYTES_MAX, LeaseState, Memory, Outcome, Params, State};

impl<M: Memory> State<M> {
    /// Whether `request` names this server in its 'server identifier'
    /// (RFC 2131 sections 4.1 and 4.3.3: DHCPDECLINE and DHCPRELEASE carry
    /// the identifier of the server they are for).
    fn named(&self, config: Config<'_>, request: &Request) -> bool {
        match request.server_id {
            Address::Valid(sid) => own_address(config.pools, sid),
            _ => false,
        }
    }

    /// The row of the requesting client's binding. A client identifier
    /// longer than a key keeps is no binding's.
    fn client_row(&self, config: Config<'_>, request: &Request, interface: u32) -> Option<usize> {
        let pool = match pool_of(config.pools, net_of(request, interface)) {
            Some(p) => p,
            None => return None,
        };
        if request.client_id.length > KEY_BYTES_MAX {
            return None;
        }
        let key = request.key(self.joined.as_ref());
        binding_for(self.bindings.as_ref(), self.bindings_len, pool, &key)
    }

    /// Whether `address` is the requesting client's: its live lease, or the
    /// address on record as offered to it. RFC 2131 section 3.1 step 4:
    /// "The combination of 'client identifier' or 'chaddr' and assigned
    /// network address constitute a unique identifier for the client's
    /// lease and are used by both the client and server to identify a lease
    /// referred to in any DHCP messages."
    fn owns(&self, config: Config<'_>, request: &Request, interface: u32, address: u32) -> bool {
        let row = self.client_row(config, request, interface);
        if let Some(_) = self.live_binding(row, address) {
            return true;
        }
        self.offered_to(config, request, interface, address)
    }

    /// Whether the first offer on record of `address` (`ServerDb.offered`)
    /// is to the requesting client.
    fn offered_to(
        &self,
        config: Config<'_>,
        request: &Request,
        interface: u32,
        address: u32,
    ) -> bool {
        let pool = match pool_of(config.pools, net_of(request, interface)) {
            Some(p) => p,
            None => return false,
        };
        if request.client_id.length > KEY_BYTES_MAX {
            return false;
        }
        let key = request.key(self.joined.as_ref());
        let offers = self.offers.as_ref();
        match table::offer_of(offers, self.offers_len, address) {
            Some(i) => {
                let o = offers[i];
                (o.pool == pool) & same_key(&o.key, &key)
            }
            None => false,
        }
    }

    /// RFC 2131 section 4.3.3: "If the server receives a DHCPDECLINE
    /// message, the client has discovered through some other means that the
    /// suggested network address is already in use. The server MUST mark
    /// the network address as not available and SHOULD notify the local
    /// system administrator of a possible configuration problem." The
    /// suggested address is the client's own lease or offer ([`Self::owns`]);
    /// a client that names another client's address declines no lease of
    /// its own, and is not answered. The client's binding of the address
    /// ends. Every pool address has a declined row; refused for an address
    /// outside every pool when the rows for those are all in use.
    pub(super) fn decline(
        &mut self,
        config: Config<'_>,
        request: &Request,
        interface: u32,
    ) -> Outcome {
        if !self.named(config, request) {
            return Outcome::Silent;
        }
        let address = match request.requested.valid() {
            Some(a) => a,
            None => return Outcome::Silent,
        };
        if !self.owns(config, request, interface, address) {
            return Outcome::Silent;
        }
        if !self.room_to_decline(config, address) {
            return Outcome::Refused;
        }
        let row = self.client_row(config, request, interface);
        let len = self.declined_len;
        let now_s = self.now_s();
        self.declined_len = match table::mark_declined(self.declined.as_mut(), len, address, now_s)
        {
            Some(n) => n,
            None => return Outcome::Refused,
        };
        self.mark(config, address, Mark::Declined);
        let declined = Outcome::Declined {
            address: Ipv4Addr::from_bits(address),
        };
        if let Some(j) = row {
            if self.row(j).address.to_bits() == address {
                self.unmark_live(config, j);
                self.bindings.as_mut()[j].state = LeaseState::Released;
            }
        }
        declined
    }

    /// Whether a declined row can be had for `address`: always for an
    /// address some pool leases or one already marked (its row is
    /// rewritten), else while fewer than `declined_outside_max` rows hold
    /// addresses outside every pool.
    fn room_to_decline(&self, config: Config<'_>, address: u32) -> bool {
        if leased(config.pools, address) {
            return true;
        }
        let rows = self.declined.as_ref();
        let outside = match table::declined_row(rows, self.declined_len, address) {
            Some(_) => return true,
            None => table::outside_rows(rows, self.declined_len, config.pools),
        };
        outside < self.declined_outside_max
    }

    /// RFC 2131 section 4.3.4: "Upon receipt of a DHCPRELEASE message, the
    /// server marks the network address as not allocated." The lease named
    /// by the client and 'ciaddr' (section 3.1 step 6) is released; its
    /// record and parameters are kept for the client. The offers held for
    /// the client go with the lease: the offer its SELECTING DHCPREQUEST
    /// answered no longer holds the address, and a delayed copy of that
    /// request answers nothing.
    pub(super) fn release(
        &mut self,
        config: Config<'_>,
        request: &Request,
        interface: u32,
    ) -> Outcome {
        if !self.named(config, request) {
            return Outcome::Silent;
        }
        let j = match self.client_row(config, request, interface) {
            Some(j) => j,
            None => return Outcome::Silent,
        };
        let address = request.header.ciaddr;
        let lease = self.row(j);
        if lease.address.to_bits() != address {
            return Outcome::Silent;
        }
        self.unmark_live(config, j);
        self.bindings.as_mut()[j].state = LeaseState::Released;
        self.forget_offer(config, &lease.key);
        Outcome::Released {
            address: Ipv4Addr::from_bits(address),
        }
    }

    /// RFC 2131 sections 3.4 and 4.3.5: a DHCPACK with the parameters of the
    /// client's subnet, sent to its 'ciaddr', with no lease and no address;
    /// the server "MUST NOT check for an existing lease". Refused for a
    /// client identifier longer than `client_id_bytes`: the budget
    /// that every reply fits its 548 octets counts only that long a one.
    pub(super) fn inform(&self, config: Config<'_>, request: &Request, out: &mut [u8]) -> Outcome {
        let ciaddr = request.header.ciaddr;
        if ciaddr == 0 {
            return Outcome::Silent;
        }
        let pool = match pool_of(config.pools, ciaddr) {
            Some(p) => p,
            None => return Outcome::Silent,
        };
        if request.client_id.length > config.rules.client_id_bytes {
            return Outcome::Refused;
        }
        let joined = self.joined.as_ref();
        let key = request.key(joined);
        let none = Params::EMPTY;
        match parameters_only(config, request, joined, pool, &key, &none, out) {
            Some((length, dest)) => Outcome::Reply { length, dest },
            None => Outcome::Silent,
        }
    }
}
