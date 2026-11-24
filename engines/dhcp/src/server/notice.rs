//! The messages that ask for no address: DHCPDECLINE (RFC 2131 section
//! 4.3.3), DHCPRELEASE (section 4.3.4) and DHCPINFORM (sections 3.4 and
//! 4.3.5).

use super::config::{own_address, pool_of};
use super::receive::{net_of, parameters_only};
use super::request::{Address, Request};
use super::table::{self, binding_for};
use super::{LeaseState, Memory, Outcome, Params, Server};

impl<M: Memory> Server<'_, M> {
    /// Whether `request` names this server in its 'server identifier'
    /// (RFC 2131 sections 4.1 and 4.3.3: DHCPDECLINE and DHCPRELEASE carry
    /// the identifier of the server they are for).
    fn named(&self, request: &Request) -> bool {
        match request.server_id {
            Address::Valid(sid) => own_address(self.config.pools, sid),
            _ => false,
        }
    }

    /// The row of the requesting client's binding.
    fn client_row(&self, request: &Request, interface: u32) -> Option<usize> {
        let pool = match pool_of(self.config.pools, net_of(request, interface)) {
            Some(p) => p,
            None => return None,
        };
        let key = request.key();
        binding_for(self.arenas.bindings.as_ref(), self.bindings_len, pool, &key)
    }

    /// RFC 2131 section 4.3.3: "The server MUST mark the network address as
    /// not available and SHOULD notify the local system administrator of a
    /// possible configuration problem." The client's binding of the address
    /// ends. Refused when the declined table is full.
    pub(super) fn decline(&mut self, request: &Request, interface: u32) -> Outcome {
        if !self.named(request) {
            return Outcome::Silent;
        }
        let address = match request.requested.valid() {
            Some(a) => a,
            None => return Outcome::Silent,
        };
        let row = self.client_row(request, interface);
        let len = self.declined_len;
        let now_s = self.now_s();
        self.declined_len =
            match table::mark_declined(self.arenas.declined.as_mut(), len, address, now_s) {
                Some(n) => n,
                None => return Outcome::Refused,
            };
        if let Some(j) = row {
            if self.row(j).address == address {
                self.arenas.bindings.as_mut()[j].state = LeaseState::Released;
            }
        }
        Outcome::Declined { address }
    }

    /// RFC 2131 section 4.3.4: "Upon receipt of a DHCPRELEASE message, the
    /// server marks the network address as not allocated." The lease named
    /// by the client and 'ciaddr' (section 3.1 step 6) is released; its
    /// record and parameters are kept for the client.
    pub(super) fn release(&mut self, request: &Request, interface: u32) -> Outcome {
        if !self.named(request) {
            return Outcome::Silent;
        }
        let j = match self.client_row(request, interface) {
            Some(j) => j,
            None => return Outcome::Silent,
        };
        let address = request.header.ciaddr;
        if self.row(j).address != address {
            return Outcome::Silent;
        }
        self.arenas.bindings.as_mut()[j].state = LeaseState::Released;
        Outcome::Released { address }
    }

    /// RFC 2131 sections 3.4 and 4.3.5: a DHCPACK with the parameters of the
    /// client's subnet, sent to its 'ciaddr', with no lease and no address;
    /// the server "MUST NOT check for an existing lease".
    pub(super) fn inform(&self, request: &Request, out: &mut [u8]) -> Outcome {
        let ciaddr = request.header.ciaddr;
        if ciaddr == 0 {
            return Outcome::Silent;
        }
        let pool = match pool_of(self.config.pools, ciaddr) {
            Some(p) => p,
            None => return Outcome::Silent,
        };
        let key = request.key();
        let none = Params::EMPTY;
        match parameters_only(self.config, request, pool, &key, &none, out) {
            Some((length, dest)) => Outcome::Reply { length, dest },
            None => Outcome::Silent,
        }
    }
}
