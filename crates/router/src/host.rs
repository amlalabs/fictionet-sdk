//! The router as the device of its own `Net`.

use fictionet_core::Address;
use fictionet_layer_ip::GivenCidr;
use fictionet_net::Net;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{IpAddress, IpCidr};
use fictionet_net::{IFACE_MAX_ADDR_COUNT, Route};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use crate::header;
use crate::interface::{Port, Used};
use crate::kinds::{is_link_local, same};
use crate::memory::Slot;
use crate::queue::Place;
use crate::room::Room;
use crate::{Error, Hop, Origin, Router, Rule};

/// The routes of the `Net`: all it sends goes to the router. The router looks
/// up the way of each packet itself, so the next hop is written nowhere.
const ROUTES: [Route; 2] = [
    everything_by(IpAddress::v4(169, 254, 0, 1)),
    everything_by(IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, 1)),
];

/// The route of all packets by the machine `router`.
const fn everything_by(router: IpAddress) -> Route {
    let any = match router {
        IpAddress::Ipv4(_) => IpAddress::v4(0, 0, 0, 0),
        IpAddress::Ipv6(_) => IpAddress::v6(0, 0, 0, 0, 0, 0, 0, 0),
    };
    Route {
        cidr: all_like(any),
        via_router: router,
        preferred_until: None,
        expires_at: None,
    }
}

/// The prefix of every address of the family of `any`.
const fn all_like(any: IpAddress) -> IpCidr {
    match IpCidr::new(any, 0) {
        Ok(cidr) => cidr,
        Err(_) => panic!("no prefix is shorter"),
    }
}

/// What fills a list where no address is.
const NONE: IpCidr = all_like(IpAddress::v4(0, 0, 0, 0));

/// The addresses a `Net` gets.
struct List {
    cidrs: [IpCidr; IFACE_MAX_ADDR_COUNT],
    len: usize,
}

impl List {
    /// Adds the addresses of `used` but the link-local ones.
    fn add_all<D>(&mut self, used: &Used<D>) -> Result<(), Error> {
        let own = used.own();
        let mut at = 0;
        while at < own.len() {
            if !is_link_local(own[at].address) {
                self.add(own[at])?;
            }
            at += 1;
        }
        Ok(())
    }

    /// Puts `cidr` at the end, unless its address is listed.
    fn add(&mut self, new: GivenCidr) -> Result<(), Error> {
        let mut at = 0;
        while at < self.len {
            if same(Address::from(self.cidrs[at].address()), new.address) {
                return Ok(());
            }
            at += 1;
        }
        if self.len >= self.cidrs.len() {
            return Err(Error::Address);
        }
        let Ok(cidr) = IpCidr::new(IpAddress::from(new.address), new.prefix_len) else {
            return Err(Error::Address);
        };
        self.cidrs[self.len] = cidr;
        self.len += 1;
        Ok(())
    }
}

impl<Ports, Routes, Slots, R, D, const MTU: usize> Router<Ports, Routes, Slots, R>
where
    Ports: Room<Item = Port<D>>,
    Routes: Room<Item = (usize, Route)>,
    Slots: Room<Item = Slot<MTU>>,
    R: Rule,
    D: Device,
{
    /// Makes `net`, built on this router, the router's own host: it gets the
    /// router's addresses and sends everything to the router. Call it again
    /// after a change of addresses.
    ///
    /// The router answers echo requests itself; `net` gets everything else
    /// that is for the router. It has no link-local address, since it cannot
    /// say on which port.
    ///
    /// # Errors
    ///
    /// `Address`, when the router has more addresses than `net` has room for.
    pub fn attach<TM: TcpMemory, UM: UdpMemory, const RB: usize, const MB: usize>(
        &self,
        net: &mut Net<TM, UM, RB, MB>,
    ) -> Result<(), Error> {
        let list = self.addresses()?;
        let Ok(()) = net.set_ip_addrs(&list.cidrs[..list.len]) else {
            return Err(Error::Address);
        };
        let Ok(()) = net.set_routes(&ROUTES) else {
            return Err(Error::Address);
        };
        Ok(())
    }

    /// The router's addresses but the link-local ones. Those of the port the
    /// default route leaves by are first: a `Net` sends from the first where
    /// no other is on the network of the destination.
    fn addresses(&self) -> Result<List, Error> {
        let mut list = List {
            cidrs: [NONE; IFACE_MAX_ADDR_COUNT],
            len: 0,
        };
        if let Some(used) = self.table.default_port() {
            list.add_all(used)?;
        }
        let ports = self.table.ports.all();
        let mut port = 0;
        while port < ports.len() {
            if let Some(used) = &ports[port].used {
                list.add_all(used)?;
            }
            port += 1;
        }
        Ok(list)
    }

    /// The oldest packet for the router itself.
    fn first_for_host(&self) -> Option<Place> {
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            if matches!(self.queue.slot(place.at).held.hop, Hop::Host) {
                return Some(place);
            }
            next = self.queue.after(place);
            steps += 1;
        }
        None
    }
}

/// The router as the device of its own `Net`: it carries bare IP packets.
impl<Ports, Routes, Slots, R, D, const MTU: usize> Device for Router<Ports, Routes, Slots, R>
where
    Ports: Room<Item = Port<D>>,
    Routes: Room<Item = (usize, Route)>,
    Slots: Room<Item = Slot<MTU>>,
    R: Rule,
    D: Device,
{
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: MTU,
            loopback: false,
        }
    }

    fn receive(&mut self, timestamp: Instant) -> Option<&[u8]> {
        self.table.has_net = true;
        self.free_read();
        self.advance(timestamp);
        match self.first_for_host() {
            None => None,
            Some(place) => {
                self.table.one_goes(self.queue.slot(place.at).origin);
                let _ = self.queue.remove(place);
                self.read_by_net = Some(place.at);
                Some(self.queue.slot(place.at).octets())
            }
        }
    }

    fn release(&mut self) {
        self.free_read();
    }

    /// `None` when every slot is taken and the `Net` has the most: it is told
    /// to wait.
    fn transmit(&mut self, timestamp: Instant, len: usize) -> Option<&mut [u8]> {
        self.advance(timestamp);
        let has_room =
            self.queue.has_free() || matches!(self.table.busiest(Origin::Host), Origin::Port(_));
        self.is_lent = has_room & (len <= MTU);
        if !self.is_lent {
            return None;
        }
        let now = self.table.now;
        let slot = self.queue.at_hand_mut();
        slot.begin(Origin::Host, now);
        Some(slot.room(len))
    }

    /// What stands after the end of the packet is left out.
    fn send(&mut self) {
        if self.is_lent {
            self.is_lent = false;
            let slot = self.queue.at_hand_mut();
            if let Some(seen) = header::read(slot.octets()) {
                let len = seen.octets.len();
                let _ = slot.room(len);
                self.pass(false);
            }
        }
    }
}
