//! The router as the device of its own `Net`.

use fictionet_core::{Address, Cidr};
use fictionet_net::Net;
use fictionet_net::memory::LinkMemory;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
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
    everything_by(Address::V4([169, 254, 0, 1])),
    everything_by(Address::v6(0xfe80 << 112 | 1)),
];

/// The route of all packets by the machine `router`.
const fn everything_by(router: Address) -> Route {
    Route {
        cidr: match router {
            Address::V4(_) => Cidr::ANY_V4,
            Address::V6(_) => Cidr::ANY_V6,
        },
        via_router: router,
        preferred_until: None,
        expires_at: None,
    }
}

/// The addresses a `Net` gets.
struct List {
    cidrs: [Cidr; IFACE_MAX_ADDR_COUNT],
    len: usize,
}

impl List {
    /// Adds the addresses of `used` but the link-local ones.
    fn add_all<D>(&mut self, used: &Used<D>) -> Result<(), Error> {
        let own = used.own();
        let mut at = 0;
        while at < own.len() {
            if !is_link_local(own[at].address()) {
                self.add(own[at])?;
            }
            at += 1;
        }
        Ok(())
    }

    /// Puts `new` at the end, unless its address is listed.
    const fn add(&mut self, new: Cidr) -> Result<(), Error> {
        let mut at = 0;
        while at < self.len {
            if same(self.cidrs[at].address(), new.address()) {
                return Ok(());
            }
            at += 1;
        }
        if self.len >= self.cidrs.len() {
            return Err(Error::Address);
        }
        self.cidrs[self.len] = new;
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
    /// Gives the router sockets of its own: `net` gets the router's addresses, and sends
    /// everything by it.
    ///
    /// Make the `Net` with the router as its device, then attach it. In your loop, poll both:
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut router = router()?;
    /// use fictionet_net::{Limits, Net};
    /// # let secrets = fictionet_net::Secrets {
    /// #     tcp_sequence_numbers: [1; 32],
    /// #     tcp_ports: [2; 32],
    /// #     udp_ports: [3; 32],
    /// #     ipv4_identifications: [4; 32],
    /// #     neighbor_times: [5; 32],
    /// #     duplicate_address_nonces: [6; 32],
    /// # };
    ///
    /// let limits = Limits::new().tcp_sockets(4);
    /// let mut net = Net::builder(HardwareAddress::Ip, secrets, limits)
    ///     .build(&mut router, Instant::ZERO)?;
    /// router.attach(&mut net)?;
    /// let mut listener = net.listen(80)?;
    ///
    /// # for ms in 0..3 {
    /// # let now = Instant::from_millis(ms);
    /// // One turn of the loop:
    /// router.poll(now);
    /// net.poll(now, &mut router);
    /// if let Some(stream) = net.accept(&mut listener)? {
    ///     net.tcp_mut(&stream).send(b"hello")?;
    ///     net.close(stream)?;
    /// }
    /// net.poll(now, &mut router); // hands what was sent to the router
    /// let sleep_until = [router.poll_at(now), net.poll_at(now)].into_iter().flatten().min();
    /// # let _ = sleep_until;
    /// # }
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// Call `attach` again after a change of the router's addresses. The router goes on
    /// answering `ping` itself. The `Net` does not get the router's link-local addresses,
    /// because it could not say at which port they are.
    ///
    /// # Errors
    ///
    /// [`Error::Address`]: the router has more addresses than one `Net` takes, four of IPv4 and
    /// four of IPv6.
    pub fn attach<
        TM: TcpMemory,
        UM: UdpMemory,
        LM: LinkMemory,
        const RB: usize,
        const MB: usize,
    >(
        &self,
        net: &mut Net<TM, UM, LM, RB, MB>,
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
            cidrs: [Cidr::ANY_V4; IFACE_MAX_ADDR_COUNT],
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

/// The router as the device of its own `Net`, which carries bare IP packets: see
/// [`attach`](Self::attach).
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
