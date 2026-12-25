//! Virtual machines that start and stop, each on its own port and network,
//! with one router between them.

use fictionet_net::iface::LinkSources;
use fictionet_net::phy::Device;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr};
use fictionet_router::{Error, OwnedRouter, Port, Router, Slot};

/// The router, with the machines' devices in its ports.
#[derive(Clone)]
pub struct Machines<D> {
    router: OwnedRouter<D>,
}

impl<D: Device> Machines<D> {
    /// Room for `most` machines, none started.
    pub fn new(most: usize) -> Result<Self, Error> {
        let ports = (0..most).map(|_| Port::UNUSED).collect();
        let slots = vec![Slot::EMPTY; 4 * most + 1];
        let router = Router::new(ports, vec![], (), slots)?;
        Ok(Self { router })
    }

    /// Machine `n` starts, with the router at `gateway` on its network.
    pub fn start(
        &mut self,
        n: usize,
        device: D,
        mac: HardwareAddress,
        random: LinkSources,
        gateway: IpCidr,
    ) -> Result<(), Error> {
        let port = Port::new(device, mac, random, &[gateway])?;
        self.router.set_port(n, port)
    }

    /// Machine `n` stops, and its device is dropped.
    pub fn stop(&mut self, n: usize) -> Result<(), Error> {
        self.router.set_port(n, Port::UNUSED)
    }

    /// The device of machine `n`, for the program that runs the machine.
    pub fn device(&mut self, n: usize) -> Option<&mut D> {
        self.router.device_mut(n)
    }

    /// One turn for every machine that runs: when to come back.
    pub fn poll(&mut self, now: Instant) -> Option<Instant> {
        self.router.poll(now);
        self.router.poll_at(now)
    }
}
