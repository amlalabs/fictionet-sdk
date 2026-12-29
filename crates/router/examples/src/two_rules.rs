//! Two rules put together: guests stay out of the local network, and open no
//! SSH anywhere.

use std::error::Error;
use std::io;

use fictionet_core::{Address, Cidr};
use fictionet_net::Route;
use fictionet_net::address::{HardwareAddress, IpProtocol, Ipv4Address};
use fictionet_net::phy::Device;
use fictionet_net::time::Instant;
use fictionet_router::{Hop, LinkSecrets, Origin, Packet, Port, Refusal, Router, Slot};

const LAN: usize = 0;
const GUESTS: usize = 1;
const WAN: usize = 2;

fn guests_stay_out(packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
    match (packet.origin(), hop) {
        (Origin::Port(GUESTS), Hop::Port { port: LAN, .. }) => Err(Refusal::Drop),
        _ => Ok(()),
    }
}

fn no_ssh_for_guests(packet: &mut Packet<'_>, _: &mut Hop) -> Result<(), Refusal> {
    if packet.origin() != Origin::Port(GUESTS) || packet.protocol()? != IpProtocol::Tcp {
        return Ok(());
    }
    match packet.flow()? {
        Some(flow) if flow.destination.port == 22 => Err(Refusal::Reject),
        _ => Ok(()),
    }
}

/// `wait` sleeps until a device has a frame or the time given has come.
pub fn two_rules<D: Device>(
    (lan, lan_mac, lan_secrets): (D, HardwareAddress, LinkSecrets),
    (guests, guests_mac, guests_secrets): (D, HardwareAddress, LinkSecrets),
    (wan, wan_mac, wan_secrets): (D, HardwareAddress, LinkSecrets),
    mut wait: impl FnMut(Option<Instant>) -> io::Result<Instant>,
) -> Result<(), Box<dyn Error>> {
    let inside = Cidr::new(Address::V4([198, 51, 100, 1]), 24)?;
    let visitors = Cidr::new(Address::V4([203, 0, 113, 1]), 24)?;
    let outside = Cidr::new(Address::V4([192, 0, 2, 2]), 24)?;
    let provider = Ipv4Address::new(192, 0, 2, 1);

    let ports = [
        Port::new(lan, lan_mac, lan_secrets, &[inside])?,
        Port::new(guests, guests_mac, guests_secrets, &[visitors])?,
        Port::new(wan, wan_mac, wan_secrets, &[outside])?,
    ];
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes([(WAN, Route::new_ipv4_gateway(provider))])
        .rule((guests_stay_out, no_ssh_for_guests))
        .build()?;

    let mut now = Instant::ZERO;
    loop {
        router.poll(now);
        now = wait(router.poll_at(now))?;
    }
}
