//! A gateway between a local network and the internet. The provider routes
//! 198.51.100.0/24 to it.

use std::error::Error;
use std::io;

use fictionet_core::Address;
use fictionet_net::Route;
use fictionet_net::phy::Device;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr, Ipv4Address};
use fictionet_router::{LinkSecrets, Port, Router, Slot};

const WAN: usize = 1;

/// `wait` sleeps until a device has a frame or the time given has come.
pub fn gateway<D: Device>(
    (lan, lan_mac, lan_secrets): (D, HardwareAddress, LinkSecrets),
    (wan, wan_mac, wan_secrets): (D, HardwareAddress, LinkSecrets),
    mut wait: impl FnMut(Option<Instant>) -> io::Result<Instant>,
) -> Result<(), Box<dyn Error>> {
    let inside = IpCidr::new(Address::V4([198, 51, 100, 1]), 24)?;
    let outside = IpCidr::new(Address::V4([192, 0, 2, 2]), 24)?;
    let provider = Ipv4Address::new(192, 0, 2, 1);

    let mut router = Router::new(
        [
            Port::new(lan, lan_mac, lan_secrets, &[inside])?,
            Port::new(wan, wan_mac, wan_secrets, &[outside])?,
        ],
        [(WAN, Route::new_ipv4_gateway(provider))],
        (),
        vec![Slot::<1500>::EMPTY; 64],
    )?;

    let mut now = Instant::ZERO;
    loop {
        router.poll(now);
        now = wait(router.poll_at(now))?;
    }
}
