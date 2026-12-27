//! A gateway with a server of its own: a `Net` whose device is the router.

use std::error::Error;
use std::io;

use fictionet_core::Address;
use fictionet_net::Route;
use fictionet_net::phy::Device;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr, Ipv4Address};
use fictionet_net::{Limits, Net, Secrets};
use fictionet_router::{LinkSecrets, Port, Router, Slot};

const WAN: usize = 1;

/// `secrets` are the `Net`'s. `wait` sleeps until a
/// device has a frame or the time given has come.
pub fn server<D: Device>(
    (lan, lan_mac, lan_secrets): (D, HardwareAddress, LinkSecrets),
    (wan, wan_mac, wan_secrets): (D, HardwareAddress, LinkSecrets),
    secrets: Secrets,
    mut wait: impl FnMut(Option<Instant>) -> io::Result<Instant>,
) -> Result<(), Box<dyn Error>> {
    let inside = IpCidr::new(Address::V4([198, 51, 100, 1]), 24)?;
    let outside = IpCidr::new(Address::V4([192, 0, 2, 2]), 24)?;
    let provider = Ipv4Address::new(192, 0, 2, 1);
    let mut now = Instant::ZERO;

    let mut router = Router::new(
        [
            Port::new(lan, lan_mac, lan_secrets, &[inside])?,
            Port::new(wan, wan_mac, wan_secrets, &[outside])?,
        ],
        [(WAN, Route::new_ipv4_gateway(provider))],
        (),
        vec![Slot::<1500>::EMPTY; 64],
    )?;

    let limits = Limits::new().tcp_sockets(4);
    let mut net = Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut router, now)?;
    router.attach(&mut net)?;
    let mut listener = net.listen(80)?;

    loop {
        router.poll(now);
        net.poll(now, &mut router);
        if let Some(stream) = net.accept(&mut listener)? {
            net.tcp_mut(&stream).send(b"hello")?;
            net.close(stream)?;
        }
        net.poll(now, &mut router);
        now = wait(
            [router.poll_at(now), net.poll_at(now)]
                .into_iter()
                .flatten()
                .min(),
        )?;
    }
}
