//! Guests share 1,000 packets a second, 100 of them at once.

use std::error::Error;
use std::io;

use fictionet_core::{Address, Cidr};
use fictionet_net::Route;
use fictionet_net::address::{HardwareAddress, Ipv4Address};
use fictionet_net::phy::Device;
use fictionet_net::time::{Duration, Instant};
use fictionet_router::{LinkSecrets, Origin, Packet, Port, Refusal, Router, Rule, Slot};

const GUESTS: usize = 1;
const WAN: usize = 2;

/// Lets a packet from `port` pass once in `every`, up to `burst` ahead of time.
struct Limit {
    port: usize,
    every: Duration,
    burst: Duration,
    next: Instant,
    dropped: u64,
}

impl Rule for Limit {
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        if packet.origin() != Origin::Port(self.port) {
            return Ok(());
        }
        let turn = self.next.max(packet.time());
        if turn - packet.time() > self.burst {
            self.dropped += 1;
            return Err(Refusal::Drop);
        }
        self.next = turn + self.every;
        Ok(())
    }
}

/// `wait` sleeps until a device has a frame or the time given has come.
pub fn limit<D: Device>(
    (lan, lan_mac, lan_secrets): (D, HardwareAddress, LinkSecrets),
    (guests, guests_mac, guests_secrets): (D, HardwareAddress, LinkSecrets),
    (wan, wan_mac, wan_secrets): (D, HardwareAddress, LinkSecrets),
    mut report: impl FnMut(u64),
    mut wait: impl FnMut(Option<Instant>) -> io::Result<Instant>,
) -> Result<(), Box<dyn Error>> {
    let inside = Cidr::new(Address::V4([198, 51, 100, 1]), 24)?;
    let visitors = Cidr::new(Address::V4([203, 0, 113, 1]), 24)?;
    let outside = Cidr::new(Address::V4([192, 0, 2, 2]), 24)?;
    let provider = Ipv4Address::new(192, 0, 2, 1);

    let limit = Limit {
        port: GUESTS,
        every: Duration::from_millis(1),
        burst: Duration::from_millis(100),
        next: Instant::ZERO,
        dropped: 0,
    };

    let ports = [
        Port::new(lan, lan_mac, lan_secrets, &[inside])?,
        Port::new(guests, guests_mac, guests_secrets, &[visitors])?,
        Port::new(wan, wan_mac, wan_secrets, &[outside])?,
    ];
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 64])
        .routes([(WAN, Route::new_ipv4_gateway(provider))])
        .rule(limit)
        .build()?;

    let mut now = Instant::ZERO;
    loop {
        router.poll(now);
        report(router.rule().dropped);
        now = wait(router.poll_at(now))?;
    }
}
