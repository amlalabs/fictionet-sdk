// The hidden first line of the examples in the documentation includes this
// file: a router to try one call on.

use fictionet_core::{Address, Cidr};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::address::HardwareAddress;
use fictionet_router::{Error, LinkSecrets, OwnedRouter, Port, Router, Slot};

/// The secrets of a port, fixed, so that the examples repeat.
fn secrets() -> Result<LinkSecrets, getrandom::Error> {
    Ok(LinkSecrets { neighbor_times: [1; 32], duplicate_address_nonces: [2; 32] })
}

/// A port with this address, on a network of 256 addresses.
fn port(address: [u8; 4]) -> Result<Port<Loopback>, Box<dyn std::error::Error>> {
    let device = Loopback::new(Medium::Ip).with_mtu(1500);
    let network = Cidr::new(Address::V4(address), 24)?;
    Ok(Port::new(device, HardwareAddress::Ip, secrets()?, &[network])?)
}

/// A router between two networks, with a third port that is not in use.
fn router() -> Result<OwnedRouter<Loopback>, Box<dyn std::error::Error>> {
    let ports = vec![port([10, 0, 1, 1])?, port([10, 0, 2, 1])?, Port::UNUSED];
    Ok(Router::builder(ports, vec![Slot::EMPTY; 16]).routes(vec![]).build()?)
}
