//! An open that no network could take asks for no memory.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{BindError, ConnectError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet};

fn network() -> OwnedNet {
    let mut device = Loopback::new(Medium::Ip);
    Net::builder(HardwareAddress::Ip, super::secrets_of(1, 2))
        .build(&mut device, Time::ZERO)
        .unwrap()
}

/// What `open` answers, and how many bytes it asked the allocator for.
fn counted<R>(open: impl FnOnce() -> R) -> (R, u64) {
    let before = crate::allocated_bytes();
    let answer = open();
    (answer, crate::allocated_bytes() - before)
}

#[test]
fn a_connect_that_is_refused_for_what_it_asks_takes_no_memory() {
    let mut net = network();
    let remote = (Address::V4([10, 0, 0, 1]), 80);
    let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());

    let (answer, bytes) = counted(|| net.connect(remote, LocalPort::Number(0), buffers, options));
    assert_eq!(
        (answer.err(), bytes),
        (Some(ConnectError::Unaddressable), 0)
    );

    let no_hops = options.hop_limit(Some(0));
    let (answer, bytes) = counted(|| net.connect(remote, LocalPort::Any, buffers, no_hops));
    assert_eq!(
        (answer.err(), bytes),
        (Some(ConnectError::InvalidOption), 0)
    );
}

#[test]
fn a_bind_that_is_refused_for_what_it_asks_takes_no_memory() {
    let mut net = network();
    let (buffers, options) = (UdpBuffers::new(), UdpOptions::new());

    let (answer, bytes) = counted(|| net.bind_udp(LocalPort::Number(0), buffers, options));
    assert_eq!((answer.err(), bytes), (Some(BindError::Unaddressable), 0));

    let no_hops = options.hop_limit(Some(0));
    let (answer, bytes) = counted(|| net.bind_udp(LocalPort::Any, buffers, no_hops));
    assert_eq!((answer.err(), bytes), (Some(BindError::InvalidOption), 0));
}
