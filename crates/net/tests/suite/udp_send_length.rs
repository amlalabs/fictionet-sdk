//! A datagram length that no send queue holds is refused, whatever it is:
//! also one whose sum with the queue's tail is past `usize::MAX`. On a link
//! too small for IPv6 (RFC 8200 section 5) an IPv6 send is refused as
//! `Unaddressable` before the queue. On owned and on borrowed memory.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv6Address};
use fictionet_net::error::UdpSendError;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const LIMITS: Limits<'_> = Limits::new().udp(&[(1, UDP)]);

/// A link of IP MTU `mtu` that keeps what it is given and brings nothing.
struct Port {
    mtu: usize,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: self.mtu,
            ..DeviceCapabilities::default()
        }
    }
}

/// One datagram of 3 octets waits, so the queue's tail is 3. `len` is then
/// refused with `refusal` by each call that takes a length, and leaves the
/// queue, its room and the place reserved before as they were.
fn refused<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    port: &mut Port,
    len: usize,
    refusal: UdpSendError,
) {
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let u = net.bind_udp(7000, UDP, UdpOptions::new()).unwrap();
    net.poll(Instant::ZERO, port);
    let four = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let six = Endpoint::new(
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
        80,
    );
    net.udp_mut(&u).send_to(b"one", four).unwrap();
    net.udp_mut(&u)
        .reserve(3, four)
        .unwrap()
        .copy_from_slice(b"two");
    assert_eq!(net.udp_mut(&u).reserve(len, six).err(), Some(refusal));
    net.udp_mut(&u).commit().unwrap();
    let mut asked = false;
    let r = net.udp_mut(&u).send_to_with(len, six, |_| {
        asked = true;
        Some(())
    });
    assert_eq!((r, asked), (Err(refusal), false));
    net.udp_mut(&u).send_to(b"three", four).unwrap();
    port.sent.clear();
    for ms in 0..4 {
        net.poll(Instant::from_millis(ms), port);
    }
    let data: Vec<&[u8]> = port.sent.iter().map(|p| &p[28..]).collect();
    assert_eq!(data, [&b"one"[..], b"two", b"three"]);
}

fn on_each_memory(mtu: usize, len: usize, refusal: UdpSendError) {
    let secrets = || super::secrets_of(1, 1);
    let port = || Port {
        mtu,
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut p = port();
    let mut net = Net::builder(HardwareAddress::Ip, secrets())
        .build(&mut p, Instant::ZERO)
        .unwrap();
    refused(&mut net, &mut p, len, refusal);

    let mut p = port();
    let mut memory = super::memory::octets_for(&LIMITS);
    let mut net = Net::builder_in(HardwareAddress::Ip, secrets(), LIMITS)
        .build_in(&mut memory, &mut p, Instant::ZERO)
        .unwrap();
    refused(&mut net, &mut p, len, refusal);
}

#[test]
fn the_longest_length_is_refused() {
    for mtu in [68, 576, 1279] {
        on_each_memory(mtu, usize::MAX, UdpSendError::Unaddressable);
    }
}

#[test]
fn the_longest_length_but_one_is_refused() {
    for mtu in [68, 576, 1279] {
        on_each_memory(mtu, usize::MAX - 1, UdpSendError::Unaddressable);
    }
}

/// `usize::MAX - 3` is the first length whose sum with the tail 3 is a
/// `usize`; with the tail 6, after the second datagram, its sum is not.
#[test]
fn lengths_around_the_first_whose_sum_fits_are_refused() {
    for len in usize::MAX - 8..=usize::MAX - 2 {
        on_each_memory(1279, len, UdpSendError::Unaddressable);
    }
}

/// With IPv6 on, its datagram size refuses the length before the queue.
#[test]
fn a_link_of_1280_octets_refuses_by_the_datagram_size() {
    for len in [usize::MAX, usize::MAX - 1, usize::MAX - 3] {
        on_each_memory(1280, len, UdpSendError::TooLarge);
    }
}

/// A datagram the link never sends is refused at the call also before the
/// first poll: the sizes are the interface's from the moment the network
/// is built. The longest one that fits is taken and goes.
#[test]
fn a_datagram_too_long_for_the_link_is_refused_before_the_first_poll() {
    for mtu in [576, 1500] {
        for longer in [0, 1] {
            let mut port = Port {
                mtu,
                frame: Vec::new(),
                sent: Vec::new(),
            };
            let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
                .build(&mut port, Instant::ZERO)
                .unwrap();
            net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
                .unwrap();
            let u = net.bind_udp(7000, UDP, UdpOptions::new()).unwrap();
            let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
            let data = vec![7; mtu - 28 + longer];
            let answer = net.udp_mut(&u).send_to(&data, to);
            net.poll(Instant::ZERO, &mut port);
            let sent: Vec<usize> = port.sent.iter().map(Vec::len).collect();
            if longer == 0 {
                assert_eq!((answer, sent), (Ok(()), vec![mtu]), "mtu {mtu}");
            } else {
                assert_eq!(
                    (answer, sent),
                    (Err(UdpSendError::TooLarge), vec![]),
                    "mtu {mtu}"
                );
            }
        }
    }
}

/// The same for the broadcast a host sends before it has an address.
#[test]
fn a_bootstrap_broadcast_too_long_for_the_link_is_refused_before_the_first_poll() {
    let mut port = Port {
        mtu: 1500,
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .acquiring()
        .build(&mut port, Instant::ZERO)
        .unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    assert_eq!(
        net.send_broadcast(&s, 67, &[0; 1473]).err(),
        Some(UdpSendError::TooLarge)
    );
}
