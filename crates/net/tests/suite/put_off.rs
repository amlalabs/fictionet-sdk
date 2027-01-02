//! A device takes one frame a poll, and the unit that stands first in TCP or
//! UDP goes to a host that answers no ARP request. The other transport always
//! has something to send. What stands behind that unit still goes.

use super::accept_wire::{ISS, SYN, Wire, read, sum};
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet};

pub const HOST: [u8; 4] = [10, 0, 0, 1];
pub const PEER: [u8; 4] = [10, 0, 0, 9];
const SILENT: [u8; 4] = [10, 0, 0, 77];

pub const fn mac(last: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, last]
}

/// A frame from the peer to the host.
pub fn frame(kind: u16, body: &[u8]) -> Vec<u8> {
    let mut frame = [&mac(1)[..], &mac(9), &kind.to_be_bytes(), body].concat();
    frame.resize(frame.len().max(60), 0);
    frame
}

/// A packet from `source` to the host, by way of the peer.
pub fn ipv4(source: [u8; 4], protocol: u8, body: &[u8]) -> Vec<u8> {
    let [high, low] = (20 + body.len() as u16).to_be_bytes();
    let mut p = vec![0x45, 0, high, low, 0, 0, 0x40, 0, 64, protocol, 0, 0];
    p.extend(source);
    p.extend(HOST);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(body);
    frame(0x0800, &p)
}

pub fn arp_request() -> Vec<u8> {
    let head = [0, 1, 8, 0, 6, 4, 0, 1];
    let body = [&head[..], &mac(9), &PEER, &[0; 6], &HOST].concat();
    frame(0x0806, &body)
}

/// A SYN to a port nothing listens on: TCP owes `source` a reset.
fn stray_syn(source: [u8; 4]) -> Vec<u8> {
    let mut s = [&[3, 232, 0, 7][..], &ISS.to_be_bytes(), &[0; 4]].concat();
    s.extend([0x50, SYN, 0x10, 0, 0, 0, 0, 0]);
    let check = sum(&[&source, &HOST, &[0, 6, 0, 20], &s]);
    s[16..18].copy_from_slice(&check.to_be_bytes());
    ipv4(source, 6, &s)
}

/// A host that knows the peer's link address.
fn host() -> (OwnedNet, Wire) {
    let mut wire = Wire::new(Medium::Ethernet);
    let hardware = HardwareAddress::Ethernet(EthernetAddress(mac(1)));
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .build(&mut wire, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4(HOST), 24).unwrap()])
        .unwrap();
    wire.rx.push(arp_request());
    net.poll(Time::ZERO, &mut wire);
    wire.tx.clear();
    (net, wire)
}

/// The poll, of 20 with one frame each, in which the first frame goes that
/// `is` names. `before` comes before each poll.
fn poll_of(
    net: &mut OwnedNet,
    wire: &mut Wire,
    mut before: impl FnMut(&mut OwnedNet, &mut Wire),
    is: fn(&[u8]) -> bool,
) -> Option<u64> {
    (1..=20).find(|&t| {
        before(net, wire);
        wire.room = 1;
        net.poll(Time::from_millis(t), wire);
        wire.tx.drain(..).any(|f| f[12..14] == [8, 0] && is(&f))
    })
}

#[test]
fn a_dial_goes_behind_a_reset_put_off() {
    let (mut net, mut wire) = host();
    let busy = net
        .bind_udp(1000, UdpBuffers::new(), UdpOptions::new())
        .unwrap();
    let to = Endpoint::new(Address::V4(PEER), 80);
    let _dial = net
        .connect(to, LocalPort::Any, TcpBuffers::new(), TcpOptions::new())
        .unwrap();
    wire.rx.push(stray_syn(SILENT));
    let datagrams = |net: &mut OwnedNet, _: &mut Wire| {
        let to = (Address::V4(PEER), 2000);
        while net.udp_mut(&busy).send_to(&[7], to).is_ok() {}
    };
    let went = poll_of(&mut net, &mut wire, datagrams, |f| {
        f[23] == 6 && read(&f[14..]).unwrap().1.flags == SYN
    });
    println!("the SYN went at poll {went:?}");
    assert!(went.is_some_and(|poll| poll <= 4), "{went:?}");
}

#[test]
fn a_datagram_goes_behind_one_put_off() {
    let (mut net, mut wire) = host();
    for (port, to) in [(1000, SILENT), (1001, PEER)] {
        let socket = net
            .bind_udp(port, UdpBuffers::new(), UdpOptions::new())
            .unwrap();
        let to = (Address::V4(to), 2000);
        net.udp_mut(&socket).send_to(&[7], to).unwrap();
    }
    let resets = |_: &mut OwnedNet, wire: &mut Wire| wire.rx.push(stray_syn(PEER));
    let went = poll_of(&mut net, &mut wire, resets, |f| f[23] == 17);
    println!("the datagram went at poll {went:?}");
    assert!(went.is_some_and(|poll| poll <= 4), "{went:?}");
}
