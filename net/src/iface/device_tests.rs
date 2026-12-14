//! The byte-slice [`Device`](crate::phy::Device): frames lent in place,
//! padding written over storage used before, and a full ring.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::iface::{Config, Interface, SocketSet, SocketStorage};
use crate::phy::{Device, FixedLoopback, Medium};
use crate::socket::udp;
use crate::time::Instant;
use crate::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address};

const MTU: usize = 1514;

/// Fills every slot of `device` with `0xee`, then frees them all, so each
/// frame sent next lands on storage that holds old bytes.
fn dirty<const N: usize>(device: &mut FixedLoopback<N, MTU>) {
    for _ in 0..N {
        device.transmit(Instant::ZERO, MTU).unwrap().fill(0xee);
        device.send();
    }
    assert!(device.transmit(Instant::ZERO, MTU).is_none());
    for _ in 0..N {
        assert!(device.receive(Instant::ZERO).is_some());
        device.release();
    }
    assert_eq!(device.queued(), 0);
}

fn interface<const N: usize>(device: &mut FixedLoopback<N, MTU>) -> Interface {
    let mac = EthernetAddress([2, 0, 0, 0, 0, 1]);
    Interface::new(
        Config::for_test(HardwareAddress::Ethernet(mac), 7),
        device,
        Instant::ZERO,
    )
}

/// The bootstrap datagram of `ordinary_udp_bootstrap_binding_is_exclusive_and_revocable`:
/// "bootstrap" from 0.0.0.0:68 to 255.255.255.255:67, a 51-octet frame
/// padded to 60.
fn bootstrap_metadata() -> udp::UdpMetadata {
    udp::UdpMetadata {
        endpoint: IpEndpoint::new(IpAddress::Ipv4(Ipv4Address::BROADCAST), 67),
        local_address: Some(IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)),
        meta: crate::phy::PacketMeta::default(),
    }
}

fn assert_bootstrap(frame: &[u8], payload: &[u8]) {
    assert_eq!(frame.len(), 60);
    assert_eq!(&frame[30..34], &[255, 255, 255, 255]);
    assert_eq!(&frame[42..42 + payload.len()], payload);
    assert!(
        frame[42 + payload.len()..].iter().all(|&b| b == 0),
        "padding must be zero: {:02x?}",
        &frame[42 + payload.len()..]
    );
}

#[test]
fn the_device_lends_its_own_slots() {
    let mut device = FixedLoopback::<2, MTU>::new(Medium::Ethernet);
    let out = device.transmit(Instant::ZERO, 60).unwrap();
    out.fill(7);
    let slot = out.as_ptr();
    device.send();
    let frame = device.receive(Instant::ZERO).unwrap();
    assert_eq!(frame.as_ptr(), slot, "received in place, not copied");
    assert_eq!(frame, &[7; 60][..]);
    // Until released, the frame stays the one received.
    assert_eq!(device.receive(Instant::ZERO).unwrap().as_ptr(), slot);
    device.release();
    assert!(device.receive(Instant::ZERO).is_none());

    // A transmit not followed by send sends nothing.
    device.transmit(Instant::ZERO, 60).unwrap().fill(9);
    assert_eq!(device.queued(), 0);
    assert!(device.receive(Instant::ZERO).is_none());
}

#[test]
fn padding_is_zero_on_dirty_reused_slots() {
    let mut device = FixedLoopback::<4, MTU>::new(Medium::Ethernet);
    let mut iface = interface(&mut device);
    dirty(&mut device);

    // An ARP request (42 octets, the link's own frame) padded to 60.
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24))
            .unwrap();
    });
    let mut storage = [SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let mut tx_meta = [udp::PacketMetadata::EMPTY; 1];
    let mut tx = [0; 64];
    let handle = sockets.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut [][..], &mut [][..]),
        udp::PacketBuffer::new(&mut tx_meta[..], &mut tx[..]),
    ));
    let socket = sockets.get_mut::<udp::Socket<'_>>(handle);
    socket.bind(5000).unwrap();
    socket
        .send_slice(b"x", IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 9))
        .unwrap();
    let _ = iface.poll(Instant::ZERO, &mut device, &mut sockets);
    let frame = device.receive(Instant::ZERO).expect("ARP request");
    assert_eq!(&frame[12..14], &[0x08, 0x06], "ARP");
    assert_eq!(frame.len(), 60);
    assert!(frame[42..].iter().all(|&b| b == 0), "{:02x?}", &frame[42..]);
    device.release();
}

#[test]
fn padding_is_zero_on_a_dirty_slot_for_a_short_datagram() {
    let mut device = FixedLoopback::<4, MTU>::new(Medium::Ethernet);
    let mut iface = interface(&mut device);
    dirty(&mut device);

    let mut storage = [SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let mut tx_meta = [udp::PacketMetadata::EMPTY; 1];
    let mut tx = [0; 64];
    let client = sockets.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut [][..], &mut [][..]),
        udp::PacketBuffer::new(&mut tx_meta[..], &mut tx[..]),
    ));
    sockets.get_mut::<udp::Socket<'_>>(client).bind(68).unwrap();
    sockets.permit_ipv4_bootstrap(client).unwrap();
    sockets
        .get_mut::<udp::Socket<'_>>(client)
        .send_slice(b"bootstrap", bootstrap_metadata())
        .unwrap();
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    let frame = device.receive(Instant::ZERO).expect("bootstrap datagram");
    assert_bootstrap(frame, b"bootstrap");
    device.release();
}

#[test]
fn a_full_ring_holds_the_datagram_until_a_slot_frees() {
    let mut device = FixedLoopback::<1, MTU>::new(Medium::Ethernet);
    let mut iface = interface(&mut device);
    dirty(&mut device);

    let mut storage = [SocketStorage::EMPTY];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let mut tx_meta = [udp::PacketMetadata::EMPTY; 2];
    let mut tx = [0; 64];
    let client = sockets.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut [][..], &mut [][..]),
        udp::PacketBuffer::new(&mut tx_meta[..], &mut tx[..]),
    ));
    sockets.get_mut::<udp::Socket<'_>>(client).bind(68).unwrap();
    sockets.permit_ipv4_bootstrap(client).unwrap();
    for payload in [&b"first"[..], &b"second"[..]] {
        sockets
            .get_mut::<udp::Socket<'_>>(client)
            .send_slice(payload, bootstrap_metadata())
            .unwrap();
    }

    // One slot: the first datagram goes, the second ("second", 6 octets)
    // waits in the socket.
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    assert_eq!(device.queued(), 1);
    assert_eq!(sockets.get::<udp::Socket<'_>>(client).send_queue(), 6);
    // Polling again with the ring still full sends nothing and loses nothing.
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    assert_eq!(device.queued(), 1);
    assert_eq!(sockets.get::<udp::Socket<'_>>(client).send_queue(), 6);

    let frame = device.receive(Instant::ZERO).expect("first datagram");
    assert_bootstrap(frame, b"first");
    device.release();

    // The slot freed: the second goes into it.
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    assert_eq!(sockets.get::<udp::Socket<'_>>(client).send_queue(), 0);
    let frame = device.receive(Instant::ZERO).expect("second datagram");
    assert_bootstrap(frame, b"second");
    device.release();
    assert!(device.receive(Instant::ZERO).is_none());
}
