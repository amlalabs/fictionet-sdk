//! A socket set holds TCP, UDP, `DHCPv4` and DNS sockets together.
#![cfg(all(feature = "socket-dhcpv4", feature = "socket-dns"))]
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::iface::{SocketSet, SocketStorage};
use fictionet_net::socket::dns::{self, DnsQuery};
use fictionet_net::socket::{Socket as AnySocket, dhcpv4, tcp, udp};
use fictionet_net::wire::{IpAddress, Ipv4Address};

const DNS1: Ipv4Address = Ipv4Address::new(1, 1, 1, 1);

#[test]
fn socket_set_holds_tcp_udp_dhcpv4_and_dns_together() {
    let mut storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut set = timed(SocketSet::new(&mut storage[..]));

    let mut tcp_rx = [0u8; 64];
    let mut tcp_tx = [0u8; 64];
    let mut udp_rm = [udp::PacketMetadata::EMPTY; 2];
    let mut udp_rp = [0u8; 64];
    let mut udp_tm = [udp::PacketMetadata::EMPTY; 2];
    let mut udp_tp = [0u8; 64];
    let mut dns_slots: [Option<DnsQuery>; 2] = [const { None }; 2];

    let h_tcp = set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut tcp_rx[..]),
        tcp::SocketBuffer::new(&mut tcp_tx[..]),
    ));
    let h_udp = set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut udp_rm[..], &mut udp_rp[..]),
        udp::PacketBuffer::new(&mut udp_tm[..], &mut udp_tp[..]),
    ));
    let h_dhcp = set.add(dhcpv4::Socket::new());
    let h_dns = set.add(dns::Socket::new(
        &[IpAddress::Ipv4(DNS1)],
        &mut dns_slots[..],
    ));

    let mut kinds = [0usize; 4];
    for (_, sock) in set.iter() {
        match sock {
            AnySocket::Tcp(_) => kinds[0] += 1,
            AnySocket::Udp(_) => kinds[1] += 1,
            AnySocket::Dhcpv4(_) => kinds[2] += 1,
            AnySocket::Dns(_) => kinds[3] += 1,
        }
    }
    assert_eq!(kinds, [1, 1, 1, 1]);

    assert!(matches!(set.remove(h_dhcp), AnySocket::Dhcpv4(_)));
    assert!(matches!(set.remove(h_dns), AnySocket::Dns(_)));
    assert_eq!(set.iter().count(), 2);
    assert_eq!(
        set.get::<tcp::Socket<'_>>(h_tcp).state(),
        tcp::State::Closed
    );
    assert!(!set.get::<udp::Socket<'_>>(h_udp).is_open());
}

/// `set` with the DNS timers its DNS sockets need; the server idle timeout
/// is the test's own choice.
fn timed(mut set: SocketSet<'_>) -> SocketSet<'_> {
    assert!(set.set_dns_timers(dns_timers(1_000)));
    set
}

/// The DNS timers with the server idle timeout `ms`.
const fn dns_timers(ms: u64) -> dns::DnsTimers {
    dns::DnsTimers::new(ms)
}
