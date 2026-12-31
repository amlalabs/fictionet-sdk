//! What a new network holds, on a heap that makes no table larger and on
//! memory it is lent: as many free sockets as was asked.

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{BindError, ListenError};
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::phy::{FixedLoopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::allocator::Ledger;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(1024).send_bytes(512);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(5).bytes(1536);

/// Every number differs, so no two lengths can be swapped unseen.
const LIMITS: Limits<'_> = Limits::new().tcp(&[(3, TCP)]).udp(&[(2, UDP)]);

type Device = FixedLoopback<8, 1500>;

fn every_socket_is_free<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
) {
    let here = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(here, 24).unwrap()]).unwrap();
    let streams: Vec<_> = (0..3)
        .map(|i| {
            net.connect(
                Endpoint::new(here, 80 + i),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap()
        })
        .collect();
    assert_eq!(
        net.listen(99, 1, TCP, TcpOptions::new()).err(),
        Some(ListenError::Full)
    );
    for stream in &streams {
        let status = net.tcp(stream).status().unwrap();
        assert_eq!((status.recv_capacity, status.send_capacity), (1024, 512));
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
    let sockets: Vec<_> = (0..2)
        .map(|i| net.bind_udp(53 + i, UDP, UdpOptions::new()).unwrap())
        .collect();
    assert_eq!(
        net.bind_udp(99, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
    for socket in &sockets {
        let status = net.udp(socket).status().unwrap();
        assert_eq!(
            (status.packet_recv_capacity, status.packet_send_capacity),
            (5, 5)
        );
        assert_eq!(
            (status.payload_recv_capacity, status.payload_send_capacity),
            (1536, 1536)
        );
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
}

#[test]
fn a_built_network_has_every_socket_of_its_limits_free() {
    let secrets = || super::secrets_of(1, 1);
    let mut device = Device::new(Medium::Ip);
    let heap = Ledger::new(usize::MAX);
    let mut owned = Net::builder(HardwareAddress::Ip, secrets())
        .tcp_capacity(3)
        .udp_capacity(2)
        .allocator(&heap)
        .build(&mut device, Instant::ZERO)
        .unwrap();
    heap.keep_tables();
    every_socket_is_free(&mut owned);

    let mut memory = super::memory::octets_for(&LIMITS);
    let mut lent = Net::builder_in(HardwareAddress::Ip, secrets(), LIMITS)
        .build_in(&mut memory, &mut device, Instant::ZERO)
        .unwrap();
    every_socket_is_free(&mut lent);
}
