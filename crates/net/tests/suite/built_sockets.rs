//! What a new network holds, on memory it owns and on memory it is lent: as
//! many free sockets as its limits say. The layers refuse an arena shorter
//! than the layout, so a network that is made has none; one that is longer
//! cannot be seen through a public call.

use fictionet_core::{Address, Cidr};
use fictionet_net::error::{BindError, ListenError};
use fictionet_net::phy::{FixedLoopback, Medium};
use fictionet_net::socket::{Endpoint, LocalPort};
use fictionet_net::time::Instant;
use fictionet_net::wire::HardwareAddress;
use fictionet_net::{Limits, Net, net_storage};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

/// Every number differs, so no two lengths can be swapped unseen.
const LIMITS: Limits = Limits::new()
    .tcp_sockets(3)
    .tcp_receive_bytes(1024)
    .tcp_send_bytes(512)
    .udp_sockets(2)
    .udp_datagrams(5)
    .udp_queue_bytes(1536);
net_storage!(ram, LIMITS);

type Device = FixedLoopback<8, 1500>;

fn every_socket_is_free<TM: TcpMemory, UM: UdpMemory>(net: &mut Net<TM, UM>) {
    let here = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(here, 24).unwrap()]).unwrap();
    let streams: Vec<_> = (0..3)
        .map(|i| {
            net.connect(Endpoint::new(here, 80 + i), LocalPort::Any)
                .unwrap()
        })
        .collect();
    assert_eq!(net.listen(99).err(), Some(ListenError::Full));
    for stream in &streams {
        let status = net.tcp(stream).status().unwrap();
        assert_eq!((status.recv_capacity, status.send_capacity), (1024, 512));
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
    let sockets: Vec<_> = (0..2).map(|i| net.bind_udp(53 + i).unwrap()).collect();
    assert_eq!(net.bind_udp(99).err(), Some(BindError::Full));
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
    let mut owned = Net::builder(HardwareAddress::Ip, secrets(), LIMITS)
        .build(&mut device, Instant::ZERO)
        .unwrap();
    every_socket_is_free(&mut owned);

    let mut buffers = ram::Buffers::new();
    let mut rows = ram::Rows::new();
    let mut lent = Net::builder(HardwareAddress::Ip, secrets(), LIMITS)
        .build_in(rows.storage(&mut buffers), &mut device, Instant::ZERO)
        .unwrap();
    every_socket_is_free(&mut lent);
}
