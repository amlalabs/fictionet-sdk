//! One stack at `10.0.0.1` and `fd00::1`, its transports driven by hand.

extern crate std;

use std::vec;

use fictionet_core::Address;
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::Tcp;
use fictionet_layer_udp::Udp;

use super::egress;
use super::harness::{self, Datagrams, Streams};
use crate::{HostStack, IFACE_MAX_ADDR_COUNT, Routing, Upper};

pub const MAC: [u8; 6] = harness::mac(1);
pub const ME4: u32 = 0x0a00_0001;
pub const ME6: u128 = 0xfd00_0000_0000_0000_0000_0000_0000_0001;
pub const YOU6: u128 = 0xfd00_0000_0000_0000_0000_0000_0000_0002;
pub const PORT: u16 = 5000;

/// A stack on `medium` holding `10.0.0.1/24` and, when `v6`, `fd00::1/64`,
/// with no route besides the prefixes, on a device of IP MTU
/// `mtu`, whose link and IP were pulled once under `up`.
pub fn stack(medium: LinkMedium, v6: bool, mtu: usize, up: &mut impl Upper) -> HostStack {
    let mut stack = HostStack::new(
        crate::host_arenas(),
        crate::ip_arenas(1500, 16),
        medium,
        MAC,
        mtu,
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([1; 32]),
            dad: fictionet_core::DadSource::new([2; 32]),
        },
        fictionet_core::Ipv4IdKey::new([3; 32]),
        0,
    )
    .unwrap();
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    addrs4[0] = Cidr4 {
        address: ME4,
        prefix: 24,
    };
    let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
    addrs6[0] = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    assert!(stack.configure(&addrs4, 1, &addrs6, usize::from(v6), &Routing::NONE));
    let _ = stack.poll_maintenance_now(up);
    stack
}

/// A TCP host with an active open from `local` to `remote`, port 80.
pub fn tcp_opening(now: u64, local: Address, remote: Address) -> Tcp<Streams> {
    let mut tcp = harness::tcp(1, 8192, 7);
    let answer = tcp.host_call(
        now,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: local,
            local_port: 40000,
            remote_address: remote,
            remote_port: 80,
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Named(_)));
    tcp
}

/// A UDP layer with one socket bound to `PORT`, sending from `10.0.0.1` or
/// `fd00::1`.
pub fn udp() -> Udp<Datagrams> {
    let mut udp = harness::udp(4, ME4, ME6, 0);
    egress::bind(&mut udp, PORT);
    udp
}

/// Queues one datagram of `len` octets from `source` to `destination`.
pub fn udp_send(
    udp: &mut Udp<Datagrams>,
    now: u64,
    source: Address,
    destination: Address,
    len: usize,
) {
    let data = vec![0x5a; len];
    let mut scratch = [0u8; 16];
    let answer = udp.call(
        now,
        ToUdp::Send(SendRequest {
            src_port: PORT,
            source: Some(source),
            destination,
            dst_port: 4000,
            data: &data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut scratch,
    );
    assert!(answer.is_some());
    assert!(udp.rows[0].tx.len == 1, "the datagram is queued");
}
