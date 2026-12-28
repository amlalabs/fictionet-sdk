//! A UDP send to an IPv6 peer on a link too small for IPv6 is refused at
//! the call, as a TCP connect there is (`v6_small_link.rs`): "IPv6
//! requires that every link in the Internet have an MTU of 1280 octets or
//! greater" (RFC 8200 section 5), so IPv6 does not run on such a link and
//! the datagram has no way out. Linux turns IPv6 off on a device below
//! 1280 (`addrconf_ifdown` on `NETDEV_CHANGEMTU`), and `sendmsg` to an
//! IPv6 peer fails at the call (`EADDRNOTAVAIL` with no source named,
//! `EINVAL` with `IPV6_PKTINFO`).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr};
use fictionet_net::error::{AddressRefused, UdpSendError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::Endpoint;
use fictionet_net::socket::udp::{DfMode, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::{Limits, Net, UdpMetadata, net_storage};
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

const LIMITS: Limits = Limits::new()
    .tcp_sockets(1)
    .tcp_receive_bytes(512)
    .tcp_send_bytes(512)
    .udp_sockets(1)
    .udp_datagrams(4)
    .udp_queue_bytes(70_000);
net_storage!(ram, LIMITS);

/// A link of IP MTU `mtu` that keeps the frames sent and brings none.
struct Link {
    medium: Medium,
    mtu: usize,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Link {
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
        let header = match self.medium {
            Medium::Ethernet => 14,
            Medium::Ip => 0,
        };
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu + header,
            ..DeviceCapabilities::default()
        }
    }
}

fn check_small_link<TM: TcpMemory, UM: UdpMemory>(
    net: &mut Net<TM, UM>,
    link: &mut Link,
    held: bool,
    polled: bool,
    named_source: bool,
    df_mode: DfMode,
) {
    let ours4 = Address::V4([10, 0, 0, 1]);
    let ours6 = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    let peer4 = Endpoint::new(Address::V4([10, 0, 0, 2]), 5000);
    let peer6 = Endpoint::new(
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
        5000,
    );

    let v4 = Cidr::new(ours4, 24).unwrap();
    net.set_ip_addrs(&[v4]).unwrap();
    if held {
        let v6 = Cidr::new(ours6, 64).unwrap();
        assert_eq!(net.set_ip_addrs(&[v4, v6]), Err(AddressRefused));
        assert_eq!(net.ip_addrs(), &[v4]);
    }
    if polled {
        for ms in 0..30 {
            net.poll(Instant::from_millis(ms * 100), link);
        }
    }

    let socket = net
        .bind_udp_with(4000, UdpOptions::new().df_mode(df_mode))
        .unwrap();

    let to6 = if named_source {
        UdpMetadata::new(peer6, Some(ours6))
    } else {
        UdpMetadata::from(peer6)
    };

    for len in [0usize, 100, 3000, 60_000] {
        let data = vec![7u8; len];
        assert_eq!(
            net.udp_mut(&socket).send_to(&data, to6),
            Err(UdpSendError::Unaddressable),
            "send_to({len}) medium={:?} mtu={} held={held} polled={polled} named={named_source} df={df_mode:?}",
            link.medium,
            link.mtu
        );
        assert_eq!(net.udp(&socket).status().unwrap().send_queue, 0);

        let with_res = net
            .udp_mut(&socket)
            .send_to_with(len, to6, |room| {
                room.fill(7);
                Some(())
            })
            .map(|_| ());
        assert_eq!(
            with_res,
            Err(UdpSendError::Unaddressable),
            "send_to_with({len}) medium={:?} mtu={} held={held} polled={polled} named={named_source} df={df_mode:?}",
            link.medium,
            link.mtu
        );
        assert_eq!(net.udp(&socket).status().unwrap().send_queue, 0);

        assert_eq!(
            net.udp_mut(&socket).reserve(len, to6).err(),
            Some(UdpSendError::Unaddressable),
            "reserve({len}) medium={:?} mtu={} held={held} polled={polled} named={named_source} df={df_mode:?}",
            link.medium,
            link.mtu
        );
    }

    // Even usize::MAX is refused as Unaddressable on a link without IPv6.
    assert_eq!(
        net.udp_mut(&socket).reserve(usize::MAX, to6).err(),
        Some(UdpSendError::Unaddressable)
    );

    // IPv4 still works on the same link.
    let small4 = [7u8; 32];
    assert_eq!(net.udp_mut(&socket).send_to(&small4, peer4), Ok(()));
}

/// On links of IP MTU 68, 576, 1000 and 1279, bare IP and Ethernet, owned and
/// borrowed memory, with or without a refused attempt to add an IPv6 address,
/// source named or not, before and after the first poll, under Want and Do DF
/// modes: every UDP send to an IPv6 peer is refused at the call with
/// `Unaddressable`, and nothing is queued.
#[test]
fn a_udp_send_to_ipv6_on_a_link_below_1280_is_refused_at_the_call() {
    for mtu in [68usize, 576, 1000, 1279] {
        for medium in [Medium::Ip, Medium::Ethernet] {
            let hardware = match medium {
                Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, 1])),
                Medium::Ip => HardwareAddress::Ip,
            };
            for held in [false, true] {
                for polled in [false, true] {
                    for named_source in [false, true] {
                        for df_mode in [DfMode::Want, DfMode::Do] {
                            let mut link = Link {
                                medium,
                                mtu,
                                frame: Vec::new(),
                                sent: Vec::new(),
                            };
                            let mut net = Net::builder(hardware, super::secrets_of(1, 1), LIMITS)
                                .build(&mut link, Instant::ZERO)
                                .unwrap();
                            check_small_link(
                                &mut net,
                                &mut link,
                                held,
                                polled,
                                named_source,
                                df_mode,
                            );

                            let mut link = Link {
                                medium,
                                mtu,
                                frame: Vec::new(),
                                sent: Vec::new(),
                            };
                            let mut buffers = ram::Buffers::new();
                            let mut rows = ram::Rows::new();
                            let mut net = Net::builder(hardware, super::secrets_of(1, 1), LIMITS)
                                .build_in(rows.storage(&mut buffers), &mut link, Instant::ZERO)
                                .unwrap();
                            check_small_link(
                                &mut net,
                                &mut link,
                                held,
                                polled,
                                named_source,
                                df_mode,
                            );
                        }
                    }
                }
            }
        }
    }
}

/// At IP MTU 1280, IPv6 runs: a datagram that fits is accepted and sent,
/// and one past the IPv6 payload limit is refused with `TooLarge`.
#[test]
fn a_udp_send_to_ipv6_on_a_1280_link_is_accepted() {
    let ours6 = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    let peer6 = Endpoint::new(
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
        5000,
    );
    let mut link = Link {
        medium: Medium::Ip,
        mtu: 1280,
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1), LIMITS)
        .build(&mut link, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(ours6, 64).unwrap()]).unwrap();
    let socket = net.bind_udp(4000).unwrap();
    assert_eq!(net.udp_mut(&socket).send_to(&[7u8; 1232], peer6), Ok(()));
    assert_eq!(
        net.udp_mut(&socket).send_to(&[7u8; 1233], peer6),
        Err(UdpSendError::TooLarge)
    );
    net.poll(Instant::ZERO, &mut link);
    assert_eq!(link.sent.len(), 1);
}
