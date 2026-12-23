//! A UDP send that names no source, on a host with no address of the
//! destination's family. The call refuses it, as Linux does (ENETUNREACH for
//! IPv4, EADDRNOTAVAIL for IPv6), and queues nothing: the socket's later
//! datagrams go, its row is free once it is closed, and `poll_at` names no
//! time. A datagram queued while the host had an address goes from that one
//! alone: when the host gives it up, the datagram is dropped and its socket
//! told. One that names the unspecified address waits for the next one.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{SendRefusal, UdpError};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Error, Limits, Net, OwnedNet, UdpMetadata, UdpSocket};

/// A bare IP link that keeps the packets sent.
#[derive(Default)]
struct Link {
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
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

fn address(v6: bool, last: u8) -> IpAddress {
    if v6 {
        IpAddress::v6(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last))
    } else {
        IpAddress::v4(10, 0, 0, last)
    }
}

/// A host with one UDP row, and the time of its next poll.
struct Host {
    net: OwnedNet,
    link: Link,
    now: i64,
}

impl Host {
    /// Holds the address of each family in `held` alone.
    fn new(held: &[bool]) -> Self {
        let mut link = Link::default();
        let net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
            .limits(Limits::new().udp(1, 4, 4096))
            .build(&mut link, Instant::ZERO)
            .unwrap();
        let mut host = Self { net, link, now: 0 };
        host.hold(held);
        host.run(10);
        host.link.sent.clear();
        host
    }

    fn hold(&mut self, held: &[bool]) {
        let cidrs: Vec<IpCidr> = held
            .iter()
            .map(|&v6| IpCidr::new(address(v6, 1), 24).unwrap())
            .collect();
        self.net.set_ip_addrs(&cidrs).unwrap();
    }

    fn run(&mut self, polls: usize) {
        for _ in 0..polls {
            self.net
                .poll(Instant::from_millis(self.now), &mut self.link);
            self.now += 1;
        }
    }

    fn send(&mut self, s: &UdpSocket, v6: bool, data: &[u8]) -> Result<(), Error> {
        let to = IpEndpoint::new(address(v6, 2), 5000);
        self.net.udp_mut(s).send_to(data, to)
    }

    fn queued(&self, s: &UdpSocket) -> usize {
        self.net.udp(s).status().unwrap().send_queue
    }

    /// The data of the UDP datagrams sent, taken.
    fn data_sent(&mut self) -> Vec<Vec<u8>> {
        let datagram = |p: Vec<u8>| match p[0] >> 4 {
            4 if p[9] == 17 => Some(p[28..].to_vec()),
            6 if p[6] == 17 => Some(p[48..].to_vec()),
            _ => None,
        };
        self.link.sent.drain(..).filter_map(datagram).collect()
    }

    /// No socket is open: nothing is due, and the row takes a new one.
    fn all_is_free(&mut self) {
        let at = self.net.poll_at(Instant::from_millis(self.now));
        assert_eq!(at, None, "nothing is due, yet poll_at names a time");
        let again = self.net.bind_udp(4001);
        assert!(again.is_ok(), "the only UDP row is taken: {again:?}");
    }
}

#[test]
fn a_send_to_a_family_with_no_address_is_refused_at_the_call() {
    for v6 in [false, true] {
        let mut host = Host::new(&[!v6]);
        let s = host.net.bind_udp(4000).unwrap();
        assert_eq!(host.send(&s, v6, b"none"), Err(Error::Unaddressable));
        let to = IpEndpoint::new(address(v6, 2), 5000);
        assert_eq!(
            host.net.udp_mut(&s).send_to_with(4, to, |_| Some(())),
            Err(Error::Unaddressable)
        );
        assert_eq!(
            host.net.udp_mut(&s).reserve(4, to).map(|room| room.len()),
            Err(Error::Unaddressable)
        );
        assert_eq!(host.queued(&s), 0, "nothing queued");
        host.send(&s, !v6, b"other").unwrap();
        host.run(100);
        assert_eq!(host.data_sent(), [b"other".to_vec()]);
        host.net.close(s).unwrap();
        host.run(1000);
        host.all_is_free();
    }
}

#[test]
fn a_queued_datagram_that_names_no_source_goes_from_no_other_address() {
    for v6 in [false, true] {
        for closed in [false, true] {
            let mut host = Host::new(&[v6]);
            let s = host.net.bind_udp(4000).unwrap();
            host.send(&s, v6, b"early").unwrap();
            host.hold(&[]);
            let open = if closed {
                host.net.close(s).unwrap();
                None
            } else {
                Some(s)
            };
            host.run(100);
            if let Some(s) = &open {
                assert_eq!(host.queued(s), 0, "it is dropped");
                let lost = UdpError::Refused(SendRefusal::Arguments);
                assert_eq!(host.net.udp_mut(s).take_error(), Ok(Some(lost)));
            }
            host.hold(&[v6]);
            host.run(100);
            assert_eq!(host.data_sent(), [] as [Vec<u8>; 0], "it never goes");
            if let Some(s) = open {
                assert_eq!(host.net.udp_mut(&s).take_error(), Ok(None), "told once");
                host.net.close(s).unwrap();
            }
            host.all_is_free();
        }
    }
}

#[test]
fn a_queued_datagram_from_the_unspecified_address_waits_for_the_hosts_next_address() {
    for v6 in [false, true] {
        for closed in [false, true] {
            let mut host = Host::new(&[v6]);
            let s = host.net.bind_udp(4000).unwrap();
            let zero = if v6 {
                IpAddress::v6(0, 0, 0, 0, 0, 0, 0, 0)
            } else {
                IpAddress::v4(0, 0, 0, 0)
            };
            let to = UdpMetadata::new(IpEndpoint::new(address(v6, 2), 5000), Some(zero));
            host.net.udp_mut(&s).send_to(b"early", to).unwrap();
            host.hold(&[]);
            host.run(100);
            assert_eq!(host.data_sent(), [] as [Vec<u8>; 0], "no address");
            assert_eq!(host.queued(&s), 5, "it waits");
            let open = if closed {
                host.net.close(s).unwrap();
                None
            } else {
                Some(s)
            };
            host.hold(&[v6]);
            host.run(100);
            assert_eq!(host.data_sent(), [b"early".to_vec()]);
            if let Some(s) = open {
                assert_eq!(host.net.udp_mut(&s).take_error(), Ok(None));
                host.net.close(s).unwrap();
            }
            host.all_is_free();
        }
    }
}
