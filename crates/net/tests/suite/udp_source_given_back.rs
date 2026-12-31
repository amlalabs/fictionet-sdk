//! A datagram queued from an address the host holds, when the host gives
//! that address up and is given it back before the next poll, is sent from
//! it, or the program reads why it was not at `take_error`. RFC 1122
//! section 4.1.3.6 lets a host send only from an address it holds: it holds
//! this one again when the datagram goes. RFC 1122 section 4.1.4: UDP passes
//! up to the application the errors it gets from IP, so a datagram it does
//! not send is not lost silently. Linux sends the datagram at the call
//! (`sendmsg` from a held address), so it is never lost. IPv4 sends it here.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{SendRefusal, UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, UdpMetadata};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

/// A bare IP link that keeps the packets sent.
#[derive(Default)]
struct Link {
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
    full: bool,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        if self.full {
            return None;
        }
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

fn address(v6: bool, last: u8) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)))
    } else {
        Address::V4([10, 0, 0, last])
    }
}

fn hold(net: &mut OwnedNet, v6: bool, held: &[u8]) {
    let prefix = if v6 { 64 } else { 24 };
    let cidrs: Vec<Cidr> = held
        .iter()
        .map(|&last| Cidr::new(address(v6, last), prefix).unwrap())
        .collect();
    net.set_ip_addrs(&cidrs).unwrap();
}

fn run(net: &mut OwnedNet, link: &mut Link, now: &mut i64, polls: usize) {
    for _ in 0..polls {
        net.poll(Instant::from_millis(*now), link);
        *now += 1;
    }
}

/// The sources and data of the UDP datagrams among the packets sent, taken.
fn datagrams(v6: bool, link: &mut Link) -> Vec<(Address, Vec<u8>)> {
    link.sent
        .drain(..)
        .filter(|p| {
            if v6 {
                p[0] >> 4 == 6 && p[6] == 17
            } else {
                p[0] >> 4 == 4 && p[9] == 17
            }
        })
        .map(|p| {
            if v6 {
                let w: Vec<u16> = p[8..24]
                    .chunks(2)
                    .map(|w| u16::from_be_bytes([w[0], w[1]]))
                    .collect();
                let source = Address::from(Ipv6Address::new(
                    w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7],
                ));
                (source, p[48..].to_vec())
            } else {
                (Address::V4([p[12], p[13], p[14], p[15]]), p[28..].to_vec())
            }
        })
        .collect()
}

fn host(link: &mut Link) -> OwnedNet {
    Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .udp_capacity(2)
        .build(link, Instant::ZERO)
        .unwrap()
}

/// How the source is named: by the socket's bind, or by the send.
#[derive(Clone, Copy, Debug)]
enum Named {
    Bind,
    Send,
}

#[test]
fn a_datagram_whose_source_is_given_back_before_a_poll_is_sent_or_reported() {
    let mut lost = Vec::new();
    for v6 in [false, true] {
        for named in [Named::Bind, Named::Send] {
            let mut link = Link::default();
            let mut net = host(&mut link);
            let mut now = 0;
            hold(&mut net, v6, &[1]);
            run(&mut net, &mut link, &mut now, 10);
            link.sent.clear();
            let (s, to) = match named {
                Named::Bind => (
                    net.bind_udp((address(v6, 1), 1000), UDP, UdpOptions::new())
                        .unwrap(),
                    UdpMetadata::from(Endpoint::new(address(v6, 2), 2000)),
                ),
                Named::Send => (
                    net.bind_udp(1000, UDP, UdpOptions::new()).unwrap(),
                    UdpMetadata::new(Endpoint::new(address(v6, 2), 2000), Some(address(v6, 1))),
                ),
            };
            let answer = net.udp_mut(&s).send_to_with(4, to, |room| {
                room.copy_from_slice(b"ping");
                Some(())
            });
            assert_eq!(answer, Ok(Some(())), "IPv6 {v6} {named:?}");
            hold(&mut net, v6, &[]);
            hold(&mut net, v6, &[1]);
            run(&mut net, &mut link, &mut now, 50);
            let sent = datagrams(v6, &mut link);
            let left = net.udp(&s).status().unwrap().send_queue;
            let error = net.udp_mut(&s).take_error().unwrap();
            let line = format!(
                "{} {named:?}: sent {sent:?}, {left} octets queued, take_error {error:?}",
                if v6 { "IPv6" } else { "IPv4" }
            );
            println!("{line}");
            if !(sent == [(address(v6, 1), b"ping".to_vec())] || error.is_some()) {
                lost.push(line);
            }
        }
    }
    assert!(lost.is_empty(), "lost without a report: {lost:#?}");
}

/// The addresses 10.0.0.1, 10.0.0.2 and fd00::1.
fn held() -> [Cidr; 3] {
    [(false, 1, 24), (false, 2, 24), (true, 1, 64)]
        .map(|(v6, last, prefix)| Cidr::new(address(v6, last), prefix).unwrap())
}

/// A datagram's family, the last octet of its source, and its data.
type Queued = (bool, u8, &'static [u8]);

/// One socket queues `queued`, then the host holds `after`. What one poll
/// sends and what the socket reads after it. The poll leaves nothing to do
/// at its own time.
fn one_poll(
    queued: &[Queued],
    after: &[Cidr],
    egress_alone: bool,
) -> (Vec<Vec<u8>>, Option<UdpError>) {
    let mut link = Link::default();
    let mut net = host(&mut link);
    net.set_ip_addrs(&held()).unwrap();
    // The IPv6 address is the host's once its uniqueness test has ended.
    for ms in (0..5000).step_by(10) {
        net.poll(Instant::from_millis(ms), &mut link);
    }
    link.sent.clear();
    let now = Instant::from_millis(5000);
    let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    for &(v6, last, data) in queued {
        let to = Endpoint::new(address(v6, 9), 2000);
        let to = UdpMetadata::new(to, Some(address(v6, last)));
        net.udp_mut(&socket).send_to(data, to).unwrap();
    }
    net.set_ip_addrs(after).unwrap();
    if egress_alone {
        net.poll_egress(now, &mut link);
    } else {
        net.poll(now, &mut link);
    }
    let sent = link
        .sent
        .iter()
        .map(|p| p[if p[0] >> 4 == 6 { 48 } else { 28 }..].to_vec())
        .collect();
    let again = net.poll_at(now);
    assert!(
        again.is_none_or(|at| at > now),
        "asks for {again:?} after a poll at {now:?}"
    );
    (sent, net.udp_mut(&socket).take_error().unwrap())
}

#[test]
fn a_datagram_behind_one_that_goes_is_refused_in_the_same_poll() {
    let [one, _, six] = held();
    let cases: [([Queued; 3], &[Cidr]); 2] = [
        (
            [
                (false, 1, b"first"),
                (true, 1, b"gone"),
                (false, 1, b"last"),
            ],
            &[one],
        ),
        (
            [(true, 1, b"first"), (false, 2, b"gone"), (true, 1, b"last")],
            &[one, six],
        ),
    ];
    for (queued, after) in cases {
        for egress_alone in [false, true] {
            let (sent, error) = one_poll(&queued, after, egress_alone);
            assert_eq!(sent, [b"first".to_vec(), b"last".to_vec()]);
            assert_eq!(error, Some(UdpError::Refused(SendRefusal::Arguments)));
        }
    }
}

/// What becomes of `ping`, sent from the interface's own source on a socket
/// bound to every address, when the host then holds each of `changes` in turn.
/// With `polled`, a poll that the device has no room for follows each change.
fn from_the_interface_source(
    v6: bool,
    changes: &[&[Cidr]],
    polled: bool,
) -> (Vec<(Address, Vec<u8>)>, Option<UdpError>) {
    let mut link = Link::default();
    let mut net = host(&mut link);
    net.set_ip_addrs(&held()).unwrap();
    let mut now = 0;
    run(&mut net, &mut link, &mut now, 5000);
    link.sent.clear();
    let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    let to = UdpMetadata::new(Endpoint::new(address(v6, 9), 2000), Some(address(v6, 1)));
    net.udp_mut(&socket).send_to(b"ping", to).unwrap();
    link.full = true;
    for held in changes {
        net.set_ip_addrs(held).unwrap();
        run(&mut net, &mut link, &mut now, usize::from(polled));
    }
    link.full = false;
    run(&mut net, &mut link, &mut now, 5000);
    let error = net.udp_mut(&socket).take_error().unwrap();
    (datagrams(v6, &mut link), error)
}

#[test]
fn a_datagram_from_the_interface_source_goes_unless_the_host_gave_it_up() {
    let all = held();
    let [one, two, six] = all;
    let goes = |v6| (vec![(address(v6, 1), b"ping".to_vec())], None);
    let refused = (vec![], Some(UdpError::Refused(SendRefusal::Arguments)));
    for (v6, without) in [(false, [two, six]), (true, [one, two])] {
        for polled in [false, true] {
            let sent = |changes: &[&[Cidr]]| from_the_interface_source(v6, changes, polled);
            let kept: [&[&[Cidr]]; 2] = [&[], &[&all]];
            for kept in kept {
                assert_eq!(sent(kept), goes(v6), "IPv6 {v6}, polled {polled}");
            }
            let lost: [&[&[Cidr]]; 3] = [&[&without], &[&[]], &[&without, &all]];
            for lost in lost {
                assert_eq!(sent(lost), refused, "IPv6 {v6}, polled {polled}");
            }
        }
    }
}
