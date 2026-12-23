//! A datagram reserved (`reserve`), then queued (`commit`) after the host's
//! settings changed, ends as one `send_to` queues at the time of the commit:
//! UDP asks IP to send from no address the host has given up (RFC 1122
//! sections 3.2.1.3 and 4.1.3.6), and refuses at the call what it does not
//! send. The change is made with and without a poll before the commit.

use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::UdpError;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv6Address};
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

#[derive(Clone, Copy, Debug)]
enum Family {
    V4,
    V6,
}

/// Which call queues the datagram once the settings have changed.
#[derive(Clone, Copy, Debug)]
enum Call {
    /// `commit`, for a place reserved before the change.
    Commit,
    /// `send_to`, the control.
    SendTo,
}

/// When the sockets read the change: at a poll before the call, or not yet.
#[derive(Clone, Copy, Debug)]
enum Poll {
    BeforeTheCall,
    AfterTheCall,
}

/// How the datagram ended.
#[derive(Debug, PartialEq)]
struct End {
    /// What the call answered.
    answer: Result<(), Error>,
    /// Octets queued just after it.
    queued: usize,
    /// The sources and data of the datagrams that left while the settings
    /// stood as changed.
    sent: Vec<(IpAddress, Vec<u8>)>,
    /// Octets still queued then.
    left: usize,
    /// The socket's error.
    error: Option<UdpError>,
}

const PORT: u16 = 1000;

impl Family {
    fn address(self, last: u8) -> IpAddress {
        match self {
            Self::V4 => IpAddress::v4(10, 0, 0, last),
            Self::V6 => IpAddress::v6(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)),
        }
    }

    fn cidr(self, last: u8) -> IpCidr {
        let prefix = match self {
            Self::V4 => 24,
            Self::V6 => 64,
        };
        IpCidr::new(self.address(last), prefix).unwrap()
    }

    fn peer(self) -> IpEndpoint {
        IpEndpoint::new(self.address(2), 2000)
    }

    /// The UDP datagrams of this family among the packets sent, taken.
    fn datagrams(self, link: &mut Link) -> Vec<(IpAddress, Vec<u8>)> {
        let udp = |p: &Vec<u8>| match self {
            Self::V4 => p[0] >> 4 == 4 && p[9] == 17,
            Self::V6 => p[0] >> 4 == 6 && p[6] == 17,
        };
        link.sent
            .drain(..)
            .filter(udp)
            .map(|p| match self {
                Self::V4 => {
                    let source = IpAddress::v4(p[12], p[13], p[14], p[15]);
                    (source, p[28..].to_vec())
                }
                Self::V6 => {
                    let source = u128::from_be_bytes(p[8..24].try_into().unwrap());
                    let source = IpAddress::Ipv6(Ipv6Address::from_bits(source));
                    (source, p[48..].to_vec())
                }
            })
            .collect()
    }
}

/// A host and its link, polled each millisecond.
struct Host {
    family: Family,
    link: Link,
    net: OwnedNet,
    now: i64,
}

impl Host {
    /// A host holding the addresses `held`.
    fn new(family: Family, held: &[u8]) -> Self {
        let mut link = Link::default();
        let net = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
            .limits(Limits::new().udp(2, 4, 4096))
            .build(&mut link, Instant::ZERO)
            .unwrap();
        let mut host = Self {
            family,
            link,
            net,
            now: 0,
        };
        host.hold(held);
        host.run(10);
        host
    }

    fn hold(&mut self, held: &[u8]) {
        let cidrs: Vec<IpCidr> = held.iter().map(|&last| self.family.cidr(last)).collect();
        self.net.set_ip_addrs(&cidrs).unwrap();
    }

    fn run(&mut self, polls: usize) {
        for _ in 0..polls {
            self.net
                .poll(Instant::from_millis(self.now), &mut self.link);
            self.now += 1;
        }
    }

    /// Reserves `data` when `call` is `Commit`, makes `change`, makes the
    /// call, and reads how the datagram ended.
    fn end(
        mut self,
        s: &UdpSocket,
        to: UdpMetadata,
        data: &[u8],
        call: Call,
        poll: Poll,
        change: impl FnOnce(&mut Self),
    ) -> (Self, End) {
        if let Call::Commit = call {
            self.net
                .udp_mut(s)
                .reserve(data.len(), to)
                .unwrap()
                .copy_from_slice(data);
        }
        change(&mut self);
        if let Poll::BeforeTheCall = poll {
            self.run(10);
        }
        let answer = match call {
            Call::Commit => self.net.udp_mut(s).commit(),
            Call::SendTo => self.net.udp_mut(s).send_to(data, to),
        };
        let queued = self.net.udp(s).status().unwrap().send_queue;
        self.run(50);
        let end = End {
            answer,
            queued,
            sent: self.family.datagrams(&mut self.link),
            left: self.net.udp(s).status().unwrap().send_queue,
            error: self.net.udp_mut(s).take_error().unwrap(),
        };
        (self, end)
    }
}

/// `check` in each family, for each time of the poll, the control first.
fn on_each(check: impl Fn(Family, Poll, Call)) {
    for family in [Family::V4, Family::V6] {
        for poll in [Poll::BeforeTheCall, Poll::AfterTheCall] {
            for call in [Call::SendTo, Call::Commit] {
                check(family, poll, call);
            }
        }
    }
}

/// Refused at the call: nothing queued, nothing sent, no later error.
const fn refused(why: Error) -> End {
    End {
        answer: Err(why),
        queued: 0,
        sent: vec![],
        left: 0,
        error: None,
    }
}

/// The host gives up the address the socket is bound to: the datagram is
/// refused at the call and does not hold the queue for the ones behind it.
#[test]
fn a_reserved_datagram_from_a_bound_address_given_up_is_refused() {
    on_each(|family, poll, call| {
        let mut host = Host::new(family, &[1, 3]);
        let s = host.net.bind_udp((family.address(3), PORT)).unwrap();
        let to = family.peer().into();
        let (mut host, end) = host.end(&s, to, b"ping", call, poll, |h| h.hold(&[1]));
        assert_eq!(
            end,
            refused(Error::Unaddressable),
            "{family:?} {poll:?} {call:?}"
        );
        host.hold(&[1, 3]);
        host.run(10);
        host.net.udp_mut(&s).send_to(b"next", to).unwrap();
        host.run(10);
        assert_eq!(
            family.datagrams(&mut host.link),
            [(family.address(3), b"next".to_vec())],
            "{family:?} {poll:?} {call:?}"
        );
    });
}

/// The same where the host is left with no address at all.
#[test]
fn a_reserved_datagram_from_the_only_address_given_up_is_refused() {
    on_each(|family, poll, call| {
        let mut host = Host::new(family, &[1]);
        let s = host.net.bind_udp((family.address(1), PORT)).unwrap();
        let to = family.peer().into();
        let (_, end) = host.end(&s, to, b"ping", call, poll, |h| h.hold(&[]));
        assert_eq!(
            end,
            refused(Error::Unaddressable),
            "{family:?} {poll:?} {call:?}"
        );
    });
}

/// No source named and no address left: an IPv4 datagram is refused at the
/// call, and an IPv6 one waits and goes from the address the host is given
/// next.
#[test]
fn a_reserved_datagram_with_no_source_and_no_address_left() {
    on_each(|family, poll, call| {
        let mut host = Host::new(family, &[1]);
        let s = host.net.bind_udp(PORT).unwrap();
        let to = family.peer().into();
        let (mut host, end) = host.end(&s, to, b"ping", call, poll, |h| h.hold(&[]));
        let (ends, later) = match family {
            Family::V4 => (refused(Error::Unaddressable), vec![]),
            Family::V6 => (
                End {
                    answer: Ok(()),
                    queued: 4,
                    sent: vec![],
                    left: 4,
                    error: None,
                },
                vec![(family.address(9), b"ping".to_vec())],
            ),
        };
        assert_eq!(end, ends, "{family:?} {poll:?} {call:?}");
        host.hold(&[9]);
        host.run(50);
        assert_eq!(
            family.datagrams(&mut host.link),
            later,
            "{family:?} {poll:?} {call:?}"
        );
        assert_eq!(host.net.udp_mut(&s).take_error().unwrap(), None);
    });
}

/// No source named and the address replaced: the datagram goes from the new
/// one. The commit judges only what the send named, so it does not refuse
/// one that named no source because the address of the reserve is gone.
#[test]
fn a_reserved_datagram_with_no_source_goes_from_the_new_address() {
    on_each(|family, poll, call| {
        let mut host = Host::new(family, &[1]);
        let s = host.net.bind_udp(PORT).unwrap();
        let to = family.peer().into();
        let (_, end) = host.end(&s, to, b"ping", call, poll, |h| h.hold(&[9]));
        let goes = End {
            answer: Ok(()),
            queued: 4,
            sent: vec![(family.address(9), b"ping".to_vec())],
            left: 0,
            error: None,
        };
        assert_eq!(end, goes, "{family:?} {poll:?} {call:?}");
    });
}

/// The send names a source the host then gives up: refused at the call.
#[test]
fn a_reserved_datagram_from_a_named_address_given_up_is_refused() {
    on_each(|family, poll, call| {
        let mut host = Host::new(family, &[1, 3]);
        let s = host.net.bind_udp(PORT).unwrap();
        let to = UdpMetadata::new(family.peer(), Some(family.address(3)));
        let (_, end) = host.end(&s, to, b"ping", call, poll, |h| h.hold(&[1]));
        assert_eq!(
            end,
            refused(Error::Unaddressable),
            "{family:?} {poll:?} {call:?}"
        );
    });
}
