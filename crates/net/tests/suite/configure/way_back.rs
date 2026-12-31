//! A TCP segment refused for want of a route, a router or its source address
//! goes in the first poll that has it again, and until then the caller sleeps
//! while the timers of the connection run.

use super::*;
use fictionet_core::Endpoint;
use fictionet_net::TcpStream;
use fictionet_net::memory::{OwnedIp, OwnedLink, OwnedTcp, OwnedUdp};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpOptions};
use fictionet_net::time::Duration;

/// What is refused. `SynAgain` and `DataAgain` went once, and their timer
/// runs out while there is no way.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum What {
    Syn,
    SynAgain,
    SynAck,
    Data,
    DataAgain,
    Fin,
}

/// What goes and comes back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Way {
    Route,
    /// The prefix of the host's address, which holds the peer.
    Network,
    /// The host's address.
    Source,
    /// The router that Router Advertisements name.
    Advertised,
}

const SYN: u8 = 2;
const ACK: u8 = 16;

struct Case {
    h: Host<OwnedTcp, OwnedUdp<false>, OwnedLink, OwnedIp>,
    family: Family,
    way: Way,
    peer: Address,
}

impl Case {
    /// A host that reaches the peer.
    fn new(family: Family, bare: bool, way: Way) -> Self {
        let peer = match way {
            Way::Network | Way::Source => near(family, PEER),
            Way::Route | Way::Advertised => far(family),
        };
        let h = Host::owned_on(bare);
        let mut c = Self {
            h,
            family,
            way,
            peer,
        };
        c.h.addresses(&[cidr(family, OWN)]);
        c.h.run(4000);
        c.set(true);
        c.h.run(100);
        c
    }

    /// Gives the way or takes it.
    fn set(&mut self, there: bool) {
        let own = cidr(self.family, OWN);
        match self.way {
            Way::Route if there => self.h.routes(&[route(self.family, R1)]),
            Way::Route => self.h.routes(&[]),
            Way::Network | Way::Source if there => self.h.addresses(&[own]),
            Way::Network => {
                let whole = if self.family == V4 { 32 } else { 128 };
                let alone = Cidr::new(own.address(), whole).unwrap();
                self.h.addresses(&[alone]);
            }
            Way::Source => self.h.addresses(&[]),
            Way::Advertised => {
                let router = Address::from(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, R1.into()));
                let all = Address::from(Ipv6Address::new(0xff02, 0, 0, 0, 0, 0, 0, 1));
                let lifetime = if there { 7 } else { 0 };
                let mut m = vec![134, 0, 0, 0, 64, 0, lifetime, 0];
                m.extend([0; 8]);
                let mut f = frame(R1, (router, all), ICMP6, 255, m);
                f[..6].copy_from_slice(&[0x33, 0x33, 0, 0, 0, 1]);
                self.h.arrives(f);
            }
        }
    }

    /// The peer's segment from port 80 arrives.
    fn segment(&self, port: u16, seq: u32, ack: u32, flags: u8) {
        let mut s = [80u16.to_be_bytes(), port.to_be_bytes()].concat();
        s.extend(seq.to_be_bytes());
        s.extend(ack.to_be_bytes());
        s.extend([0x50, flags, 0x20, 0, 0, 0, 0, 0]);
        self.h
            .arrives(frame(R1, (self.peer, near(self.family, OWN)), TCP, 64, s));
    }

    fn dial(&mut self) -> TcpStream {
        let to = Endpoint::new(self.peer, 80);
        self.h
            .net
            .connect(to, LocalPort::Any, TCP_SIZES, TcpOptions::new())
            .unwrap()
    }

    /// The segments the host sent since they were last taken.
    fn segments(&mut self) -> Vec<Vec<u8>> {
        let sent = self.h.sent.drain(..).filter(|s| s.protocol == TCP);
        sent.map(|s| s.payload).collect()
    }

    fn open(&mut self) -> TcpStream {
        let stream = self.dial();
        self.h.run(20);
        let syn = self.segments().remove(0);
        let port = u16::from_be_bytes([syn[0], syn[1]]);
        let seq = u32::from_be_bytes(syn[4..8].try_into().unwrap());
        self.segment(port, 7000, seq.wrapping_add(1), SYN | ACK);
        self.h.run(20);
        assert_eq!(self.segments().len(), 1, "the ACK of the SYN-ACK");
        stream
    }

    /// `what` is made and the way taken before the poll that would send it;
    /// the stream, if the program holds one.
    fn refused(&mut self, what: What) -> Option<TcpStream> {
        let _listener = self
            .h
            .net
            .listen(81, 1, TCP_SIZES, TcpOptions::new())
            .unwrap();
        let mut stream = match what {
            What::Syn | What::SynAgain => Some(self.dial()),
            What::SynAck => None,
            What::Data | What::DataAgain | What::Fin => Some(self.open()),
        };
        match what {
            What::Syn | What::SynAgain => {}
            What::SynAck => self.segment(81, 9000, 0, SYN),
            What::Data | What::DataAgain => {
                let sent = self.h.net.tcp_mut(stream.as_ref().unwrap()).send(b"text");
                assert_eq!(sent, Ok(4));
            }
            What::Fin => self.h.net.close(stream.take().unwrap()).ok().unwrap(),
        }
        let again = matches!(what, What::SynAgain | What::DataAgain);
        if again {
            self.h.run(20);
            assert_eq!(self.segments().len(), 1, "{what:?} the first time");
        }
        self.set(false);
        self.h.run(if again { 1100 } else { 20 });
        assert!(self.segments().is_empty(), "{what:?} without a way");
        stream
    }
}

/// `what` goes in the first poll that has the way again.
fn goes_at_once(what: What, way: Way, family: Family, bare: bool) {
    let mut c = Case::new(family, bare, way);
    let _stream = c.refused(what);
    c.set(true);
    if way == Way::Source && family == V6 && !bare {
        // The address is tested for a second first (RFC 4862 section 5.4).
        c.h.run(1000);
        assert!(c.segments().is_empty(), "{what:?} from a tentative address");
    }
    c.h.step();
    let went = c.segments().len();
    assert_eq!(went, 1, "{what:?} {way:?} {family:?} bare {bare}");
}

/// Each `what` over each family and link, but for the one named in `but`.
fn each_goes_at_once(way: Way, but: Option<What>) {
    use What::{Data, DataAgain, Fin, Syn, SynAck, SynAgain};
    for what in [Syn, SynAgain, SynAck, Data, DataAgain, Fin] {
        for (family, bare) in [(V4, false), (V4, true), (V6, false), (V6, true)] {
            let learned = way == Way::Advertised && (family == V4 || bare);
            if but != Some(what) && !learned {
                goes_at_once(what, way, family, bare);
            }
        }
    }
}

#[test]
fn a_segment_refused_for_want_of_a_route_goes_once_there_is_one() {
    each_goes_at_once(Way::Route, None);
}

#[test]
fn a_segment_refused_for_want_of_a_network_goes_once_there_is_one() {
    each_goes_at_once(Way::Network, None);
}

#[test]
fn a_segment_refused_for_want_of_a_router_goes_once_one_advertises() {
    each_goes_at_once(Way::Advertised, None);
}

/// A SYN to an address the host does not hold opens nothing, so no SYN-ACK
/// waits for its source.
#[test]
fn a_segment_refused_for_want_of_its_source_goes_once_it_is_held() {
    each_goes_at_once(Way::Source, Some(What::SynAck));
}

/// Without a way the caller that sleeps until `poll_at` polls when a timer
/// of the connection runs out and no more, until the connection ends.
/// `ends_after` counts from the time the way is gone, at most 1,120 ms after
/// the segment was made.
fn sleeps_until_the_end(what: What, bare: bool, ends_after: core::ops::Range<i64>) {
    let mut c = Case::new(V4, bare, Way::Route);
    let stream = c.refused(what).unwrap();
    let (start, mut polls) = (c.h.now, 0);
    while c.h.net.tcp(&stream).status().unwrap().state != State::Closed {
        let now = Instant::from_millis(c.h.now);
        let next = c.h.net.poll_at(now).expect("a timer runs");
        assert!(next > now, "{what:?}: a poll with nothing to do");
        c.h.now = next.total_micros() / 1000;
        c.h.net.poll(next, &mut c.h.wire);
        polls += 1;
        assert!(
            polls < 60,
            "{what:?}: {polls} polls in {} ms",
            c.h.now - start
        );
    }
    assert!(c.h.wire.tx.borrow().iter().all(|f| f[12..14] != [8, 0]));
    let after = c.h.now - start;
    assert!(
        ends_after.contains(&after),
        "{what:?}: over after {after} ms"
    );
}

/// RFC 9293 section 3.8.3: R2 for a SYN is at least 3 minutes, and for data
/// "at least 100 seconds".
#[test]
fn a_connection_without_a_way_ends_as_one_whose_peer_is_silent() {
    for bare in [false, true] {
        for syn in [What::Syn, What::SynAgain] {
            sleeps_until_the_end(syn, bare, 178_000..400_000);
        }
        for data in [What::Data, What::DataAgain] {
            sleeps_until_the_end(data, bare, 100_000..2_000_000);
        }
    }
}

/// How long after `what` was made its connection ends: the way goes before
/// the poll that would send it (again), the program sets a user timeout of
/// 10 s, and it sleeps until `poll_at`.
fn ends_after(what: What, way: Way, family: Family, bare: bool) -> i64 {
    let mut c = Case::new(family, bare, way);
    let mut made = c.h.now;
    let stream = c.refused(what).unwrap();
    if matches!(what, What::Data | What::DataAgain) {
        // The time the connection takes to open.
        made += 40;
    }
    let options =
        c.h.net
            .tcp(&stream)
            .options()
            .unwrap()
            .timeout(Some(Duration::from_secs(10)));
    c.h.net.tcp_mut(&stream).set_options(options).unwrap();
    while c.h.net.tcp(&stream).status().unwrap().state != State::Closed {
        let now = Instant::from_millis(c.h.now);
        let next = c.h.net.poll_at(now).expect("a timer runs");
        c.h.now = next.total_micros() / 1000;
        c.h.net.poll(next, &mut c.h.wire);
    }
    c.h.now - made
}

/// "For any state if the user timeout expires, flush all queues, signal the
/// user" (RFC 9293 section 3.10.8), and "If data is not successfully
/// delivered to the destination within the timeout period, the TCP endpoint
/// will abort the connection" (section 3.9.1.1), also when the segment never
/// went. A second more is one round of the first timer, from which Linux
/// counts for data that it could not send (`tcp_probe_timer`).
#[test]
fn a_user_timeout_ends_a_connection_whose_segment_never_went() {
    let mut late = Vec::new();
    for way in [Way::Route, Way::Network, Way::Source] {
        for what in [What::Syn, What::SynAgain, What::Data, What::DataAgain] {
            for (family, bare) in [(V4, false), (V4, true), (V6, false), (V6, true)] {
                let after = ends_after(what, way, family, bare);
                if !(10_000..=11_000).contains(&after) {
                    late.push((what, way, family, bare, after));
                }
            }
        }
    }
    assert!(late.is_empty(), "not over at the user timeout: {late:?}");
}
