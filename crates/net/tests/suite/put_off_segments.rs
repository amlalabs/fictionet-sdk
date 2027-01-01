//! A TCP segment that the layers below cannot send yet goes once they can,
//! whatever number of TCP rows the host has, when the caller sleeps for
//! `poll_delay` alone. Here A has lost its next hop B from its ARP table, and
//! asked for the host in every place of it a moment ago. A place is kept for a
//! second after its request, which spaces the requests for one host (RFC 1122
//! section 2.3.2.1). So A cannot ask for B until that second has passed, and
//! nothing tells TCP then.
//!
//! Over IPv6 A looks up as many silent hosts as its Neighbor Cache has places
//! instead. TCP is told when a lookup ends.

use core::time::Duration;
use fictionet_core::{Cidr, Endpoint, Time};
use fictionet_layer_link::NEIGHBOURS;
use fictionet_layer_link::nd::NEIGHBOURS6;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, TcpStream};

use super::ninth_lookup::{asked_for, reply};
use super::no_neighbour_place_free::{frames, on_link, put};
use super::support::fixed_pipe::FixedPipe;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(16).bytes(8192);

/// The host at `10.0.0.<last>` or `fd00::<last>`, of `rows` TCP rows.
fn host(v6: bool, last: u8, rows: usize, device: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .neighbors(8)
        .tcp_capacity(rows)
        .udp_capacity(NEIGHBOURS6)
        .build(device, Time::ZERO)
        .unwrap();
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[Cidr::new(on_link(v6, last), prefix).unwrap()])
        .unwrap();
    net
}

/// A place may be given to another host a second after its last request.
const PLACE_FREE_AT: u64 = 1;

/// A lookup fails after three solicitations 1 s apart (RFC 4861 section 10,
/// `MAX_MULTICAST_SOLICIT`, `RETRANS_TIMER`).
const LOOKUP_FAILS_AT: u64 = 3;

/// Whether `frame` holds an IPv4 or IPv6 packet of `protocol`.
fn holds(frame: &[u8], protocol: u8) -> bool {
    match frame[12..14] {
        [8, 0] => frame[23] == protocol,
        [0x86, 0xdd] => frame[20] == protocol,
        _ => false,
    }
}

fn is_tcp(frame: &[u8]) -> bool {
    holds(frame, 6)
}

/// Whether `frame` is an ARP request or a Neighbor Solicitation.
fn is_lookup(frame: &[u8]) -> bool {
    asked_for(frame).is_some() || (holds(frame, 58) && frame[54] == 135)
}

/// The one TCP segment that waits at `port`.
fn segment(port: &mut FixedPipe) -> Vec<u8> {
    let mut segments = frames(port);
    segments.retain(|f| is_tcp(f));
    assert_eq!(segments.len(), 1);
    segments.remove(0)
}

/// Two hosts, the first and second of one link, joined by a connection that A
/// opened to B.
struct Hosts {
    v6: bool,
    a: OwnedNet,
    b: OwnedNet,
    port_a: FixedPipe,
    port_b: FixedPipe,
    now: Time,
    client: TcpStream,
    server: TcpStream,
}

impl Hosts {
    fn new(v6: bool, rows: usize, keep_alive: Option<Duration>) -> Self {
        let (mut port_a, mut port_b) = FixedPipe::pair();
        let mut a = host(v6, 1, rows, &mut port_a);
        let mut b = host(v6, 2, 3, &mut port_b);
        let mut now = Time::ZERO;
        if v6 {
            // Duplicate address detection ends before the connect.
            run_both(&mut a, &mut port_a, &mut b, &mut port_b, &mut now, 5);
        }
        let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let remote = Endpoint::new(on_link(v6, 2), 80);
        let client = a
            .connect(
                remote,
                LocalPort::Any,
                TCP,
                TcpOptions::new().keep_alive(keep_alive),
            )
            .unwrap();
        run_both(&mut a, &mut port_a, &mut b, &mut port_b, &mut now, 1);
        let server = b.accept(&mut listener).unwrap().expect("the connection");
        Self {
            v6,
            a,
            b,
            port_a,
            port_b,
            now,
            client,
            server,
        }
    }

    /// The segment B sends now, taken off the link before A sees it.
    fn segment_of_b(&mut self) -> Vec<u8> {
        self.b.poll(self.now, &mut self.port_b);
        segment(&mut self.port_a)
    }

    fn run_both(&mut self, seconds: u64) {
        run_both(
            &mut self.a,
            &mut self.port_a,
            &mut self.b,
            &mut self.port_b,
            &mut self.now,
            seconds,
        );
    }

    /// Lets A forget B's link address, with no place free to ask for it: A
    /// sends a datagram to as many other hosts as its ARP table has places,
    /// and each answers A's request at once. The last takes B's place. Over
    /// IPv6 none of the other hosts answers.
    fn forget_b(&mut self) {
        if self.v6 {
            return self.look_up_silent_hosts();
        }
        let udp = self.a.bind_udp(9, UDP, UdpOptions::new()).unwrap();
        for last in (100..).take(NEIGHBOURS) {
            let to = Endpoint::new(on_link(false, last), 9000);
            self.a.udp_mut(&udp).send_to(b"a", to).unwrap();
            self.a.poll(self.now, &mut self.port_a);
            let asked: Vec<_> = frames(&mut self.port_b)
                .iter()
                .map(|f| asked_for(f))
                .collect();
            assert_eq!(asked, [Some(last)]);
            put(&mut self.port_b, &reply(last, [2, 0, 0, 0, 1, last]));
            self.a.poll(self.now, &mut self.port_a);
            let sent = frames(&mut self.port_b);
            assert_eq!(sent.len(), 1, "the datagram to {last}");
            assert!(holds(&sent[0], 17), "the datagram to {last}");
        }
    }

    /// Starts as many lookups as A's Neighbor Cache has places, each of a host
    /// that never answers. The last takes B's place.
    fn look_up_silent_hosts(&mut self) {
        for last in (100..).take(NEIGHBOURS6) {
            let udp = self
                .a
                .bind_udp(u16::from(last), UDP, UdpOptions::new())
                .unwrap();
            let to = Endpoint::new(on_link(true, last), 9000);
            self.a.udp_mut(&udp).send_to(b"a", to).unwrap();
        }
        self.a.poll(self.now, &mut self.port_a);
        let sent = frames(&mut self.port_b);
        assert_eq!(sent.len(), NEIGHBOURS6);
        assert!(sent.iter().all(|f| is_lookup(f)));
    }

    /// Polls A once, answers its requests for B, and sleeps until A asks for the
    /// next poll; a delay of zero costs the caller 10 ms. The TCP segments A
    /// sent, which B does not get.
    fn poll_and_sleep(&mut self) -> usize {
        self.a.poll(self.now, &mut self.port_a);
        let sent = frames(&mut self.port_b);
        let segments = sent.iter().filter(|f| is_tcp(f)).count();
        if sent.iter().any(|f| is_lookup(f)) {
            for lookup in sent.iter().filter(|f| is_lookup(f)) {
                put(&mut self.port_a, lookup);
            }
            self.b.poll(self.now, &mut self.port_b);
            for answer in frames(&mut self.port_a).iter().filter(|f| !is_tcp(f)) {
                put(&mut self.port_b, answer);
            }
            return segments + self.poll_and_sleep();
        }
        // Without a time, nothing but a frame would wake the caller.
        let delay = self
            .a
            .poll_delay(self.now)
            .unwrap_or(Duration::from_secs(7200));
        self.now = self.now + delay.max(Duration::from_millis(10));
        segments
    }

    /// The seconds after `frame` reached A at which A sent a segment, in 400 s.
    /// Something else polls A `others` times in the first second.
    fn answers_to(&mut self, frame: &[u8], others: u64) -> Vec<u64> {
        let start = self.now;
        put(&mut self.port_b, frame);
        let mut at = Vec::new();
        while self.now < start + Duration::from_secs(400) {
            let polled = self.now;
            for _ in 0..self.poll_and_sleep() {
                at.push(polled.as_micros() / 1_000_000 - start.as_micros() / 1_000_000);
            }
            let other = (1..=others)
                .map(|n| start + Duration::from_millis(1000 * n / (others + 1)))
                .find(|t| *t > polled);
            self.now = other.map_or(self.now, |t| t.min(self.now));
        }
        at
    }
}

/// Runs both hosts for `seconds`, on a link that takes 10 ms.
fn run_both(
    a: &mut OwnedNet,
    port_a: &mut FixedPipe,
    b: &mut OwnedNet,
    port_b: &mut FixedPipe,
    now: &mut Time,
    seconds: u64,
) {
    let end = *now + Duration::from_secs(seconds);
    while *now < end {
        a.poll(*now, port_a);
        b.poll(*now, port_b);
        *now = *now + Duration::from_millis(10);
    }
}

/// The seconds after which a connection with a keep-alive ends once its peer
/// gets no more segments, its first keep-alive put off; none when it is still
/// open after an hour. The first keep-alive is due 129.5 s after the
/// connection's last segment, which went 1 s before the start, so half a
/// second after A forgot B. It goes only when a place is free.
fn end_of_a_connection_to_a_dead_peer(rows: usize) -> Option<u64> {
    let mut hosts = Hosts::new(false, rows, Some(Duration::from_millis(129_500)));
    let start = hosts.now;
    hosts.run_both(128);
    let forgotten_at = hosts.now;
    hosts.forget_b();
    let mut first = None;
    while hosts.now < start + Duration::from_secs(3600) {
        let polled = hosts.now;
        if hosts.poll_and_sleep() != 0 && first.is_none() {
            first = Some(polled.as_micros() / 1_000_000 - forgotten_at.as_micros() / 1_000_000);
            assert_eq!(first, Some(PLACE_FREE_AT), "the first keep-alive");
        }
        if hosts.a.tcp(&hosts.client).status().unwrap().state == State::Closed {
            return Some(hosts.now.as_micros() / 1_000_000 - start.as_micros() / 1_000_000);
        }
    }
    None
}

#[test]
fn a_put_off_keep_alive_still_ends_a_connection_to_a_dead_peer() {
    let one = end_of_a_connection_to_a_dead_peer(1);
    let two = end_of_a_connection_to_a_dead_peer(2);
    assert!(two.is_some());
    assert_eq!(one, two);
}

/// The seconds after which A answers the segment that `send` makes B send,
/// when nothing else polls A and when something does three times.
fn answered_at(v6: bool, rows: usize, send: fn(&mut Hosts)) -> [Vec<u64>; 2] {
    [0, 3].map(|others| {
        let mut hosts = Hosts::new(v6, rows, None);
        send(&mut hosts);
        let segment = hosts.segment_of_b();
        hosts.forget_b();
        hosts.answers_to(&segment, others)
    })
}

const PLACE_FREE: [[u64; 1]; 2] = [[PLACE_FREE_AT], [PLACE_FREE_AT]];

const LOOKUP_FAILS: [[u64; 1]; 2] = [[LOOKUP_FAILS_AT], [LOOKUP_FAILS_AT]];

fn send_text(hosts: &mut Hosts) {
    hosts.b.tcp_mut(&hosts.server).send(b"text").unwrap();
}

fn connect_to_a_closed_port(hosts: &mut Hosts) {
    let closed = Endpoint::new(on_link(hosts.v6, 1), 81);
    let _refused = hosts
        .b
        .connect(closed, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
}

#[test]
fn a_put_off_ack_goes_once_it_can() {
    assert_eq!(answered_at(false, 2, send_text), PLACE_FREE, "two rows");
    assert_eq!(answered_at(false, 1, send_text), PLACE_FREE, "one row");
}

#[test]
fn a_put_off_reset_goes_once_it_can() {
    let send = connect_to_a_closed_port;
    assert_eq!(answered_at(false, 2, send), PLACE_FREE, "two rows");
    assert_eq!(answered_at(false, 1, send), PLACE_FREE, "one row");
}

#[test]
fn an_ack_and_a_reset_wait_for_an_ipv6_lookup_to_end() {
    for send in [send_text, connect_to_a_closed_port] {
        assert_eq!(answered_at(true, 2, send), LOOKUP_FAILS, "two rows");
        assert_eq!(answered_at(true, 1, send), LOOKUP_FAILS, "one row");
    }
}

/// When A asks to be polled after `call`, made 30 ms after a segment was put
/// off, in which time A took frames and sent none. Four octets wait to be read.
fn asks_for_a_poll_after(call: fn(&mut Hosts)) -> Option<Time> {
    let mut hosts = Hosts::new(false, 1, None);
    hosts.b.tcp_mut(&hosts.server).send(b"text").unwrap();
    hosts.run_both(1);
    hosts.forget_b();
    hosts.a.tcp_mut(&hosts.client).send(b"put off").unwrap();
    hosts.a.poll(hosts.now, &mut hosts.port_a);
    assert_eq!(frames(&mut hosts.port_b).len(), 0);
    hosts.now = hosts.now + Duration::from_millis(30);
    hosts.a.poll_ingress_single(hosts.now, &mut hosts.port_a);
    call(&mut hosts);
    hosts.a.poll_at(hosts.now)
}

#[test]
fn a_send_by_copy_asks_for_the_same_poll_as_one_in_place() {
    let copied: [fn(&mut Hosts); 2] = [
        |hosts| assert_eq!(hosts.a.tcp_mut(&hosts.client).send(b"more"), Ok(4)),
        |hosts| assert_eq!(hosts.a.tcp_mut(&hosts.client).send(b""), Ok(0)),
    ];
    let in_place: [fn(&mut Hosts); 2] = [
        |hosts| {
            let mut client = hosts.a.tcp_mut(&hosts.client);
            let sent = client.send_with(|room| {
                room[..4].copy_from_slice(b"more");
                (4, ())
            });
            assert_eq!(sent, Ok(()));
        },
        |hosts| {
            let sent = hosts.a.tcp_mut(&hosts.client).send_with(|_| (0, ()));
            assert_eq!(sent, Ok(()));
        },
    ];
    assert_eq!(
        copied.map(asks_for_a_poll_after),
        in_place.map(asks_for_a_poll_after)
    );
}

#[test]
fn a_receive_by_copy_asks_for_the_same_poll_as_one_in_place() {
    let copied: [fn(&mut Hosts); 2] = [
        |hosts| assert_eq!(hosts.a.tcp_mut(&hosts.client).recv(&mut [0; 4]), Ok(4)),
        |hosts| assert_eq!(hosts.a.tcp_mut(&hosts.client).recv(&mut []), Ok(0)),
    ];
    let in_place: [fn(&mut Hosts); 2] = [
        |hosts| {
            let read = hosts.a.tcp_mut(&hosts.client).recv_with(|_| (4, ()));
            assert_eq!(read, Ok(()));
        },
        |hosts| {
            let read = hosts.a.tcp_mut(&hosts.client).recv_with(|_| (0, ()));
            assert_eq!(read, Ok(()));
        },
    ];
    assert_eq!(
        copied.map(asks_for_a_poll_after),
        in_place.map(asks_for_a_poll_after)
    );
}
