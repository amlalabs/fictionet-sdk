//! A TCP segment that the layers below cannot send yet goes once they can,
//! whatever number of TCP rows the host has, when the caller sleeps for
//! `poll_delay` alone. Here A has lost its next hop B from its Neighbor
//! Cache, and probes the neighbours in every other place of the cache but
//! one, which stays free of probes (RFC 4861 section 7.3.3). So it cannot
//! look up B until it has given one of them up, and nothing tells TCP then.

use fictionet_layer_link::nd::NEIGHBOURS6;
use fictionet_net::socket::tcp::State;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpCidr, IpEndpoint};
use fictionet_net::{Limits, Net, OwnedNet, TcpStream};

use super::no_neighbour_place_free::{frames, on_link, put};
use super::support::fixed_pipe::FixedPipe;
use super::v6::eth_icmpv6;

/// The host at `fd00::<last>`, of `rows` TCP rows.
fn host(last: u8, rows: usize, device: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(last), last))
        .limits(Limits::new().tcp(rows, 4096, 4096).udp(1, 16, 8192))
        .build(device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(on_link(true, last), 64).unwrap()])
        .unwrap();
    net
}

/// A neighbour that has gone silent is given up 8 s after A sent to it: 5 s
/// in DELAY, then three probes 1 s apart (RFC 4861 section 10,
/// `DELAY_FIRST_PROBE_TIME`, `MAX_UNICAST_SOLICIT`, `RETRANS_TIMER`).
const PLACE_FREE_AT: i64 = 8;

fn is_tcp(frame: &[u8]) -> bool {
    frame[12..14] == [0x86, 0xdd] && frame[20] == 6
}

fn is_solicitation(frame: &[u8]) -> bool {
    frame[12..14] == [0x86, 0xdd] && frame[20] == 58 && frame[54] == 135
}

fn is_advertisement(frame: &[u8]) -> bool {
    frame[12..14] == [0x86, 0xdd] && frame[20] == 58 && frame[54] == 136
}

/// The Neighbor Solicitation with which the host at `fd00::<last>` asks for
/// A's link address and gives its own, sent to A.
fn solicitation_from(last: u8) -> Vec<u8> {
    let a: u128 = (0xfd00 << 112) | 1;
    let mac = [2, 0, 0, 0, 1, last];
    let mut icmp = vec![135, 0, 0, 0, 0, 0, 0, 0];
    icmp.extend_from_slice(&a.to_be_bytes());
    icmp.extend_from_slice(&[1, 1]);
    icmp.extend_from_slice(&mac);
    let from = (0xfd00 << 112) | u128::from(last);
    eth_icmpv6([2, 0, 0, 0, 0, 1], mac, from, a, icmp)
}

/// The one TCP segment that waits at `port`.
fn segment(port: &mut FixedPipe) -> Vec<u8> {
    let mut segments = frames(port);
    segments.retain(|f| is_tcp(f));
    assert_eq!(segments.len(), 1);
    segments.remove(0)
}

/// Two hosts at `fd00::1` and `fd00::2`, joined by a connection that A
/// opened to B.
struct Hosts {
    a: OwnedNet,
    b: OwnedNet,
    port_a: FixedPipe,
    port_b: FixedPipe,
    now: Instant,
    client: TcpStream,
    server: TcpStream,
}

impl Hosts {
    fn new(rows: usize, keep_alive: Option<Duration>) -> Self {
        let (mut port_a, mut port_b) = FixedPipe::pair();
        let mut a = host(1, rows, &mut port_a);
        let mut b = host(2, 3, &mut port_b);
        let mut now = Instant::ZERO;
        // Duplicate address detection ends before the connect.
        run_both(&mut a, &mut port_a, &mut b, &mut port_b, &mut now, 5);
        let mut listener = b.listen(80).unwrap();
        let remote = IpEndpoint::new(on_link(true, 2), 80);
        let client = a
            .connect_with(remote, 0, |o| o.keep_alive = keep_alive)
            .unwrap();
        run_both(&mut a, &mut port_a, &mut b, &mut port_b, &mut now, 1);
        let server = b.accept(&mut listener).unwrap().expect("the connection");
        Self {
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

    /// Lets A forget B's link address, with no lookup free to ask for it.
    /// Every place of A's Neighbor Cache but B's goes to a host that tells A
    /// its link address, gets a datagram, and then is silent. A solicitation
    /// from B with another link address makes B's entry STALE (RFC 4861
    /// section 7.2.3), and one from a last host takes its place.
    fn forget_b(&mut self) {
        let udp = self.a.bind_udp(9).unwrap();
        for last in (100..).take(NEIGHBOURS6 - 1) {
            put(&mut self.port_b, &solicitation_from(last));
            self.a.poll(self.now, &mut self.port_a);
            let to = IpEndpoint::new(on_link(true, last), 9000);
            self.a.udp_mut(&udp).send_to(b"a", to).unwrap();
            self.a.poll(self.now, &mut self.port_a);
            let sent = frames(&mut self.port_b);
            let datagrams = sent.iter().filter(|f| f[20] == 17).count();
            assert_eq!(datagrams, 1, "the datagram to {last}");
        }
        for last in [2, 99] {
            put(&mut self.port_b, &solicitation_from(last));
            self.a.poll(self.now, &mut self.port_a);
            assert_eq!(frames(&mut self.port_b).len(), 1, "the answer to {last}");
        }
    }

    /// Polls A once, answers its lookups of B, and sleeps until A asks for the
    /// next poll; a delay of zero costs the caller 10 ms. The TCP segments A
    /// sent, which B does not get.
    fn poll_and_sleep(&mut self) -> usize {
        self.a.poll(self.now, &mut self.port_a);
        let sent = frames(&mut self.port_b);
        let segments = sent.iter().filter(|f| is_tcp(f)).count();
        if sent.iter().any(|f| is_solicitation(f)) {
            for lookup in sent.iter().filter(|f| is_solicitation(f)) {
                put(&mut self.port_a, lookup);
            }
            self.b.poll(self.now, &mut self.port_b);
            for reply in frames(&mut self.port_a)
                .iter()
                .filter(|f| is_advertisement(f))
            {
                put(&mut self.port_b, reply);
            }
            return segments + self.poll_and_sleep();
        }
        // Without a time, nothing but a frame would wake the caller.
        let delay = self
            .a
            .poll_delay(self.now)
            .unwrap_or(Duration::from_secs(7200));
        self.now += delay.max(Duration::from_millis(10));
        segments
    }

    /// The seconds after `frame` reached A at which A sent a segment, in 400 s.
    /// Something else polls A `others` times in the first second.
    fn answers_to(&mut self, frame: &[u8], others: u64) -> Vec<i64> {
        let start = self.now;
        put(&mut self.port_b, frame);
        let mut at = Vec::new();
        while self.now < start + Duration::from_secs(400) {
            let polled = self.now;
            for _ in 0..self.poll_and_sleep() {
                at.push(polled.secs() - start.secs());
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
    now: &mut Instant,
    seconds: u64,
) {
    let end = *now + Duration::from_secs(seconds);
    while *now < end {
        a.poll(*now, port_a);
        b.poll(*now, port_b);
        *now += Duration::from_millis(10);
    }
}

/// The seconds after which a connection with a keep-alive ends once its peer
/// gets no more segments, its first keep-alive put off; none when it is still
/// open after an hour. The first keep-alive is due 130 s after the
/// connection's last segment, which went 1 s before the start, and the silent
/// hosts are probed from 5 s before it is due to 3 s after. It goes only
/// then.
fn end_of_a_connection_to_a_dead_peer(rows: usize) -> Option<i64> {
    let mut hosts = Hosts::new(rows, Some(Duration::from_secs(130)));
    let start = hosts.now;
    hosts.run_both(124);
    let forgotten_at = hosts.now;
    hosts.forget_b();
    let mut first = None;
    while hosts.now < start + Duration::from_secs(3600) {
        let polled = hosts.now;
        if hosts.poll_and_sleep() != 0 && first.is_none() {
            first = Some(polled.secs() - forgotten_at.secs());
            assert_eq!(first, Some(PLACE_FREE_AT), "the first keep-alive");
        }
        if hosts.a.tcp(&hosts.client).status().unwrap().state == State::Closed {
            return Some(hosts.now.secs() - start.secs());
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
fn answered_at(rows: usize, send: fn(&mut Hosts)) -> [Vec<i64>; 2] {
    [0, 3].map(|others| {
        let mut hosts = Hosts::new(rows, None);
        send(&mut hosts);
        let segment = hosts.segment_of_b();
        hosts.forget_b();
        hosts.answers_to(&segment, others)
    })
}

const PLACE_FREE: [[i64; 1]; 2] = [[PLACE_FREE_AT], [PLACE_FREE_AT]];

#[test]
fn a_put_off_ack_goes_once_it_can() {
    let send = |hosts: &mut Hosts| {
        hosts.b.tcp_mut(&hosts.server).send(b"text").unwrap();
    };
    assert_eq!(answered_at(2, send), PLACE_FREE, "two rows");
    assert_eq!(answered_at(1, send), PLACE_FREE, "one row");
}

#[test]
fn a_put_off_reset_goes_once_it_can() {
    let send = |hosts: &mut Hosts| {
        let closed = IpEndpoint::new(on_link(true, 1), 81);
        let _refused = hosts.b.connect(closed, 0).unwrap();
    };
    assert_eq!(answered_at(2, send), PLACE_FREE, "two rows");
    assert_eq!(answered_at(1, send), PLACE_FREE, "one row");
}

/// When A asks to be polled after `call`, made 30 ms after a segment was put
/// off, in which time A took frames and sent none. Four octets wait to be read.
fn asks_for_a_poll_after(call: fn(&mut Hosts)) -> Option<Instant> {
    let mut hosts = Hosts::new(1, None);
    hosts.b.tcp_mut(&hosts.server).send(b"text").unwrap();
    hosts.run_both(1);
    hosts.forget_b();
    hosts.a.tcp_mut(&hosts.client).send(b"put off").unwrap();
    hosts.a.poll(hosts.now, &mut hosts.port_a);
    assert_eq!(frames(&mut hosts.port_b).len(), 0);
    hosts.now += Duration::from_millis(30);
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
