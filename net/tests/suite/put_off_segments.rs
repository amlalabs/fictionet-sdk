//! A TCP segment that the layers below cannot send yet goes once they can,
//! whatever number of TCP rows the host has, when the caller sleeps for
//! `poll_delay` alone. Here IPv4 has no identification free for it (RFC 6864
//! section 4.1).

use fictionet_net::socket::tcp::State;
use fictionet_net::socket::udp::DfMode;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Limits, Net, OwnedNet, TcpStream};

use super::no_neighbour_place_free::{frames, put};
use super::pair::unreachable;
use super::support::fixed_pipe::FixedPipe;

/// The host at 10.0.0.`last`, of `rows` TCP rows.
fn host(last: u8, rows: usize, device: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(super::net_config_of(hardware, u64::from(last), last))
        .limits(Limits::new().tcp(rows, 4096, 4096).udp(1, 16, 8192))
        .build(device, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap()])
        .unwrap();
    net
}

fn is_tcp(frame: &[u8]) -> bool {
    frame[12..14] == [0x08, 0x00] && frame[23] == 6
}

fn is_arp(frame: &[u8]) -> bool {
    frame[12..14] == [0x08, 0x06]
}

/// The one TCP segment that waits at `port`.
fn segment(port: &mut FixedPipe) -> Vec<u8> {
    let mut segments = frames(port);
    segments.retain(|f| is_tcp(f));
    assert_eq!(segments.len(), 1);
    segments.remove(0)
}

/// Two hosts joined by a connection that A opened to B. A's path to B is so
/// narrow that IPv4 sends without DF, so each segment needs an identification.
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
        let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
        let client = a
            .connect_with(remote, 0, |o| o.keep_alive = keep_alive)
            .unwrap();
        run_both(&mut a, &mut port_a, &mut b, &mut port_b, &mut now, 1);
        let server = b.accept(&mut listener).unwrap().expect("the connection");
        // A router reports a narrow path for the first segment, which A sends
        // again without DF.
        a.tcp_mut(&client).send(&[7; 1000]).unwrap();
        a.poll(now, &mut port_a);
        let sent = segment(&mut port_b);
        let report = [
            &[2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 8, 0],
            &unreachable(4, 68, &sent[14..42])[..],
        ]
        .concat();
        put(&mut port_b, &report);
        run_both(&mut a, &mut port_a, &mut b, &mut port_b, &mut now, 2);
        assert_eq!(b.tcp(&server).status().unwrap().recv_queue, 1000);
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

    /// Lets the connection's own identifications end, 120 s after its last
    /// segment, and gives every one of the 64 places to another destination.
    fn take_every_identification(&mut self) {
        let end = self.now + Duration::from_secs(122);
        while self.now < end {
            self.a.poll(self.now, &mut self.port_a);
            frames(&mut self.port_b);
            self.now += Duration::from_millis(10);
        }
        let udp = self
            .a
            .bind_udp_with(9, |o| o.df_mode = DfMode::Dont)
            .unwrap();
        for group in 1..=64 {
            let to = IpEndpoint::new(IpAddress::v4(239, 0, 0, group), 9000);
            self.a.udp_mut(&udp).send_to(b"a", to).unwrap();
            self.a.poll(self.now, &mut self.port_a);
            assert_eq!(frames(&mut self.port_b).len(), 1, "datagram {group}");
        }
    }

    /// Polls A once, answers its lookups of B if `answers`, and sleeps until A
    /// asks for the next poll; a delay of zero costs the caller 10 ms. The TCP
    /// segments A sent.
    fn poll_and_sleep(&mut self, answers: bool) -> usize {
        self.a.poll(self.now, &mut self.port_a);
        let sent = frames(&mut self.port_b);
        let segments = sent.iter().filter(|f| is_tcp(f)).count();
        if answers && sent.iter().any(|f| is_arp(f)) {
            for lookup in sent.iter().filter(|f| is_arp(f)) {
                put(&mut self.port_a, lookup);
            }
            self.b.poll(self.now, &mut self.port_b);
            for reply in frames(&mut self.port_a).iter().filter(|f| is_arp(f)) {
                put(&mut self.port_b, reply);
            }
            return segments + self.poll_and_sleep(answers);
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
            for _ in 0..self.poll_and_sleep(true) {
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
/// is gone, its first keep-alive put off; none when it is still open after an hour.
fn end_of_a_connection_to_a_dead_peer(rows: usize) -> Option<i64> {
    let mut hosts = Hosts::new(rows, Some(Duration::from_secs(130)));
    hosts.take_every_identification();
    let start = hosts.now;
    while hosts.now < start + Duration::from_secs(3600) {
        hosts.poll_and_sleep(false);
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
        hosts.take_every_identification();
        hosts.answers_to(&segment, others)
    })
}

/// The first identification is free again after 120 s.
const FREE_AGAIN: [[i64; 1]; 2] = [[120], [120]];

#[test]
fn a_put_off_ack_goes_once_it_can() {
    let send = |hosts: &mut Hosts| {
        hosts.b.tcp_mut(&hosts.server).send(b"text").unwrap();
    };
    assert_eq!(answered_at(2, send), FREE_AGAIN, "two rows");
    assert_eq!(answered_at(1, send), FREE_AGAIN, "one row");
}

#[test]
fn a_put_off_reset_goes_once_it_can() {
    let send = |hosts: &mut Hosts| {
        let closed = IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 81);
        let _refused = hosts.b.connect(closed, 0).unwrap();
    };
    assert_eq!(answered_at(2, send), FREE_AGAIN, "two rows");
    assert_eq!(answered_at(1, send), FREE_AGAIN, "one row");
}

/// When A asks to be polled after `call`, made 30 ms after a segment was put
/// off, in which time A took frames and sent none. Four octets wait to be read.
fn asks_for_a_poll_after(call: fn(&mut Hosts)) -> Option<Instant> {
    let mut hosts = Hosts::new(1, None);
    hosts.b.tcp_mut(&hosts.server).send(b"text").unwrap();
    hosts.b.poll(hosts.now, &mut hosts.port_b);
    hosts.take_every_identification();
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
