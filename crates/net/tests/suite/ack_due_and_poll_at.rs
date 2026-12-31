//! What `poll_at` answers while an ACK is due and the lookup of the neighbour
//! was open in the same millisecond. A copy of the network, polled at that time
//! and 1 ms later, says whether a segment can go.

use std::collections::VecDeque;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, OwnedNet, TcpStream};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

#[derive(Clone, Default)]
struct Port {
    rx: VecDeque<Vec<u8>>,
    sent: Vec<Vec<u8>>,
    frame: Vec<u8>,
    full: bool,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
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
        self.sent.push(std::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

fn is_tcp(f: &[u8]) -> bool {
    f[12..14] == [0x08, 0x00] && f[23] == 6
}

fn is_arp(f: &[u8]) -> bool {
    f[12..14] == [0x08, 0x06]
}

fn host(last: u8, rows: usize, port: &mut Port) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .tcp_capacity(rows)
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

/// A holds a connection from B and forgot B's link address; `again` is a
/// segment of B that A has: it must be answered by an ACK.
#[derive(Clone)]
struct Run {
    a: OwnedNet,
    b: OwnedNet,
    pa: Port,
    pb: Port,
    now: Instant,
    again: Vec<u8>,
    did: Vec<String>,
}

const fn ms(t: Instant) -> i64 {
    t.total_micros() / 1000
}

impl Run {
    fn new(rows: usize) -> (Self, TcpStream) {
        let (mut pa, mut pb) = (Port::default(), Port::default());
        let mut a = host(1, rows, &mut pa);
        let mut b = host(2, 1, &mut pb);
        let mut listener = a.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let mut now = Instant::ZERO;
        let (mut client, mut server, mut again) = (None, None, Vec::new());
        for step in 0..7_500 {
            if step == 500 {
                let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
                client = Some(
                    b.connect(to, LocalPort::Any, TCP, TcpOptions::new())
                        .unwrap(),
                );
            }
            if server.is_none() {
                server = a.accept(&mut listener).unwrap();
            }
            if step == 600 {
                b.tcp_mut(client.as_ref().unwrap()).send(b"text").unwrap();
            }
            a.poll(now, &mut pa);
            b.poll(now, &mut pb);
            if step == 600 {
                again.clone_from(pb.sent.iter().find(|f| is_tcp(f)).expect("text"));
            }
            pb.rx.extend(pa.sent.drain(..));
            pa.rx.extend(pb.sent.drain(..));
            now += Duration::from_millis(10);
        }
        let run = Self {
            a,
            b,
            pa,
            pb,
            now,
            again,
            did: Vec::new(),
        };
        (run, server.expect("the connection"))
    }

    fn at(&mut self) -> Option<i64> {
        self.a.poll_at(self.now).map(ms)
    }

    fn note(&mut self, what: &str) {
        let sent: Vec<_> = std::mem::take(&mut self.pa.sent);
        let tcp = sent.iter().filter(|f| is_tcp(f)).count();
        let arp = sent.iter().filter(|f| is_arp(f)).count();
        let at = self.at();
        let line = format!(
            "{} {what}: sent {tcp} TCP, {arp} ARP; poll_at {at:?}",
            ms(self.now)
        );
        self.did.push(line);
        // B answers a lookup when it is told to.
        self.pb.rx.extend(sent.into_iter().filter(|f| is_arp(f)));
    }

    fn arrive_only(&mut self) {
        self.pa.rx.push_back(self.again.clone());
        self.a.poll_ingress_single(self.now, &mut self.pa);
        self.note("poll_ingress_single of the segment");
    }

    fn arrive(&mut self, count: usize) {
        for _ in 0..count {
            self.pa.rx.push_back(self.again.clone());
        }
        self.a.poll(self.now, &mut self.pa);
        self.note(&format!("poll with {count} of the segment"));
    }

    fn learn(&mut self) {
        self.a.learn_neighbor(
            Ipv4Address::new(10, 0, 0, 2),
            EthernetAddress([2, 0, 0, 0, 0, 2]),
        );
        self.note("learn_neighbor");
    }

    /// B's answers to the lookups are put before A.
    fn answer_lookup(&mut self) -> bool {
        self.b.poll(self.now, &mut self.pb);
        let replies: Vec<_> = self.pb.sent.drain(..).filter(|f| is_arp(f)).collect();
        let any = !replies.is_empty();
        self.pa.rx.extend(replies);
        any
    }

    /// TCP segments a copy sends when it is polled `later` ms from now with
    /// no frame to take.
    fn would_send(&self, later: u64) -> usize {
        let mut copy = self.clone();
        copy.pa = Port::default();
        copy.a
            .poll(self.now + Duration::from_millis(later), &mut copy.pa);
        copy.pa.sent.iter().filter(|f| is_tcp(f)).count()
    }

    /// The first `later` of 0 and 1 at which a segment could go and which
    /// `poll_at` does not name.
    fn untold(&mut self) -> Option<u64> {
        let at = self.at();
        let now = ms(self.now);
        [0, 1]
            .into_iter()
            .find(|later| at.is_none_or(|t| t > now + *later as i64) && self.would_send(*later) > 0)
    }

    /// Only `poll_at` wakes the caller: after how many ms a segment goes.
    fn follow(&mut self) -> Option<i64> {
        let start = ms(self.now);
        self.pa.full = false;
        while let Some(at) = self.a.poll_at(self.now) {
            if ms(at) > start + 7_200_000 {
                return None;
            }
            self.now = self.now.max(at);
            self.a.poll(self.now, &mut self.pa);
            let went = self.pa.sent.iter().any(|f| is_tcp(f));
            self.note("poll at poll_at");
            if went {
                return Some(ms(self.now) - start);
            }
            if self.answer_lookup() {
                self.did.push("B answers the lookup".into());
            }
        }
        None
    }
}

/// A segment waits for B's link address (the device was full, or a lookup
/// went), the caller gives the address, and the ACK of the segment is due: a
/// poll now sends it, so `poll_at` must name now, and a caller that sleeps
/// until `poll_at` sends it in less than 0.5 s (RFC 9293 3.8.6.3, MUST-40).
#[test]
fn learn_neighbor_wakes_the_segment_that_waits() {
    for rows in [1, 2] {
        for full in [true, false] {
            let (mut run, _server) = Run::new(rows);
            run.pa.full = full;
            run.arrive(1);
            run.pa.full = false;
            run.learn();
            assert_eq!(
                run.would_send(0),
                1,
                "{rows} rows, full {full}: a poll now sends the ACK"
            );
            assert_eq!(
                run.untold(),
                None,
                "{rows} rows, full {full}: poll_at names {:?} at {}, after {:#?}",
                run.at(),
                ms(run.now),
                run.did
            );
            let after = run.follow();
            assert!(
                after.is_some_and(|d| d < 500),
                "{rows} rows, full {full}: the ACK goes after {after:?} ms"
            );
        }
    }
}

const fn below(draw: &mut u64, n: u64) -> u64 {
    *draw ^= *draw << 13;
    *draw ^= *draw >> 7;
    *draw ^= *draw << 17;
    *draw % n
}

/// Random calls, 400 seeds for each of 1 and 2 connections: the states and
/// those in which a segment could go at once or 1 ms later and `poll_at`
/// named neither time.
fn seeds() -> (u64, u64) {
    let (mut states, mut untold) = (0, 0);
    for rows in [1, 2] {
        let (start, server) = Run::new(rows);
        for seed in 1..=400u64 {
            let mut draw = seed * 0x9e37_79b9 + rows as u64;
            let mut run = start.clone();
            for _ in 0..60 {
                run.pa.full = false;
                match below(&mut draw, 12) {
                    0 | 1 => run.arrive_only(),
                    2 => run.arrive(1),
                    3 => run.arrive(2),
                    4 => {
                        run.answer_lookup();
                        run.arrive(1);
                    }
                    5 => {
                        run.answer_lookup();
                        run.a.poll_ingress_single(run.now, &mut run.pa);
                        run.note("poll_ingress_single");
                    }
                    6 => run.learn(),
                    7 => {
                        run.pa.full = true;
                        run.arrive(1);
                    }
                    8 => {
                        run.a.poll_egress(run.now, &mut run.pa);
                        run.note("poll_egress");
                    }
                    9 => {
                        let _ = run.a.tcp_mut(&server).send(b"more");
                        run.note("send");
                    }
                    10 => {
                        let more = [1, 499, 1_000, 61_000][below(&mut draw, 4) as usize];
                        run.now += Duration::from_millis(more);
                    }
                    _ => {
                        if let Some(at) = run.a.poll_at(run.now) {
                            run.now = run.now.max(at);
                        }
                    }
                }
                states += 1;
                if run.untold().is_some() {
                    untold += 1;
                    break;
                }
            }
        }
    }
    (states, untold)
}

#[test]
fn random_calls_with_learn_neighbor_leave_no_segment_untold() {
    let (states, untold) = seeds();
    assert_eq!(untold, 0, "of {states} states");
}

/// The lookup finds a full device, the caller gives the neighbour's address,
/// one ACK goes, and the same segment comes again: its ACK is due, a poll now
/// sends it, so `poll_at` must name now.
#[test]
fn poll_at_names_an_ack_due_after_learn_neighbor() {
    for rows in [1, 2] {
        let (mut run, _server) = Run::new(rows);
        run.pa.full = true;
        run.arrive(1);
        run.pa.full = false;
        run.learn();
        run.arrive(1);
        run.arrive_only();
        assert_eq!(
            run.would_send(0),
            1,
            "{rows} rows: a poll now sends the ACK"
        );
        let at = run.at();
        assert!(
            at.is_some_and(|t| t <= ms(run.now)),
            "{rows} rows: the ACK is due at {}, poll_at names {at:?}",
            ms(run.now)
        );
    }
}
