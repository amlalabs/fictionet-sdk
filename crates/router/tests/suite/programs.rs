//! The programs of `fictionet-router-examples`, run with packets.

use std::error::Error as AnyError;
use std::io;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::thread;

use fictionet_core::Endpoint;
use fictionet_net::Net;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Duration;
use fictionet_router_examples::gateway::gateway;
use fictionet_router_examples::guests::guests;
use fictionet_router_examples::limit::limit;
use fictionet_router_examples::machines::Machines;
use fictionet_router_examples::no_heap::no_heap;
use fictionet_router_examples::server::server;
use fictionet_router_examples::ssh::ssh;
use fictionet_router_examples::translation::{Translate, translation};
use fictionet_router_examples::two_rules::two_rules;

use super::host::secrets;
use super::*;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

const LAN: usize = 0;
const GUESTS: usize = 1;
const HOME: [u8; 4] = [198, 51, 100, 9];
const GUEST: [u8; 4] = [203, 0, 113, 9];
/// The router's own address at the provider.
const ROUTER: [u8; 4] = [192, 0, 2, 2];
/// A machine on the internet.
const WEB: [u8; 4] = [8, 8, 4, 4];

/// A device whose other end the test holds.
#[derive(Clone)]
struct Cable {
    wire: Arc<Mutex<Wire>>,
    /// The frame that is being received or written.
    frame: Vec<u8>,
}

impl Cable {
    fn new() -> Self {
        Self {
            wire: Arc::new(Mutex::new(Wire::new(Medium::Ip, 1500))),
            frame: Vec::new(),
        }
    }

    fn put(&self, p: &[u8]) {
        self.wire.lock().unwrap().received.push_back(p.to_vec());
    }

    fn take(&self) -> Vec<Vec<u8>> {
        std::mem::take(&mut self.wire.lock().unwrap().sent)
    }
}

impl Device for Cable {
    fn capabilities(&self) -> DeviceCapabilities {
        self.wire.lock().unwrap().capabilities()
    }

    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.frame = self.wire.lock().unwrap().receive(now)?.to_vec();
        Some(&self.frame)
    }

    fn release(&mut self) {
        self.wire.lock().unwrap().release();
    }

    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }

    fn send(&mut self) {
        let frame = std::mem::take(&mut self.frame);
        self.wire.lock().unwrap().sent.push(frame);
    }
}

type End = (Cable, HardwareAddress, LinkSecrets);
type Outcome = Result<(), Box<dyn AnyError>>;

/// What a program waits with: it says until when, and hears what time it is.
struct Wait {
    until: Sender<Option<Instant>>,
    time: Receiver<Instant>,
}

impl Wait {
    fn wait(&self, until: Option<Instant>) -> io::Result<Instant> {
        self.until.send(until).map_err(io::Error::other)?;
        self.time.recv().map_err(io::Error::other)
    }
}

/// A program that runs, until the test is over.
struct Run {
    cables: Vec<Cable>,
    until: Receiver<Option<Instant>>,
    time: Sender<Instant>,
    now: Instant,
}

impl Run {
    /// Starts `program` with `N` devices.
    fn start<const N: usize>(
        program: impl FnOnce([End; N], Wait) -> Outcome + Send + 'static,
    ) -> Self {
        let cables: [Cable; N] = core::array::from_fn(|_| Cable::new());
        let ends = cables
            .clone()
            .map(|c| (c, HardwareAddress::Ip, link_secrets(0)));
        let (until, hears_until) = channel();
        let (says_time, time) = channel();
        thread::spawn(move || {
            let stopped = program(ends, Wait { until, time }).unwrap_err();
            assert!(stopped.is::<io::Error>(), "{stopped}");
        });
        let run = Self {
            cables: cables.into(),
            until: hears_until,
            time: says_time,
            now: Instant::ZERO,
        };
        run.settle();
        run
    }

    /// Lets the program go on until it waits for something new.
    fn settle(&self) {
        while self.until.recv().unwrap().is_some_and(|t| t <= self.now) {
            self.time.send(self.now).unwrap();
        }
    }

    /// Wakes the program, and gives what it sent, with the port of each.
    fn wake(&self) -> Vec<(usize, Vec<u8>)> {
        self.time.send(self.now).unwrap();
        self.settle();
        let ports = self.cables.iter().enumerate();
        ports
            .flat_map(|(port, cable)| cable.take().into_iter().map(move |p| (port, p)))
            .collect()
    }

    fn give(&self, port: usize, p: &[u8]) -> Vec<(usize, Vec<u8>)> {
        self.cables[port].put(p);
        self.wake()
    }

    /// The packet the program sends out of `port`, and nothing else, for `p`.
    fn passes(&self, from: usize, p: &[u8], port: usize) -> Vec<u8> {
        let sent = self.give(from, p);
        let [(out, p)] = &sent[..] else {
            panic!("{sent:x?}");
        };
        assert_eq!(*out, port);
        p.clone()
    }
}

/// `p` with these ports, as a TCP packet if `is_tcp`.
fn ports(mut p: Vec<u8>, is_tcp: bool, from: u16, to: u16) -> Vec<u8> {
    p[9] = if is_tcp { 6 } else { 17 };
    seal(&mut p);
    p[20..22].copy_from_slice(&from.to_be_bytes());
    p[22..24].copy_from_slice(&to.to_be_bytes());
    p
}

fn tcp(from: ([u8; 4], u16), to: ([u8; 4], u16)) -> Vec<u8> {
    ports(packet4(from.0, to.0, 60, 0, 9), true, from.1, to.1)
}

fn udp(from: ([u8; 4], u16), to: ([u8; 4], u16)) -> Vec<u8> {
    ports(packet4(from.0, to.0, 60, 0, 9), false, from.1, to.1)
}

/// The addresses and ports of `p`, a packet of TCP or UDP.
fn ends(p: &[u8]) -> (([u8; 4], u16), ([u8; 4], u16)) {
    let address = |at: usize| p[at..at + 4].try_into().unwrap();
    let port = |at| u16::from_be_bytes([p[at], p[at + 1]]);
    ((address(12), port(20)), (address(16), port(22)))
}

#[test]
fn the_gateway_joins_the_local_network_and_the_internet() {
    let run = Run::start(|[lan, wan], w| gateway(lan, wan, |t| w.wait(t)));
    let out = packet4(HOME, WEB, 60, 0, 9);
    assert_eq!(run.passes(LAN, &out, 1), one_hop_on(&out));
    let back = packet4(WEB, HOME, 60, 0, 9);
    assert_eq!(run.passes(1, &back, LAN), one_hop_on(&back));
}

#[test]
fn guests_reach_the_internet_and_not_the_local_network() {
    let program =
        |[lan, visitors, wan]: [End; 3], w: Wait| guests(lan, visitors, wan, |t| w.wait(t));
    let run = Run::start(program);
    run.passes(GUESTS, &packet4(GUEST, WEB, 60, 0, 9), 2);
    assert_eq!(run.give(GUESTS, &packet4(GUEST, HOME, 60, 0, 9)), []);
}

#[test]
fn guests_send_as_much_as_the_limit_says() {
    let (dropped, count) = channel();
    let program = move |[lan, visitors, wan]: [End; 3], w: Wait| {
        let report = |n| dropped.send(n).unwrap();
        limit(lan, visitors, wan, report, |t| w.wait(t))
    };
    let mut run = Run::start(program);
    let p = packet4(GUEST, WEB, 60, 0, 9);
    let mut passed = 0;
    for _ in 0..200 {
        passed += run.give(GUESTS, &p).len();
    }
    assert_eq!(passed, 101);
    assert_eq!(count.try_iter().last(), Some(99));
    // The local network has no limit, and guests may go on after a while.
    run.passes(LAN, &packet4(HOME, WEB, 60, 0, 9), 2);
    run.now += Duration::from_millis(1);
    run.passes(GUESTS, &p, 2);
    assert_eq!(run.give(GUESTS, &p), []);
}

#[test]
fn guests_open_no_ssh_and_are_told() {
    let program = |[lan, visitors, wan]: [End; 3], w: Wait| ssh(lan, visitors, wan, |t| w.wait(t));
    let run = Run::start(program);
    let open = tcp((GUEST, 5000), (WEB, 22));
    let error = run.passes(GUESTS, &open, GUESTS);
    assert_eq!((&error[16..20], &error[20..22]), (&GUEST[..], &[3, 13][..]));
    // A fragment that hides its ports is dropped too.
    let later = ports(packet4(GUEST, WEB, 60, 3, 9), true, 0, 0);
    assert_eq!(run.give(GUESTS, &later), []);
    run.passes(GUESTS, &tcp((GUEST, 5000), (WEB, 443)), 2);
    run.passes(GUESTS, &packet4(GUEST, WEB, 60, 3, 9), 2);
    run.passes(LAN, &tcp((HOME, 5000), (WEB, 22)), 2);
}

#[test]
fn two_rules_hold_at_once() {
    let program =
        |[lan, visitors, wan]: [End; 3], w: Wait| two_rules(lan, visitors, wan, |t| w.wait(t));
    let run = Run::start(program);
    run.passes(GUESTS, &tcp((GUEST, 5000), (WEB, 443)), 2);
    run.passes(GUESTS, &tcp((GUEST, 5000), (WEB, 22)), GUESTS);
    assert_eq!(run.give(GUESTS, &tcp((GUEST, 5000), (HOME, 443))), []);
}

#[test]
fn machines_start_and_stop() {
    let mut machines = Machines::new(3).unwrap();
    let start = |machines: &mut Machines<Wire>, n: u8| {
        let gateway = cidr(v4([10, 0, n, 1]), 24);
        let wire = Wire::new(Medium::Ip, 1500);
        machines
            .start(
                n.into(),
                wire,
                HardwareAddress::Ip,
                link_secrets(n),
                gateway,
            )
            .unwrap();
    };
    start(&mut machines, 0);
    start(&mut machines, 1);
    let p = packet4(A, B, 60, 0, 9);
    let sent = |machines: &mut Machines<Wire>, to: usize| {
        let first = machines.device(0).unwrap();
        first.received.push_back(p.clone());
        machines.poll(at_ms(0));
        let to = machines.device(to)?;
        Some(std::mem::take(&mut to.sent))
    };
    assert_eq!(sent(&mut machines, 1), Some(vec![one_hop_on(&p)]));
    machines.stop(1).unwrap();
    assert_eq!(sent(&mut machines, 1), None);
    // What came for it while it was stopped is gone.
    start(&mut machines, 1);
    assert_eq!(sent(&mut machines, 1), Some(vec![one_hop_on(&p)]));
}

/// What a machine behind `port` of `run` hears from the server at `to`.
fn hears(run: &mut Run, port: usize, own: [u8; 4], to: [u8; 4]) -> Vec<u8> {
    let mut cable = Wire::new(Medium::Ip, 1500);
    let mut net = Net::builder(HardwareAddress::Ip, secrets(2))
        .tcp_capacity(1)
        .build(&mut cable, run.now)
        .unwrap();
    net.set_ip_addrs(&[cidr(v4(own), 24)]).unwrap();
    let mut gateway = own;
    gateway[3] = 1;
    net.set_routes(&[Route::new_ipv4_gateway(gateway.into())])
        .unwrap();
    let stream = net
        .connect((v4(to), 80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    let mut heard = [0; 9];
    for _ in 0..1000 {
        net.poll(run.now, &mut cable);
        for p in cable.sent.drain(..) {
            run.cables[port].put(&p);
        }
        for (out, p) in run.wake() {
            assert_eq!(out, port);
            cable.received.push_back(p);
        }
        net.poll(run.now, &mut cable);
        if let Ok(len) = net.tcp_mut(&stream).peek_slice(&mut heard)
            && len > 0
        {
            return heard[..len].to_vec();
        }
        run.now += Duration::from_millis(1);
    }
    panic!("the server says nothing");
}

#[test]
fn the_server_on_the_gateway_is_heard_on_both_sides() {
    let mut run = Run::start(|[lan, wan], w| server(lan, wan, secrets(1), |t| w.wait(t)));
    assert_eq!(hears(&mut run, LAN, HOME, [198, 51, 100, 1]), b"hello");
    assert_eq!(hears(&mut run, LAN, HOME, ROUTER), b"hello");
    assert_eq!(hears(&mut run, 1, [192, 0, 2, 1], ROUTER), b"hello");
}

#[test]
fn the_program_without_a_heap_keeps_its_rules_and_serves() {
    let program = |[tap, tunnel]: [End; 2], w: Wait| {
        let mut slots = vec![Slot::EMPTY; 16];
        no_heap::<_, _, Box<dyn AnyError>>(tap, (tunnel.0, tunnel.2), &mut slots, secrets(1), |t| {
            Ok(w.wait(t)?)
        })
    };
    let mut run = Run::start(program);
    run.passes(1, &tcp((WEB, 443), (HOME, 5000)), 0);
    let error = run.passes(1, &udp((WEB, 53), (HOME, 5000)), 1);
    assert_eq!(error[20..22], [3, 13]);
    let error = run.passes(0, &tcp((HOME, 5000), (WEB, 25)), 0);
    assert_eq!(error[20..22], [3, 13]);
    assert_eq!(hears(&mut run, 0, HOME, [198, 51, 100, 1]), b"hello");
}

/// The gateway that translates addresses, with 10.0.0.0/24 inside.
fn translator() -> Run {
    Run::start(|[lan, wan], w| translation(lan, wan, |t| w.wait(t)))
}

/// Machine `n` inside.
const fn inside(n: u8) -> [u8; 4] {
    [10, 0, 0, n]
}

#[test]
fn a_translated_conversation_goes_both_ways() {
    let run = translator();
    for make in [tcp, udp] {
        // Two machines inside with the same port, to the same server.
        let mut places = vec![];
        for n in [8, 9] {
            let out = run.passes(LAN, &make((inside(n), 5000), (WEB, 53)), 1);
            let ((source, port), to) = ends(&out);
            assert_eq!((source, to), (ROUTER, (WEB, 53)));
            assert_eq!(checksum(&out[..20]), 0);
            places.push((n, port));
        }
        assert_ne!(places[0].1, places[1].1);
        for (n, port) in places {
            let back = run.passes(1, &make((WEB, 53), (ROUTER, port)), LAN);
            assert_eq!(ends(&back), ((WEB, 53), (inside(n), 5000)));
            // What it sends next has the same port.
            let out = run.passes(LAN, &make((inside(n), 5000), (WEB, 53)), 1);
            assert_eq!(ends(&out).0, (ROUTER, port));
        }
    }
}

#[test]
fn a_translated_echo_comes_back() {
    let run = translator();
    let mut p = packet4(inside(9), WEB, 60, 0, 9);
    p[24..26].copy_from_slice(&[1, 2]);
    let out = run.passes(LAN, &echo_request(p), 1);
    assert_eq!((&out[12..16], out[20]), (&ROUTER[..], 8));
    assert_eq!(checksum(&out[20..]), 0);
    let mut reply = echo_request(packet4(WEB, ROUTER, 60, 0, 9));
    reply[20..].copy_from_slice(&out[20..]);
    reply[20] = 0;
    reply[22..24].fill(0);
    let sum = checksum(&reply[20..]);
    reply[22..24].copy_from_slice(&sum.to_be_bytes());
    let back = run.passes(1, &reply, LAN);
    assert_eq!(
        (&back[16..20], &back[24..26]),
        (&inside(9)[..], &[1, 2][..])
    );
    assert_eq!(checksum(&back[20..]), 0);
}

/// Destination Unreachable, with `code`, from `teller` about `p`.
fn unreachable(teller: [u8; 4], code: u8, p: &[u8]) -> Vec<u8> {
    let source = p[12..16].try_into().unwrap();
    let mut error = packet4(teller, source, 28 + p.len(), 0, 9);
    error[9] = 1;
    seal(&mut error);
    error[20..28].copy_from_slice(&[3, code, 0, 0, 0, 0, 0, 0]);
    error[28..].copy_from_slice(p);
    let sum = checksum(&error[20..]);
    error[22..24].copy_from_slice(&sum.to_be_bytes());
    error
}

#[test]
fn an_error_reaches_the_machine_whose_packet_it_is_about() {
    let run = translator();
    let sent = udp((inside(9), 5000), (WEB, 53));
    let out = run.passes(LAN, &sent, 1);
    let teller = [192, 0, 2, 1];
    let back = run.passes(1, &unreachable(teller, 3, &out), LAN);
    assert_eq!(
        (&back[12..16], &back[16..20]),
        (&teller[..], &inside(9)[..])
    );
    assert_eq!(ends(&back[28..]), ((inside(9), 5000), (WEB, 53)));
    assert_eq!((checksum(&back[20..]), checksum(&back[28..48])), (0, 0));

    // The other way: a machine inside has no such socket.
    let port = ends(&out).0.1;
    let asked = run.passes(1, &udp((WEB, 53), (ROUTER, port)), LAN);
    let told = run.passes(LAN, &unreachable(inside(9), 3, &asked), 1);
    assert_eq!((&told[12..16], &told[16..20]), (&ROUTER[..], &WEB[..]));
    assert_eq!(ends(&told[28..]), ((WEB, 53), (ROUTER, port)));
    assert_eq!(checksum(&told[20..]), 0);

    // The router's own error about such a packet hides the machine as well.
    let mut last = udp((WEB, 53), (ROUTER, port));
    last[8] = 1;
    seal(&mut last);
    let told = run.passes(1, &last, 1);
    assert_eq!(told[20], 11);
    assert_eq!(ends(&told[28..]), ((WEB, 53), (ROUTER, port)));
}

#[test]
fn a_full_table_gives_the_oldest_place_to_a_new_conversation() {
    let mut run = translator();
    let mut places = vec![];
    for n in 0..=256 {
        run.now += Duration::from_millis(1);
        let out = run.passes(LAN, &udp((inside(9), 5000 + n), (WEB, 53)), 1);
        places.push(ends(&out).0.1);
    }
    assert_eq!(places[256], places[0]);
    let back = run.passes(1, &udp((WEB, 53), (ROUTER, places[0])), LAN);
    assert_eq!(ends(&back).1, (inside(9), 5256));
}

#[test]
fn what_cannot_be_translated_stays_inside() {
    let run = translator();
    let mut other = packet4(inside(9), WEB, 60, 0, 9);
    other[9] = 47;
    seal(&mut other);
    let later = packet4(inside(9), WEB, 60, 3, 9);
    for p in [other, later] {
        assert_eq!(run.give(LAN, &p), []);
    }
}

#[test]
fn the_routers_own_socket_and_a_machine_inside_share_a_port() {
    // Port 32770 is one of the table's.
    const PORT: u16 = 32_770;
    let outside = [10, 0, 1, 1];
    let rule = Translate::<256>::new(1, v4(outside));
    let mut r = rig_with(&[IP, IP], vec![], rule);
    let mut net = Net::builder(HardwareAddress::Ip, secrets(1))
        .udp_capacity(1)
        .build(&mut r.router, at_ms(0))
        .unwrap();
    r.router.attach(&mut net).unwrap();
    let own = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let server = (B, 53);

    // Four machines inside take the first places, and one has the same port.
    let mut inside_sees = vec![];
    for n in 0..4 {
        let sent = r.answers(0, &udp((inside(20 + n), PORT), server));
        inside_sees.push(ends(&sent[0].1).0);
    }
    let to = Endpoint::new(v4(B), 53);
    net.udp_mut(&own).send_to(b"own", to).unwrap();
    net.poll(at_ms(0), &mut r.router);
    let sent = r.poll(0);
    let [(1, out)] = &sent[..] else {
        panic!("{sent:x?}");
    };
    let own_sees = ends(out).0;
    assert_eq!((own_sees.0, &out[28..]), (outside, &b"own"[..]));
    assert!(!inside_sees.contains(&own_sees));

    // Each gets its own answer.
    for (n, seen) in inside_sees.into_iter().enumerate() {
        let back = r.answers(1, &udp(server, seen));
        assert!(matches!(&back[..], [(0, p)] if ends(p).1 == (inside(20 + n as u8), PORT)));
    }
    let mut answer = udp(server, own_sees);
    answer[24..28].copy_from_slice(&[0, 40, 0, 0]);
    assert_eq!(r.answers(1, &answer), []);
    net.poll(at_ms(0), &mut r.router);
    let mut heard = [0; 64];
    let (len, meta) = net.udp(&own).peek_slice(&mut heard).unwrap();
    assert_eq!((&heard[..len], meta.endpoint()), (&answer[28..], to));
}
