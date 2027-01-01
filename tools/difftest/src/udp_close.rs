//! A UDP socket closed with a datagram unsent, and its port bound again.
//!
//! The socket sends to a neighbor whose hardware address no one has yet,
//! closes, and a second socket takes its port at once and sends too. The
//! harness plays the neighbor by hand: it answers for its address or never
//! does, returns a Port Unreachable about the closed socket's datagram, and
//! sends one to the port. The same steps run against Fictionet in-process
//! and Linux in the guest, and a note on each run (`told`) says what error the
//! second socket was given.

use std::collections::VecDeque;
use std::net::IpAddr;
use std::time::{Duration, Instant};

use fictionet_core::Time;
use fictionet_core::{Cidr, Endpoint};
use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4, GUEST_V6};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::TcpBuffers;
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions};
use fictionet_net::{Error, Net, OwnedNet, Secrets, UdpSocket};

use crate::dst::frames::{self, Checksum, Ip4};
use crate::link::Direction;
use crate::monitor::{Event, Violation};
use crate::run::parse_report;
use crate::scenarios::SUBJECT_MAC;
use crate::suite::{Cell, Options, Pairing};
use crate::vm::Vm;
use crate::wire::{self, Packet, Transport};

/// The buffers of the sockets on [`network`].
pub(crate) const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
pub(crate) const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// The port the harness's datagrams come from and the closed socket sent to.
const HARNESS_PORT: u16 = 9;

/// One run: the neighbor's address, and whether it ever answers.
#[derive(Clone, Copy)]
struct Case {
    name: &'static str,
    neighbor: IpAddr,
    port: u16,
    answers: bool,
}

fn cases() -> Vec<Case> {
    let v6 = |last| IpAddr::from([0xfd00, 0, 0, 0, 0, 0, 0, last]);
    [
        ("udp-close-answered", IpAddr::from([10, 0, 0, 71]), true),
        ("udp-close-answered-v6", v6(0x71), true),
        ("udp-close-unanswered", IpAddr::from([10, 0, 0, 72]), false),
        ("udp-close-unanswered-v6", v6(0x72), false),
    ]
    .into_iter()
    .zip(5100..)
    .map(|((name, neighbor, answers), port)| Case {
        name,
        neighbor,
        port,
        answers,
    })
    .collect()
}

/// An Ethernet frame from the neighbor carrying the IP `packet`.
fn framed(packet: &[u8]) -> Vec<u8> {
    frames::ethernet(SUBJECT_MAC, GUEST_MAC, packet)
}

impl Case {
    /// The subject's address of the neighbor's family.
    fn subject(&self) -> IpAddr {
        if self.neighbor.is_ipv6() {
            IpAddr::from(GUEST_V6)
        } else {
            IpAddr::from(GUEST_V4)
        }
    }

    /// Whether `frame` asks for the neighbor's hardware address.
    fn asked(&self, frame: &[u8]) -> bool {
        match wire::parse(frame).map(|f| f.packet) {
            Some(Packet::Arp { op: 1, target, .. }) => target == self.neighbor,
            Some(Packet::Ip(ip)) => matches!(
                (&ip.transport, self.neighbor),
                (Transport::Icmp { kind: 135, body, .. }, IpAddr::V6(a))
                    if body.get(4..20) == Some(&a.octets()[..])
            ),
            _ => false,
        }
    }

    /// The neighbor's answer (an ARP reply, a Neighbor Advertisement).
    fn answer(&self) -> Vec<u8> {
        match self.neighbor {
            IpAddr::V4(a) => wire::build_arp_reply(SUBJECT_MAC, a.octets(), GUEST_MAC, GUEST_V4),
            IpAddr::V6(a) => {
                let mut m = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
                m.extend_from_slice(&a.octets());
                m.extend_from_slice(&[2, 1]);
                m.extend_from_slice(&SUBJECT_MAC);
                let base = wire::pseudo(self.neighbor, self.subject(), 58, m.len());
                let check = !(wire::sum(base, &m) as u16);
                m[2..4].copy_from_slice(&check.to_be_bytes());
                let mut packet =
                    frames::ip_packet(self.neighbor, self.subject(), 58, &m, Ip4::default());
                packet[7] = 255;
                framed(&packet)
            }
        }
    }

    /// The neighbor's Port Unreachable about the datagram in `frame`.
    fn unreachable(&self, frame: &[u8]) -> Vec<u8> {
        let kind = if self.neighbor.is_ipv6() {
            (1, 4)
        } else {
            (3, 3)
        };
        let quoted = frames::ip_of(frame);
        framed(&frames::icmp_error(
            self.neighbor,
            self.subject(),
            kind,
            0,
            quoted,
        ))
    }

    /// A datagram from the neighbor to the port.
    fn inbound(&self) -> Vec<u8> {
        let (from, to) = (self.neighbor, self.subject());
        let datagram = frames::udp(
            (from, HARNESS_PORT),
            (to, self.port),
            b"new",
            Checksum::Right,
        );
        framed(&frames::ip_packet(from, to, 17, &datagram, Ip4::default()))
    }
}

/// What the second socket was told: the datagrams it read and the errors.
struct Told {
    datagrams: u64,
    error: String,
}

/// The stack under test.
trait Subject {
    /// Sends `frame` to it.
    fn send(&mut self, frame: &[u8]);
    /// The frames it sends in `ms`.
    fn collect(&mut self, ms: u64) -> Vec<Vec<u8>>;
    /// What its second socket was told.
    fn told(&mut self) -> Result<Told, String>;
}

/// The frames to and from Fictionet.
#[derive(Default)]
pub(crate) struct Port {
    pub(crate) rx: VecDeque<Vec<u8>>,
    pub(crate) tx: Vec<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Port {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push(std::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

/// Fictionet, on a simulated clock.
struct Ours {
    net: OwnedNet,
    port: Port,
    now_ms: u64,
    second: UdpSocket,
}

/// Fictionet at `address` with the hardware address `mac`, past its
/// duplicate address test: the network, its port, with no frame in it, and
/// the time in milliseconds.
pub(crate) fn network(mac: [u8; 6], address: IpAddr) -> Result<(OwnedNet, Port, u64), Error> {
    let mut port = Port::default();
    let net = Net::builder(HardwareAddress::Ethernet(EthernetAddress(mac)), secrets())
        .tcp_capacity(2)
        .udp_capacity(2)
        .build(&mut port, Time::ZERO)?;
    settled(net, port, address)
}

pub(crate) const fn secrets() -> Secrets {
    Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    }
}

/// `net` with `address`, past the duplicate address detection, and the time.
pub(crate) fn settled(
    mut net: OwnedNet,
    mut port: Port,
    address: IpAddr,
) -> Result<(OwnedNet, Port, u64), Error> {
    let own = Cidr::new(address.into(), if address.is_ipv6() { 64 } else { 24 })?;
    net.set_ip_addrs(&[own])?;
    let mut now_ms = 0;
    while now_ms < 5000 {
        net.poll(Time::from_millis(now_ms), &mut port);
        now_ms += 10;
    }
    port.tx.clear();
    Ok((net, port, now_ms))
}

impl Ours {
    fn new(case: &Case) -> Result<Self, Error> {
        let (mut net, port, now_ms) = network(GUEST_MAC, case.subject())?;
        let to = Endpoint::from((case.neighbor, HARNESS_PORT));
        let first = net.bind_udp(case.port, UDP, UdpOptions::new())?;
        net.udp_mut(&first).send_to(b"old", to)?;
        net.close(first)?;
        let second = net.bind_udp(case.port, UDP, UdpOptions::new())?;
        net.udp_mut(&second).send_to(b"new", to)?;
        Ok(Self {
            net,
            port,
            now_ms,
            second,
        })
    }
}

impl Subject for Ours {
    fn send(&mut self, frame: &[u8]) {
        self.port.rx.push_back(frame.to_vec());
    }

    fn collect(&mut self, ms: u64) -> Vec<Vec<u8>> {
        for _ in 0..ms {
            self.net
                .poll(Time::from_millis(self.now_ms), &mut self.port);
            self.now_ms += 1;
        }
        std::mem::take(&mut self.port.tx)
    }

    fn told(&mut self) -> Result<Told, String> {
        let mut udp = self.net.udp_mut(&self.second);
        let error = udp.take_error().map_err(|e| e.to_string())?;
        let mut datagrams = 0;
        while udp.recv_from(&mut [0; 16]).is_ok() {
            datagrams += 1;
        }
        Ok(Told {
            datagrams,
            error: error.map_or_else(
                || "none".into(),
                |e| match e {
                    UdpError::Icmp(m) => format!("icmp type {} code {}", m.kind, m.code),
                    UdpError::Refused(why) => format!("refused {why:?}"),
                },
            ),
        })
    }
}

/// Linux in the guest, in real time.
struct Linux<'a> {
    vm: &'a mut Vm,
    command: u64,
}

impl<'a> Linux<'a> {
    fn new(case: &Case, vm: &'a mut Vm) -> Self {
        vm.flush_frames();
        let command = vm.command(&format!(
            "udp reopen addr={} port={HARNESS_PORT} sport={} timeout_ms=5500",
            case.neighbor, case.port
        ));
        Self { vm, command }
    }
}

impl Subject for Linux<'_> {
    fn send(&mut self, frame: &[u8]) {
        self.vm.send_frame(frame);
    }

    fn collect(&mut self, ms: u64) -> Vec<Vec<u8>> {
        let deadline = Instant::now() + Duration::from_millis(ms);
        let mut got = Vec::new();
        while let Some(left) = deadline.checked_duration_since(Instant::now()) {
            got.extend(self.vm.recv_frame(left));
        }
        got
    }

    fn told(&mut self) -> Result<Told, String> {
        let deadline = Instant::now() + Duration::from_secs(8);
        while Instant::now() < deadline {
            if let Some(answer) = self.vm.done(self.command) {
                let report = parse_report(&answer);
                return Ok(Told {
                    datagrams: report.rx,
                    error: report.err,
                });
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        Err("the guest did not answer".into())
    }
}

/// A datagram the subject sent: its payload, and the frame it went in.
type Datagram = (Vec<u8>, Vec<u8>);

/// The run's frames, its trace and what was wrong.
#[derive(Default)]
struct Run {
    events: Vec<Event>,
    lines: Vec<String>,
    problems: Vec<String>,
    notes: Vec<Violation>,
}

impl Run {
    fn log(&mut self, direction: Direction, frame: &[u8]) {
        self.events.push(Event {
            time_us: 0,
            direction,
            sent: true,
            frame: frame.to_vec(),
            dropped: false,
        });
        let who = if direction == Direction::Out {
            "S>"
        } else {
            "P>"
        };
        if let Some(parsed) = wire::parse(frame) {
            self.lines.push(format!("{who} {}", wire::summary(&parsed)));
        }
    }

    fn send(&mut self, subject: &mut dyn Subject, frame: &[u8]) {
        self.log(Direction::In, frame);
        subject.send(frame);
    }

    /// The subject's datagrams to the neighbor in `ms`, each its payload
    /// and its frame, and whether it asked for the neighbor's address.
    fn collect(
        &mut self,
        subject: &mut dyn Subject,
        case: &Case,
        ms: u64,
    ) -> (Vec<Datagram>, bool) {
        let mut datagrams = Vec::new();
        let mut asked = false;
        for frame in subject.collect(ms) {
            self.log(Direction::Out, &frame);
            asked |= case.asked(&frame);
            if let Some(Packet::Ip(ip)) = wire::parse(&frame).map(|f| f.packet)
                && let Transport::Udp {
                    sport,
                    dport: HARNESS_PORT,
                    payload,
                    checksum_ok: true,
                } = ip.transport
                && sport == case.port
            {
                datagrams.push((payload, frame));
            }
        }
        (datagrams, asked)
    }

    fn check(&mut self, right: bool, problem: &str) {
        if !right {
            self.problems.push(problem.into());
        }
    }
}

fn run(case: &Case, subject: &mut dyn Subject) -> Run {
    let mut r = Run::default();
    let (early, asked) = r.collect(subject, case, 200);
    r.check(early.is_empty(), "sent before the neighbor answered");
    r.check(asked, "the neighbor's address was not asked for");
    if case.answers {
        r.send(subject, &case.answer());
        let (sent, _) = r.collect(subject, case, 300);
        let payloads: Vec<&[u8]> = sent.iter().map(|(p, _)| &p[..]).collect();
        r.check(
            payloads == [&b"old"[..], b"new"],
            "the closed socket's datagram, then the new one's, did not both go",
        );
        if let Some((_, old)) = sent.first() {
            r.send(subject, &case.unreachable(old));
        }
    } else {
        let (sent, _) = r.collect(subject, case, 4500);
        r.check(sent.is_empty(), "sent with no answer from the neighbor");
    }
    r.send(subject, &case.inbound());
    let _ = r.collect(subject, case, 200);
    match subject.told() {
        Ok(told) => {
            r.notes.push(Violation::new(
                "told",
                Direction::Out,
                0,
                format!("the port's new socket was given error {}", told.error),
            ));
            r.check(
                told.datagrams == 1,
                "the new socket did not get the arrival",
            );
        }
        Err(e) => r.problems.push(e),
    }
    r
}

fn cell(case: &Case, pairing: Pairing, run: Run, options: &Options) -> Cell {
    if !run.problems.is_empty() {
        let outcome = crate::run::Outcome {
            events: run.events,
            ..crate::run::Outcome::default()
        };
        let name = format!("{}-{}", case.name, pairing.heading().replace('>', "-"));
        crate::suite::write_pcap(&options.out, &name, &outcome);
    }
    Cell {
        scenario: case.name.into(),
        pairing,
        problems: run.problems,
        violations: run.notes,
        peer_violations: Vec::new(),
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: 0,
        trace: run.lines,
        states: String::new(),
    }
}

fn wanted(options: &Options) -> impl Iterator<Item = Case> {
    cases().into_iter().filter(|c| {
        options
            .only
            .as_ref()
            .is_none_or(|o| c.name.contains(o.as_str()))
    })
}

/// Fictionet's runs, in-process.
#[must_use]
pub fn run_sim(options: &Options) -> Vec<Cell> {
    wanted(options)
        .map(|case| {
            let run = match Ours::new(&case) {
                Ok(mut ours) => run(&case, &mut ours),
                Err(e) => Run {
                    problems: vec![e.to_string()],
                    ..Run::default()
                },
            };
            cell(&case, Pairing::OursOurs, run, options)
        })
        .collect()
}

/// Linux's runs, in the guest `vm`.
pub fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    wanted(options)
        .map(|case| {
            let run = run(&case, &mut Linux::new(&case, vm));
            cell(&case, Pairing::Linux, run, options)
        })
        .collect()
}
