//! UDP, ICMP, fragments, resolution, DHCP and DNS.
//!
//! The cases that are not one TCP connection: UDP both ways and to a
//! closed port, ICMP echo (with fragments), IPv4 and IPv6 reassembly,
//! address resolution toward a host that never answers, and the DHCP and
//! DNS clients against QEMU's user-mode network (its DHCP server, and its
//! DNS forwarder to the host's resolver).

use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{fill, mismatch};

use crate::app::NO_SOURCE;
use crate::link::Direction;
use crate::monitor::{Event, Monitor};
use crate::run::{Outcome, parse_report};
use crate::scenarios::{SUBJECT_MAC, peer_ip, subject_host, subject_ip};
use crate::stack::{Answer, HostConfig, Stack};
use crate::suite::{Cell, Options, Pairing};
use crate::vm::{Vm, VmConfig};
use crate::wire::{self, Packet, Transport};

/// The stack under test joined to the guest (or to the user-mode network).
struct Pump<'a> {
    subject: &'a mut dyn Stack,
    vm: &'a mut Vm,
    user: bool,
    start: Instant,
    events: Vec<Event>,
}

impl Pump<'_> {
    fn now(&self) -> i64 {
        self.start.elapsed().as_micros() as i64
    }

    fn recv(&self, wait: Duration) -> Option<Vec<u8>> {
        if self.user {
            self.vm.recv_second_frame(wait)
        } else {
            self.vm.recv_frame(wait)
        }
    }

    fn log(&mut self, direction: Direction, sent: bool, frame: &[u8]) {
        let time_us = self.now();
        self.events.push(Event {
            time_us,
            direction,
            sent,
            frame: frame.to_vec(),
            dropped: false,
        });
    }

    /// Moves frames and polls the stack once, waiting at most 1 ms.
    fn turn(&mut self) {
        let now = self.now();
        while let Some(frame) = self.recv(Duration::from_micros(1)) {
            self.log(Direction::In, true, &frame);
            self.log(Direction::In, false, &frame);
            self.subject.receive(frame);
        }
        let mut out = Vec::new();
        self.subject.poll(now, &mut out);
        for frame in out {
            self.log(Direction::Out, true, &frame);
            self.log(Direction::Out, false, &frame);
            if self.user {
                self.vm.send_second_frame(&frame);
            } else {
                self.vm.send_frame(&frame);
            }
        }
        let wait = self
            .subject
            .poll_at(now)
            .map_or(1000, |at| (at - now).clamp(1, 1000));
        if let Some(frame) = self.recv(Duration::from_micros(wait as u64)) {
            self.log(Direction::In, true, &frame);
            self.log(Direction::In, false, &frame);
            self.subject.receive(frame);
        }
    }

    /// Turns until `done` or `limit_ms`; gives whether `done` came.
    fn until(&mut self, limit_ms: u64, mut done: impl FnMut(&mut Self) -> bool) -> bool {
        let deadline = Instant::now() + Duration::from_millis(limit_ms);
        while Instant::now() < deadline {
            self.turn();
            if done(self) {
                return true;
            }
        }
        false
    }

    /// Starts a guest command and turns until its `ready`.
    fn ready(&mut self, command: &str) -> Option<u64> {
        let id = self.vm.command(command);
        let ok = self.until(3000, |p| p.vm.ready(id));
        ok.then_some(id)
    }

    /// Turns until the guest command `id` is done; its answer.
    fn done(&mut self, id: u64, limit_ms: u64) -> Option<String> {
        let mut answer = None;
        self.until(limit_ms, |p| {
            answer = p.vm.done(id);
            answer.is_some()
        });
        answer
    }
}

type Case = fn(&mut Pump<'_>, u16) -> Vec<String>;

fn udp_echo(p: &mut Pump<'_>, port: u16, v6: bool) -> Vec<String> {
    let mut problems = Vec::new();
    let sizes = [1usize, 100, 1000, if v6 { 1452 } else { 1472 }];
    let Some(id) = p.ready(&format!(
        "udp echo port={port} count={} v6={}",
        sizes.len(),
        u8::from(v6)
    )) else {
        return vec!["the guest's echo socket did not start".into()];
    };
    let socket = p.subject.udp_socket(port + 1);
    let to = SocketAddr::new(peer_ip(v6), port);
    for (k, size) in sizes.iter().enumerate() {
        let mut data = vec![0u8; *size];
        fill(k as u64, 0, &mut data);
        // An IPv6 address under its duplicate test is no source yet.
        let mut sent = Ok(());
        p.until(3000, |p| {
            sent = p.subject.udp_send(socket, &data, to);
            !v6 || sent != Err(NO_SOURCE.into())
        });
        if let Err(e) = sent {
            problems.push(format!("send of {size} octets refused: {e}"));
        }
    }
    let mut got = Vec::new();
    p.until(3000, |p| {
        while let Some(d) = p.subject.udp_recv(socket) {
            got.push(d);
        }
        got.len() == sizes.len()
    });
    for (k, size) in sizes.iter().enumerate() {
        let found = got
            .iter()
            .any(|(d, from)| d.len() == *size && mismatch(k as u64, 0, d).is_none() && *from == to);
        if !found {
            problems.push(format!(
                "echo of the {size}-octet datagram missing or wrong (got {} datagrams)",
                got.len()
            ));
        }
    }
    let _ = p.done(id, 1000);
    problems
}

fn udp_echo_v4(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    udp_echo(p, port, false)
}

fn udp_echo_v6(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    udp_echo(p, port, true)
}

fn udp_in(p: &mut Pump<'_>, port: u16, v6: bool, size: usize) -> Vec<String> {
    let socket = p.subject.udp_socket(port);
    // Let the stack settle its addresses (IPv6: the duplicate test).
    p.until(if v6 { 1500 } else { 50 }, |_| false);
    let count = 4u64;
    let id = p.vm.command(&format!(
        "udp send addr={} port={port} size={size} count={count} seed=40",
        subject_ip(v6)
    ));
    let mut got: Vec<Vec<u8>> = Vec::new();
    p.until(3000, |p| {
        while let Some((d, _)) = p.subject.udp_recv(socket) {
            got.push(d);
        }
        got.len() as u64 == count
    });
    let _ = p.done(id, 1000);
    let good = got
        .iter()
        .filter(|d| d.len() == size && (0..count).any(|k| mismatch(40 + k, 0, d).is_none()))
        .count();
    if good as u64 == count {
        Vec::new()
    } else {
        vec![format!(
            "{good} of {count} datagrams of {size} octets arrived whole (got {})",
            got.len()
        )]
    }
}

fn udp_in_v4(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    udp_in(p, port, false, 1000)
}

/// With the guest's link MTU at 1280, so Linux fragments what it sends:
/// datagrams that reassemble to at most 1500 octets, which IPv4 and IPv6
/// hosts must take (RFC 1122 3.3.2 `EMTU_R`; RFC 8200 section 5).
fn with_guest_mtu(p: &mut Pump<'_>, run: impl FnOnce(&mut Pump<'_>) -> Vec<String>) -> Vec<String> {
    if p.vm
        .run("mtu value=1280", Duration::from_secs(2))
        .as_deref()
        != Some("")
    {
        return vec!["the guest could not set its MTU".into()];
    }
    let problems = run(p);
    let _ = p.vm.run("mtu value=1500", Duration::from_secs(2));
    problems
}

fn udp_fragments_in_v4(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    with_guest_mtu(p, |p| udp_in(p, port, false, 1400))
}

fn udp_fragments_in_v6(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    with_guest_mtu(p, |p| udp_in(p, port, true, 1400))
}

fn ping_fragmented_v4(p: &mut Pump<'_>, _: u16) -> Vec<String> {
    with_guest_mtu(p, |p| ping(p, false, 1400))
}

fn ping_fragmented_v6(p: &mut Pump<'_>, _: u16) -> Vec<String> {
    with_guest_mtu(p, |p| ping(p, true, 1400))
}

fn port_unreachable(p: &mut Pump<'_>, port: u16, v6: bool) -> Vec<String> {
    p.until(if v6 { 1500 } else { 50 }, |_| false);
    let id = p.vm.command(&format!(
        "udp unreach addr={} port={port} timeout_ms=1500",
        subject_ip(v6)
    ));
    let answer = p.done(id, 3000).unwrap_or_default();
    let report = parse_report(&answer);
    if report.err == "refused" {
        Vec::new()
    } else {
        vec![format!(
            "Linux saw no ICMP port unreachable for a datagram to a closed port (its socket ended {}): RFC 1122 4.1.3.1 SHOULD, RFC 4443 3.1",
            report.err
        )]
    }
}

fn port_unreachable_v4(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    port_unreachable(p, port, false)
}

fn port_unreachable_v6(p: &mut Pump<'_>, port: u16) -> Vec<String> {
    port_unreachable(p, port, true)
}

fn ping(p: &mut Pump<'_>, v6: bool, size: usize) -> Vec<String> {
    p.until(if v6 { 1500 } else { 50 }, |_| false);
    let id = p.vm.command(&format!(
        "udp ping addr={} size={size} count=3 timeout_ms=1000",
        subject_ip(v6)
    ));
    let answer = p.done(id, 5000).unwrap_or_default();
    let report = parse_report(&answer);
    let mut problems = Vec::new();
    if report.rx != 3 {
        problems.push(format!(
            "{} of 3 echo requests of {size} octets answered (RFC 1122 3.2.2.6 MUST, RFC 4443 4.1 MUST): {answer}",
            report.rx
        ));
    } else if answer.contains("bad=") && !answer.contains("bad=0") {
        problems.push(format!(
            "replies did not carry the request's data (RFC 1122 3.2.2.6): {answer}"
        ));
    }
    problems
}

fn ping_v4(p: &mut Pump<'_>, _: u16) -> Vec<String> {
    ping(p, false, 56)
}

fn ping_v6(p: &mut Pump<'_>, _: u16) -> Vec<String> {
    ping(p, true, 56)
}

const LINUX_CASES: &[(&str, Case)] = &[
    ("udp-echo", udp_echo_v4),
    ("udp-echo-v6", udp_echo_v6),
    ("udp-in", udp_in_v4),
    ("udp-fragments-in", udp_fragments_in_v4),
    ("udp-fragments-in-v6", udp_fragments_in_v6),
    ("udp-port-unreachable", port_unreachable_v4),
    ("udp-port-unreachable-v6", port_unreachable_v6),
    ("ping", ping_v4),
    ("ping-v6", ping_v6),
    ("ping-fragmented", ping_fragmented_v4),
    ("ping-fragmented-v6", ping_fragmented_v6),
];

fn make(pairing: Pairing, config: &HostConfig, options: &Options) -> Box<dyn Stack> {
    pairing.subject().make(config, &options.turns)
}

fn finish(
    name: &'static str,
    pairing: Pairing,
    mut problems: Vec<String>,
    events: Vec<Event>,
    options: &Options,
) -> Cell {
    let mut monitor = Monitor::default();
    monitor.check(&events);
    let violations: Vec<_> = monitor
        .violations
        .iter()
        .filter(|v| v.sender == Direction::Out)
        .cloned()
        .collect();
    let outcome = Outcome {
        events,
        ..Outcome::default()
    };
    let failed = !problems.is_empty() || violations.iter().any(crate::monitor::Violation::must);
    let trace = if failed {
        crate::suite::trace(&outcome)
    } else {
        Vec::new()
    };
    if failed {
        crate::suite::write_pcap(
            &options.out,
            &format!("{name}-{}", pairing.heading().replace('>', "-")),
            &outcome,
        );
    }
    if problems.is_empty() && violations.is_empty() {
        problems.clear();
    }
    Cell {
        scenario: name.into(),
        pairing,
        problems: std::mem::take(&mut problems),
        violations,
        peer_violations: Vec::new(),
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: outcome.events.last().map_or(0, |e| e.time_us / 1000),
        trace,
        states: String::new(),
    }
}

fn run_linux_cases(pairing: Pairing, options: &Options, config: &VmConfig) -> Vec<Cell> {
    let mut config = config.clone();
    config.dir = config.dir.join(pairing.short());
    let mut vm = match Vm::boot(&config) {
        Ok(vm) => vm,
        Err(e) => return vec![crate::suite::boot_failure(pairing, &e.to_string())],
    };
    let mut cells = Vec::new();
    for (index, (name, case)) in LINUX_CASES.iter().enumerate() {
        if options
            .only
            .as_ref()
            .is_some_and(|o| !name.contains(o.as_str()))
        {
            continue;
        }
        vm.flush_frames();
        let mut subject = make(
            pairing,
            &subject_host(options.seed + 500 + index as u64),
            options,
        );
        let mut pump = Pump {
            subject: subject.as_mut(),
            vm: &mut vm,
            user: false,
            start: Instant::now(),
            events: Vec::new(),
        };
        let problems = case(&mut pump, 30_000 + index as u16 * 4);
        let events = std::mem::take(&mut pump.events);
        cells.push(finish(name, pairing, problems, events, options));
    }
    cells.extend(dhcp_dns(pairing, options, &mut vm));
    if pairing == Pairing::OursLinux {
        cells.extend(crate::udp_close::run_linux(options, &mut vm));
        cells.extend(crate::udp_short::run_linux(options, &mut vm));
        cells.extend(crate::tcp_late_read::run_linux(options, &mut vm));
    }
    cells
}

/// The A records and RCODE of the DNS responses delivered in `events`
/// (RFC 1035 4.1): every A record in each answer section, whatever its
/// owner (the CNAME chain's end included).
fn dns_responses(events: &[Event]) -> Vec<(u8, Vec<IpAddr>)> {
    let mut out = Vec::new();
    for event in events
        .iter()
        .filter(|e| !e.sent && e.direction == Direction::In)
    {
        let Some(Packet::Ip(ip)) = wire::parse(&event.frame).map(|f| f.packet) else {
            continue;
        };
        if let Transport::Udp {
            sport: 53, payload, ..
        } = ip.transport
            && let Some(parsed) = crate::dnswire::a_records(&payload)
        {
            out.push(parsed);
        }
    }
    out
}

/// What is wrong with a DNS answer, judged by the response on the wire:
/// the addresses given must be A records the server sent, and a name the
/// server answered with no A record (or NXDOMAIN) must fail.
fn judge_dns(name: &str, answer: &Answer, events: &[Event]) -> Option<String> {
    let responses = dns_responses(events);
    let Some((rcode, records)) = responses.last() else {
        return (*answer != Answer::Failed)
            .then(|| format!("{name}: no response on the wire, the client gave {answer:?}"));
    };
    match answer {
        Answer::Addresses(got) if !got.is_empty() && got.iter().all(|a| records.contains(a)) => {
            None
        }
        Answer::Failed if records.is_empty() => None,
        _ => Some(format!(
            "{name}: the server answered rcode {rcode} with A records {records:?}, the client gave {answer:?}"
        )),
    }
}

/// Queries the client makes after its lease, each judged by the server's
/// response on the wire.
fn dns_queries(pump: &mut Pump<'_>, servers: &[IpAddr]) -> Vec<String> {
    let dns = pump.subject.dns_socket(servers);
    let mut problems = Vec::new();
    for name in ["example.com", "www.github.com", "nonexistent.invalid"] {
        let query = match pump.subject.dns_query(dns, name, false) {
            Ok(q) => q,
            Err(e) => {
                problems.push(format!("{name}: query refused: {e}"));
                continue;
            }
        };
        let mut answer = Answer::Pending;
        let from = pump.events.len();
        pump.until(8000, |p| {
            answer = p.subject.dns_answer(dns, query);
            answer != Answer::Pending
        });
        if let Some(problem) = judge_dns(name, &answer, &pump.events[from..]) {
            problems.push(problem);
        }
    }
    problems
}

fn dhcp_dns(pairing: Pairing, options: &Options, vm: &mut Vm) -> Vec<Cell> {
    if options
        .only
        .as_ref()
        .is_some_and(|o| !"dhcp dns".contains(o.as_str()))
    {
        return Vec::new();
    }
    let config = HostConfig {
        mac: SUBJECT_MAC,
        addresses: Vec::new(),
        router4: None,
        seed: options.seed + 900,
        mtu: 1500,
        tcp_sockets: crate::stack::DEFAULT_TCP_SOCKETS,
        tcp: crate::stack::TcpOptions::default(),
    };
    let mut subject = make(pairing, &config, options);
    let mut pump = Pump {
        subject: subject.as_mut(),
        vm,
        user: true,
        start: Instant::now(),
        events: Vec::new(),
    };
    let dhcp = pump.subject.dhcp_socket();
    let mut lease = None;
    pump.until(10_000, |p| {
        lease = p.subject.dhcp_lease(dhcp);
        lease.is_some()
    });
    let mut cells = Vec::new();
    let expected = (IpAddr::V4(Ipv4Addr::new(10, 0, 2, 15)), 24);
    let dhcp_problems = match &lease {
        None => vec!["no lease from QEMU's DHCP server in 10 s".into()],
        Some(l)
            if l.address != expected
                || l.router != Some(IpAddr::V4(Ipv4Addr::new(10, 0, 2, 2))) =>
        {
            vec![format!("lease {l:?}, expected 10.0.2.15/24 via 10.0.2.2")]
        }
        Some(_) => Vec::new(),
    };
    let events = std::mem::take(&mut pump.events);
    cells.push(finish(
        "dhcp-client",
        pairing,
        dhcp_problems,
        events,
        options,
    ));
    let Some(lease) = lease else {
        return cells;
    };
    let servers = if lease.dns.is_empty() {
        vec![IpAddr::V4(Ipv4Addr::new(10, 0, 2, 3))]
    } else {
        lease.dns
    };
    let problems = dns_queries(&mut pump, &servers);
    let events = std::mem::take(&mut pump.events);
    cells.push(finish("dns-client", pairing, problems, events, options));
    cells
}

/// Address resolution toward a neighbor that never answers: the requests
/// must not flood (RFC 1122 2.3.2.1: at most one per second per address;
/// RFC 4861 7.2.2: `MAX_MULTICAST_SOLICIT` = 3 at `RetransTimer` = 1 s).
fn resolution_rate(pairing: Pairing, options: &Options) -> Vec<Cell> {
    let mut cells = Vec::new();
    for (name, target) in [
        ("arp-unanswered", IpAddr::V4(Ipv4Addr::new(10, 0, 0, 99))),
        (
            "nd-unanswered",
            "fd00::99"
                .parse()
                .unwrap_or(IpAddr::V4(Ipv4Addr::UNSPECIFIED)),
        ),
    ] {
        if options
            .only
            .as_ref()
            .is_some_and(|o| !name.contains(o.as_str()))
        {
            continue;
        }
        let mut subject = make(pairing, &subject_host(options.seed + 700), options);
        let socket = subject.udp_socket(5555);
        let mut events = Vec::new();
        let mut now = 0i64;
        // Five seconds, a datagram every 10 ms, nothing ever answers.
        while now < 5_000_000 {
            let _ = subject.udp_send(socket, b"anyone?", SocketAddr::new(target, 9));
            let mut out = Vec::new();
            subject.poll(now, &mut out);
            for frame in out {
                events.push(Event {
                    time_us: now,
                    direction: Direction::Out,
                    sent: true,
                    frame,
                    dropped: false,
                });
            }
            now += 10_000;
        }
        let asked = events
            .iter()
            .filter_map(|e| wire::parse(&e.frame))
            .filter(|f| match &f.packet {
                Packet::Arp { op: 1, target: t, .. } => *t == target,
                Packet::Ip(ip) => matches!(&ip.transport, Transport::Icmp { kind: 135, body, .. }
                    if body.len() >= 20 && IpAddr::from(<[u8; 16]>::try_from(&body[4..20]).unwrap_or([0; 16])) == target),
                _ => false,
            })
            .count();
        // Over 5 s from the first: at most 6 at one per second (DAD's own
        // solicitations are for the host's address, not counted).
        let problems = if asked > 6 {
            vec![format!(
                "{asked} requests for {target} in 5 s: more than one per second (RFC 1122 2.3.2.1; RFC 4861 7.2.2)"
            )]
        } else if asked == 0 {
            vec![format!("no request for {target} at all")]
        } else {
            Vec::new()
        };
        cells.push(finish(name, pairing, problems, events, options));
    }
    cells
}

/// Runs every case: the guest ones when `vm` is given (a guest with the
/// user-mode network), the in-process ones when `options.sim`.
#[must_use]
pub fn run_all(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let mut cells = crate::icmp_cases::run(options, vm);
    cells.extend(crate::arp_change::run(options, vm));
    cells.extend(crate::next_hops::run(options, vm));
    cells.extend(crate::route_choice::run(options, vm));
    cells.extend(crate::extension_headers::run(options, vm));
    cells.extend(crate::neighbors::run(options, vm));
    cells.extend(crate::error_about_error::run_all(options, vm));
    if options.sim {
        for pairing in Pairing::each_subject() {
            cells.extend(resolution_rate(pairing, options));
        }
        cells.extend(crate::udp_close::run_sim(options));
        cells.extend(crate::udp_short::run_sim(options));
        cells.extend(crate::tcp_late_read::run_sim(options));
        cells.extend(crate::syn_cookies::run(options));
    }
    if let Some(config) = vm {
        std::thread::scope(|scope| {
            let handles: Vec<_> = Pairing::against_linux()
                .into_iter()
                .map(|pairing| scope.spawn(move || run_linux_cases(pairing, options, config)))
                .collect();
            for h in handles {
                cells.extend(
                    h.join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                );
            }
        });
    }
    cells
}
