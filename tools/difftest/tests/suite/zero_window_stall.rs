//! A side that holds queued data with a zero send window and has no timer
//! left never probes the window (RFC 9293 3.8.6.1, MUST-36). The run's
//! `zero-window-stall` rule names that side: the peer's stall is the
//! peer's failure (smoltcp 0.14.0 after a reordered stale zero-window
//! ACK), and the stack under test's own stall stays its failure.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::net::{IpAddr, SocketAddr};

use fictionet_difftest::app::Mode;
use fictionet_difftest::link::Direction;
use fictionet_difftest::run::{self, Outcome, SimPeer};
use fictionet_difftest::scenarios::{self, Scenario, peer_host, subject_host};
use fictionet_difftest::stack::{Answer, Lease, Received, Stack, TcpOptions, TcpSetting, TcpState};
use fictionet_difftest::wire::{Packet, Transport};
use fictionet_difftest::{ours, smol};

fn scenario(name: &str) -> (usize, Scenario) {
    scenarios::all()
        .into_iter()
        .enumerate()
        .find(|(_, s)| s.name == name)
        .unwrap_or_else(|| panic!("no scenario {name}"))
}

fn stalls(outcome: &Outcome, who: Direction) -> usize {
    outcome
        .violations
        .iter()
        .filter(|v| v.rule == "zero-window-stall" && v.sender == who)
        .count()
}

/// Runs `name` on link seed `seed` the way the suite does.
#[cfg(not(feature = "smoltcp-main"))]
fn run_on(
    name: &str,
    seed: u64,
    subject: &mut dyn Stack,
    peer: Box<dyn Stack>,
) -> (Scenario, Outcome) {
    let (index, s) = scenario(name);
    let plan = s.plan_round(index, seed, 0);
    let mut peer = SimPeer::new(peer);
    let outcome = run::run(&plan, subject, &mut peer);
    (s, outcome)
}

/// Link seed 300001064302 of `half-close-subject-first-loss`.
/// smoltcp as the peer takes a stale win=0 ACK the link reordered, its
/// retransmission timer runs out into the zero window and it arms no
/// probe: the peer stalled, and the stack under test is not blamed.
/// smoltcp's main branch fixed that stall (its zero-window probe timer,
/// PR 1219), so the run is 0.14.0's only.
#[cfg(not(feature = "smoltcp-main"))]
#[test]
fn a_peer_that_stops_probing_is_the_peers_failure() {
    let (name, seed) = ("half-close-subject-first-loss", 300_001_064_302);
    let index = scenario(name).0 as u64;
    let mut subject = ours::Host::new(&subject_host(seed + index), 0);
    let peer = Box::new(smol::Host::new(&peer_host(seed + 1000 + index), 0));
    let (s, outcome) = run_on(name, seed, &mut subject, peer);
    assert!(outcome.timed_out, "the run hangs");
    assert_eq!(
        stalls(&outcome, Direction::In),
        1,
        "{:?}",
        outcome.violations
    );
    assert_eq!(stalls(&outcome, Direction::Out), 0);
    let problems = scenarios::verdict(&s, &outcome);
    assert!(problems.is_empty(), "{problems:?}");

    // smoltcp against smoltcp on the same seed: unchanged, a clean pass.
    let mut subject = smol::Host::new(&subject_host(seed + index), 0);
    let peer = Box::new(smol::Host::new(&peer_host(seed + 1000 + index), 0));
    let (s, outcome) = run_on(name, seed, &mut subject, peer);
    assert!(!outcome.timed_out);
    assert_eq!(stalls(&outcome, Direction::In), 0);
    assert!(scenarios::verdict(&s, &outcome).is_empty());
}

/// Timestamp variant with link seed 300000519300 of
/// `cfg:duplex-all-impairments buf4096 ts1 nagle0 ackdefault reno ka0
/// hldefault v4`. smoltcp takes the reordered win=0 ACK although its TSval
/// is older than TS.Recent (it has no PAWS, RFC 7323 5.3), so the window it
/// holds is the last one offered, not the one RFC 9293 3.10.7.4 with PAWS
/// keeps: the stall is still the peer's. 0.14.0's only, as above.
#[cfg(not(feature = "smoltcp-main"))]
#[test]
fn a_peer_without_paws_that_stops_probing_is_the_peers_failure() {
    use fictionet_difftest::configs::{apply, every_setting};
    let wanted = [
        "duplex-all-impairments",
        "duplex-gap-in",
        "half-close-subject-first",
        "zero-window-sim",
    ];
    let list: Vec<Scenario> = scenarios::all()
        .into_iter()
        .filter(|s| wanted.contains(&s.name.as_str()))
        .flat_map(|b| every_setting().into_iter().map(move |s| apply(&b, &s)))
        .collect();
    let name = "cfg:duplex-all-impairments buf4096 ts1 nagle0 ackdefault reno ka0 hldefault v4";
    let (index, s) = list
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == name)
        .expect("the setting");
    let seed = 300_000_519_300;
    let plan = s.plan_round(index, seed, 0);
    let mut subject = ours::Host::new(&subject_host(seed + index as u64), 0);
    let mut peer = SimPeer::new(Box::new(smol::Host::new(
        &peer_host(seed + 1000 + index as u64),
        0,
    )));
    let outcome = run::run(&plan, &mut subject, &mut peer);
    assert!(outcome.timed_out, "the run hangs");
    assert_eq!(
        stalls(&outcome, Direction::In),
        1,
        "{:?}",
        outcome.violations
    );
    assert_eq!(stalls(&outcome, Direction::Out), 0);
    assert!(scenarios::verdict(s, &outcome).is_empty());
}

/// A mutant of our stack: once a segment offering a zero window reaches
/// it, it sends nothing more and asks never to be polled. It stops probing
/// the zero window.
struct NoProbe {
    inner: ours::Host,
    mute: bool,
}

impl Stack for NoProbe {
    fn name(&self) -> &'static str {
        "ours-no-probe"
    }
    fn receive(&mut self, frame: Vec<u8>) {
        if let Some(f) = fictionet_difftest::wire::parse(&frame)
            && let Packet::Ip(ip) = f.packet
            && let Transport::Tcp(t) = ip.transport
            && t.window == 0
        {
            self.mute = true;
        }
        self.inner.receive(frame);
    }
    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        let mut mine = Vec::new();
        self.inner.poll(now_us, &mut mine);
        if !self.mute {
            out.append(&mut mine);
        }
    }
    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        if self.mute {
            None
        } else {
            self.inner.poll_at(now_us)
        }
    }
    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        self.inner.tcp_socket(options)
    }
    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        self.inner.tcp_listen(socket, port)
    }
    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        self.inner.tcp_connect(socket, remote, local_port)
    }
    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        self.inner.tcp_send(socket, data)
    }
    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        self.inner.tcp_recv(socket, buffer)
    }
    fn tcp_close(&mut self, socket: usize) {
        self.inner.tcp_close(socket);
    }
    fn tcp_abort(&mut self, socket: usize) {
        self.inner.tcp_abort(socket);
    }
    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        self.inner.tcp_set(socket, setting)
    }
    fn tcp_state(&self, socket: usize) -> TcpState {
        self.inner.tcp_state(socket)
    }
    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.inner.tcp_send_queue(socket)
    }
    fn udp_socket(&mut self, port: u16) -> usize {
        self.inner.udp_socket(port)
    }
    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        self.inner.udp_send(socket, data, to)
    }
    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        self.inner.udp_recv(socket)
    }
    fn dhcp_socket(&mut self) -> usize {
        self.inner.dhcp_socket()
    }
    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        self.inner.dhcp_lease(socket)
    }
    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        self.inner.dns_socket(servers)
    }
    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        self.inner.dns_query(socket, name, v6)
    }
    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        self.inner.dns_answer(socket, query)
    }
}

/// `zero-window-long` with a peer that never reads in the run: our stack
/// sends into a window that stays shut. Ours probes it (no stall); the
/// mutant that stops probing is blamed on the stack under test.
#[test]
fn our_side_that_stops_probing_is_ours_to_answer_for() {
    let name = "zero-window-long";
    let seed = 3;
    let (index, s) = scenario(name);
    let mut plan = s.plan_round(index, seed, 0);
    plan.peer.mode = Mode::Hold(1_000_000);
    let host = subject_host(seed + index as u64);
    let peer = || Box::new(smol::Host::new(&peer_host(seed + 1000 + index as u64), 0));

    let mut subject = ours::Host::new(&host, 0);
    let outcome = run::run(&plan, &mut subject, &mut SimPeer::new(peer()));
    assert!(outcome.timed_out);
    assert_eq!(
        stalls(&outcome, Direction::Out),
        0,
        "{:?}",
        outcome.violations
    );

    let mut mutant = NoProbe {
        inner: ours::Host::new(&host, 0),
        mute: false,
    };
    let outcome = run::run(&plan, &mut mutant, &mut SimPeer::new(peer()));
    assert!(mutant.mute, "the window closed");
    assert!(outcome.timed_out);
    assert_eq!(
        stalls(&outcome, Direction::Out),
        1,
        "{:?}",
        outcome.violations
    );
    assert_eq!(stalls(&outcome, Direction::In), 0);
    let problems = scenarios::verdict(&s, &outcome);
    assert!(
        problems.iter().any(|p| p.starts_with("hung")),
        "the hang stays the stack under test's: {problems:?}"
    );
}
