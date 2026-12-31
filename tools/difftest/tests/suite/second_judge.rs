//! The second judge: it allows Fictionet, refuses stacks with a planted
//! fault, and needs each entry of `rfc/tcp/DEVIATIONS.md` it was given.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::net::IpAddr;
use std::path::{Path, PathBuf};

use fictionet_difftest::app::Mode;
use fictionet_difftest::run::{self, SimPeer};
use fictionet_difftest::scenarios::{self, Scenario, peer_host, peer_ip, subject_host, subject_ip};
use fictionet_difftest::second_judge::{Judge, PROGRAM, Report, Setup};
use fictionet_difftest::stack::{Received, TcpOptions, TcpState};
use fictionet_difftest::suite::{self, Options, Pairing, Ran, Turns};
use fictionet_difftest::wire::{self, Packet, Tcp, Transport, flag};
use fictionet_difftest::{configs, ours, probe, sendcases, smol};

use super::planted::{self, Planted, Sound};

fn out() -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join("second-judge")
}

fn judge(without: &[&str]) -> Judge {
    Judge::new(Setup {
        program: PROGRAM.unwrap().into(),
        out: out(),
        without: without.iter().map(|t| (*t).to_owned()).collect(),
        one_in: 1,
    })
}

/// What a planted fault does to a segment the stack sent, or to what the
/// stack says.
#[derive(Clone, Copy, Debug)]
enum Fault {
    /// Acknowledges an octet that did not come.
    AckAhead,
    /// Its SYN,ACK acknowledges the peer's ISS, not the octet after it.
    SynAckBehind,
    /// Sends other octets than SEND took.
    OtherOctets,
    /// Sends every data segment one octet late in sequence space.
    Shifted,
    /// Its FIN goes with the first octets of the stream.
    EarlyFin,
    /// Pulls the right window edge back.
    PulledWindow,
    /// Gives the program an octet that did not come.
    WrongReceive,
    /// Tells the program of the end before it.
    EarlyEnd,
    /// Says ESTABLISHED in SYN-RECEIVED.
    EarlyEstablished,
    /// Resets a connection for no reason.
    Reset,
}

/// Each fault, and a scenario whose run shows it.
const FAULTS: [(Fault, &str); 10] = [
    (Fault::AckAhead, "duplex"),
    (Fault::SynAckBehind, "passive-open"),
    (Fault::OtherOctets, "duplex"),
    (Fault::Shifted, "duplex"),
    (Fault::EarlyFin, "duplex"),
    (Fault::PulledWindow, "duplex"),
    (Fault::WrongReceive, "duplex"),
    (Fault::EarlyEnd, "duplex"),
    (Fault::EarlyEstablished, "passive-open"),
    (Fault::Reset, "duplex"),
];

/// Where the TCP header starts in a frame over IPv4 without IP options.
const TCP: usize = 34;

/// `frame`, a TCP segment over IPv4, after `change`, with its checksum right.
fn changed(frame: &mut [u8], change: impl FnOnce(&mut [u8], &Tcp)) {
    let Some(Packet::Ip(ip)) = wire::parse(frame).map(|f| f.packet) else {
        return;
    };
    let Transport::Tcp(tcp) = ip.transport else {
        return;
    };
    // A short frame is padded behind the packet.
    let end = 14 + usize::from(u16::from_be_bytes([frame[16], frame[17]]));
    let segment = &mut frame[TCP..end];
    change(segment, &tcp);
    segment[16..18].copy_from_slice(&[0, 0]);
    let acc = wire::pseudo(ip.src, ip.dst, 6, segment.len());
    let check = !(wire::sum(acc, segment) as u16);
    segment[16..18].copy_from_slice(&check.to_be_bytes());
}

impl planted::Fault for Fault {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            changed(frame, |segment, t| self.spoil(segment, t));
        }
    }
    fn hands(&mut self, octets: &mut [u8]) {
        if let (Self::WrongReceive, Some(last)) = (*self, octets.last_mut()) {
            *last ^= 1;
        }
    }
    fn tells(&self, received: Received) -> Received {
        match (self, received) {
            (Self::EarlyEnd, Received::Nothing) => Received::Finished,
            _ => received,
        }
    }
    fn claims(&self, state: TcpState) -> TcpState {
        match (self, state) {
            (Self::EarlyEstablished, TcpState::SynReceived) => TcpState::Established,
            _ => state,
        }
    }
}

impl Fault {
    /// Changes `segment`, which reads as `t`.
    fn spoil(self, segment: &mut [u8], t: &Tcp) {
        let is_text = !t.payload.is_empty();
        let is_synchronized = t.has(flag::ACK) && !t.has(flag::SYN);
        let mut put = |at: usize, n: u32| segment[at..at + 4].copy_from_slice(&n.to_be_bytes());
        match self {
            Self::AckAhead if is_synchronized => put(8, t.ack.wrapping_add(1)),
            Self::SynAckBehind if t.has(flag::SYN) => put(8, t.ack.wrapping_sub(1)),
            Self::OtherOctets if is_text => segment[segment.len() - 1] ^= 1,
            Self::Shifted if is_text => put(4, t.seq.wrapping_add(1)),
            Self::EarlyFin if is_text => segment[13] |= flag::FIN,
            Self::PulledWindow if is_synchronized => {
                segment[14..16].copy_from_slice(&1u16.to_be_bytes());
            }
            Self::Reset if is_synchronized && !is_text => segment[13] |= flag::RST,
            _ => {}
        }
    }
}

/// Acknowledges an octet that did not come, after so many polls that sent
/// something.
struct Late(u32);

impl planted::Fault for Late {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        self.0 = self.0.saturating_sub(u32::from(!sent.is_empty()));
        if self.0 == 0 {
            planted::Fault::says(&mut Fault::AckAhead, sent);
        }
    }
}

/// Gives a connection up when its peer was silent for so many milliseconds,
/// whatever the program asked for, and asks an idle one each second.
struct GivesUp(u64);

impl planted::Fault for GivesUp {
    fn makes(&self, options: &mut TcpOptions) {
        options.timeout_ms = Some(self.0);
        options.keep_alive_ms = Some(1000);
    }
}

/// Sends no ACK for a segment with an old timestamp, unless text goes too.
#[derive(Default)]
struct Silent {
    newest: u32,
    is_old: bool,
}

impl planted::Fault for Silent {
    fn hears(&mut self, frame: &mut Vec<u8>) {
        let stamps = planted::tcp(frame).and_then(|t| t.options.timestamps);
        if let Some((value, _)) = stamps {
            self.is_old |= value < self.newest;
            self.newest = self.newest.max(value);
        }
    }
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        let has_text = |f: &Vec<u8>| planted::tcp(f).is_some_and(|t| !t.payload.is_empty());
        if std::mem::take(&mut self.is_old) && !sent.iter().any(has_text) {
            sent.clear();
        }
    }
}

/// Where the window of [`TakesPast`] ends, from the peer's ISS.
const EDGE: u32 = 1 + 4096;

/// Has room for more than its window says, and takes a FIN past it.
struct TakesPast;

impl planted::Fault for TakesPast {
    fn makes(&self, options: &mut TcpOptions) {
        options.rx_bytes *= 2;
    }
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        for frame in sent {
            changed(frame, |segment, t| {
                let left = ISS.wrapping_add(EDGE).wrapping_sub(t.ack);
                let window = u16::try_from(left).unwrap_or(0);
                segment[14..16].copy_from_slice(&window.to_be_bytes());
            });
        }
    }
}

/// What the judge says of the scenario `name` against smoltcp, with
/// Fictionet's host as `fault` leaves it, after `limit_ms` at most.
fn faulty<F: planted::Fault + 'static>(name: &str, fault: F, limit_ms: u64) -> Report {
    let judge = judge(&[]);
    let all = all();
    let (index, scenario) = all
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == name)
        .unwrap();
    let mut plan = scenario.plan(index, 1);
    plan.limit_ms = limit_ms;
    let config = subject_host(1);
    let host = Planted {
        stack: Box::new(ours::Host::new(&config, 0)),
        fault,
    };
    let mut subject = judge.watch(name, &config, Box::new(host));
    let peer = smol::Host::new(&peer_host(2), 0);
    run::run(&plan, subject.as_mut(), &mut SimPeer::new(Box::new(peer)));
    drop(subject);
    judge.report().unwrap()
}

#[test]
fn a_stack_with_a_planted_fault_is_refused() {
    // A connection that a fault stops says all it has to say in this time.
    let limit_ms = 3000;
    for name in ["passive-open", "duplex"] {
        let said = faulty(name, Sound, limit_ms);
        assert_eq!(said.ran, Ran::Passed, "{name}: {}", said.text);
    }
    for (fault, name) in FAULTS {
        let said = faulty(name, fault, limit_ms);
        assert_eq!(said.ran, Ran::Failed, "{fault:?}: {}", said.text);
    }
}

/// Many segments out of order can be read in many ways, since a host may hold
/// or drop each. A fault behind them is refused all the same.
#[test]
fn a_fault_behind_many_segments_out_of_order_is_refused() {
    let name = "many-reorders";
    let said = faulty(name, Sound, 20_000);
    assert_eq!(said.ran, Ran::Passed, "{}", said.text);
    let said = faulty(name, Late(20), 20_000);
    assert_eq!(said.ran, Ran::Failed, "{}", said.text);
}

#[test]
fn a_connection_given_up_without_a_cause_is_refused() {
    // The program set 3 s, then no timeout, then no keep-alives either. Then it
    // set keep-alives each second, and the stack gives up before the ninth; then
    // each two seconds, and the stack sends them twice as fast.
    for (name, ms) in [
        ("user-timeout", 1000),
        ("resends-to-r2", 20_000),
        ("idle-peer-gone", 4000),
        ("keepalives-to-the-last", 8500),
        ("slow-keepalives", 9500),
    ] {
        let said = faulty(name, GivesUp(ms), 30_000);
        assert_eq!(said.ran, Ran::Failed, "{name}: {}", said.text);
        assert!(
            said.text.contains("state Smollet.Spec.State.closed"),
            "{}",
            said.text
        );
    }
}

#[test]
fn an_old_timestamp_without_its_ack_is_refused() {
    let name = "late-acks";
    let said = faulty(name, Sound, 20_000);
    assert_eq!(said.ran, Ran::Passed, "{}", said.text);
    let said = faulty(name, Silent::default(), 20_000);
    assert_eq!(said.ran, Ran::Failed, "{}", said.text);
    let why = "no ACK for a segment with an old timestamp";
    assert!(said.text.contains(why), "{}", said.text);
}

/// The peer's ISS in the scripts.
const ISS: u32 = 1_000_000;

/// The peer's segment `at` octets after its ISS.
fn segment(at: u32, flags: u8, octets: u32) -> wire::Segment {
    wire::Segment {
        seq: ISS + at,
        flags,
        payload: vec![b'x'; octets as usize],
        ..wire::Segment::default()
    }
}

/// What `judge` says of a host with `fault` and the socket options `tcp` that
/// gets `segments`, and after each `polls` polls 50 ms apart. Its program closes
/// before the segment of the number `close`.
fn scripted<F: planted::Fault + 'static>(
    judge: &Judge,
    name: &str,
    fault: F,
    tcp: TcpOptions,
    polls: u32,
    close: Option<usize>,
    segments: Vec<wire::Segment>,
) -> Report {
    const PORTS: (u16, u16) = (40_000, 24_000);
    let config = subject_host(1);
    let host = Planted {
        stack: Box::new(ours::Host::new(&config, 0)),
        fault,
    };
    let mut host = judge.watch(name, &config, Box::new(host));
    let socket = host.tcp_socket(&tcp);
    host.tcp_listen(socket, PORTS.1).unwrap();
    let (IpAddr::V4(peer), IpAddr::V4(subject)) = (peer_ip(false), subject_ip(false)) else {
        unreachable!("asked for IPv4")
    };
    let (peer, subject) = (peer.octets(), subject.octets());
    let macs = (peer_host(2).mac, config.mac);
    let mut now = 0;
    host.poll(now, &mut Vec::new());
    host.receive(wire::build_arp_reply(macs.0, peer, macs.1, subject));
    let mut their_next = 0_u32;
    for (index, segment) in segments.into_iter().enumerate() {
        if close == Some(index) {
            host.tcp_close(socket);
        }
        let segment = wire::Segment {
            sport: PORTS.0,
            dport: PORTS.1,
            ack: their_next.wrapping_add(segment.ack),
            window: 65535,
            ..segment
        };
        host.receive(wire::build_tcp4(macs, peer, subject, &segment));
        for _ in 0..polls {
            let mut sent = Vec::new();
            host.poll(now, &mut sent);
            now += 50_000;
            for frame in sent {
                if let Some(t) = planted::tcp(&frame) {
                    their_next = t.seq + u32::from(t.has(flag::SYN));
                }
            }
        }
    }
    drop(host);
    assert_ne!(their_next, 0, "no SYN,ACK came");
    judge.report().unwrap()
}

/// What the judge says of a host with `fault` that gets a FIN alone right past
/// its window, while some of the octets before the edge are missing, and then
/// those.
fn fin_past_edge<F: planted::Fault + 'static>(fault: F) -> Report {
    let last = EDGE - 96;
    let segments = vec![
        segment(0, flag::SYN, 0),
        segment(1, flag::ACK, 0),
        segment(1, flag::ACK, 1000),
        segment(1001, flag::ACK, 1000),
        segment(2001, flag::ACK, 1000),
        segment(3001, flag::ACK, last - 3001),
        segment(EDGE - 40, flag::ACK, 40),
        segment(EDGE, flag::ACK | flag::FIN, 0),
        segment(last, flag::ACK, 56),
    ];
    let mut tcp = subject_host(1).tcp;
    tcp.rx_bytes = 4096;
    // Longer than an ACK is delayed.
    scripted(&judge(&[]), "fin-past-edge", fault, tcp, 20, None, segments)
}

#[test]
fn a_fin_taken_past_the_window_is_refused() {
    let said = fin_past_edge(Sound);
    assert_eq!(said.ran, Ran::Passed, "{}", said.text);
    let said = fin_past_edge(TakesPast);
    assert_eq!(said.ran, Ran::Failed, "{}", said.text);
    let ack = format!("ACK=(some {})", ISS + EDGE + 1);
    assert!(said.text.contains(&ack), "{}", said.text);
}

/// Sends nothing but its SYN,ACK.
struct Mute;

impl planted::Fault for Mute {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        sent.retain(|f| planted::tcp(f).is_none_or(|t| t.has(flag::SYN)));
    }
}

/// A reset in the window comes, and 100 ms later a segment with an old timestamp.
/// The ACK for the first, which the judge does not ask for, paces that for the
/// second, so a stack that sends neither owes one.
#[test]
fn a_pace_without_its_ack_is_refused() {
    let segments = || {
        [
            (0, flag::SYN, 1000),
            (1, flag::ACK, 1001),
            (2, flag::RST, 1002),
            (1, flag::ACK, 1),
        ]
        .map(|(at, flags, stamp): (u32, u8, u32)| wire::Segment {
            // Two NOPs, then Timestamps.
            options: [&[1, 1, 8, 10][..], &stamp.to_be_bytes(), &[0; 4]].concat(),
            ..segment(at, flags, 0)
        })
        .to_vec()
    };
    let mut tcp = subject_host(1).tcp;
    tcp.timestamps = true;
    let said = scripted(&judge(&[]), "pace-no-ack", Sound, tcp, 2, None, segments());
    assert_eq!(said.ran, Ran::Passed, "{}", said.text);
    let pace = "read with: Answers to unacceptable segments are paced per connection (";
    assert!(said.text.contains(pace), "{}", said.text);
    let said = scripted(&judge(&[]), "pace-no-ack", Mute, tcp, 2, None, segments());
    assert_eq!(said.ran, Ran::Failed, "{}", said.text);
    let why = "no ACK for a segment with an old timestamp";
    assert!(said.text.contains(why), "{}", said.text);
}

/// Each segment draws an ACK by RFC 9293 3.10.7.4 or RFC 5961, and the stack
/// sends none.
#[test]
fn a_missing_ack_is_refused() {
    let old = segment(1, flag::ACK, 10);
    let mut unsent = segment(11, flag::ACK, 0);
    unsent.ack = 100_000;
    let mut too_old = segment(1, flag::ACK, 0);
    too_old.ack = 0_u32.wrapping_sub(1 << 30);
    let outside = "a segment that is not acceptable (RFC 9293 3.10.7.4";
    let not_sent = "an ACK of something not yet sent (RFC 5961 5.2";
    let mut passed = Vec::new();
    for (what, last, why) in [
        ("text that came before", old, outside),
        (
            "empty, before the window",
            segment(0, flag::ACK, 0),
            outside,
        ),
        (
            "text past the window",
            segment(500_000, flag::ACK, 10),
            outside,
        ),
        ("an ACK for what was not sent", unsent, not_sent),
        (
            "an ACK 2^30 below SND.UNA",
            too_old,
            "an ACK that is too old (RFC 5961 5.2",
        ),
        (
            "a SYN in the window",
            segment(5, flag::SYN, 0),
            "a SYN (RFC 5961 4.2",
        ),
    ] {
        let segments = || {
            vec![
                segment(0, flag::SYN, 0),
                segment(1, flag::ACK, 0),
                last.clone(),
                last.clone(),
            ]
        };
        let tcp = subject_host(1).tcp;
        let said = scripted(&judge(&[]), "missing-ack", Sound, tcp, 20, None, segments());
        assert_eq!(said.ran, Ran::Passed, "{what}: {}", said.text);
        let said = scripted(&judge(&[]), "missing-ack", Mute, tcp, 20, None, segments());
        if said.ran == Ran::Passed {
            passed.push(what);
        } else {
            let why = format!("no ACK for {why}");
            assert!(said.text.contains(&why), "{what}: {}", said.text);
        }
    }
    assert!(passed.is_empty(), "passed without an ACK: {passed:?}");
}

/// Sends so many TCP segments, and then no more.
struct First(usize);

impl planted::Fault for First {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        sent.retain(|f| {
            let goes = planted::tcp(f).is_none() || self.0 > 0;
            self.0 -= usize::from(goes && planted::tcp(f).is_some());
            goes
        });
    }
}

/// In TIME-WAIT a SYN is not one of the segments that the entry on the pace has
/// go without an answer, though an ACK went 100 ms before it.
/// The SYN is that of a SYN,ACK: one alone may open a new connection, and the
/// judge does not read that.
#[test]
fn a_syn_in_time_wait_is_not_paced() {
    let mut fin = segment(1, flag::ACK | flag::FIN, 0);
    fin.ack = 1;
    let segments = || {
        vec![
            segment(0, flag::SYN, 0),
            segment(1, flag::ACK, 0),
            segment(1, flag::ACK, 0),
            fin.clone(),
            segment(0, flag::ACK, 0),
            segment(0, flag::SYN | flag::ACK, 0),
        ]
    };
    let tcp = subject_host(1).tcp;
    let said = scripted(
        &judge(&[]),
        "time-wait-syn",
        Sound,
        tcp,
        2,
        Some(2),
        segments(),
    );
    assert_eq!(said.ran, Ran::Passed, "{}", said.text);
    // Its SYN,ACK, its FIN, the ACK of the peer's and that of the empty segment.
    let said = scripted(
        &judge(&[]),
        "time-wait-syn",
        First(4),
        tcp,
        2,
        Some(2),
        segments(),
    );
    assert_eq!(said.ran, Ran::Failed, "{}", said.text);
    let why = "no ACK for a SYN (RFC 5961 4.2";
    assert!(said.text.contains(why), "{}", said.text);
    assert!(said.text.contains("State.timeWait"), "{}", said.text);
}

/// A run of the difftest.
struct Run {
    part: &'static str,
    /// Words of its name.
    only: &'static str,
    seed: u64,
}

/// What the judge says, without the titles `without`, of Fictionet's
/// connections in `run`.
fn judged(run: &Run, without: &[&str]) -> Report {
    let judge = judge(without);
    let options = Options {
        linux: None,
        threads: 2,
        linux_jobs: 1,
        every_setting: false,
        sim: true,
        only: Some(run.only.into()),
        out: out(),
        seed: run.seed,
        seeds: 1,
        tick_us: None,
        one_frame_per_poll: false,
        parts: Vec::new(),
        turns: Turns::default().judged(judge.clone()),
    };
    match run.part {
        "tcp" => {
            let all = all();
            let rows = suite::wanted(&options, &all);
            for pairing in [Pairing::OursSmol, Pairing::OursOurs] {
                drop(suite::run_sim(pairing, &options, &rows));
            }
        }
        "configs" => drop(configs::run_sim(&options, 1)),
        "probes" => drop(probe::run_all(&options)),
        "send" => drop(sendcases::run_all(&options)),
        "syns" => {
            let segments = vec![
                segment(0, flag::SYN, 0),
                segment(1, flag::ACK, 0),
                segment(5, flag::SYN, 0),
                segment(5, flag::SYN, 0),
            ];
            let tcp = subject_host(run.seed).tcp;
            return scripted(&judge, run.only, Sound, tcp, 2, None, segments);
        }
        part => panic!("no part {part}"),
    }
    judge.report().unwrap()
}

/// The scenarios of the difftest, and some made of them.
fn all() -> Vec<Scenario> {
    let mut all = scenarios::all();
    let like = |name: &str| all.iter().find(|s| s.name == name).unwrap().clone();
    let mut many = like("duplex-reorder");
    many.name = "many-reorders".into();
    many.subject_mode = Mode::Duplex(64 << 10);
    many.peer_mode = Mode::Duplex(64 << 10);
    many.link.reorder_ppm = 200_000;
    // A few octets over a link on which half of the segments come late, so that
    // a FIN can come before the text ahead of it.
    let mut reorder = like("duplex-reorder");
    reorder.name = "short-reorder".into();
    reorder.subject_mode = Mode::Sink;
    reorder.peer_mode = Mode::Source(4096);
    reorder.link.reorder_ppm = 500_000;
    let mut resends = like("user-timeout");
    resends.name = "resends-to-r2".into();
    resends.subject_tcp.timeout_ms = None;
    resends.limit_ms = 400_000;
    let mut keepalives = like("keepalive-dead-peer");
    keepalives.name = "keepalives-to-the-last".into();
    keepalives.subject_tcp.timeout_ms = None;
    keepalives.subject_mode = Mode::Idle(1_000_000);
    keepalives.limit_ms = 1_000_000;
    let mut gone = keepalives.clone();
    gone.name = "idle-peer-gone".into();
    gone.subject_tcp.keep_alive_ms = None;
    let mut slow = keepalives.clone();
    slow.name = "slow-keepalives".into();
    slow.subject_tcp.keep_alive_ms = Some(2000);
    // Text sent again comes before text sent earlier, whose timestamp is old.
    let mut text = like("duplex-all-impairments");
    text.name = "late-text".into();
    text.subject_mode = Mode::Duplex(16 << 10);
    text.peer_mode = Mode::Duplex(16 << 10);
    text.link.loss_ppm = 50_000;
    text.link.reorder_ppm = 200_000;
    // Many ACKs come late, with an old timestamp.
    let mut acks = reorder.clone();
    acks.name = "late-acks".into();
    acks.subject_mode = Mode::Source(256 << 10);
    acks.peer_mode = Mode::Sink;
    acks.subject_tcp.timestamps = true;
    acks.peer_tcp.timestamps = true;
    all.extend([many, reorder, resends, keepalives, gone, slow, text, acks]);
    all
}

const fn run(part: &'static str, only: &'static str, seed: u64) -> Run {
    Run { part, only, seed }
}

/// Each title the judge was given, with a run that needs it.
const NEEDED: [(&str, Run); 9] = [
    (
        "RECEIVE gives the octets left while the connection closes",
        run("tcp", "echo", 1),
    ),
    (
        "RECEIVE in CLOSED says how the connection ended",
        run("probes", "time-wait-rst-tsval", 1),
    ),
    (
        "An empty segment at the right window edge is acceptable",
        run(
            "configs",
            "cfg:duplex-all-impairments buf4096 ts0 nagle0 ack200 reno ka0 hl1 v6",
            1,
        ),
    ),
    ("Send MSS floor of 48", run("send", "snd-mss-1", 1)),
    (
        "Answers to unacceptable segments are paced per connection",
        run("tcp", "late-acks", 1),
    ),
    (
        "Challenge ACKs share the per-connection 500 ms pace",
        run("syns", "two-syns", 1),
    ),
    (
        "Keep-alive probe count, repeat interval, active reset, and user-timeout precedence",
        run("tcp", "keepalives-to-the-last", 1),
    ),
    (
        "RFC 9293 3.10.7.4, seventh step: a FIN that came early is held",
        run("tcp", "short-reorder", 1),
    ),
    (
        "RFC 7323 5.3, R1: a segment with an old timestamp is dropped",
        run("tcp", "late-text", 36),
    ),
];

#[test]
fn each_departure_has_a_run_that_is_refused_without_it() {
    for (title, run) in NEEDED {
        let said = judged(&run, &[]);
        assert_eq!(said.ran, Ran::Passed, "{title}: {}", said.text);
        let used = format!("read with: {title} (");
        assert!(said.text.contains(&used), "{title}: {}", said.text);
        let said = judged(&run, &[title]);
        assert_eq!(said.ran, Ran::Failed, "{title}: {}", said.text);
    }
}

/// The peer's window update at our right window edge is accepted, so it draws
/// no ACK and starts no pace: the ACK for an old timestamp does, and an old
/// timestamp 212 ms later gets none.
#[test]
fn a_segment_at_the_right_edge_does_not_start_the_pace() {
    let only = "cfg:duplex-all-impairments buf4096 ts1 nagle1 ack200 cubic ka1 hldefault v6";
    let said = judged(&run("configs", only, 300_021_249_500), &[]);
    assert_eq!(said.ran, Ran::Passed, "{}", said.text);
}

#[test]
fn each_cause_to_give_up_has_a_run() {
    for (cause, name) in [
        (
            "3.10.8: given up, the user timeout was over",
            "user-timeout",
        ),
        ("3.8.3: given up, R2 was reached", "resends-to-r2"),
        (
            "3.8.4: given up, keep-alives had no answer",
            "keepalives-to-the-last",
        ),
    ] {
        let said = judged(&run("tcp", name, 1), &[]);
        assert_eq!(said.ran, Ran::Passed, "{name}: {}", said.text);
        let used = format!("read with: RFC 9293 {cause} (");
        assert!(said.text.contains(&used), "{name}: {}", said.text);
    }
}

/// The titles of `smollet/Departures.lean` are those of [`NEEDED`], and each
/// is a heading of `rfc/tcp/DEVIATIONS.md`, but for a place in the RFC that
/// smollet's specification leaves out.
#[test]
fn each_departure_is_an_entry_of_the_list_and_has_a_run() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let read = |path: &str| std::fs::read_to_string(root.join(path)).unwrap();
    let source = read("smollet/Departures.lean");
    let titles: Vec<&str> = source
        .lines()
        .filter_map(|l| l.trim().strip_prefix("title := \"")?.strip_suffix('"'))
        .collect();
    let needed = NEEDED.map(|(title, ..)| title);
    assert_eq!(titles, needed);
    let list = read("../../rfc/tcp/DEVIATIONS.md");
    for title in titles.iter().filter(|t| !t.starts_with("RFC ")) {
        assert!(list.contains(&format!("\n## {title}\n")), "{title}");
    }
}
