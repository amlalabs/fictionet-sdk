//! Running one TCP scenario: the stack under test and its peer joined by a
//! [`Link`], every frame logged, until both applications are done and the
//! connection has ended, or the scenario's time runs out.

use std::fmt::Write as _;
use std::time::{Duration, Instant};

use crate::app::{App, Mode, Report, Role, Spec, WrongOctet};
use crate::link::{Direction, Impairment, Link};
use crate::monitor::{Event, Monitor, Violation};
use crate::stack::{Stack, TcpOptions, TcpState};
use crate::vm::Vm;
use crate::wrong_octet;

/// The peer's side of a scenario, as both kinds of peer read it.
#[derive(Debug, Clone)]
pub struct PeerSpec {
    /// How it opens (the endpoint is the stack under test's).
    pub role: Role,
    /// What it does.
    pub mode: Mode,
    /// The stream it checks.
    pub seed: u64,
    /// Its socket's settings (Linux: buffer sizes as `SO_RCVBUF`/`SO_SNDBUF`).
    pub tcp: TcpOptions,
    /// Linux only: the MSS it announces (`TCP_MAXSEG`).
    pub mss: Option<u16>,
    /// Linux only: keep-alive `idle:interval:count`, in seconds.
    pub keepalive: Option<(u32, u32, u32)>,
    /// Whether it ends with a reset.
    pub close_rst: bool,
    /// Linux only: sysctls set before the scenario.
    pub sysctls: Vec<(&'static str, &'static str)>,
}

/// A scenario as one run takes it.
#[derive(Debug, Clone)]
pub struct Plan {
    /// The stack under test's application.
    pub subject: Spec,
    /// The peer's.
    pub peer: PeerSpec,
    /// The link.
    pub link: Impairment,
    /// The seed of the link's draws.
    pub link_seed: u64,
    /// When the run is given up as hung.
    pub limit_ms: u64,
    /// Whether the run waits for the peer's application to finish.
    pub wait_peer: bool,
    /// Poll the stacks at least this often (else only when they ask).
    pub tick_us: Option<i64>,
    /// Poll the stack under test after each frame it receives, not once
    /// after all the frames due at that moment.
    pub one_frame_per_poll: bool,
}

impl Plan {
    /// The connection's ports: the stack under test's, and the peer's.
    const fn ports(&self) -> (u16, u16) {
        match (self.subject.role, self.peer.role) {
            (Role::Connect(remote, local), _) => (local, remote.port()),
            (Role::Listen(port), Role::Connect(_, local) | Role::Listen(local)) => (port, local),
        }
    }
}

/// What a run gave.
#[derive(Debug, Default)]
pub struct Outcome {
    /// The stack under test's application's report.
    pub subject: Option<Report>,
    /// The peer's.
    pub peer: Option<Report>,
    /// The stack under test's states, with when it entered each.
    pub states: Vec<(i64, TcpState)>,
    /// The error the stack under test gave its last OPEN, if any.
    pub open_error: Option<String>,
    /// How long the run took (scenario time).
    pub elapsed_us: i64,
    /// Whether it hit its limit.
    pub timed_out: bool,
    /// At the limit, whether data was still moving (sent in the last 5 s):
    /// a slow run, not a hung one.
    pub still_moving: bool,
    /// Whether the stack under test broke the no-hangs clause
    /// ([`crate::nohangs`]): it asked to be polled again at once, or kept
    /// waking, with nothing to do (a busy poll).
    pub busy_poll: bool,
    /// What the no-hangs checker saw.
    pub no_hangs: crate::nohangs::Counts,
    /// Every frame sent and delivered.
    pub events: Vec<Event>,
    /// The rules frames broke.
    pub violations: Vec<Violation>,
    /// Retransmission series whose gaps did not grow (sequence, times).
    pub flat_backoff: Vec<(u32, Vec<i64>)>,
    /// What the stack under test's `poll_at` said when the run ended.
    pub last_poll_at: Option<i64>,
    /// Octets the stack under test held unacknowledged when the run ended.
    pub last_send_queue: usize,
    /// Octets the stack under test's application had read and sent then.
    pub last_progress: (u64, u64),
    /// What the peer's `poll_at` said when the run ended at its limit, and
    /// the octets it held queued then (`None`: a peer that does not say).
    pub peer_last_poll_at: Option<i64>,
    /// See [`Outcome::peer_last_poll_at`].
    pub peer_send_queue: Option<usize>,
}

impl Outcome {
    /// The last state the stack under test was in.
    #[must_use]
    pub fn last_state(&self) -> Option<TcpState> {
        self.states.last().map(|(_, s)| *s)
    }

    /// Whether the stack under test ever entered `state`.
    #[must_use]
    pub fn entered(&self, state: TcpState) -> bool {
        self.states.iter().any(|(_, s)| *s == state)
    }
}

/// The other end of the link.
pub trait Peer {
    /// Starts the peer's application.
    ///
    /// # Errors
    ///
    /// When the peer could not start it.
    fn start(&mut self, spec: &PeerSpec) -> Result<(), String>;
    /// Gives the peer a frame.
    fn deliver(&mut self, frame: &[u8], now_us: i64);
    /// Runs the peer to `now_us`; frames it sends go to `out`.
    fn advance(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>);
    /// When the peer next needs to run (simulated peers).
    fn wake_at(&mut self, now_us: i64) -> Option<i64>;
    /// The peer application's report, once done.
    fn report(&mut self) -> Option<Report>;
    /// Octets the peer's connection holds queued, sent or not (simulated
    /// peers).
    fn send_queue(&self) -> Option<usize>;
    /// The first wrong octet its application read (simulated peers).
    fn wrong_octet(&self) -> Option<WrongOctet>;
    /// Whether the peer's connection is over.
    fn ended(&self) -> bool;
    /// Real time: wait for a frame up to `wait`.
    fn wait(&mut self, wait: Duration);
    /// Whether the peer runs in real time.
    fn real_time(&self) -> bool;
}

/// A peer in-process: a stack and its application.
pub struct SimPeer {
    stack: Box<dyn Stack>,
    app: Option<App>,
}

impl SimPeer {
    /// A peer on `stack`.
    #[must_use]
    pub fn new(stack: Box<dyn Stack>) -> Self {
        Self { stack, app: None }
    }
}

impl Peer for SimPeer {
    fn start(&mut self, spec: &PeerSpec) -> Result<(), String> {
        let app = App::start(
            self.stack.as_mut(),
            Spec {
                role: spec.role,
                mode: spec.mode,
                seed: spec.seed,
                tcp: spec.tcp,
                close_rst: spec.close_rst,
            },
        );
        if let Some(e) = &app.open_error
            && !app.lacks_source()
        {
            return Err(e.clone());
        }
        self.app = Some(app);
        Ok(())
    }

    fn deliver(&mut self, frame: &[u8], _: i64) {
        self.stack.receive(frame.to_vec());
    }

    fn advance(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        self.stack.poll(now_us, out);
        if let Some(app) = self.app.as_mut() {
            app.open_again(self.stack.as_mut());
            app.step(self.stack.as_mut(), now_us);
        }
        self.stack.poll(now_us, out);
    }

    fn wake_at(&mut self, now_us: i64) -> Option<i64> {
        self.stack.poll_at(now_us)
    }

    fn report(&mut self) -> Option<Report> {
        self.app.as_ref().and_then(|a| a.report().cloned())
    }

    fn send_queue(&self) -> Option<usize> {
        self.app
            .as_ref()
            .map(|a| self.stack.tcp_send_queue(a.socket()))
    }

    fn wrong_octet(&self) -> Option<WrongOctet> {
        self.app.as_ref().and_then(App::wrong_octet)
    }

    fn ended(&self) -> bool {
        self.app.as_ref().is_none_or(|a| {
            matches!(
                self.stack.tcp_state(a.socket()),
                TcpState::Closed | TcpState::TimeWait
            )
        })
    }

    fn wait(&mut self, _: Duration) {}

    fn real_time(&self) -> bool {
        false
    }
}

/// The Linux guest as a peer.
pub struct LinuxPeer<'a> {
    vm: &'a mut Vm,
    id: Option<u64>,
    report: Option<Report>,
    inbox: Vec<Vec<u8>>,
}

impl<'a> LinuxPeer<'a> {
    /// The guest `vm` as a peer.
    pub fn new(vm: &'a mut Vm) -> Self {
        vm.flush_frames();
        Self {
            vm,
            id: None,
            report: None,
            inbox: Vec::new(),
        }
    }
}

/// Reads a guest answer `rx=.. tx=.. bad=.. err=..`.
#[must_use]
pub fn parse_report(answer: &str) -> Report {
    let field = |key: &str| {
        answer
            .split_whitespace()
            .find_map(|w| w.strip_prefix(key).and_then(|v| v.strip_prefix('=')))
            .unwrap_or("")
            .to_owned()
    };
    Report {
        rx: field("rx").parse().unwrap_or(0),
        tx: field("tx").parse().unwrap_or(0),
        bad: field("bad")
            .parse::<i64>()
            .ok()
            .filter(|b| *b >= 0)
            .map(|b| b as u64),
        err: if field("err").is_empty() {
            "none".to_owned()
        } else {
            field("err")
        },
    }
}

fn mode_words(mode: Mode) -> String {
    match mode {
        Mode::Sink => "mode=sink".into(),
        Mode::Source(n) => format!("mode=source bytes={n}"),
        Mode::Duplex(n) => format!("mode=duplex bytes={n}"),
        Mode::Echo => "mode=echo".into(),
        Mode::Rst => "mode=rst".into(),
        Mode::Hold(ms) => format!("mode=hold hold_ms={ms}"),
        Mode::Shut => "mode=shut".into(),
        Mode::Idle(ms) => format!("mode=idle hold_ms={ms}"),
        Mode::Trickle(n, write) => format!("mode=trickle bytes={n} write={write}"),
    }
}

/// The guest command for `spec`.
#[must_use]
pub fn guest_command(spec: &PeerSpec, timeout_ms: u64) -> String {
    let mut words = match spec.role {
        // On `::`, which takes IPv4 connections as well (bindv6only is 0).
        Role::Listen(port) => format!("tcp listen port={port} v6=1"),
        Role::Connect(remote, sport) => {
            format!(
                "tcp connect addr={} port={} sport={sport}",
                remote.ip(),
                remote.port()
            )
        }
    };
    words.push(' ');
    words.push_str(&mode_words(spec.mode));
    let _ = write!(
        words,
        " seed={} timeout_ms={timeout_ms} rcvbuf={} sndbuf={}",
        spec.seed, spec.tcp.rx_bytes, spec.tcp.tx_bytes
    );
    if let Some(mss) = spec.mss {
        let _ = write!(words, " mss={mss}");
    }
    if !spec.tcp.nagle {
        words.push_str(" nodelay");
    }
    if let Some((idle, interval, count)) = spec.keepalive {
        let _ = write!(words, " keepalive={idle}:{interval}:{count}");
    }
    if spec.close_rst {
        words.push_str(" close=rst");
    }
    words
}

/// The sysctls every scenario starts from (Linux's defaults), then `spec`'s.
fn sysctls(spec: &PeerSpec) -> Vec<(&'static str, String)> {
    let mut all: Vec<(&'static str, String)> = vec![
        (
            "net/ipv4/tcp_timestamps",
            u8::from(spec.tcp.timestamps).to_string(),
        ),
        ("net/ipv4/tcp_sack", "1".into()),
        ("net/ipv4/tcp_window_scaling", "1".into()),
        ("net/ipv4/tcp_syn_retries", "6".into()),
        ("net/ipv4/tcp_synack_retries", "5".into()),
        ("net/ipv4/tcp_retries2", "15".into()),
        ("net/ipv4/tcp_ecn", "2".into()),
        ("net/ipv4/tcp_no_metrics_save", "1".into()),
    ];
    for (key, value) in &spec.sysctls {
        all.retain(|(k, _)| k != key);
        all.push((key, (*value).to_owned()));
    }
    all
}

impl Peer for LinuxPeer<'_> {
    fn start(&mut self, spec: &PeerSpec) -> Result<(), String> {
        for (key, value) in sysctls(spec) {
            self.vm
                .run(
                    &format!("sysctl key={key} value={value}"),
                    Duration::from_secs(5),
                )
                .ok_or("sysctl: no answer")?;
        }
        let setup = self.vm.setup.clone();
        let unknown = setup.apply(self.vm, spec.tcp.timestamps)?;
        if !unknown.is_empty() {
            return Err(format!("this kernel has no {}", unknown.join(", ")));
        }
        let command = setup.socket(&guest_command(spec, 60_000), spec.mode, spec.role);
        let id = self.vm.command(&command);
        self.id = Some(id);
        if let Role::Listen(_) = spec.role {
            let start = Instant::now();
            while !self.vm.ready(id) {
                if let Some(answer) = self.vm.done(id) {
                    return Err(format!("listen: {answer}"));
                }
                if start.elapsed() > Duration::from_secs(5) {
                    return Err("listen: no answer".into());
                }
                std::thread::sleep(Duration::from_micros(200));
            }
        }
        Ok(())
    }

    fn deliver(&mut self, frame: &[u8], _: i64) {
        self.vm.send_frame(frame);
    }

    fn advance(&mut self, _: i64, out: &mut Vec<Vec<u8>>) {
        out.append(&mut self.inbox);
        while let Some(frame) = self.vm.recv_frame(Duration::from_micros(1)) {
            out.push(frame);
        }
        if self.report.is_none()
            && let Some(id) = self.id
            && let Some(answer) = self.vm.done(id)
        {
            self.report = Some(parse_report(&answer));
        }
    }

    fn wake_at(&mut self, _: i64) -> Option<i64> {
        None
    }

    fn report(&mut self) -> Option<Report> {
        self.report.clone()
    }

    fn send_queue(&self) -> Option<usize> {
        None
    }

    fn wrong_octet(&self) -> Option<WrongOctet> {
        None
    }

    fn ended(&self) -> bool {
        self.report.is_some()
    }

    fn wait(&mut self, wait: Duration) {
        if let Some(frame) = self.vm.recv_frame(wait) {
            self.inbox.push(frame);
        }
    }

    fn real_time(&self) -> bool {
        true
    }
}

/// A run in progress.
struct Runner<'s> {
    subject: &'s mut dyn Stack,
    link: Link,
    outcome: Outcome,
    no_hangs: crate::nohangs::Checker,
    one_frame_per_poll: bool,
}

impl Runner<'_> {
    fn log(&mut self, now: i64, direction: Direction, sent: bool, frame: &[u8]) {
        self.outcome.events.push(Event {
            time_us: now,
            direction,
            sent,
            frame: frame.to_vec(),
            dropped: false,
        });
    }

    fn step_subject(&mut self, now: i64, app: &mut App) {
        let mut out = Vec::new();
        let one_by_one = self.one_frame_per_poll;
        for frame in self.link.due(Direction::In, now) {
            self.log(now, Direction::In, false, &frame);
            self.subject.receive(frame);
            if one_by_one {
                self.subject.poll(now, &mut out);
            }
        }
        self.subject.poll(now, &mut out);
        app.open_again(self.subject);
        app.step(self.subject, now);
        self.subject.poll(now, &mut out);
        let state = self.subject.tcp_state(app.socket());
        if self.outcome.last_state() != Some(state) {
            self.outcome.states.push((now, state));
        }
        let quiet = out.is_empty();
        for frame in out {
            self.log(now, Direction::Out, true, &frame);
            let lost = self.link.send(Direction::Out, now, frame);
            if let Some(e) = self.outcome.events.last_mut() {
                e.dropped = lost;
            }
        }
        let wake = self.subject.poll_at(now);
        self.no_hangs.moved(now, !quiet, wake);
        if self.no_hangs.counts.hung() {
            self.outcome.busy_poll = true;
        }
        self.outcome.no_hangs = self.no_hangs.counts;
    }

    fn step_peer(&mut self, now: i64, peer: &mut dyn Peer) {
        for frame in self.link.due(Direction::Out, now) {
            self.log(now, Direction::Out, false, &frame);
            peer.deliver(&frame, now);
        }
        let mut out = Vec::new();
        peer.advance(now, &mut out);
        for frame in out {
            self.log(now, Direction::In, true, &frame);
            let lost = self.link.send(Direction::In, now, frame);
            if let Some(e) = self.outcome.events.last_mut() {
                e.dropped = lost;
            }
        }
    }
}

impl Runner<'_> {
    /// At the limit: what the stack under test was doing.
    fn give_up(&mut self, now: i64, app: &App, peer: &mut dyn Peer) {
        let moving = |e: &Event| {
            e.sent
                && matches!(
                    crate::wire::parse(&e.frame).map(|f| f.packet),
                    Some(crate::wire::Packet::Ip(crate::wire::Ip {
                        transport: crate::wire::Transport::Tcp(ref t),
                        ..
                    })) if !t.payload.is_empty()
                )
        };
        let outcome = &mut self.outcome;
        outcome.timed_out = true;
        outcome.still_moving = outcome
            .events
            .iter()
            .rev()
            .take_while(|e| e.time_us > now - 5_000_000)
            .any(moving);
        outcome.last_poll_at = self.subject.poll_at(now);
        outcome.last_send_queue = self.subject.tcp_send_queue(app.socket());
        outcome.last_progress = app.progress();
        if !peer.real_time() {
            outcome.peer_last_poll_at = peer.wake_at(now);
            outcome.peer_send_queue = peer.send_queue();
        }
    }

    /// The next moment anything is due: a stack's `poll_at`, a frame on
    /// the link, the end of settling, the limit.
    fn next_wake(
        &mut self,
        now: i64,
        peer: &mut dyn Peer,
        settled: Option<i64>,
        limit: i64,
    ) -> i64 {
        [
            self.subject.poll_at(now),
            peer.wake_at(now),
            self.link.next_due(),
            settled,
            Some(limit),
        ]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(limit)
    }
}

const SETTLE_US: i64 = 300_000;

/// Runs `plan` with `subject` against `peer`.
pub fn run(plan: &Plan, subject: &mut dyn Stack, peer: &mut dyn Peer) -> Outcome {
    let mut app = App::start(subject, plan.subject);
    let mut runner = Runner {
        subject,
        link: Link::new(plan.link.clone(), plan.link_seed),
        outcome: Outcome::default(),
        no_hangs: crate::nohangs::Checker::default(),
        one_frame_per_poll: plan.one_frame_per_poll,
    };
    if let Err(e) = peer.start(&plan.peer) {
        runner.outcome.peer = Some(Report {
            rx: 0,
            tx: 0,
            bad: None,
            err: format!("start: {e}"),
        });
        return runner.outcome;
    }
    let real = peer.real_time();
    let clock = Instant::now();
    let limit = (plan.limit_ms as i64) * 1000;
    let mut now: i64 = 0;
    let mut ended_at: Option<i64> = None;
    loop {
        if real {
            now = clock.elapsed().as_micros() as i64;
        }
        runner.step_peer(now, peer);
        runner.step_subject(now, &mut app);
        runner.step_peer(now, peer);
        let subject_state = runner.subject.tcp_state(app.socket());
        let peer_done = !plan.wait_peer || (peer.report().is_some() && peer.ended());
        let done = app.report().is_some()
            && peer_done
            && matches!(subject_state, TcpState::Closed | TcpState::TimeWait);
        if done && ended_at.is_none() {
            ended_at = Some(now);
        }
        if ended_at.is_some_and(|t| now - t >= SETTLE_US) {
            break;
        }
        if now >= limit {
            runner.give_up(now, &app, peer);
            break;
        }
        let mut next = runner.next_wake(now, peer, ended_at.map(|t| t + SETTLE_US), limit);
        if let Some(tick) = plan.tick_us {
            // Polled at least this often, whatever poll_at says: a run that
            // passes only this way shows a wrong poll_at.
            next = next.min(now + tick);
        }
        if real {
            let wait = (next - now).clamp(0, 2000);
            peer.wait(Duration::from_micros(wait as u64));
        } else {
            // A stack that asks to run again at once is run again a
            // microsecond later; one flagged as busy-polling, a millisecond.
            if next <= now {
                next = now + if runner.outcome.busy_poll { 1000 } else { 1 };
            }
            now = next;
        }
    }
    runner.outcome.open_error = app.open_error.take();
    runner.outcome.subject = app.report().cloned();
    runner.outcome.peer = peer.report();
    runner.outcome.elapsed_us = now;
    let wrong = [app.wrong_octet(), peer.wrong_octet()];
    broken_rules(plan, &mut runner.outcome, wrong);
    runner.outcome
}

/// The rules each end broke in `o`, with whose fault the first wrong octet is
/// that the stack under test handed on, and that the peer did.
fn broken_rules(plan: &Plan, o: &mut Outcome, wrong: [Option<WrongOctet>; 2]) {
    let mut monitor = Monitor::default();
    monitor.check(&o.events);
    o.flat_backoff = monitor.flat_backoff(crate::scenarios::SUBJECT_V4);
    stalls(&mut monitor, o, o.elapsed_us);
    o.violations = monitor.violations;
    let (subject, peer) = plan.ports();
    let ends = [
        (Direction::Out, (subject, peer)),
        (Direction::In, (peer, subject)),
    ];
    for ((reader, ports), wrong) in ends.into_iter().zip(wrong) {
        let found = wrong.map(|w| wrong_octet::judge(&o.events, reader, ports, &w));
        o.violations.extend(found);
    }
}

/// At the limit, [`stalled`] on each side.
fn stalls(monitor: &mut Monitor, o: &Outcome, end: i64) {
    if !o.timed_out {
        return;
    }
    let ends = [
        (Direction::Out, o.last_poll_at, Some(o.last_send_queue)),
        (Direction::In, o.peer_last_poll_at, o.peer_send_queue),
    ];
    for (who, wake, queued) in ends {
        stalled(monitor, who, wake, queued, end);
    }
}

/// RFC 9293 section 3.8.6.1: "The sending TCP peer must regularly transmit
/// at least one octet of new data (if available), or retransmit to the
/// receiving TCP peer even if the send window is zero", and "Probing of
/// zero (offered) windows MUST be supported (MUST-36)". At the limit, the
/// side `who` reports `queued` octets and no timer left (`poll_at` none),
/// and its send window is zero by what was delivered to it (as section
/// 3.10.7.4 keeps it, or as the last segment offered it, which a stack
/// that takes every update holds): it will never send again, so no probe
/// comes within any RTO limit. Flagged on `who`: the peer's is a peer
/// failure.
fn stalled(
    monitor: &mut Monitor,
    who: Direction,
    wake: Option<i64>,
    queued: Option<usize>,
    end: i64,
) {
    let Some(queued) = queued.filter(|q| *q > 0) else {
        return;
    };
    if wake.is_some() {
        return;
    }
    let Some(window) = monitor.send_window(who).filter(|w| w.zero) else {
        return;
    };
    let (una, last_sent) = (window.una, window.last_sent_us);
    monitor.violations.push(Violation::new("zero-window-stall", who, last_sent.unwrap_or(0), format!(
            "stalled: RFC 9293 MUST-36 (3.8.6.1): holds {queued} queued octets with a zero send window at SND.UNA {una}, sent nothing after {:.3} s and has no timer armed at {:.3} s (poll_at none), so it never probes the window",
            last_sent.unwrap_or(0) as f64 / 1e6,
            end as f64 / 1e6
        )));
}
