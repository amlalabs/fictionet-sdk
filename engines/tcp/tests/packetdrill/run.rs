//! Runs a packetdrill script against one engine. Inbound packets become
//! peer segments; socket calls become commands and checks on what the
//! application was told; outbound packets are expectations matched against
//! what the engine asked IP to send.
//!
//! Only what the RFCs fix is checked: the control bits, the sequence and
//! acknowledgment numbers, the octets of the stream, the timestamp echo
//! (RFC 7323 section 4.3), the first SACK block (RFC 2018 section 4), the
//! options a SYN-ACK may carry (RFC 7323 sections 2.2 and 3.2), and the
//! results of the calls. Windows, MSS values, segment sizes, the TSval
//! clock and timing are the implementation's choices: the octets the
//! script expects may come in any segmentation and at a later time. A
//! pure ACK the script does not expect is recorded with the segment that
//! drew it; the report lists the ones no RFC sentence explains.

use std::collections::VecDeque;
use std::format;
use std::string::{String, ToString};
use std::vec::Vec;

use fictionet_core::Time as Tick;
use fictionet_engine_tcp::{
    Arrival, CallError, Changes, Command, Config, KeepAlive, Mptcp, Notice, Options, Payload,
    Report, SackBlock, Segment, State, Timestamps, flags,
};
use fictionet_interface_streams as streams;

use super::parse::{Call, Dir, Ecn, Kind, Opt, Packet, Stmt, When, parse};
use crate::support::{
    Buf, Host, LOCAL_PORT, Mem, Outgoing, PEER_PORT, Setup, abort, close, octets, piece, received,
    send, set,
};

/// The engine's ISS in every run, and the peer's ISN the scripts' zero
/// stands for. Both far from zero, so a missed offset shows.
pub const ISS: u32 = 0x8000_1000;
pub const PEER_ISN: u32 = 0x4000_2000;

/// The longest the runner waits for an expected packet past its script
/// time, in milliseconds: past every RFC 6298 backoff a script reaches.
const PATIENCE: u64 = 130_000;

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every statement ran and every check held.
    Pass,
    /// The script uses something with no counterpart in the engine (a
    /// Linux socket option, TCP Fast Open, TCP_INFO). Every statement
    /// before `line` ran and held.
    Stopped { line: usize, why: String },
    /// A check failed at `line`.
    Diverged { line: usize, what: String },
}

/// The result of one run.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub verdict: Verdict,
    /// Statements run.
    pub ran: usize,
    /// Things worth reading that are not failures: permitted choices the
    /// engine made differently from Linux.
    pub notes: Vec<String>,
    /// Unexpected pure ACKs whose cause no RFC sentence covers.
    pub review: Vec<String>,
}

/// The settings that stand for Linux's defaults (the corpus's
/// `defaults.sh`): timestamps, SACK and window scaling on, ECN off, and
/// RFC 5961 section 5's ACK check on (RFC 9293 MAY-12; Linux applies it).
pub fn linux_config() -> Config {
    Config {
        ecn_enabled: false,
        ack_mitigation: true,
        ..Config::default()
    }
}

/// Runs `script` with `config` as the starting settings.
pub fn run(script: &str, config: Config) -> Outcome {
    run_within(script, config, None)
}

/// Runs `script`; with `slack`, every expected packet must come within
/// `slack` milliseconds of its script time. Only for scenarios whose
/// timing the RFC fixes: an immediate ACK, a fast retransmission.
pub fn run_within(script: &str, config: Config, slack: Option<u64>) -> Outcome {
    let stmts = parse(script);
    let mut r = Run::new(config);
    r.slack = slack;
    let mut ran = 0;
    let mut verdict = Verdict::Pass;
    for s in &stmts {
        match r.stmt(s) {
            Ok(()) => ran += 1,
            Err(Stop::Unsupported(why)) => {
                verdict = Verdict::Stopped { line: s.line, why };
                break;
            }
            Err(Stop::Diverged(what)) => {
                verdict = Verdict::Diverged { line: s.line, what };
                break;
            }
        }
    }
    if verdict == Verdict::Pass
        && let Err(Stop::Diverged(what)) = r.finish()
    {
        verdict = Verdict::Diverged {
            line: stmts.last().map_or(0, |s| s.line),
            what,
        };
    }
    Outcome {
        verdict,
        ran,
        notes: r.notes,
        review: r.review,
    }
}

/// Runs `script` and panics unless every statement ran and every check
/// held, printing the notes.
pub fn pass(script: &str, config: Config) -> Outcome {
    pass_within(script, config, None)
}

/// `pass` with `run_within`'s timing check.
pub fn pass_within(script: &str, config: Config, slack: Option<u64>) -> Outcome {
    let out = run_within(script, config, slack);
    for n in &out.notes {
        std::println!("note: {n}");
    }
    assert_eq!(out.verdict, Verdict::Pass, "review: {:?}", out.review);
    assert!(out.review.is_empty(), "unexplained ACKs: {:?}", out.review);
    out
}

enum Stop {
    Unsupported(String),
    Diverged(String),
}

type Step = Result<(), Stop>;

fn unsupported<T>(why: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Unsupported(why.into()))
}

fn diverged<T>(what: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Diverged(what.into()))
}

/// The octet the script's peer sends at relative sequence `k`.
pub fn peer_octet(k: u32) -> u8 {
    (k.wrapping_mul(31).wrapping_add(7) >> 1) as u8
}

/// The octet the application writes at relative sequence `k`.
pub fn our_octet(k: u32) -> u8 {
    (k.wrapping_mul(17).wrapping_add(3) >> 2) as u8
}

/// What drew a segment the engine sent.
#[derive(Clone, Debug)]
enum Cause {
    /// An inbound segment, described, with whether it carried text, FIN or
    /// was outside the window (an ACK is then required), or was an RST.
    Inbound {
        line: usize,
        text: String,
        answerable: bool,
        rst: bool,
        /// The text it carried, as absolute peer sequence numbers.
        range: Option<(u32, u32)>,
    },
    /// A timer or a call.
    Other,
}

struct Sent {
    at: u64,
    out: Outgoing,
    cause: Cause,
}

/// Octets the engine sent past what the script has expected so far.
#[derive(Clone, Copy)]
struct Credit {
    start: u32,
    end: u32,
    fin: Option<u32>,
}

enum Pending {
    /// A blocking accept, connect, or read waiting to complete.
    Accept {
        line: usize,
    },
    Connect {
        line: usize,
        refused: bool,
    },
    Read {
        line: usize,
        want: usize,
        n: usize,
    },
    Eof {
        line: usize,
    },
}

struct Run {
    config: Setup,
    host: Option<Host>,
    listen_fd: Option<i64>,
    conn_fd: Option<i64>,
    accepted: bool,
    nonblocking: Vec<i64>,
    linger_zero: bool,
    passive: bool,
    /// The previous statement's script time, microseconds.
    script: i64,
    queue: VecDeque<Sent>,
    credit: Option<Credit>,
    /// Octets delivered, in order; how many the script has read.
    rx: Vec<u8>,
    consumed: usize,
    eof: bool,
    reset: bool,
    errors: Vec<CallError>,
    /// Octets the application wrote; octets a blocking write still holds.
    written: u32,
    unwritten: u64,
    pending: Vec<Pending>,
    /// Our TSval minus the script's, once one outbound TSval is matched.
    ts_shift: Option<u32>,
    last_tsval: Option<u32>,
    /// Options of the peer's SYN, for the SYN-ACK checks.
    peer_syn: Option<Options>,
    keep: (bool, u64),
    /// Commands given to the current engine; buffer sizes can change only
    /// before the first.
    commands: usize,
    /// See `run_within`.
    slack: Option<u64>,
    notes: Vec<String>,
    review: Vec<String>,
    line: usize,
}

fn has(bits: u8, b: u8) -> bool {
    bits & b == b
}

fn describe(s: &Segment<Buf>, iss: u32, isn: u32) -> String {
    let mut f = String::new();
    for (b, c) in [
        (flags::SYN, 'S'),
        (flags::FIN, 'F'),
        (flags::RST, 'R'),
        (flags::PSH, 'P'),
        (flags::URG, 'U'),
        (flags::ECE, 'E'),
        (flags::CWR, 'W'),
        (flags::ACK, '.'),
    ] {
        if has(s.flags, b) {
            f.push(c);
        }
    }
    let seq = s.seq.wrapping_sub(iss);
    let len = s.payload.len() as u32;
    let mut d = format!("{f} {seq}:{}({len})", seq.wrapping_add(len));
    if has(s.flags, flags::ACK) {
        d.push_str(&format!(" ack {}", s.ack.wrapping_sub(isn)));
    }
    d.push_str(&format!(" win {}", s.window));
    if let Some(ts) = s.options.timestamps {
        d.push_str(&format!(" TS val {} ecr {}", ts.value, ts.echo));
    }
    for b in &s.options.sack[..usize::from(s.options.sack_len).min(4)] {
        d.push_str(&format!(
            " sack {}:{}",
            b.left.wrapping_sub(isn),
            b.right.wrapping_sub(isn)
        ));
    }
    d
}

fn pure_ack(s: &Segment<Buf>) -> bool {
    has(s.flags, flags::ACK)
        && s.flags & (flags::SYN | flags::FIN | flags::RST) == 0
        && s.payload.is_empty()
}

/// Serial comparison of sequence numbers (RFC 9293 section 3.4).
fn before(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

fn payload_bytes(p: &Payload<Buf>) -> Vec<u8> {
    Vec::from(p.bytes())
}

fn synchronized(s: State) -> bool {
    !matches!(
        s,
        State::Closed | State::Listen | State::SynSent | State::SynReceived
    )
}

impl Run {
    fn new(config: Config) -> Self {
        let config = Setup::from(config);
        Run {
            config,
            host: None,
            listen_fd: None,
            conn_fd: None,
            accepted: false,
            nonblocking: Vec::new(),
            linger_zero: false,
            passive: false,
            script: 0,
            queue: VecDeque::new(),
            credit: None,
            rx: Vec::new(),
            consumed: 0,
            eof: false,
            reset: false,
            errors: Vec::new(),
            written: 0,
            unwritten: 0,
            pending: Vec::new(),
            ts_shift: None,
            last_tsval: None,
            peer_syn: None,
            keep: (false, 7_200_000),
            commands: 0,
            slack: None,
            notes: Vec::new(),
            review: Vec::new(),
            line: 0,
        }
    }

    fn host(&mut self) -> Result<&mut Host, Stop> {
        match self.host.as_mut() {
            Some(h) => Ok(h),
            None => unsupported("a packet or call before socket()"),
        }
    }

    fn now(&self) -> u64 {
        self.host.as_ref().map_or(0, |h| h.now)
    }

    /// Takes what the engine queued: segments into the queue with `cause`,
    /// notices into the receive state.
    fn collect(&mut self, cause: &Cause) -> Step {
        let Some(h) = self.host.as_mut() else {
            return Ok(());
        };
        let at = h.now;
        let trace = std::env::var_os("PACKETDRILL_TRACE").is_some();
        for out in h.outgoing() {
            if trace {
                std::println!(
                    "trace {at} ms line {}: sent {} ({:?}, snd_wnd {}, rcv_wnd {}, cwnd {}, in flight {}, unsent {})",
                    self.line,
                    describe(&out.segment, ISS, PEER_ISN),
                    h.tcp.state(),
                    h.tcp.snd_wnd(),
                    h.tcp.rcv_wnd(),
                    h.tcp.congestion_window(),
                    h.tcp.in_flight(),
                    h.tcp.unsent()
                );
            }
            if let Some(ts) = out.segment.options.timestamps
                && !has(out.segment.flags, flags::RST)
            {
                if let Some(last) = self.last_tsval
                    && before(ts.value, last)
                {
                    return diverged(format!(
                        "TSval went back from {last} to {} (RFC 7323 section 5.4)",
                        ts.value
                    ));
                }
                self.last_tsval = Some(ts.value);
            }
            self.queue.push_back(Sent {
                at,
                out,
                cause: cause.clone(),
            });
        }
        h.other.clear();
        for b in h.read() {
            let k = self.rx.len() as u32 + 1;
            if b != peer_octet(k) {
                return diverged(format!(
                    "delivered octet at relative sequence {k} is not the peer's"
                ));
            }
            self.rx.push(b);
        }
        for n in h.told() {
            match n {
                streams::Event::Stream {
                    notice: Notice::Report(Report::ConnectionClosing),
                    ..
                } => self.eof = true,
                streams::Event::Stream {
                    notice: Notice::Report(Report::Aborted),
                    ..
                } => self.reset = true,
                streams::Event::Stream {
                    notice: Notice::Refused(e),
                    ..
                } => self.errors.push(e),
                _ => {}
            }
        }
        Ok(())
    }

    /// Runs the engine's clock to `t`, stopping at each deadline on the way
    /// so every timer fires at its own time.
    fn step_to(&mut self, t: u64) -> Step {
        loop {
            let Some(h) = self.host.as_mut() else {
                return Ok(());
            };
            let next = match h.tcp.wake_at() {
                Some(Tick(0)) => Some(h.now),
                Some(Tick(d)) => Some(d.max(h.now)),
                None => None,
            };
            match next {
                Some(d) if d <= t => {
                    let by = d - h.now;
                    h.advance(by);
                    self.collect(&Cause::Other)?;
                    self.retry_write()?;
                    // A deadline at the clock that does nothing would loop.
                    if by == 0 {
                        let again = self.host.as_ref().and_then(|h| h.tcp.wake_at());
                        if again == Some(Tick(0)) || again.is_some_and(|Tick(x)| x <= self.now()) {
                            let h = self.host.as_mut().expect("host");
                            h.advance(1);
                            self.collect(&Cause::Other)?;
                        }
                    }
                }
                _ => {
                    if h.now < t {
                        let by = t - h.now;
                        h.advance(by);
                        self.collect(&Cause::Other)?;
                        self.retry_write()?;
                    }
                    return Ok(());
                }
            }
        }
    }

    /// One step toward the next deadline, at most `limit`. Answers false
    /// when nothing is scheduled before it.
    fn wait_more(&mut self, limit: u64) -> Result<bool, Stop> {
        let Some(h) = self.host.as_ref() else {
            return Ok(false);
        };
        let now = h.now;
        let next = match h.tcp.wake_at() {
            Some(Tick(0)) => now + 1,
            Some(Tick(d)) => d.max(now + 1),
            None => return Ok(false),
        };
        if next > limit {
            return Ok(false);
        }
        self.step_to(next)?;
        Ok(true)
    }

    fn command(&mut self, c: Command<Mem>) -> Step {
        self.commands += 1;
        let h = self.host()?;
        let taken = h.command(c);
        self.collect(&Cause::Other)?;
        if !taken {
            return diverged("the engine did not take a command (no room)");
        }
        Ok(())
    }

    fn write(&mut self, n: u64) -> Step {
        self.unwritten += n;
        self.retry_write()
    }

    /// `send(..., MSG_OOB)`: `n` octets, the last of them urgent (RFC 9293
    /// section 3.8.5), written at once.
    fn write_urgent(&mut self, n: u64) -> Step {
        if self.unwritten > 0 {
            return unsupported("urgent data behind a blocked write");
        }
        let start = self.written.wrapping_add(1);
        let data: Vec<u8> = (0..n as u32)
            .map(|i| our_octet(start.wrapping_add(i)))
            .collect();
        let before = self.errors.len();
        self.command(send(octets(&data), true, true))?;
        if self.errors.len() > before {
            return diverged(format!(
                "urgent write of {n} octets refused: {:?}",
                &self.errors[before..]
            ));
        }
        self.written = self.written.wrapping_add(n as u32);
        Ok(())
    }

    /// SO_RCVBUF and SO_SNDBUF: the capacities, which the engine takes
    /// only when it is made.
    fn set_capacity(&mut self, receive: bool, n: u64) -> Step {
        let fresh = self
            .host
            .as_ref()
            .is_some_and(|h| h.tcp.state() == State::Closed)
            && self.commands == 0;
        if !fresh {
            return unsupported("a buffer size set after listen or connect");
        }
        let n = n.clamp(1, 65535);
        if receive {
            self.config.receive = n as usize;
        } else {
            self.config.send = n as usize;
        }
        let now = self.now();
        let mut h = Host::new(self.config, ISS);
        h.now = now;
        self.host = Some(h);
        Ok(())
    }

    /// Writes as much of a blocked write as the send buffer takes
    /// (RFC 9293 section 3.9.1.2: SEND may block until there is room).
    fn retry_write(&mut self) -> Step {
        if self.unwritten == 0 {
            return Ok(());
        }
        let Some(h) = self.host.as_ref() else {
            return Ok(());
        };
        // `in_flight` counts an unacknowledged SYN and FIN; the send buffer
        // holds only octets.
        let state = h.tcp.state();
        let syn = u64::from(matches!(state, State::SynSent | State::SynReceived));
        let fin = u64::from(matches!(
            state,
            State::FinWaitOne | State::Closing | State::LastAck
        ));
        let flight = h.tcp.in_flight().saturating_sub(syn + fin);
        let room = h
            .tcp
            .send_capacity()
            .saturating_sub(h.tcp.unsent() + flight);
        let n = room.min(self.unwritten);
        if n == 0 {
            return Ok(());
        }
        let start = self.written.wrapping_add(1);
        let data: Vec<u8> = (0..n as u32)
            .map(|i| our_octet(start.wrapping_add(i)))
            .collect();
        let before = self.errors.len();
        let h = self.host.as_mut().expect("host");
        h.command(send(octets(&data), false, true));
        self.collect(&Cause::Other)?;
        if self.errors.len() > before {
            return diverged(format!(
                "write of {n} octets refused: {:?}",
                &self.errors[before..]
            ));
        }
        self.written = self.written.wrapping_add(n as u32);
        self.unwritten -= n;
        Ok(())
    }

    fn time_of(&self, w: When) -> i64 {
        match w {
            When::At(t) => t,
            When::After(d) => self.script + d,
            When::Any => self.script,
        }
    }

    fn stmt(&mut self, s: &Stmt) -> Step {
        self.line = s.line;
        let at = match s.time {
            Some(t) => {
                let start = self.time_of(t.start);
                if start < self.script && !matches!(t.start, When::Any) {
                    return unsupported("time going backward");
                }
                start
            }
            None => self.script,
        };
        self.script = at;
        let ms = (at.max(0) as u64).div_ceil(1000);
        let result = match &s.kind {
            Kind::Packet(p) if p.dir == Dir::In => self.inbound(p, ms),
            Kind::Packet(p) => {
                let any = matches!(s.time.map(|t| t.start), Some(When::Any));
                self.outbound(p, ms, any)
            }
            Kind::Call(c) => {
                if self.host.is_some() {
                    self.step_to(ms)?;
                }
                self.call(c)
            }
            Kind::Shell(cmd) => self.shell(cmd),
            Kind::Python(text) => {
                self.notes.push(format!(
                    "line {}: TCP_INFO assertion not checked: {}",
                    s.line,
                    text.lines().next().unwrap_or("")
                ));
                Ok(())
            }
            Kind::Icmp(t) => unsupported(format!("ICMP packet: {t}")),
            Kind::Unknown(t) => unsupported(format!("statement not modeled: {t}")),
        };
        result?;
        self.settle_pending(false)
    }

    fn finish(&mut self) -> Step {
        self.settle_pending(true)?;
        for s in &self.queue {
            let seg = &s.out.segment;
            if !pure_ack(seg) {
                return diverged(format!(
                    "the engine sent {} at {} ms, which the script never expects",
                    describe(seg, ISS, PEER_ISN),
                    s.at
                ));
            }
        }
        let extras: Vec<Sent> = self.queue.drain(..).collect();
        for s in extras {
            self.extra_ack(&s);
        }
        Ok(())
    }

    fn settle_pending(&mut self, end: bool) -> Step {
        let state = self.host.as_ref().map(|h| h.tcp.state());
        let mut keep = Vec::new();
        let pending = core::mem::take(&mut self.pending);
        for p in pending {
            let done = match &p {
                Pending::Accept { .. } => state.is_some_and(synchronized) || self.reset,
                Pending::Connect { refused, .. } => {
                    if *refused {
                        self.reset
                    } else {
                        state.is_some_and(synchronized)
                    }
                }
                Pending::Read { want, n, .. } => {
                    let avail = self.rx.len() - self.consumed;
                    if avail >= (*want).min(*n) && avail > 0 {
                        if (*n).min(avail) != *want && *want < *n {
                            // Linux would have returned fewer; the counts of
                            // a blocking read are its own business.
                        }
                        self.consumed += (*want).min(avail);
                        true
                    } else {
                        false
                    }
                }
                Pending::Eof { .. } => self.eof && self.rx.len() == self.consumed,
            };
            if !done {
                keep.push(p);
            }
        }
        self.pending = keep;
        if end && let Some(p) = self.pending.first() {
            let (line, what) = match p {
                Pending::Accept { line } => (*line, "accept never completed"),
                Pending::Connect { line, .. } => (*line, "connect never completed"),
                Pending::Read { line, .. } => (*line, "read never returned its octets"),
                Pending::Eof { line } => (*line, "read never saw end of stream"),
            };
            return diverged(format!("line {line}: {what}"));
        }
        Ok(())
    }

    // ---- Inbound.

    fn inbound(&mut self, p: &Packet, ms: u64) -> Step {
        if self.host.is_none() {
            return unsupported("a packet before socket()");
        }
        self.step_to(ms)?;
        let mut bits = 0u8;
        for c in p.flags.chars() {
            bits |= match c {
                'S' => flags::SYN,
                '.' => flags::ACK,
                'P' => flags::PSH,
                'F' => flags::FIN,
                'R' => flags::RST,
                'E' => flags::ECE,
                'W' => flags::CWR,
                'U' => flags::URG,
                '-' => 0,
                _ => return unsupported("AccECN flags (AE bit)"),
            };
        }
        if has(bits, flags::SYN) && p.len > 0 {
            return unsupported("SYN with data (TCP Fast Open)");
        }
        let window = match p.win {
            Some(w) if w <= 65535 => w as u16,
            Some(_) => return unsupported("window field above 65535"),
            None => 0,
        };
        let mut options = Options::absent();
        if let Some(Some(list)) = &p.opts {
            for o in list {
                match o {
                    Opt::Nop | Opt::Eol => {}
                    Opt::Mss(v) => options.mss = Some(*v),
                    Opt::Wscale(v) => options.window_scale = Some(*v),
                    Opt::SackOk => options.sack_permitted = true,
                    Opt::Ts { val, ecr } => {
                        let echo = if *ecr == 0 && !has(bits, flags::ACK) {
                            0
                        } else {
                            ecr.wrapping_add(self.ts_shift.unwrap_or(0))
                        };
                        options.timestamps = Some(Timestamps { value: *val, echo });
                    }
                    Opt::Sack(blocks) => {
                        for (i, (l, r)) in blocks.iter().take(4).enumerate() {
                            options.sack[i] = SackBlock {
                                left: ISS.wrapping_add(*l),
                                right: ISS.wrapping_add(*r),
                            };
                        }
                        options.sack_len = blocks.len().min(4) as u8;
                    }
                    Opt::Other(t) => return unsupported(format!("inbound option {t}")),
                }
            }
        } else if let Some(None) = &p.opts {
            return unsupported("inbound <...>");
        }
        let urgent = match p.urg {
            Some(u) if has(bits, flags::URG) && u <= 65535 => u as u16,
            Some(_) => return unsupported("urgent pointer without URG or above 65535"),
            None => 0,
        };
        let data: Vec<u8> = (0..p.len)
            .map(|i| peer_octet(p.start.wrapping_add(i)))
            .collect();
        let segment = Segment {
            source_port: PEER_PORT,
            destination_port: LOCAL_PORT,
            seq: PEER_ISN.wrapping_add(p.start),
            // packetdrill's ACK numbers are relative to our ISS; one left out
            // is relative 0.
            ack: if p.ack.is_some() || has(bits, flags::ACK) {
                ISS.wrapping_add(p.ack.unwrap_or(0))
            } else {
                0
            },
            flags: bits,
            window,
            urgent,
            options,
            mptcp: Mptcp::empty(),
            payload: if data.is_empty() {
                Payload::empty()
            } else {
                Payload::one(piece(&data))
            },
        };
        if has(bits, flags::SYN) && !has(bits, flags::ACK) {
            self.peer_syn = Some(options);
        }
        let text = describe(&segment, PEER_ISN, ISS);
        // A pure ACK queued before this arrival and never expected is an
        // extra: account for it now.
        let mut kept = VecDeque::new();
        let old: Vec<Sent> = self.queue.drain(..).collect();
        for s in old {
            if pure_ack(&s.out.segment) {
                self.extra_ack(&s);
            } else {
                kept.push_back(s);
            }
        }
        self.queue = kept;
        let arrival = Arrival::<Mem> {
            segment,
            broadcast_destination: false,
            source_valid: true,
            more: false,
            ce: p.ecn == Some(Ecn::Ce),
            return_route: None,
        };
        let answerable = p.len > 0 || has(bits, flags::FIN) || has(bits, flags::SYN);
        let h = self.host()?;
        // The text that can be held: what lies below RCV.NXT + RCV.WND at
        // arrival (RCV.NXT is one past the SYN plus every octet in order).
        let edge = PEER_ISN
            .wrapping_add(1)
            .wrapping_add((h.tcp.delivered() + h.tcp.ready() + h.tcp.rcv_wnd()) as u32);
        let (l, r) = (PEER_ISN.wrapping_add(p.start), PEER_ISN.wrapping_add(p.end));
        let r = if before(edge, r) { edge } else { r };
        let range = (p.len > 0 && before(l, r)).then_some((l, r));
        h.below(received(arrival));
        self.collect(&Cause::Inbound {
            line: self.line,
            text,
            answerable,
            rst: has(bits, flags::RST),
            range,
        })?;
        self.retry_write()
    }

    /// Records a pure ACK the script did not expect.
    fn extra_ack(&mut self, s: &Sent) {
        let d = describe(&s.out.segment, ISS, PEER_ISN);
        match &s.cause {
            Cause::Inbound {
                line,
                text,
                answerable,
                rst,
                ..
            } => {
                if *answerable && !*rst {
                    self.notes.push(format!(
                        "extra ACK {d} for line {line} ({text}): acknowledging each segment is permitted (RFC 9293 section 3.8.6.3 SHOULD delay)"
                    ));
                } else {
                    self.review
                        .push(format!("ACK {d} at {} ms after line {line} ({text})", s.at));
                }
            }
            Cause::Other => self
                .notes
                .push(format!("extra ACK {d} at {} ms from a timer or call", s.at)),
        }
    }

    // ---- Outbound.

    fn outbound(&mut self, p: &Packet, ms: u64, any_time: bool) -> Step {
        if self.host.is_none() {
            return unsupported("a packet before socket()");
        }
        if p.flags.contains('A') {
            return unsupported("AccECN flags (AE bit)");
        }
        let limit = match self.slack {
            Some(s) => ms + s,
            None => ms.max(self.now()) + PATIENCE,
        };
        let _ = any_time;
        let mut progress = Progress::new(p, self.credit.take());
        loop {
            match self.try_match(p, &mut progress)? {
                true => return Ok(()),
                false => {
                    if !self.wait_more(limit)? {
                        return diverged(format!(
                            "expected {} by {} ms; the engine sent nothing more{}",
                            want(p),
                            ms,
                            self.queue_text()
                        ));
                    }
                }
            }
        }
    }

    fn queue_text(&self) -> String {
        if self.queue.is_empty() {
            return String::new();
        }
        let mut t = String::from(" (queued:");
        for s in &self.queue {
            t.push_str(&format!(
                " [{} at {}]",
                describe(&s.out.segment, ISS, PEER_ISN),
                s.at
            ));
        }
        t.push(')');
        t
    }

    /// Answers whether `p` is now matched; an error when what the engine
    /// sent contradicts it.
    fn try_match(&mut self, p: &Packet, g: &mut Progress) -> Result<bool, Stop> {
        let syn = p.flags.contains('S');
        let rst = p.flags.contains('R');
        let fin = p.flags.contains('F');
        let ack_bit = p.flags.contains('.');
        if syn || rst {
            // The first segment that is not a pure ACK must be it.
            let Some(i) = self.queue.iter().position(|s| !pure_ack(&s.out.segment)) else {
                return Ok(false);
            };
            let s = self.queue.remove(i).expect("index");
            for e in self.queue.drain(..i).collect::<Vec<_>>() {
                self.extra_ack(&e);
            }
            let seg = &s.out.segment;
            let want_bits = if syn { flags::SYN } else { flags::RST };
            if !has(seg.flags, want_bits)
                || has(seg.flags, flags::ACK) != ack_bit
                || has(seg.flags, flags::FIN)
            {
                return diverged(format!(
                    "expected {}, the engine sent {}",
                    want(p),
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            self.check_numbers(p, seg)?;
            self.check_ecn(p, &s.out)?;
            self.check_options(p, seg, &s.cause)?;
            return Ok(true);
        }
        if p.len == 0 && !fin {
            return self.match_ack(p);
        }
        self.match_text(p, g)
    }

    fn check_numbers(&mut self, p: &Packet, seg: &Segment<Buf>) -> Step {
        let seq = seg.seq.wrapping_sub(ISS);
        if seq != p.start {
            return diverged(format!(
                "expected {}, the engine sent {} (sequence number)",
                want(p),
                describe(seg, ISS, PEER_ISN)
            ));
        }
        if let Some(a) = p.ack
            && seg.ack.wrapping_sub(PEER_ISN) != a
        {
            return diverged(format!(
                "expected {}, the engine sent {} (acknowledgment number)",
                want(p),
                describe(seg, ISS, PEER_ISN)
            ));
        }
        Ok(())
    }

    fn match_ack(&mut self, p: &Packet) -> Result<bool, Stop> {
        let want_ack = PEER_ISN.wrapping_add(p.ack.unwrap_or(0));
        let mut i = 0;
        while i < self.queue.len() {
            let seg = &self.queue[i].out.segment;
            if seg.flags & (flags::SYN | flags::RST) != 0 {
                return diverged(format!(
                    "expected {}, the engine sent {}",
                    want(p),
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            if !has(seg.flags, flags::ACK) {
                i += 1;
                continue;
            }
            if seg.ack == want_ack {
                if pure_ack(seg) {
                    let s = self.queue.remove(i).expect("index");
                    let earlier: Vec<Sent> = self.queue.drain(..i).collect();
                    let mut rest = VecDeque::new();
                    for e in earlier {
                        if pure_ack(&e.out.segment) {
                            self.extra_ack(&e);
                        } else {
                            rest.push_back(e);
                        }
                    }
                    rest.extend(self.queue.drain(..));
                    self.queue = rest;
                    self.check_numbers(p, &s.out.segment)?;
                    self.check_options(p, &s.out.segment, &s.cause)?;
                    return Ok(true);
                }
                // The ACK rides on text or a FIN the engine sent along.
                self.notes.push(format!(
                    "line {}: ACK {} carried on {}",
                    self.line,
                    p.ack.unwrap_or(0),
                    describe(seg, ISS, PEER_ISN)
                ));
                return Ok(true);
            }
            if pure_ack(seg) && !before(seg.ack, want_ack) {
                return diverged(format!(
                    "expected {}, the engine sent {}",
                    want(p),
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            i += 1;
        }
        Ok(false)
    }

    fn match_text(&mut self, p: &Packet, g: &mut Progress) -> Result<bool, Stop> {
        let fin = p.flags.contains('F');
        loop {
            if g.cur == p.end && (!fin || g.fin == Some(p.end)) {
                // Done; leftover becomes credit.
                return Ok(true);
            }
            if !before(g.cur, p.end) && g.cur != p.end {
                // Overshoot: the octets past the expectation are credit.
                if fin {
                    return diverged(format!(
                        "expected FIN at {}, the engine sent text past it",
                        p.end
                    ));
                }
                return Ok(true);
            }
            let Some(i) = self.queue.iter().position(|s| !pure_ack(&s.out.segment)) else {
                if !g.waited {
                    g.waited = true;
                    if let Some(h) = self.host.as_ref() {
                        let (flight, cwnd) = (h.tcp.in_flight(), h.tcp.congestion_window());
                        if h.tcp.unsent() > 0 && flight >= cwnd {
                            g.limited = Some((flight, cwnd));
                        }
                    }
                }
                return Ok(false);
            };
            let s = self.queue.remove(i).expect("index");
            let seg = &s.out.segment;
            let seq = seg.seq.wrapping_sub(ISS);
            let len = seg.payload.len() as u32;
            if let (Some((flight, cwnd)), true) = (g.limited, before(seq, g.cur)) {
                // The script's stack sent more than our congestion window
                // allowed (Linux's IW10, RFC 6928, or its RACK-TLP probes,
                // RFC 8985); the engine waited and its timer fired.
                return unsupported(format!(
                    "Linux sent past our congestion window ({flight} in flight, cwnd {cwnd}): the engine waited, then retransmitted {} on its timer",
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            if seg.flags & (flags::SYN | flags::RST) != 0 || seq != g.cur {
                return diverged(format!(
                    "expected {} (at relative {}), the engine sent {}",
                    want(p),
                    g.cur,
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            if !has(seg.flags, flags::ACK) {
                return diverged(format!("{} without ACK", describe(seg, ISS, PEER_ISN)));
            }
            if g.fin.is_some() {
                return diverged(format!(
                    "the engine sent {} after its FIN",
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            let bytes = payload_bytes(&seg.payload);
            for (j, b) in bytes.iter().enumerate() {
                let k = seq.wrapping_add(j as u32);
                if *b != our_octet(k) {
                    return diverged(format!(
                        "the engine sent an octet at relative {k} that was not written there"
                    ));
                }
            }
            if let Some(a) = p.ack {
                let theirs = PEER_ISN.wrapping_add(a);
                if seg.ack != theirs {
                    if before(seg.ack, theirs) {
                        self.notes.push(format!(
                            "line {}: text sent with ack {} before the peer's later octets came",
                            self.line,
                            seg.ack.wrapping_sub(PEER_ISN)
                        ));
                    } else {
                        return diverged(format!(
                            "expected {}, the engine sent {} (acknowledgment number)",
                            want(p),
                            describe(seg, ISS, PEER_ISN)
                        ));
                    }
                }
            }
            self.check_ecn(p, &s.out)?;
            self.check_options(p, seg, &s.cause)?;
            self.check_urgent(p, seg)?;
            g.cur = seq.wrapping_add(len);
            if has(seg.flags, flags::FIN) {
                g.fin = Some(g.cur);
                if (!fin || g.cur != p.end) && fin {
                    return diverged(format!(
                        "expected FIN at {}, the engine sent it at {}",
                        p.end, g.cur
                    ));
                }
            }
            // Text past the expectation carries to the next one.
            if !before(g.cur, p.end) && g.cur != p.end
                || (g.cur == p.end && g.fin.is_some() && !fin)
            {
                self.credit = Some(Credit {
                    start: p.end,
                    end: g.cur,
                    fin: g.fin,
                });
                return Ok(true);
            }
        }
    }

    /// RFC 9293 section 3.8.5: while urgent data is ahead, a segment carries
    /// URG and a pointer to the octet after the last urgent one. Linux's
    /// pointer is the same position, so the absolute positions must agree.
    fn check_urgent(&mut self, p: &Packet, seg: &Segment<Buf>) -> Step {
        let ours = has(seg.flags, flags::URG);
        match (p.flags.contains('U'), p.urg, ours) {
            (true, Some(u), true) => {
                let want = ISS.wrapping_add(p.start).wrapping_add(u);
                let got = seg.seq.wrapping_add(u32::from(seg.urgent));
                if want != got {
                    return diverged(format!(
                        "urgent pointer at relative {}, Linux's at {} (RFC 9293 section 3.8.5)",
                        got.wrapping_sub(ISS),
                        want.wrapping_sub(ISS)
                    ));
                }
                Ok(())
            }
            (true, _, false) => diverged(format!(
                "expected URG on {}, the engine sent {} (RFC 9293 section 3.8.5)",
                want(p),
                describe(seg, ISS, PEER_ISN)
            )),
            (false, _, true) => {
                self.notes.push(format!(
                    "line {}: URG on {} where Linux sent none",
                    self.line,
                    describe(seg, ISS, PEER_ISN)
                ));
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn check_ecn(&mut self, p: &Packet, out: &Outgoing) -> Step {
        // The engine asks for ECT(0) (RFC 3168 section 6.1.1) or for none.
        let ecn = if out.ect { 2 } else { 0 };
        let ok = match p.ecn {
            None => true,
            Some(Ecn::NotEct) => ecn == 0,
            Some(Ecn::Ect0) => ecn == 2,
            Some(Ecn::Ect1) => ecn == 1,
            Some(Ecn::Either) => ecn == 1 || ecn == 2,
            Some(Ecn::Ce) => ecn == 3,
        };
        if ok {
            Ok(())
        } else {
            diverged(format!(
                "expected IP ECN {:?}, the engine asked for codepoint {}",
                p.ecn, ecn
            ))
        }
    }

    fn check_options(&mut self, p: &Packet, seg: &Segment<Buf>, cause: &Cause) -> Step {
        let rst = has(seg.flags, flags::RST);
        let syn = has(seg.flags, flags::SYN);
        let synack = syn && has(seg.flags, flags::ACK);
        let o = &seg.options;
        // RFC 7323 sections 2.2 and 3.2: a SYN-ACK carries Window Scale or
        // TSopt only if the SYN did.
        if synack && let Some(peer) = self.peer_syn {
            if o.window_scale.is_some() && peer.window_scale.is_none() {
                return diverged(
                    "SYN-ACK carries Window Scale the SYN lacked (RFC 7323 section 2.2)",
                );
            }
            if o.timestamps.is_some() && peer.timestamps.is_none() {
                return diverged("SYN-ACK carries TSopt the SYN lacked (RFC 7323 section 3.2)");
            }
        }
        let list: Option<&Vec<Opt>> = match &p.opts {
            Some(Some(l)) => Some(l),
            Some(None) => None,
            None => {
                // No options written: Linux sent none.
                if !rst && o.timestamps.is_some() {
                    return diverged(format!(
                        "expected {} without TSopt, the engine sent {}",
                        want(p),
                        describe(seg, ISS, PEER_ISN)
                    ));
                }
                return Ok(());
            }
        };
        let Some(list) = list else {
            return Ok(());
        };
        let ts = list.iter().find_map(|x| match x {
            Opt::Ts { val, ecr } => Some((*val, *ecr)),
            _ => None,
        });
        match (ts, o.timestamps) {
            (Some((val, ecr)), Some(ours)) => {
                if ours.echo != ecr && !(syn && !has(seg.flags, flags::ACK)) {
                    return diverged(format!(
                        "expected TSecr {ecr}, the engine echoed {} in {} (RFC 7323 section 4.3)",
                        ours.echo,
                        describe(seg, ISS, PEER_ISN)
                    ));
                }
                if self.ts_shift.is_none() {
                    self.ts_shift = Some(ours.value.wrapping_sub(val));
                }
            }
            (Some(_), None) if !rst => {
                return diverged(format!(
                    "expected TSopt, the engine sent {} without it",
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            (None, Some(_)) if !rst => {
                return diverged(format!(
                    "expected no TSopt, the engine sent {}",
                    describe(seg, ISS, PEER_ISN)
                ));
            }
            _ => {}
        }
        if syn {
            let theirs_ws = list.iter().any(|x| matches!(x, Opt::Wscale(_)));
            let theirs_sack = list.iter().any(|x| matches!(x, Opt::SackOk));
            if theirs_ws != o.window_scale.is_some() {
                self.notes.push(format!(
                    "line {}: Window Scale on our SYN differs from Linux's",
                    self.line
                ));
            }
            if theirs_sack != o.sack_permitted {
                self.notes.push(format!(
                    "line {}: SACK-permitted on our SYN differs from Linux's",
                    self.line
                ));
            }
        }
        let sack = list.iter().find_map(|x| match x {
            Opt::Sack(b) => Some(b.clone()),
            _ => None,
        });
        let ours: Vec<(u32, u32)> = o.sack[..usize::from(o.sack_len).min(4)]
            .iter()
            .map(|b| {
                (
                    b.left.wrapping_sub(PEER_ISN),
                    b.right.wrapping_sub(PEER_ISN),
                )
            })
            .collect();
        // RFC 2018 section 4: the first block MUST hold the segment that drew
        // this ACK, while that segment is above the cumulative ACK. The order
        // of the others, and every block once the trigger is acknowledged,
        // follow SHOULDs: a difference from Linux there is only noted.
        let trigger = match cause {
            Cause::Inbound {
                range: Some((l, r)),
                ..
            } if before(seg.ack, *r) => Some((
                if before(*l, seg.ack) { seg.ack } else { *l }.wrapping_sub(PEER_ISN),
                r.wrapping_sub(PEER_ISN),
            )),
            _ => None,
        };
        if let (Some((l, r)), Some(&(left, right))) = (trigger, ours.first())
            && (before(l, left) || before(right, r))
        {
            return diverged(format!(
                "first SACK block {left}:{right} does not hold the segment {l}:{r} that drew {} (RFC 2018 section 4)",
                describe(seg, ISS, PEER_ISN)
            ));
        }
        match (sack, ours.first()) {
            (Some(b), Some(first)) => {
                if b.first() != Some(first) && trigger.is_none() {
                    self.notes.push(format!(
                        "line {}: SACK blocks {ours:?} where Linux sent {b:?} (order after the trigger is acknowledged is a SHOULD)",
                        self.line
                    ));
                } else if b.first() != Some(first) {
                    self.notes.push(format!(
                        "line {}: first SACK block {first:?} holds the trigger; Linux's is {:?}",
                        self.line,
                        b.first()
                    ));
                }
            }
            (Some(b), None) => self.notes.push(format!(
                "line {}: no SACK option where Linux sent {b:?} (RFC 2018 section 4 SHOULD)",
                self.line
            )),
            (None, Some(_)) => self.notes.push(format!(
                "line {}: SACK option {ours:?} where Linux sent none",
                self.line
            )),
            (None, None) => {}
        }
        Ok(())
    }

    // ---- Calls.

    fn arg_int(c: &Call, i: usize) -> Option<i64> {
        let a = c.args.get(i)?.trim();
        a.parse().ok()
    }

    fn fd_nonblocking(&self, fd: i64) -> bool {
        self.nonblocking.contains(&fd)
    }

    fn new_host(&mut self) {
        let h = Host::new(self.config, ISS);
        let mut h = h;
        if let Some(old) = &self.host {
            h.now = old.now;
        }
        self.host = Some(h);
        self.listen_fd = None;
        self.conn_fd = None;
        self.accepted = false;
        self.passive = false;
        self.queue.clear();
        self.credit = None;
        self.rx.clear();
        self.consumed = 0;
        self.eof = false;
        self.reset = false;
        self.errors.clear();
        self.written = 0;
        self.unwritten = 0;
        self.ts_shift = None;
        self.last_tsval = None;
        self.peer_syn = None;
        self.linger_zero = false;
        self.commands = 0;
    }

    fn call(&mut self, c: &Call) -> Step {
        let fd = Self::arg_int(c, 0);
        match c.name.as_str() {
            "socket" => {
                if let Some(h) = &self.host {
                    let s = h.tcp.state();
                    if !matches!(s, State::Closed | State::TimeWait | State::Listen)
                        || (s == State::Listen && self.listen_fd.is_some())
                    {
                        return unsupported("a second socket while one is open");
                    }
                }
                self.new_host();
                if c.args.get(1).is_some_and(|a| a.contains("SOCK_NONBLOCK")) {
                    self.nonblocking.push(c.ret);
                }
                self.conn_fd = Some(c.ret);
                Ok(())
            }
            "bind" => Ok(()),
            "fcntl" => {
                if c.args.iter().any(|a| a.contains("O_NONBLOCK"))
                    && let Some(f) = fd
                {
                    self.nonblocking.push(f);
                }
                Ok(())
            }
            "listen" => {
                self.listen_fd = fd;
                self.conn_fd = None;
                self.passive = true;
                let open = self.host()?.passive_open();
                self.command(open)?;
                if self.host.as_ref().map(|h| h.tcp.state()) != Some(State::Listen) {
                    return diverged("listen did not reach LISTEN");
                }
                Ok(())
            }
            "accept" | "accept4" => {
                if c.ret < 0 {
                    let s = self.host()?.tcp.state();
                    if synchronized(s) {
                        return diverged(format!(
                            "accept expected {} but the connection is {s:?}",
                            c.errno.clone().unwrap_or_default()
                        ));
                    }
                    return Ok(());
                }
                self.conn_fd = Some(c.ret);
                self.accepted = true;
                let s = self.host()?.tcp.state();
                if !synchronized(s) {
                    if fd.is_some_and(|f| self.fd_nonblocking(f)) {
                        return diverged(format!("accept: the connection is still {s:?}"));
                    }
                    self.pending.push(Pending::Accept { line: self.line });
                }
                Ok(())
            }
            "connect" => {
                let open = self.host()?.active_open();
                self.command(open)?;
                match (c.ret, c.errno.as_deref()) {
                    (0, _) => self.pending.push(Pending::Connect {
                        line: self.line,
                        refused: false,
                    }),
                    (-1, Some("EINPROGRESS")) => {}
                    (-1, Some("ECONNREFUSED")) => self.pending.push(Pending::Connect {
                        line: self.line,
                        refused: true,
                    }),
                    _ => return unsupported(format!("connect result {:?}", c.errno)),
                }
                Ok(())
            }
            "write" | "send" | "sendto" => {
                let n = match c.args.get(2).and_then(|a| a.trim().parse::<u64>().ok()) {
                    Some(n) => n,
                    None => return unsupported("write with a length not given"),
                };
                let mut urgent = false;
                if c.name != "write" {
                    let fl = c.args.get(3).map(|s| s.trim()).unwrap_or("0");
                    match fl {
                        "0" => {}
                        "MSG_OOB" => urgent = true,
                        _ => return unsupported(format!("send flags {fl}")),
                    }
                }
                if c.ret < 0 {
                    return self.failed_write(c);
                }
                if c.ret as u64 != n {
                    return unsupported("a short write");
                }
                if urgent {
                    return self.write_urgent(n);
                }
                self.write(n)
            }
            "read" | "recv" | "recvfrom" => {
                let n = match c.args.get(2).and_then(|a| a.trim().parse::<usize>().ok()) {
                    Some(n) => n,
                    None => return unsupported("read with a length not given"),
                };
                if c.name != "read" {
                    let fl = c.args.get(3).map(|s| s.trim()).unwrap_or("0");
                    if fl != "0" {
                        return unsupported(format!("recv flags {fl}"));
                    }
                }
                self.read(c, n, fd)
            }
            "close" => self.close(fd),
            "shutdown" => {
                let how = c.args.get(1).map(|s| s.trim()).unwrap_or("");
                match how {
                    "SHUT_WR" | "SHUT_RDWR" => self.command(close()),
                    _ => unsupported(format!("shutdown {how}")),
                }
            }
            "setsockopt" => self.setsockopt(c),
            "getsockopt" => {
                let name = c.args.get(2).map(|s| s.trim()).unwrap_or("");
                if name == "SO_ERROR" {
                    let v = c.args.get(3).map(|s| s.trim()).unwrap_or("");
                    let ok = match v {
                        "[0]" => !self.reset,
                        "[ECONNREFUSED]" | "[ECONNRESET]" => self.reset,
                        _ => return unsupported(format!("SO_ERROR {v}")),
                    };
                    if !ok {
                        return diverged(format!("SO_ERROR expected {v}"));
                    }
                    return Ok(());
                }
                unsupported(format!("getsockopt {name}"))
            }
            "ioctl" => {
                let req = c.args.get(1).map(|s| s.trim()).unwrap_or("");
                let v = c.args.get(2).map(|s| s.trim()).unwrap_or("");
                let n: Option<usize> = v
                    .strip_prefix('[')
                    .and_then(|x| x.strip_suffix(']'))
                    .and_then(|x| x.parse().ok());
                match (req, n) {
                    ("SIOCINQ" | "FIONREAD", Some(n)) => {
                        let avail = self.rx.len() - self.consumed;
                        if avail != n {
                            return diverged(format!(
                                "SIOCINQ expected {n}, the engine delivered {avail} unread"
                            ));
                        }
                        Ok(())
                    }
                    _ => unsupported(format!("ioctl {req}")),
                }
            }
            other => unsupported(format!("call {other}")),
        }
    }

    fn failed_write(&mut self, c: &Call) -> Step {
        let e = c.errno.as_deref().unwrap_or("");
        let before = self.errors.len();
        let n = 1;
        let data: Vec<u8> = (0..n).map(|i| our_octet(self.written + 1 + i)).collect();
        let h = self.host()?;
        h.command(send(octets(&data), false, true));
        self.collect(&Cause::Other)?;
        let refused = self.errors.len() > before;
        match e {
            "EPIPE" | "ECONNRESET" if refused => Ok(()),
            "EAGAIN" => unsupported("a write refused for lack of buffer"),
            "EFAULT" => unsupported("a write from a bad buffer address (no counterpart)"),
            _ if refused => Ok(()),
            _ => diverged(format!("write expected {e}, the engine took it")),
        }
    }

    fn read(&mut self, c: &Call, n: usize, fd: Option<i64>) -> Step {
        let avail = self.rx.len() - self.consumed;
        match (c.ret, c.errno.as_deref()) {
            (r, _) if r > 0 => {
                let r = r as usize;
                if avail == 0 && !fd.is_some_and(|f| self.fd_nonblocking(f)) {
                    self.pending.push(Pending::Read {
                        line: self.line,
                        want: r,
                        n,
                    });
                    return Ok(());
                }
                if avail.min(n) != r {
                    return diverged(format!(
                        "read of {n} expected {r}, the engine delivered {avail} unread"
                    ));
                }
                self.consumed += r;
                Ok(())
            }
            (0, _) => {
                if avail > 0 {
                    return diverged(format!(
                        "read expected end of stream, {avail} octets unread"
                    ));
                }
                if !self.eof {
                    if fd.is_some_and(|f| self.fd_nonblocking(f)) {
                        return diverged("read expected end of stream; no FIN was delivered");
                    }
                    self.pending.push(Pending::Eof { line: self.line });
                }
                Ok(())
            }
            (-1, Some("EAGAIN")) => {
                if avail > 0 || self.eof {
                    return diverged(format!(
                        "read expected EAGAIN, the engine delivered {avail} unread (end: {})",
                        self.eof
                    ));
                }
                Ok(())
            }
            (-1, Some("ECONNRESET")) => {
                if !self.reset {
                    return diverged("read expected ECONNRESET; no reset was reported");
                }
                Ok(())
            }
            (-1, e) => unsupported(format!("read result {e:?}")),
            _ => unsupported("read result"),
        }
    }

    fn close(&mut self, fd: Option<i64>) -> Step {
        let Some(h) = self.host.as_ref() else {
            return Ok(());
        };
        let state = h.tcp.state();
        if fd.is_some() && fd == self.listen_fd {
            self.listen_fd = None;
            if self.accepted {
                return Ok(());
            }
            return match state {
                State::Listen => self.command(close()),
                State::Closed => Ok(()),
                _ => unsupported("listener closed with a connection never accepted"),
            };
        }
        if self.unread() > 0 {
            return unsupported(
                "close with unread octets (Linux resets, RFC 1122 4.2.2.13 permits FIN or RST)",
            );
        }
        if self.linger_zero {
            return self.command(abort());
        }
        if state == State::Closed {
            return Ok(());
        }
        self.command(close())
    }

    fn unread(&self) -> usize {
        self.rx.len() - self.consumed
    }

    fn setsockopt(&mut self, c: &Call) -> Step {
        let name = c.args.get(2).map(|s| s.trim()).unwrap_or("");
        let v = c.args.get(3).map(|s| s.trim()).unwrap_or("");
        let int: Option<u64> = v
            .strip_prefix('[')
            .and_then(|x| x.strip_suffix(']'))
            .and_then(|x| x.parse().ok());
        match (name, int) {
            ("SO_REUSEADDR" | "SO_REUSEPORT", _) => Ok(()),
            ("SO_RCVBUF", Some(n)) => self.set_capacity(true, n),
            ("SO_SNDBUF", Some(n)) => self.set_capacity(false, n),
            // The settings come with a SEND of no octets, which CLOSED and
            // LISTEN refuse; the settings hold all the same.
            ("TCP_NODELAY", Some(n)) => self.command(set(Changes {
                nagle: Some(n == 0),
                ..Changes::kept()
            })),
            ("TCP_USER_TIMEOUT", Some(ms)) => {
                if ms == 0 {
                    return unsupported("TCP_USER_TIMEOUT 0 (back to Linux's default)");
                }
                self.command(set(Changes {
                    timeout_ms: Some(Some(ms)),
                    ..Changes::kept()
                }))
            }
            ("SO_KEEPALIVE", Some(n)) => {
                self.keep.0 = n != 0;
                self.keep_alive()
            }
            ("TCP_KEEPIDLE", Some(s)) => {
                self.keep.1 = s * 1000;
                self.keep_alive()
            }
            ("TCP_KEEPINTVL", Some(s)) => self.set_keep(Some(s * 1000), None),
            ("TCP_KEEPCNT", Some(n)) => self.set_keep(None, Some(n)),
            ("SO_LINGER", _) => {
                if v.contains("l_onoff=1") && v.contains("l_linger=0") {
                    self.linger_zero = true;
                    Ok(())
                } else {
                    unsupported(format!("SO_LINGER {v}"))
                }
            }
            _ => unsupported(format!("setsockopt {name}")),
        }
    }

    fn keep_alive(&mut self) -> Step {
        let (on, idle) = self.keep;
        self.command(set(Changes {
            keep_alive: Some(KeepAlive { on, idle_ms: idle }),
            ..Changes::kept()
        }))
    }

    /// TCP_KEEPINTVL and TCP_KEEPCNT: the time between unanswered
    /// keep-alives and how many make the connection dead, which the engine
    /// takes only when it is made (`Config`).
    fn set_keep(&mut self, interval: Option<u64>, limit: Option<u64>) -> Step {
        let fresh = self
            .host
            .as_ref()
            .is_some_and(|h| h.tcp.state() == State::Closed)
            && self.commands == 0;
        if !fresh {
            return unsupported("a keep-alive interval or count set after a call");
        }
        if let Some(i) = interval {
            self.config.config.keep_interval = i;
        }
        if let Some(n) = limit {
            self.config.config.keep_limit = n;
        }
        let now = self.now();
        let mut h = Host::new(self.config, ISS);
        h.now = now;
        self.host = Some(h);
        Ok(())
    }

    fn shell(&mut self, cmd: &str) -> Step {
        // One command per line; a trailing backslash continues it.
        let mut joined = String::new();
        for line in cmd.lines() {
            let line = line.trim();
            if let Some(head) = line.strip_suffix('\\') {
                joined.push_str(head);
                joined.push(' ');
                continue;
            }
            joined.push_str(line);
            let c = core::mem::take(&mut joined);
            let c = c.trim();
            if !c.is_empty() {
                self.shell_line(c)?;
            }
        }
        Ok(())
    }

    /// One `net.ipv4` setting, from `sysctl -q` or `set_sysctls.py`.
    fn sysctl(&mut self, k: &str, v: &str) -> Step {
        let v = v.trim().trim_matches('"');
        let on = v != "0";
        match k {
            "tcp_timestamps" => self.config.config.timestamps_enabled = on,
            "tcp_sack" => self.config.config.sack_enabled = on,
            "tcp_window_scaling" => self.config.config.scale_enabled = on,
            // 1 requests and accepts RFC 3168 ECN; 2 and 3 accept it on a
            // passive open (3 adds AccECN, which the engine does not have).
            "tcp_ecn" => self.config.config.ecn_enabled = v != "0",
            // Linux's rate limit on challenge and out-of-window ACKs;
            // 0 lifts it (RFC 5961 section 7 leaves the limit to us).
            "tcp_invalid_ratelimit" if v == "0" => self.config.config.challenge_limit = 1000,
            // Packetization, pacing, buffer autotuning, TFO keys and SYN
            // cookies: choices no RFC sentence fixes, or features the
            // scripts reach only through calls stopped elsewhere.
            "tcp_tso_win_divisor"
            | "tcp_min_tso_segs"
            | "tcp_pacing_ss_ratio"
            | "tcp_pacing_ca_ratio"
            | "tcp_rmem"
            | "tcp_wmem"
            | "tcp_fastopen"
            | "tcp_fastopen_key"
            | "tcp_syncookies" => {}
            // RFC 5681 is Reno's arithmetic.
            "tcp_congestion_control" if v == "reno" => {}
            _ => return unsupported(format!("sysctl {k}={v}")),
        }
        Ok(())
    }

    fn shell_line(&mut self, c: &str) -> Step {
        if c.ends_with("defaults.sh")
            || c.contains("sysctl_restore")
            || c.starts_with("nstat")
            || c.starts_with("ip tcp_metrics")
            // fq paces; the runner does not check timing. Other qdiscs
            // (a drop-all pfifo) change what reaches the wire and stop.
            || (c.starts_with("tc qdisc replace") && c.ends_with(" fq"))
            || c.starts_with("ethtool")
        {
            if c.starts_with("nstat") && c.contains("grep") {
                self.notes.push(format!(
                    "line {}: Linux counter check not run: {c}",
                    self.line
                ));
            }
            return Ok(());
        }
        let words: Vec<&str> = c.split_whitespace().collect();
        let settings: Option<&[&str]> = match words.as_slice() {
            ["sysctl", "-q", rest @ ..] => Some(rest),
            [tool, rest @ ..] if tool.ends_with("set_sysctls.py") => Some(rest),
            _ => None,
        };
        if let Some(settings) = settings {
            // `tcp_rmem="4096 540000 ..."` splits on its spaces; only its key
            // matters, and those keys are choices.
            for s in settings {
                let Some((k, v)) = s.split_once('=') else {
                    continue;
                };
                let k = k
                    .strip_prefix("net.ipv4.")
                    .or_else(|| k.strip_prefix("/proc/sys/net/ipv4/"))
                    .or_else(|| k.strip_prefix("net/ipv4/"));
                match k {
                    Some(k) => self.sysctl(k, v)?,
                    None => return unsupported(format!("setting {s}")),
                }
            }
            return Ok(());
        }
        unsupported(format!("shell command {c}"))
    }
}

struct Progress {
    cur: u32,
    fin: Option<u32>,
    /// The engine's flight and congestion window when it first had no
    /// more text to send for this expectation, if the window was full.
    limited: Option<(u64, u64)>,
    waited: bool,
}

impl Progress {
    fn new(p: &Packet, credit: Option<Credit>) -> Self {
        match credit {
            Some(c) if c.start == p.start => Progress {
                cur: c.end,
                fin: c.fin,
                limited: None,
                waited: false,
            },
            _ => Progress {
                cur: p.start,
                fin: None,
                limited: None,
                waited: false,
            },
        }
    }
}

fn want(p: &Packet) -> String {
    let mut s = format!("{} {}:{}({})", p.flags, p.start, p.end, p.len);
    if let Some(a) = p.ack {
        s.push_str(&format!(" ack {a}"));
    }
    s
}

impl Credit {
    #[allow(dead_code)]
    fn text(&self) -> String {
        format!("{}..{} fin {:?}", self.start, self.end, self.fin).to_string()
    }
}
