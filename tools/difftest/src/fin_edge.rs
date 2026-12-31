//! A FIN at the edge of a full receive window.
//!
//! The harness fills the window of a program that does not read yet and ends
//! its stream there, with the FIN in the last place of the window, one past it
//! or two past it. RFC 9293 3.10.7.4 has the FIN in the window taken. Of one
//! outside it says "One could tailor actual segments to fit this assumption by
//! trimming off any portions that lie outside the window (including SYN and
//! FIN)", so a receiver may take the FIN that comes right after the text it
//! took, or leave it, and it may take or leave an octet past the window. The
//! note of each row says what it did. What it must do is take the FIN in the
//! window, answer one it leaves with an ACK ("If an incoming segment is not
//! acceptable, an acknowledgment should be sent in reply"), and give the
//! program every octet before it says the end.
//!
//! The window means the furthest edge the receiver offered: a window that
//! shrinks later takes nothing back of what it offered.
//!
//! What is not acknowledged the harness sends again one second later, then
//! two, then four (RFC 6298 2.1 and 5.5). The program reads two seconds after
//! it opened, to the end, and every octet must be there.

use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4, fill, mismatch};

use crate::link::Direction;
use crate::monitor::Violation;
use crate::probe::{HARNESS_IP, LinuxTarget, Role, SimTarget, Target, cell};
use crate::run::parse_report;
use crate::scenarios::{SUBJECT_MAC, peer_host};
use crate::stack::{Received, Stack, TcpOptions};
use crate::suite::{Cell, Options, Pairing};
use crate::vm::Vm;
use crate::wire::{self, Segment, Tcp, flag};

/// How the stream ends.
struct Case {
    name: &'static str,
    /// Where the FIN lies from the first place past the window: -1 is the
    /// last place in it.
    fin: i32,
    /// Whether the FIN goes in a segment of its own, after the text was
    /// acknowledged.
    alone: bool,
}

const CASES: [Case; 4] = [
    Case {
        name: "fin-last-in-window",
        fin: -1,
        alone: false,
    },
    Case {
        name: "fin-one-past-window",
        fin: 0,
        alone: false,
    },
    Case {
        name: "fin-alone-past-full-window",
        fin: 0,
        alone: true,
    },
    Case {
        name: "fin-two-past-window",
        fin: 1,
        alone: false,
    },
];

const ISN: u32 = 1_000_000;
/// The sequence number of its first octet.
const START: u32 = ISN + 1;
/// The stream the program checks.
const SEED: u64 = 9;
/// When the program reads, from its connection.
const HOLD_MS: u64 = 2000;
/// How long it waits for the answer to the FIN: an ACK may be delayed by less
/// than half a second (RFC 9293 3.8.6.3).
const ANSWER_MS: u64 = 500;
/// How often the harness looks at what came.
const STEP_MS: u64 = 10;

/// A stack and the program on it.
trait Host {
    fn target(&mut self) -> &mut dyn Target;
    /// What the program was told, once its stream has ended: octets read, the
    /// first wrong one, how it ended.
    fn told(&mut self, open_ms: u64) -> Option<(u64, Option<u64>, String)>;
}

struct SimHost {
    target: SimTarget,
    read: u64,
    bad: Option<u64>,
}

impl Host for SimHost {
    fn target(&mut self) -> &mut dyn Target {
        &mut self.target
    }

    fn told(&mut self, open_ms: u64) -> Option<(u64, Option<u64>, String)> {
        if open_ms < HOLD_MS {
            return None;
        }
        let mut buffer = [0; 4096];
        loop {
            let end = match self.target.read(&mut buffer) {
                Received::Data(n) => {
                    let at = mismatch(SEED, self.read, &buffer[..n]);
                    self.bad = self.bad.or_else(|| at.map(|at| self.read + at as u64));
                    self.read += n as u64;
                    continue;
                }
                Received::Nothing => return None,
                Received::Finished => "none",
                Received::Invalid => "error",
            };
            return Some((self.read, self.bad, end.into()));
        }
    }
}

struct LinuxHost<'a> {
    target: LinuxTarget<'a>,
    command: u64,
}

impl Host for LinuxHost<'_> {
    fn target(&mut self) -> &mut dyn Target {
        &mut self.target
    }

    fn told(&mut self, _: u64) -> Option<(u64, Option<u64>, String)> {
        let report = parse_report(&self.target.done(self.command)?);
        Some((report.rx, report.bad, report.err))
    }
}

/// The harness: a peer whose stream is `SEED`'s.
struct Peer<'a> {
    host: &'a mut dyn Host,
    ports: (u16, u16),
    /// Its next acknowledgment, and what the stack acknowledged.
    ack: u32,
    acked: u32,
    /// The window of the last segment, and the furthest edge offered.
    window: u16,
    edge: u32,
    /// How many ACKs came.
    acks: u32,
    /// Time since the connection opened.
    open_ms: u64,
}

impl Peer<'_> {
    /// Sends the octets from `from` up to `to`, with `flags`.
    fn send(&mut self, from: u32, to: u32, flags: u8, options: Vec<u8>) {
        let mut payload = vec![0; (to - from) as usize];
        fill(SEED, u64::from(from.saturating_sub(START)), &mut payload);
        let segment = Segment {
            sport: self.ports.1,
            dport: self.ports.0,
            seq: from,
            ack: self.ack,
            flags,
            window: 65535,
            options,
            payload,
            bad_checksum: false,
        };
        let frame = wire::build_tcp4((SUBJECT_MAC, GUEST_MAC), HARNESS_IP, GUEST_V4, &segment);
        self.host.target().send(frame);
    }

    /// Takes what the stack sends in one step.
    fn step(&mut self) -> Vec<Tcp> {
        let got = self.host.target().collect(self.ports.1, STEP_MS);
        self.open_ms += STEP_MS;
        for t in got.iter().filter(|t| t.has(flag::ACK)) {
            (self.acked, self.window) = (t.ack, t.window);
            self.acks += 1;
            let edge = t.ack.wrapping_add(u32::from(t.window));
            if (edge.wrapping_sub(self.edge) as i32) > 0 {
                self.edge = edge;
            }
        }
        got
    }

    /// Waits until the stack has acknowledged up to `seq`.
    fn acknowledged(&mut self, seq: u32) -> Result<(), String> {
        for _ in 0..60 {
            self.step();
            if self.acked == seq {
                return Ok(());
            }
        }
        let at = seq - START;
        Err(format!("the first {at} octets were not acknowledged"))
    }
}

/// What came of the FIN.
struct Seen {
    /// The octets before the FIN.
    octets: u32,
    /// The octets the window held, and those left before the last segment.
    window: (u32, u32),
    /// Its answer within [`ANSWER_MS`]: octets acknowledged, the FIN counting as
    /// one, and the window offered.
    answer: (u32, u16),
    /// Whether any ACK came by then.
    is_answered: bool,
    /// How often the FIN went, and how long after the first one it was
    /// acknowledged.
    sends: u32,
    fin_ms: Option<u64>,
    /// What the program was told, and when, from the first FIN.
    told: (u64, Option<u64>, String),
    told_ms: u64,
}

impl Seen {
    const fn is_taken(&self) -> bool {
        self.answer.0 == self.octets + 1
    }

    /// The row's note, or what the stack did wrong.
    fn judged(&self, case: &Case) -> Result<String, String> {
        let taken = if self.is_taken() {
            "taken"
        } else {
            "not taken"
        };
        let acknowledged = self
            .fin_ms
            .map_or_else(|| "never".into(), |ms| format!("after {ms} ms"));
        let said = format!(
            "a window of {} octets with {} left, the FIN after {} octets: {taken}, ACK {}, window {}; the FIN went {} times and was acknowledged {acknowledged}; the program read {} octets and was told the end {:?} after {} ms",
            self.window.0,
            self.window.1,
            self.octets,
            self.answer.0,
            self.answer.1,
            self.sends,
            self.told.0,
            self.told.2,
            self.told_ms,
        );
        if self.told != (u64::from(self.octets), None, "none".into()) {
            let bad = self.told.1;
            return Err(format!(
                "the program was not told what was sent (first wrong octet {bad:?}): {said}"
            ));
        }
        if case.fin < 0 && !self.is_taken() {
            return Err(format!("RFC 9293 3.10.7.4, table 6: {said}"));
        }
        if !self.is_answered {
            return Err(format!("no ACK came in answer to the FIN: {said}"));
        }
        Ok(said)
    }
}

impl Peer<'_> {
    /// Opens the connection.
    fn open(&mut self) -> Result<(), String> {
        self.send(ISN, ISN, flag::SYN, vec![2, 4, 0x05, 0xb4]);
        let isn = (0..60)
            .find_map(|_| self.step().iter().find(|t| t.has(flag::SYN)).map(|t| t.seq))
            .ok_or("no SYN,ACK")?;
        self.ack = isn.wrapping_add(1);
        self.send(START, START, flag::ACK, Vec::new());
        self.open_ms = 0;
        self.step();
        Ok(())
    }

    /// Runs `case` on the open connection.
    fn run(&mut self, case: &Case) -> Result<Seen, String> {
        let mut next = START;
        // The window may grow while the text comes.
        while self.edge - next > 1000 {
            while self.edge - next > 1000 {
                self.send(next, next + 1000, flag::ACK, Vec::new());
                next += 1000;
            }
            self.acknowledged(next)?;
        }
        while case.alone && self.edge != next {
            self.send(next, self.edge, flag::ACK | flag::PSH, Vec::new());
            next = self.edge;
            self.acknowledged(next)?;
        }
        let fin = self.edge.wrapping_add_signed(case.fin);
        let window = (self.edge - START, self.edge - next);
        let acks = self.acks;
        self.send(next, fin, flag::ACK | flag::FIN, Vec::new());
        let sent_ms = self.open_ms;
        let mut fin_ms = None;
        for _ in 0..ANSWER_MS / STEP_MS {
            self.step();
            if fin_ms.is_none() && self.acked == fin + 1 {
                fin_ms = Some(self.open_ms - sent_ms);
            }
        }
        let answer = (self.acked - START, self.window);
        let is_answered = self.acks > acks;
        let (mut sends, mut wait_ms, mut again_ms) = (1, 1000, sent_ms + 1000);
        loop {
            if let Some(told) = self.host.told(self.open_ms) {
                return Ok(Seen {
                    octets: fin - START,
                    window,
                    answer,
                    is_answered,
                    sends,
                    fin_ms,
                    told,
                    told_ms: self.open_ms - sent_ms,
                });
            }
            if self.open_ms > sent_ms + 12_000 {
                let at = self.acked - START;
                return Err(format!(
                    "12 s after the first of {sends} FINs the program was not told of the end, and the ACK is {at}"
                ));
            }
            if fin_ms.is_none() && self.open_ms >= again_ms {
                self.send(self.acked, fin, flag::ACK | flag::FIN, Vec::new());
                sends += 1;
                wait_ms *= 2;
                again_ms += wait_ms;
            }
            self.step();
            if fin_ms.is_none() && self.acked == fin + 1 {
                fin_ms = Some(self.open_ms - sent_ms);
            }
        }
    }
}

/// Runs `case` on `host`: what it did, or what it did wrong.
fn run(case: &Case, host: &mut dyn Host, ports: (u16, u16)) -> Result<String, String> {
    let mut peer = Peer {
        host,
        ports,
        ack: 0,
        acked: ISN,
        window: 0,
        edge: ISN,
        acks: 0,
        open_ms: 0,
    };
    peer.open()?;
    peer.run(case)?.judged(case)
}

fn row(
    case: &Case,
    pairing: Pairing,
    got: Result<String, String>,
    host: &mut dyn Host,
    options: &Options,
) -> Cell {
    let events = host.target().take_events();
    let problems = got.as_ref().err().cloned().into_iter().collect();
    let mut cell = cell(case.name, pairing, Vec::new(), problems, events, options);
    cell.violations = got
        .into_iter()
        .map(|said| Violation::new("measured", Direction::Out, 0, said))
        .collect();
    cell
}

fn wanted(options: &Options) -> impl Iterator<Item = (u16, &'static Case)> {
    (0..).zip(&CASES).filter(|(_, c)| {
        options
            .only
            .as_ref()
            .is_none_or(|o| c.name.contains(o.as_str()))
    })
}

/// The cases on a stack in this process.
pub fn run_sim(pairing: Pairing, options: &Options) -> Vec<Cell> {
    wanted(options)
        .map(|(index, case)| {
            let ports = (24_000 + index, 44_000 + index);
            let mut config = peer_host(options.seed + 700 + u64::from(index));
            config.tcp = TcpOptions {
                rx_bytes: 4096,
                ..TcpOptions::default()
            };
            let stack: Box<dyn Stack> = pairing.subject().make(&config, &options.turns);
            let mut host = SimHost {
                target: SimTarget::new(stack, Role::ListenHold, ports.0, ports.1),
                read: 0,
                bad: None,
            };
            let got = run(case, &mut host, ports);
            row(case, pairing, got, &mut host, options)
        })
        .collect()
}

/// The cases on Linux in the guest `vm`.
pub fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    let mut cells = Vec::new();
    for (index, case) in wanted(options) {
        let ports = (24_100 + index, 44_100 + index);
        vm.flush_frames();
        let command = vm.command(&format!(
            "tcp listen port={} v6=1 mode=hold hold_ms={HOLD_MS} rcvbuf=4096 seed={SEED} timeout_ms=15000",
            ports.0
        ));
        let start = Instant::now();
        while !vm.ready(command) && start.elapsed() < Duration::from_secs(3) {
            std::thread::sleep(Duration::from_millis(1));
        }
        let mut host = LinuxHost {
            target: LinuxTarget::new(vm),
            command,
        };
        let got = run(case, &mut host, ports);
        cells.push(row(case, Pairing::Linux, got, &mut host, options));
    }
    cells
}
