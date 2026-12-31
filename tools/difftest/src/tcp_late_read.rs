//! A TCP connection read only after it has ended.
//!
//! A Fictionet host sends `unread` to the subject, which does not read. Then
//! either both sides close in order, or the sender resets the connection, and
//! only then does the subject make four reads. Every octet was acknowledged,
//! so the first read gives them all (RFC 9293 3.6.1). What the later reads
//! give differs on purpose: Linux gives a reset once and then 0, Fictionet
//! the same end every time. Each is checked for its own behavior.

use std::net::IpAddr;
use std::time::{Duration, Instant};

use fictionet_core::Endpoint;
use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};
use fictionet_net::error::RecvError;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::time::Instant as Moment;
use fictionet_net::{Error, OwnedNet, TcpListener, TcpStream};

use crate::link::Direction;
use crate::monitor::Violation;
use crate::run::parse_report;
use crate::scenarios::SUBJECT_MAC;
use crate::suite::{Cell, Options, Pairing};
use crate::udp_close::{Port, TCP, network};
use crate::vm::Vm;

const DATA: &[u8] = b"unread";
const SENDER: [u8; 4] = [10, 0, 0, 74];

/// How the connection ends.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    /// The sender closes, then the subject: its last ACK deletes the
    /// subject's connection (LAST-ACK).
    BothClose,
    /// The sender resets it.
    Reset,
}

struct Case {
    name: &'static str,
    port: u16,
    end: End,
    ours: &'static str,
    linux: &'static str,
}

const CASES: [Case; 2] = [
    Case {
        name: "tcp-read-after-both-closed",
        port: 5120,
        end: End::BothClose,
        ours: "6,finished,finished,finished",
        linux: "6,0,0,0",
    },
    Case {
        name: "tcp-read-after-reset",
        port: 5121,
        end: End::Reset,
        ours: "6,reset,reset,reset",
        linux: "6,reset,0,0",
    },
];

/// When, in ms from its connection, the subject closes its side and when it
/// reads: the sender is done 400 ms after connecting.
const CLOSE_MS: i64 = 600;
const READ_MS: i64 = 1000;

/// The stack under test: it takes the connection, closes its side at
/// `CLOSE_MS` when the case says so, and reads at `READ_MS`.
trait Subject {
    /// Runs it for a millisecond: the frames it is sent, and those it sends.
    fn run(&mut self, frames: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, Error>;
    /// What its four reads gave.
    fn reads(&mut self) -> Result<String, String>;
}

/// Fictionet, on a simulated clock.
struct Ours {
    net: OwnedNet,
    port: Port,
    now_ms: i64,
    listener: TcpListener,
    stream: Option<(TcpStream, i64)>,
    closes: bool,
    reads: Vec<String>,
}

impl Ours {
    fn new(case: &Case) -> Result<Self, Error> {
        let (mut net, port, now_ms) = network(GUEST_MAC, IpAddr::from(GUEST_V4))?;
        let listener = net.listen(case.port, 1, TCP, TcpOptions::new())?;
        Ok(Self {
            net,
            port,
            now_ms,
            listener,
            stream: None,
            closes: case.end == End::BothClose,
            reads: Vec::new(),
        })
    }
}

impl Subject for Ours {
    fn run(&mut self, frames: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, Error> {
        self.port.rx.extend(frames);
        self.net
            .poll(Moment::from_millis(self.now_ms), &mut self.port);
        self.now_ms += 1;
        match &self.stream {
            None => {
                let taken = self.net.accept(&mut self.listener)?;
                self.stream = taken.map(|s| (s, self.now_ms));
            }
            Some((stream, since)) => {
                let mut tcp = self.net.tcp_mut(stream);
                let age = self.now_ms - since;
                if self.closes && age == CLOSE_MS {
                    tcp.shutdown()?;
                }
                if age == READ_MS {
                    for _ in 0..4 {
                        self.reads.push(match tcp.recv(&mut [0; 64]) {
                            Ok(n) => n.to_string(),
                            Err(RecvError::Finished) => "finished".into(),
                            Err(RecvError::Reset) => "reset".into(),
                            Err(e) => e.to_string(),
                        });
                    }
                }
            }
        }
        Ok(std::mem::take(&mut self.port.tx))
    }

    fn reads(&mut self) -> Result<String, String> {
        Ok(self.reads.join(","))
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
        let close = if case.end == End::BothClose {
            format!(" close_ms={CLOSE_MS}")
        } else {
            String::new()
        };
        let command = vm.command(&format!(
            "tcp late port={}{close} read_ms={READ_MS}",
            case.port
        ));
        let deadline = Instant::now() + Duration::from_secs(8);
        while !vm.ready(command) && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(5));
        }
        Self { vm, command }
    }
}

impl Subject for Linux<'_> {
    fn run(&mut self, frames: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, Error> {
        for frame in frames {
            self.vm.send_frame(&frame);
        }
        let end = Instant::now() + Duration::from_millis(1);
        let mut got = Vec::new();
        while let Some(left) = end.checked_duration_since(Instant::now()) {
            got.extend(self.vm.recv_frame(left));
        }
        Ok(got)
    }

    fn reads(&mut self) -> Result<String, String> {
        let deadline = Instant::now() + Duration::from_secs(8);
        while Instant::now() < deadline {
            if let Some(answer) = self.vm.done(self.command) {
                return Ok(parse_report(&answer).err);
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        Err("the guest did not answer".into())
    }
}

/// Runs `case` on `subject`: what its reads gave.
fn run(case: &Case, subject: &mut dyn Subject) -> Result<String, String> {
    let mut script = || -> Result<(), Error> {
        let (mut net, mut port, mut now_ms) = network(SUBJECT_MAC, IpAddr::from(SENDER))?;
        let to = Endpoint::from((IpAddr::from(GUEST_V4), case.port));
        let mut stream = Some(net.connect(to, LocalPort::Any, TCP, TcpOptions::new())?);
        for ms in 0..READ_MS + 200 {
            net.poll(Moment::from_millis(now_ms), &mut port);
            now_ms += 1;
            let frames = subject.run(std::mem::take(&mut port.tx))?;
            port.rx.extend(frames);
            if ms == 200
                && let Some(s) = &stream
            {
                net.tcp_mut(s).send(DATA)?;
            }
            if ms == 400
                && let Some(s) = stream.take()
            {
                match case.end {
                    End::BothClose => net.close(s)?,
                    End::Reset => net.abort(s)?,
                }
            }
        }
        Ok(())
    };
    script().map_err(|e| e.to_string())?;
    subject.reads()
}

fn cell(case: &Case, pairing: Pairing, got: Result<String, String>, expected: &str) -> Cell {
    let mut problems = Vec::new();
    let mut notes = Vec::new();
    match got {
        Ok(reads) if reads == expected => notes.push(Violation::new(
            "read-after-end",
            Direction::Out,
            0,
            format!("the four reads gave {reads}"),
        )),
        Ok(reads) => problems.push(format!("the four reads gave {reads}, not {expected}")),
        Err(e) => problems.push(e),
    }
    Cell {
        scenario: case.name.into(),
        pairing,
        problems,
        violations: notes,
        peer_violations: Vec::new(),
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: 0,
        trace: Vec::new(),
        states: String::new(),
    }
}

fn wanted(options: &Options) -> impl Iterator<Item = &'static Case> {
    CASES.iter().filter(|c| {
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
            let got = Ours::new(case)
                .map_err(|e| e.to_string())
                .and_then(|mut ours| run(case, &mut ours));
            cell(case, Pairing::OursOurs, got, case.ours)
        })
        .collect()
}

/// Linux's runs, in the guest `vm`.
pub fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    wanted(options)
        .map(|case| {
            let got = run(case, &mut Linux::new(case, vm));
            cell(case, Pairing::Linux, got, case.linux)
        })
        .collect()
}
