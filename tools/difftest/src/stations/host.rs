//! The host in the middle: a stack of this process, or Linux in the guest.

use std::net::{IpAddr, SocketAddr};
use std::time::{Duration, Instant};

use super::Program;
use super::frames;
use super::plan::{HOST_V6, OPEN, Plan, TESTED_US, What};
use crate::link::Direction;
use crate::monitor::Event;
use crate::stack::{Stack, TcpOptions};
use crate::vm::Vm;

/// The port of the program's IPv4 socket, and the one after it of its IPv6
/// one.
const PROGRAM: u16 = 7000;
/// The port that its datagrams go to.
pub(super) const TO: u16 = 9;

/// What the datagram of item `at` says.
pub(super) fn words(at: usize) -> Vec<u8> {
    format!("item {at}").into_bytes()
}

/// A host on the link, and its clock in microseconds.
pub trait Host {
    /// The time.
    fn now(&self) -> i64;
    /// How late the time of a frame may be.
    fn late_us(&self) -> i64;
    /// Goes on until the host sends something or it is `until`. Gives what it
    /// sent.
    fn run(&mut self, until: i64, events: &mut Vec<Event>) -> Vec<Vec<u8>>;
    /// A frame comes to it.
    fn hear(&mut self, frame: Vec<u8>, events: &mut Vec<Event>);
    /// Its program sends the datagram of item `at` to `to`.
    fn say(&mut self, at: usize, to: IpAddr);
    /// What its program says, at the end.
    fn program(&mut self) -> Program;
}

const fn event(time_us: i64, direction: Direction, frame: Vec<u8>) -> Event {
    Event {
        time_us,
        direction,
        sent: true,
        frame,
        dropped: false,
    }
}

/// A stack of this process.
pub struct InProcess {
    stack: Box<dyn Stack>,
    now: i64,
    busy_us: i64,
    /// Something came since it ran: the next turn is now.
    is_due: bool,
    sockets: [usize; 2],
    program: Program,
}

impl InProcess {
    /// `stack`, which runs only at multiples of `busy_us`, if that is not 0.
    #[must_use]
    pub fn new(mut stack: Box<dyn Stack>, busy_us: i64) -> Self {
        let listener = stack.tcp_socket(&TcpOptions::default());
        let _ = stack.tcp_listen(listener, OPEN);
        let sockets = [PROGRAM, PROGRAM + 1].map(|port| stack.udp_socket(port));
        Self {
            stack,
            now: 0,
            busy_us,
            is_due: true,
            sockets,
            program: Program::default(),
        }
    }

    /// The next time from `at` on when it runs.
    const fn runs(&self, at: i64) -> i64 {
        if self.busy_us == 0 {
            return at;
        }
        (at + self.busy_us - 1) / self.busy_us * self.busy_us
    }
}

impl Host for InProcess {
    fn now(&self) -> i64 {
        self.now
    }

    fn late_us(&self) -> i64 {
        0
    }

    fn run(&mut self, until: i64, events: &mut Vec<Event>) -> Vec<Vec<u8>> {
        loop {
            let wants = if self.is_due {
                self.now
            } else {
                self.stack.poll_at(self.now).unwrap_or(until)
            };
            let at = self.runs(wants.max(self.now));
            if at > until {
                self.now = until;
                return Vec::new();
            }
            self.now = at;
            self.is_due = false;
            let mut sent = Vec::new();
            self.stack.poll(at, &mut sent);
            if let Some(n) = self.stack.udp_errors(self.sockets[1]) {
                *self.program.told.get_or_insert(0) += n;
            }
            if !sent.is_empty() {
                for frame in &sent {
                    events.push(event(at, Direction::Out, frame.clone()));
                }
                return sent;
            }
            if at == until {
                return Vec::new();
            }
            self.now = at + 1;
        }
    }

    fn hear(&mut self, frame: Vec<u8>, events: &mut Vec<Event>) {
        events.push(event(self.now, Direction::In, frame.clone()));
        self.stack.receive(frame);
        self.is_due = true;
    }

    fn say(&mut self, at: usize, to: IpAddr) {
        let socket = self.sockets[usize::from(to.is_ipv6())];
        let to = SocketAddr::new(to, TO);
        self.is_due = true;
        if self.stack.udp_send(socket, &words(at), to).is_ok() {
            self.program.taken.push(at);
        }
    }

    fn program(&mut self) -> Program {
        std::mem::take(&mut self.program)
    }
}

/// Linux in a guest of its own. Its clock is the real one.
pub struct InGuest {
    vm: Vm,
    start: Instant,
    /// The commands of the program's two sockets.
    programs: Vec<u64>,
}

impl InGuest {
    /// Gives the guest of `vm` its address, and a program for `plan`.
    ///
    /// # Errors
    ///
    /// What the guest refuses.
    pub fn new(mut vm: Vm, plan: &Plan) -> Result<Self, String> {
        let limit = Duration::from_secs(5);
        let listen = vm.command(&format!("tcp listen v6=1 port={OPEN} timeout_ms=600000"));
        let since = Instant::now();
        while !vm.ready(listen) {
            if since.elapsed() > limit {
                return Err("the guest does not listen".into());
            }
        }
        vm.flush_frames();
        let start = Instant::now();
        let mut programs = Vec::new();
        for v6 in [false, true] {
            let says: Vec<String> = (plan.items.iter().enumerate())
                .filter_map(|(at, item)| match item.what {
                    What::Say(to) => Some((at, item.at, plan.stations[to].address)),
                    _ => None,
                })
                .filter(|(.., to)| to.is_ipv6() == v6)
                .map(|(at, when, to)| format!("{}@{at}@{to}", when / 1000))
                .collect();
            if says.is_empty() {
                continue;
            }
            let from = frames::host(frames::station(v6, 0));
            programs.push(vm.command(&format!(
                "udp program from={from} bind_ms={} port={} to_port={TO} says={} end_ms={}",
                TESTED_US / 1000 - 100,
                PROGRAM + u16::from(v6),
                says.join(","),
                plan.end() / 1000 - 500,
            )));
        }
        vm.command(&format!("address dev=eth0 ip={HOST_V6} prefix=64 test=1"));
        Ok(Self {
            vm,
            start,
            programs,
        })
    }
}

impl Host for InGuest {
    fn now(&self) -> i64 {
        self.start.elapsed().as_micros() as i64
    }

    fn late_us(&self) -> i64 {
        500_000
    }

    fn run(&mut self, until: i64, events: &mut Vec<Event>) -> Vec<Vec<u8>> {
        let wait = Duration::from_micros((until - self.now()).max(1) as u64);
        let Some(frame) = self.vm.recv_frame(wait) else {
            return Vec::new();
        };
        events.push(event(self.now(), Direction::Out, frame.clone()));
        vec![frame]
    }

    fn hear(&mut self, frame: Vec<u8>, events: &mut Vec<Event>) {
        events.push(event(self.now(), Direction::In, frame.clone()));
        self.vm.send_frame(&frame);
    }

    /// The program in the guest has its own clock.
    fn say(&mut self, _: usize, _: IpAddr) {}

    fn program(&mut self) -> Program {
        let mut all = Program {
            told: Some(0),
            ..Program::default()
        };
        for id in std::mem::take(&mut self.programs) {
            let since = Instant::now();
            let answer = loop {
                let answer = self.vm.done(id);
                if answer.is_some() || since.elapsed() > Duration::from_secs(3) {
                    break answer.unwrap_or_default();
                }
                std::thread::sleep(Duration::from_millis(5));
            };
            for word in answer.split_whitespace() {
                match word.split_once('=') {
                    Some(("taken", items)) => {
                        let items = items.split(',').filter_map(|at| at.parse::<usize>().ok());
                        all.taken.extend(items);
                    }
                    Some(("told6", n)) => {
                        *all.told.get_or_insert(0) += n.parse::<u64>().unwrap_or(0);
                    }
                    _ => {}
                }
            }
        }
        all
    }
}
