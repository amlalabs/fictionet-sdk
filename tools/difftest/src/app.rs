//! A TCP application run on an in-process stack, doing what the guest's
//! `tcp listen` and `tcp connect` modes do on Linux (see `guest/src/tcp.rs`),
//! so a scenario reads the same with either peer.

use std::net::SocketAddr;

use fictionet_difftest_guest::{fill, mismatch};

use crate::stack::{Received, Stack, TcpOptions, TcpState};

/// What a stack answers when no address of the host can be the source.
pub const NO_SOURCE: &str = "Unaddressable";

/// What the application does once connected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Read to the end, checking the stream.
    Sink,
    /// Send this many octets, close, then read to the end.
    Source(u64),
    /// Send this many octets (stream `seed ^ 1`) while reading (`seed`).
    Duplex(u64),
    /// Send back what is read; close after the peer's FIN.
    Echo,
    /// ABORT at once.
    Rst,
    /// Wait this long before reading (a zero window), then sink.
    Hold(u64),
    /// CLOSE at once, then sink.
    Shut,
    /// Wait this long, sending nothing, then CLOSE and sink.
    Idle(u64),
    /// Send this many octets in writes of at most the second number of
    /// octets, one write each time the application runs, then close and
    /// read to the end (many small writes: Nagle and the sender's SWS
    /// avoidance at work).
    Trickle(u64, u64),
}

/// How the application opens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// Passive OPEN on this port.
    Listen(u16),
    /// Active OPEN toward this endpoint from this local port.
    Connect(SocketAddr, u16),
}

/// An application, as a scenario gives it.
#[derive(Debug, Clone, Copy)]
pub struct Spec {
    /// How it opens.
    pub role: Role,
    /// What it does.
    pub mode: Mode,
    /// The stream it checks (it sends `seed ^ 1` in duplex, `seed` in source).
    pub seed: u64,
    /// The socket's settings.
    pub tcp: TcpOptions,
    /// ABORT instead of CLOSE at the end.
    pub close_rst: bool,
}

/// What the application saw, as the guest reports it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    /// Octets read.
    pub rx: u64,
    /// Octets the stack took to send.
    pub tx: u64,
    /// The first octet read that was not the stream's.
    pub bad: Option<u64>,
    /// How it ended: `none`, `reset` (closed with no FIN), `timeout`.
    pub err: String,
}

/// An octet the stack handed to an application that was not the stream's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WrongOctet {
    /// Its place in the stream, from 0.
    pub offset: u64,
    /// What was handed on.
    pub octet: u8,
    /// When.
    pub time_us: i64,
}

/// The next octets of a stream, kept from one write to the next.
///
/// An application writes whenever it runs, and a full send buffer takes
/// little or nothing of it: the octets not taken are offered again, not made
/// again.
#[derive(Debug, Clone, Default)]
pub struct Ahead {
    seed: u64,
    at: u64,
    octets: Vec<u8>,
}

impl Ahead {
    /// The `len` octets from `at` on of the stream with `seed`.
    pub fn octets(&mut self, seed: u64, at: u64, len: usize) -> &[u8] {
        let gone = at
            .checked_sub(self.at)
            .filter(|gone| seed == self.seed && *gone <= self.octets.len() as u64);
        match gone {
            Some(gone) => drop(self.octets.drain(..gone as usize)),
            None => self.octets.clear(),
        }
        (self.seed, self.at) = (seed, at);
        let have = self.octets.len();
        if have < len {
            self.octets.resize(len, 0);
            fill(seed, at + have as u64, &mut self.octets[have..]);
        }
        &self.octets[..len]
    }
}

/// An application running.
pub struct App {
    spec: Spec,
    socket: usize,
    started_us: Option<i64>,
    connected_us: Option<i64>,
    rx: u64,
    tx: u64,
    now_us: i64,
    bad: Option<WrongOctet>,
    echo_pending: Vec<u8>,
    ahead: Ahead,
    buffer: Vec<u8>,
    finished: bool,
    closed: bool,
    report: Option<Report>,
    /// The error the stack gave the OPEN call, if any.
    pub open_error: Option<String>,
}

impl App {
    /// Makes the socket and opens it.
    pub fn start(stack: &mut dyn Stack, spec: Spec) -> Self {
        let socket = stack.tcp_socket(&spec.tcp);
        let mut app = Self {
            spec,
            socket,
            started_us: None,
            connected_us: None,
            rx: 0,
            tx: 0,
            now_us: 0,
            bad: None,
            echo_pending: Vec::new(),
            ahead: Ahead::default(),
            buffer: vec![0; 16_384],
            finished: false,
            closed: false,
            report: None,
            open_error: None,
        };
        app.open(stack);
        app
    }

    fn open(&mut self, stack: &mut dyn Stack) {
        self.open_error = match self.spec.role {
            Role::Listen(port) => stack.tcp_listen(self.socket, port),
            Role::Connect(remote, local) => stack.tcp_connect(self.socket, remote, local),
        }
        .err();
    }

    /// Whether the stack refused an IPv6 dial for want of a source address:
    /// an address is none until its duplicate test is over (RFC 4862 5.4;
    /// `connect` on Linux gives `EADDRNOTAVAIL`). IPv4 has no such test.
    #[must_use]
    pub fn lacks_source(&self) -> bool {
        matches!(self.spec.role, Role::Connect(remote, _) if remote.is_ipv6())
            && self.open_error.as_deref() == Some(NO_SOURCE)
    }

    /// Opens again after a refusal for want of a source address. A stack
    /// that never has one leaves the refusal as the OPEN's result.
    pub fn open_again(&mut self, stack: &mut dyn Stack) {
        if self.lacks_source() {
            self.open(stack);
        }
    }

    /// The socket, in its stack.
    #[must_use]
    pub const fn socket(&self) -> usize {
        self.socket
    }

    /// Octets read and sent so far.
    #[must_use]
    pub const fn progress(&self) -> (u64, u64) {
        (self.rx, self.tx)
    }

    /// The first wrong octet read so far, if any.
    #[must_use]
    pub const fn wrong_octet(&self) -> Option<WrongOctet> {
        self.bad
    }

    /// The report, once done.
    #[must_use]
    pub const fn report(&self) -> Option<&Report> {
        self.report.as_ref()
    }

    const fn sending_seed(&self) -> u64 {
        match self.spec.mode {
            Mode::Duplex(_) => self.spec.seed ^ 1,
            _ => self.spec.seed,
        }
    }

    fn read(&mut self, stack: &mut dyn Stack) {
        loop {
            match stack.tcp_recv(self.socket, &mut self.buffer) {
                Received::Data(n) => {
                    if self.bad.is_none()
                        && let Some(at) = mismatch(self.spec.seed, self.rx, &self.buffer[..n])
                    {
                        self.bad = Some(WrongOctet {
                            offset: self.rx + at as u64,
                            octet: self.buffer[at],
                            time_us: self.now_us,
                        });
                    }
                    if self.spec.mode == Mode::Echo {
                        self.echo_pending.extend_from_slice(&self.buffer[..n]);
                    }
                    self.rx += n as u64;
                }
                Received::Finished => {
                    self.finished = true;
                    return;
                }
                Received::Nothing | Received::Invalid => return,
            }
        }
    }

    fn send(&mut self, stack: &mut dyn Stack, total: u64) {
        let seed = self.sending_seed();
        while self.tx < total {
            let n = (total - self.tx).min(16_384) as usize;
            let taken = stack.tcp_send(self.socket, self.ahead.octets(seed, self.tx, n));
            if taken == 0 {
                return;
            }
            self.tx += taken as u64;
        }
    }

    fn trickle(&mut self, stack: &mut dyn Stack, total: u64, write: u64) {
        let seed = self.sending_seed();
        let n = (total - self.tx).min(write).min(16_384) as usize;
        self.tx += stack.tcp_send(self.socket, self.ahead.octets(seed, self.tx, n)) as u64;
    }

    fn echo(&mut self, stack: &mut dyn Stack) {
        if self.echo_pending.is_empty() {
            return;
        }
        let taken = stack.tcp_send(self.socket, &self.echo_pending);
        self.echo_pending.drain(..taken);
        self.tx += taken as u64;
    }

    fn close(&mut self, stack: &mut dyn Stack) {
        if !self.closed {
            self.closed = true;
            if self.spec.close_rst {
                stack.tcp_abort(self.socket);
            } else {
                stack.tcp_close(self.socket);
            }
        }
    }

    fn finish(&mut self, err: &str) {
        if self.report.is_none() {
            self.report = Some(Report {
                rx: self.rx,
                tx: self.tx,
                bad: self.bad.map(|b| b.offset),
                err: err.to_owned(),
            });
        }
    }

    /// Runs the application after a poll at `now_us`.
    pub fn step(&mut self, stack: &mut dyn Stack, now_us: i64) {
        if self.report.is_some() {
            return;
        }
        self.now_us = now_us;
        self.started_us.get_or_insert(now_us);
        let state = stack.tcp_state(self.socket);
        let opened = !matches!(
            state,
            TcpState::Closed | TcpState::Listen | TcpState::SynSent | TcpState::SynReceived
        );
        if opened && self.connected_us.is_none() {
            self.connected_us = Some(now_us);
        }
        let Some(connected) = self.connected_us else {
            if state == TcpState::Closed && self.open_error.is_none() && self.saw_open(stack) {
                self.finish("refused");
            }
            return;
        };
        self.run_mode(stack, now_us - connected);
        if self.report.is_none() && stack.tcp_state(self.socket) == TcpState::Closed {
            let err = if self.finished { "none" } else { "reset" };
            self.finish(err);
        }
    }

    fn saw_open(&self, stack: &dyn Stack) -> bool {
        // A connect that went from SYN-SENT back to CLOSED was refused or
        // timed out; a listener never goes to CLOSED by itself.
        matches!(self.spec.role, Role::Connect(..))
            && stack.tcp_state(self.socket) == TcpState::Closed
    }

    fn run_mode(&mut self, stack: &mut dyn Stack, since_us: i64) {
        match self.spec.mode {
            // ABORT once the peer has surely taken the connection (its
            // final handshake ACK may still be on the way at ESTABLISHED).
            Mode::Rst if since_us < 100_000 => {}
            Mode::Rst => {
                stack.tcp_abort(self.socket);
                self.finish("none");
            }
            Mode::Hold(ms) | Mode::Idle(ms) if since_us < (ms as i64) * 1000 => {}
            Mode::Sink | Mode::Hold(_) => self.sink(stack),
            Mode::Shut | Mode::Idle(_) => {
                self.close(stack);
                self.sink(stack);
            }
            Mode::Source(total) | Mode::Duplex(total) => {
                self.send(stack, total);
                if self.tx == total {
                    self.close(stack);
                }
                self.read(stack);
                if self.finished && self.tx == total {
                    self.finish("none");
                }
            }
            Mode::Trickle(total, write) => {
                if self.tx < total {
                    self.trickle(stack, total, write);
                }
                if self.tx == total {
                    self.close(stack);
                }
                self.read(stack);
                if self.finished && self.tx == total {
                    self.finish("none");
                }
            }
            Mode::Echo => {
                self.read(stack);
                self.echo(stack);
                if self.finished && self.echo_pending.is_empty() {
                    self.close(stack);
                    self.finish("none");
                }
            }
        }
    }

    fn sink(&mut self, stack: &mut dyn Stack) {
        self.read(stack);
        if self.finished {
            self.close(stack);
            self.finish("none");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Ahead;
    use fictionet_difftest_guest::mismatch;

    #[test]
    fn the_octets_kept_ahead_are_the_streams_after_any_write() {
        let mut ahead = Ahead::default();
        // Taken whole, in part, not at all; the stream gone back (a
        // connection that returned to LISTEN); another stream.
        for (seed, at, len) in [
            (3, 0, 100),
            (3, 100, 64),
            (3, 107, 200),
            (3, 107, 200),
            (3, 307, 5),
            (3, 20, 50),
            (3, 900, 9),
            (4, 900, 9),
            (4, 903, 0),
            (4, 903, 30),
        ] {
            let octets = ahead.octets(seed, at, len);
            assert_eq!(octets.len(), len);
            assert_eq!(mismatch(seed, at, octets), None);
        }
    }
}
