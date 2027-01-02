//! A second judge of Fictionet's TCP: RFC 9293 as github.com/ausimian/smollet
//! states it.
//!
//! [`Judge::watch`] puts a [`Stack`] around one of Fictionet's hosts that
//! passes every call on and writes down, for each TCP socket, the calls and
//! what they gave, the segments the host took and sent, and the state it said
//! it was in. When the host is dropped, the program built from `smollet/`
//! reads each record and says whether the specification allows it.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write as _};
use std::net::{IpAddr, SocketAddr};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use crate::stack::{
    Answer, HostConfig, Lease, Received, Stack, TcpOptions, TcpSetting, TcpState, Way,
};
use crate::suite::Ran;
use crate::wire::{self, Packet, Tcp, Transport, flag};

/// The program built from `smollet/`; `None` without the `smollet` feature.
pub const PROGRAM: Option<&str> = option_env!("SMOLLET_JUDGE");

/// What the judge says of one record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// The RFC allows it, with these entries of `rfc/tcp/DEVIATIONS.md`.
    Allowed(Vec<String>),
    /// It allows it no further than here.
    Refused(String),
    /// It could be read in too many ways to follow them all, and those followed
    /// end here: what came after is not judged.
    Stopped(String),
    /// The record cannot be followed, and why.
    Unread(String),
}

/// What a [`Judge`] says of all its runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report {
    /// The counts, and each connection it refused or stopped at.
    pub text: String,
    /// How many connections it judged to the end, for the last line.
    pub summary: String,
    /// Whether it refused none.
    pub ran: Ran,
}

/// The judge, and what it said so far; clones share it.
#[derive(Debug, Clone)]
pub struct Judge(Arc<Shared>);

/// How a [`Judge`] works.
#[derive(Debug)]
pub struct Setup {
    /// The program built from `smollet/`.
    pub program: PathBuf,
    /// The folder for the records that were not allowed.
    pub out: PathBuf,
    /// Titles of `smollet/Departures.lean` to do without, to show what needs
    /// them.
    pub without: Vec<String>,
    /// Judges one run in this many; the name of a run says whether it is one.
    pub one_in: u64,
}

#[derive(Debug)]
struct Shared {
    setup: Setup,
    said: Mutex<Said>,
}

#[derive(Debug, Default)]
struct Said {
    allowed: usize,
    left_out: usize,
    departures: Counts,
    refused: Vec<String>,
    stopped: Vec<String>,
    unread: Counts,
    took: Duration,
}

/// How many runs there were of each kind, and the first of them by name.
#[derive(Debug, Default)]
struct Counts(BTreeMap<String, (usize, String)>);

impl Counts {
    fn add(&mut self, kind: String, run: &str) {
        let (n, first) = self.0.entry(kind).or_insert_with(|| (0, run.to_owned()));
        *n += 1;
        if run < first.as_str() {
            run.clone_into(first);
        }
    }
}

impl Judge {
    /// A judge that has said nothing yet.
    #[must_use]
    pub fn new(setup: Setup) -> Self {
        Self(Arc::new(Shared {
            setup,
            said: Mutex::default(),
        }))
    }

    /// `stack`, a host on `config`, with its TCP sockets written down; `run`
    /// names the run. Gives `stack` as it is when the run is left out.
    #[must_use]
    pub fn watch(&self, run: &str, config: &HostConfig, stack: Box<dyn Stack>) -> Box<dyn Stack> {
        // FNV-1a; its high bits are the ones well mixed.
        let hash = run.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
        });
        if !(hash >> 32).is_multiple_of(self.0.setup.one_in.max(1)) {
            self.said().left_out += 1;
            return stack;
        }
        Box::new(Watched {
            stack,
            addresses: config.addresses.iter().map(|(a, _)| *a).collect(),
            waiting: VecDeque::new(),
            now_us: 0,
            sockets: Vec::new(),
            judge: self.clone(),
            run: run.to_owned(),
        })
    }

    fn said(&self) -> MutexGuard<'_, Said> {
        self.0.said.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Judges `record`.
    #[must_use]
    pub fn judge(&self, record: &str) -> Verdict {
        match self.ask(record) {
            Ok(answer) => {
                let mut lines = answer.lines().map(str::to_owned);
                match lines.next().as_deref() {
                    Some("allowed") => Verdict::Allowed(lines.collect()),
                    Some("refused") => Verdict::Refused(lines.next().unwrap_or_default()),
                    Some("stopped") => Verdict::Stopped(lines.next().unwrap_or_default()),
                    _ => Verdict::Unread(format!("the judge said {answer:?}")),
                }
            }
            Err(e) => Verdict::Unread(e.to_string()),
        }
    }

    fn ask(&self, record: &str) -> io::Result<String> {
        let mut program = Command::new(&self.0.setup.program)
            .args(&self.0.setup.without)
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        // It reads the whole record before it says anything.
        if let Some(mut input) = program.stdin.take() {
            input.write_all(record.as_bytes())?;
        }
        let output = program.wait_with_output()?;
        if output.status.success() {
            Ok(String::from_utf8_lossy(&output.stdout).into_owned())
        } else {
            let said = String::from_utf8_lossy(&output.stderr);
            Err(io::Error::other(said.trim().to_owned()))
        }
    }

    /// Judges `record` of the run `run` and counts it. The record goes to the
    /// folder `out` unless it is allowed.
    fn take(&self, run: &str, record: Result<&str, &'static str>) {
        let started = Instant::now();
        let verdict = record.map_or_else(|why| Verdict::Unread(why.into()), |r| self.judge(r));
        let took = started.elapsed();
        let told = |why: String| {
            let name = run.replace([' ', '/', '>', ':'], "-");
            let file = self.0.setup.out.join(format!("{name}.txt"));
            let kept = fs::create_dir_all(&self.0.setup.out)
                .and_then(|()| fs::write(&file, record.unwrap_or_default()));
            match kept {
                Ok(()) => format!("{run}: {why} ({})", file.display()),
                Err(e) => format!("{run}: {why} (its record is lost: {e})"),
            }
        };
        let mut said = self.said();
        said.took += took;
        match verdict {
            Verdict::Allowed(departures) => {
                said.allowed += 1;
                for departure in departures {
                    said.departures.add(departure, run);
                }
            }
            Verdict::Refused(why) => said.refused.push(told(why)),
            Verdict::Stopped(why) => said.stopped.push(told(why)),
            Verdict::Unread(why) => said.unread.add(why, run),
        }
    }

    /// What it said of every run; `None` when Fictionet had no connection.
    #[must_use]
    pub fn report(&self) -> Option<Report> {
        let said = self.said();
        let judged = said.allowed + said.refused.len();
        let stopped = said.stopped.len();
        let unread: usize = said.unread.0.values().map(|(n, _)| n).sum();
        if judged + stopped + unread + said.left_out == 0 {
            return None;
        }
        let summary = format!(
            "second judge: {judged} judged to the end, {stopped} stopped, {unread} not read"
        );
        let mut text = format!(
            "second judge (RFC 9293 as smollet states it): {judged} of Fictionet's connections judged to the end, {} refused, {stopped} stopped, {unread} not read; {:.1} s of its time\n",
            said.refused.len(),
            said.took.as_secs_f64(),
        );
        if said.left_out > 0 {
            let _ = writeln!(
                text,
                "  a sample: one run in {} is judged, {} hosts were left out",
                self.0.setup.one_in, said.left_out,
            );
        }
        for (title, (n, run)) in &said.departures.0 {
            let _ = writeln!(text, "  {n} read with: {title} ({run})");
        }
        for (why, (n, run)) in &said.unread.0 {
            let _ = writeln!(text, "  {n} not read: {why} ({run})");
        }
        for (what, runs) in [("STOPPED", &said.stopped), ("REFUSED", &said.refused)] {
            for run in runs {
                let _ = writeln!(text, "  {what} {run}");
            }
        }
        let ran = if judged == 0 {
            Ran::Not("no connection of Fictionet's was judged".into())
        } else {
            said.refused.is_empty().into()
        };
        Some(Report { text, summary, ran })
    }
}

/// A segment on the link, and its two ends.
struct Segment {
    src: SocketAddr,
    dst: SocketAddr,
    tcp: Tcp,
    is_fragment: bool,
}

impl Segment {
    /// The TCP segment of `frame`, unless a host has to drop it unread.
    fn read(frame: &[u8]) -> Option<Self> {
        let Packet::Ip(ip) = wire::parse(frame)?.packet else {
            return None;
        };
        let Transport::Tcp(tcp) = ip.transport else {
            return None;
        };
        (ip.header_ok && tcp.checksum_ok).then(|| Self {
            src: SocketAddr::new(ip.src, tcp.sport),
            dst: SocketAddr::new(ip.dst, tcp.dport),
            tcp,
            is_fragment: ip
                .fragment
                .is_some_and(|(offset, more, _)| offset != 0 || more),
        })
    }

    /// Its line in a record.
    fn line(&self, way: &str) -> String {
        let t = &self.tcp;
        let or_none = |n: Option<u32>| n.map_or_else(|| "-".to_owned(), |n| n.to_string());
        let flags: String = [
            (flag::SYN, 'S'),
            (flag::FIN, 'F'),
            (flag::RST, 'R'),
            (flag::PSH, 'P'),
        ]
        .into_iter()
        .filter(|(bit, _)| t.has(*bit))
        .map(|(_, name)| name)
        .chain(['.'])
        .collect();
        format!(
            "{way} {} {} {} {} {} {} {flags} {} {} {} {} {}\n",
            self.src.ip(),
            self.src.port(),
            self.dst.ip(),
            self.dst.port(),
            t.seq,
            or_none(t.has(flag::ACK).then_some(t.ack)),
            t.window,
            or_none(t.options.mss.map(u32::from)),
            or_none(t.options.wscale.map(u32::from)),
            or_none(t.options.timestamps.map(|(value, _)| value)),
            hex(&t.payload),
        )
    }
}

fn hex(octets: &[u8]) -> String {
    if octets.is_empty() {
        return "-".into();
    }
    let mut text = String::with_capacity(octets.len() * 2);
    for octet in octets {
        let _ = write!(text, "{octet:02x}");
    }
    text
}

/// One TCP socket and its record.
#[derive(Default)]
struct Socket {
    record: String,
    /// The local port, once open, and the peer, once known.
    port: Option<u16>,
    remote: Option<SocketAddr>,
    /// Whether it was opened with LISTEN and its connection is not yet
    /// handed over: a SEND or CLOSE then waits in the harness's host.
    is_listener: bool,
    early: Vec<u8>,
    is_closed_early: bool,
    /// The keep-alive time and the user timeout, in milliseconds.
    limits: (Option<u64>, Option<u64>),
    /// The last state written.
    state: Option<TcpState>,
    has_segments: bool,
    unread: Option<&'static str>,
}

impl Socket {
    fn write_limits(&mut self) {
        let or_none = |ms: Option<u64>| ms.map_or_else(|| "-".to_owned(), |ms| ms.to_string());
        let (keep_alive, timeout) = self.limits;
        let _ = writeln!(
            self.record,
            "options {} {}",
            or_none(keep_alive),
            or_none(timeout)
        );
    }

    fn write_state(&mut self, state: TcpState) {
        let _ = writeln!(self.record, "state {state:?}");
        self.state = Some(state);
    }
}

/// A host whose TCP sockets are written down.
struct Watched {
    stack: Box<dyn Stack>,
    addresses: Vec<IpAddr>,
    /// The frames its device holds, oldest first; `None` for one that is no
    /// TCP segment it has to read.
    waiting: VecDeque<Option<Segment>>,
    now_us: i64,
    sockets: Vec<Socket>,
    judge: Judge,
    run: String,
}

impl Watched {
    /// The socket a segment belongs to: the newest connection with its two
    /// ends that is not over, else the newest at its port that has no peer
    /// yet, else the newest at its port.
    fn owner(&self, port: u16, remote: SocketAddr) -> Option<usize> {
        let newest = |is_it: &dyn Fn(&Socket) -> bool| {
            self.sockets
                .iter()
                .rposition(|s| s.port == Some(port) && is_it(s))
        };
        newest(&|s| s.remote == Some(remote) && s.state != Some(TcpState::Closed))
            .or_else(|| newest(&|s| s.remote.is_none()))
            .or_else(|| newest(&|_| true))
    }

    /// Writes down one run of the stack.
    fn write_poll(&mut self, taken: &[Segment], sent: &[Segment]) {
        let mut lines = vec![String::new(); self.sockets.len()];
        let ways = [("in", taken, true), ("out", sent, false)];
        for (way, segments, is_in) in ways {
            for s in segments {
                let (local, remote) = if is_in {
                    (s.dst, s.src)
                } else {
                    (s.src, s.dst)
                };
                let Some(at) = self.owner(local.port(), remote) else {
                    continue;
                };
                lines[at].push_str(&s.line(way));
                let is_bare_syn = s.tcp.has(flag::SYN) && !s.tcp.has(flag::ACK);
                if is_in && is_bare_syn && self.sockets[at].state == Some(TcpState::TimeWait) {
                    // The stack may hand it to a listener at the port.
                    for s in &mut self.sockets {
                        if s.port == Some(local.port()) {
                            s.unread = Some("a connection opened again from TIME-WAIT");
                        }
                    }
                }
                let socket = &mut self.sockets[at];
                socket.has_segments = true;
                if s.is_fragment {
                    socket.unread = Some("a segment in IP fragments");
                }
                if !is_in && s.tcp.has(flag::SYN) {
                    socket.remote = Some(remote);
                }
            }
        }
        for (at, lines) in lines.iter().enumerate() {
            if self.sockets[at].port.is_none() {
                continue;
            }
            let state = self.stack.tcp_state(at);
            let now = self.now_us;
            let socket = &mut self.sockets[at];
            if lines.is_empty() && socket.state == Some(state) {
                continue;
            }
            let _ = write!(socket.record, "poll {now}\n{lines}");
            let is_over = matches!(state, TcpState::Listen | TcpState::Closed);
            if socket.is_listener && state != TcpState::SynReceived {
                // The host handed the connection over, or lost it.
                socket.is_listener = state == TcpState::Listen;
                let early = std::mem::take(&mut socket.early);
                let is_closed = std::mem::take(&mut socket.is_closed_early);
                if is_closed || !early.is_empty() && !is_over {
                    socket.record.push_str("state -\n");
                    if !early.is_empty() && !is_over {
                        let _ = writeln!(socket.record, "send {}", hex(&early));
                    }
                    if is_closed {
                        socket.record.push_str("close\n");
                    }
                }
            }
            if state == TcpState::Listen {
                socket.remote = None;
            }
            socket.write_state(state);
        }
    }

    /// Whether a call on `socket` waits in the harness's host.
    fn is_held(&self, socket: usize) -> bool {
        self.sockets[socket].is_listener && self.stack.tcp_state(socket) == TcpState::SynReceived
    }
}

impl Drop for Watched {
    fn drop(&mut self) {
        if std::thread::panicking() {
            return;
        }
        let run = &self.run;
        let several = self.sockets.iter().filter(|s| s.has_segments).count() > 1;
        for (at, socket) in self.sockets.iter().enumerate() {
            if !socket.has_segments {
                continue;
            }
            let name = if several {
                format!("{run} socket {at}")
            } else {
                run.clone()
            };
            let record = socket.unread.map_or(Ok(socket.record.as_str()), Err);
            self.judge.take(&name, record);
        }
    }
}

impl Stack for Watched {
    fn name(&self) -> &'static str {
        self.stack.name()
    }

    fn receive(&mut self, frame: Vec<u8>) {
        let segment = Segment::read(&frame).filter(|s| self.addresses.contains(&s.dst.ip()));
        self.waiting.push_back(segment);
        self.stack.receive(frame);
    }

    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        self.now_us = now_us;
        let at = out.len();
        self.stack.poll(now_us, out);
        let left = self.stack.rx_pending().unwrap_or(0);
        let taken = self.waiting.len().saturating_sub(left);
        let taken: Vec<Segment> = self.waiting.drain(..taken).flatten().collect();
        let sent: Vec<Segment> = out[at..].iter().filter_map(|f| Segment::read(f)).collect();
        self.write_poll(&taken, &sent);
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        self.stack.poll_at(now_us)
    }

    fn rx_pending(&self) -> Option<usize> {
        self.stack.rx_pending()
    }

    fn device_room(&mut self, frames: usize) -> bool {
        self.stack.device_room(frames)
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        let socket = self.stack.tcp_socket(options);
        self.sockets.resize_with(socket + 1, Socket::default);
        let s = &mut self.sockets[socket];
        s.limits = (options.keep_alive_ms, options.timeout_ms);
        s.write_limits();
        socket
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        self.stack.tcp_listen(socket, port)?;
        let s = &mut self.sockets[socket];
        s.port = Some(port);
        s.is_listener = true;
        let _ = writeln!(s.record, "passive {port}");
        Ok(())
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        self.stack.tcp_connect(socket, remote, local_port)?;
        let is_v4 = remote.is_ipv4();
        let local = self.addresses.iter().find(|a| a.is_ipv4() == is_v4);
        let s = &mut self.sockets[socket];
        s.port = Some(local_port);
        s.remote = Some(remote);
        if let Some(local) = local {
            let _ = writeln!(
                s.record,
                "active {local} {local_port} {} {}",
                remote.ip(),
                remote.port()
            );
        } else {
            s.unread = Some("an OPEN with no address of its own");
        }
        Ok(())
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        let is_held = self.is_held(socket);
        let taken = self.stack.tcp_send(socket, data);
        let s = &mut self.sockets[socket];
        if is_held {
            s.early.extend_from_slice(&data[..taken]);
        } else if taken > 0 {
            let _ = writeln!(s.record, "send {}", hex(&data[..taken]));
        }
        taken
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let got = self.stack.tcp_recv(socket, buffer);
        let s = &mut self.sockets[socket];
        // A listener has no RECEIVE: the harness's host answers it.
        if s.port.is_some() && !s.is_listener {
            let _ = match got {
                Received::Data(n) => writeln!(s.record, "receive {}", hex(&buffer[..n])),
                Received::Nothing => writeln!(s.record, "receive -"),
                Received::Finished => writeln!(s.record, "finished"),
                Received::Invalid => writeln!(s.record, "invalid"),
            };
        }
        got
    }

    fn tcp_close(&mut self, socket: usize) {
        let is_held = self.is_held(socket);
        let before = self.stack.tcp_state(socket);
        self.stack.tcp_close(socket);
        let after = self.stack.tcp_state(socket);
        let s = &mut self.sockets[socket];
        // After these a CLOSE is an error, and the harness is not told it.
        let is_error = matches!(
            before,
            TcpState::Closed | TcpState::Closing | TcpState::LastAck | TcpState::TimeWait
        );
        if is_held {
            s.is_closed_early = true;
        } else if s.port.is_some() && !is_error {
            s.record.push_str("close\n");
            s.write_state(after);
        }
    }

    fn tcp_abort(&mut self, socket: usize) {
        let before = self.stack.tcp_state(socket);
        self.stack.tcp_abort(socket);
        let after = self.stack.tcp_state(socket);
        let s = &mut self.sockets[socket];
        if s.port.is_some() && before != TcpState::Closed {
            s.record.push_str("abort\n");
            s.write_state(after);
        }
    }

    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        let is_set = self.stack.tcp_set(socket, setting);
        let s = &mut self.sockets[socket];
        match setting {
            TcpSetting::KeepAlive(ms) if is_set => s.limits.0 = ms,
            TcpSetting::Timeout(ms) if is_set => s.limits.1 = ms,
            _ => return is_set,
        }
        s.write_limits();
        is_set
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        self.stack.tcp_state(socket)
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.stack.tcp_send_queue(socket)
    }

    fn tcp_abandoned(&mut self, socket: usize) -> u64 {
        self.stack.tcp_abandoned(socket)
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        self.stack.udp_socket(port)
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        self.stack.udp_send(socket, data, to)
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        self.stack.udp_recv(socket)
    }
    fn udp_close(&mut self, socket: usize) {
        self.stack.udp_close(socket);
    }
    fn udp_errors(&mut self, socket: usize) -> Option<u64> {
        self.stack.udp_errors(socket)
    }

    fn set_routes(&mut self, routes: &[Way]) -> bool {
        self.stack.set_routes(routes)
    }
    fn dhcp_socket(&mut self) -> usize {
        self.stack.dhcp_socket()
    }

    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        self.stack.dhcp_lease(socket)
    }

    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        self.stack.dns_socket(servers)
    }

    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        self.stack.dns_query(socket, name, v6)
    }

    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        self.stack.dns_answer(socket, query)
    }
}
