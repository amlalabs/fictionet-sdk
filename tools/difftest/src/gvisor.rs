//! gVisor's netstack as a [`Stack`]: the Go program in `gvisor-peer/`
//! (gVisor's `tcpip` stack on an Ethernet link endpoint, the release its
//! `go.mod` pins), one child process per host, driven over pipes.
//!
//! The program runs the stack on the harness's clock (a `tcpip.Clock` that
//! moves only when the host is polled) with its random sources seeded from
//! the host's seed, and answers a request only once the stack's goroutines
//! have finished what it set off, so runs are deterministic like smoltcp's.
//! Frames given to [`Stack::receive`] wait here for the next poll, as with
//! the other in-process stacks.
//!
//! gVisor sockets differ from the smoltcp-shaped interface in ways the
//! program bridges or that stay visible:
//!
//! - A listening socket takes one connection, as smoltcp's do: the program
//!   keeps one gVisor listener per port, with a backlog of one more than the
//!   sockets waiting on it, and hands accepted connections to them in the
//!   order they listened. A waiting socket is LISTEN until its connection
//!   is ESTABLISHED (gVisor finishes the handshake before accept), so
//!   SYN-RECEIVED never shows.
//! - The netstack offers timestamps on every SYN and has no per-socket
//!   delayed-ACK setting ([`Stack::tcp_set`] says so); buffers below its
//!   minimum (4096 octets) are raised to it.
//! - It has no DHCP or DNS client.

use std::cell::RefCell;
use std::io::{BufWriter, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Arc, Mutex};

use crate::stack::{
    AckDelay, Answer, Congestion, HostConfig, Lease, Received, Stack, TcpOptions, TcpSetting,
    TcpState,
};

/// The program `build.rs` made.
const PROGRAM: &str = env!("GVISOR_PEER_BINARY");

const NAME: &str = "gvisor";

/// The program's operations (`gvisor-peer/main.go`).
#[derive(Clone, Copy)]
#[repr(u8)]
enum Op {
    Host = 1,
    Poll = 2,
    PollAt = 3,
    TcpSocket = 4,
    TcpListen = 5,
    TcpConnect = 6,
    TcpSend = 7,
    TcpRecv = 8,
    TcpClose = 9,
    TcpAbort = 10,
    TcpSet = 11,
    TcpState = 12,
    TcpSendQueue = 13,
    UdpSocket = 14,
    UdpSend = 15,
    UdpRecv = 16,
    Stats = 17,
}

struct Pipe {
    child: Child,
    to: BufWriter<ChildStdin>,
    from: ChildStdout,
    errors: Arc<Mutex<Vec<u8>>>,
}

impl Pipe {
    fn died(&mut self, what: &str) -> ! {
        let status = self.child.wait().map(|s| s.to_string()).unwrap_or_default();
        // The thread reading its standard error ends with the process.
        std::thread::sleep(std::time::Duration::from_millis(50));
        let errors = self.errors.lock().map(|e| e.clone()).unwrap_or_default();
        let text = String::from_utf8_lossy(&errors);
        let tail: String = text.lines().take(12).collect::<Vec<_>>().join(" | ");
        panic!("gvisor-peer {what} ({status}): {tail}");
    }

    fn call(&mut self, op: Op, body: &[u8]) -> Vec<u8> {
        let mut head = [0u8; 5];
        head[0] = op as u8;
        head[1..].copy_from_slice(&(body.len() as u32).to_le_bytes());
        if self
            .to
            .write_all(&head)
            .and_then(|()| self.to.write_all(body))
            .and_then(|()| self.to.flush())
            .is_err()
        {
            self.died("stopped taking requests");
        }
        let mut len = [0u8; 4];
        if self.from.read_exact(&mut len).is_err() {
            self.died("ended");
        }
        let mut out = vec![0u8; u32::from_le_bytes(len) as usize];
        if self.from.read_exact(&mut out).is_err() {
            self.died("ended mid-answer");
        }
        out
    }
}

/// A request's body.
#[derive(Default)]
struct Body(Vec<u8>);

impl Body {
    fn u8(mut self, v: u8) -> Self {
        self.0.push(v);
        self
    }
    fn u16(mut self, v: u16) -> Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn u32(mut self, v: u32) -> Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn u64(mut self, v: u64) -> Self {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn i64(self, v: i64) -> Self {
        self.u64(v as u64)
    }
    fn addr(mut self, ip: IpAddr) -> Self {
        let mut b = [0u8; 16];
        match ip {
            IpAddr::V4(a) => {
                self.0.push(0);
                b[..4].copy_from_slice(&a.octets());
            }
            IpAddr::V6(a) => {
                self.0.push(1);
                b = a.octets();
            }
        }
        self.0.extend_from_slice(&b);
        self
    }
    fn bytes(mut self, data: &[u8]) -> Self {
        self.0.extend_from_slice(data);
        self
    }
}

/// An answer, read front to back.
struct Answered<'a>(&'a [u8]);

impl Answered<'_> {
    const fn take(&mut self, n: usize) -> &[u8] {
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        head
    }
    const fn u8(&mut self) -> u8 {
        self.take(1)[0]
    }
    fn u16(&mut self) -> u16 {
        u16::from_le_bytes(self.take(2).try_into().expect("2 octets"))
    }
    fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take(4).try_into().expect("4 octets"))
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().expect("8 octets"))
    }
    fn text(&mut self) -> String {
        let n = self.u32() as usize;
        String::from_utf8_lossy(self.take(n)).into_owned()
    }
    fn addr(&mut self) -> IpAddr {
        let v6 = self.u8() != 0;
        let b: [u8; 16] = self.take(16).try_into().expect("16 octets");
        if v6 {
            IpAddr::V6(Ipv6Addr::from(b))
        } else {
            IpAddr::V4(Ipv4Addr::new(b[0], b[1], b[2], b[3]))
        }
    }
}

fn refusal(text: &str) -> Result<(), String> {
    if text.is_empty() {
        Ok(())
    } else {
        Err(format!("gVisor: {text}"))
    }
}

fn ms(v: Option<u64>) -> i64 {
    v.map_or(-1, |ms| ms as i64)
}

/// One gVisor host: its program and the frames given to it but not yet run.
pub struct Host {
    pipe: RefCell<Pipe>,
    rx: Vec<Vec<u8>>,
}

impl Host {
    /// gVisor on `config`, started at `now_us`.
    ///
    /// # Panics
    ///
    /// When the program cannot be started.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        let mut child = Command::new(PROGRAM)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("starting {PROGRAM}: {e}"));
        let to = BufWriter::new(child.stdin.take().expect("piped"));
        let from = child.stdout.take().expect("piped");
        let mut stderr = child.stderr.take().expect("piped");
        let errors = Arc::new(Mutex::new(Vec::new()));
        let sink = Arc::clone(&errors);
        std::thread::spawn(move || {
            let mut buf = [0u8; 4096];
            while let Ok(n) = stderr.read(&mut buf) {
                if n == 0 {
                    break;
                }
                if let Ok(mut e) = sink.lock()
                    && e.len() < 1 << 20
                {
                    e.extend_from_slice(&buf[..n]);
                }
            }
        });
        let mut body = Body::default()
            .bytes(&config.mac)
            .u64(config.seed)
            .u32(config.mtu as u32)
            .u8(config.addresses.len() as u8);
        for (ip, prefix) in &config.addresses {
            body = body.addr(*ip).u8(*prefix);
        }
        body = match config.router4 {
            Some(r) => body.u8(1).addr(r),
            None => body.u8(0),
        };
        let mut pipe = Pipe {
            child,
            to,
            from,
            errors,
        };
        pipe.call(Op::Host, &body.0);
        let mut host = Self {
            pipe: RefCell::new(pipe),
            rx: Vec::new(),
        };
        let mut out = Vec::new();
        host.poll(now_us, &mut out);
        assert!(out.is_empty(), "gVisor sent frames before any socket");
        host
    }

    fn call(&self, op: Op, body: &Body) -> Vec<u8> {
        self.pipe.borrow_mut().call(op, &body.0)
    }

    /// The stack's TCP counters, as text.
    #[must_use]
    pub fn stats(&self) -> String {
        String::from_utf8_lossy(&self.call(Op::Stats, &Body::default())).into_owned()
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        let pipe = self.pipe.get_mut();
        let _ = pipe.to.flush();
        let _ = pipe.child.kill();
        let _ = pipe.child.wait();
    }
}

impl Stack for Host {
    fn name(&self) -> &'static str {
        NAME
    }

    fn receive(&mut self, frame: Vec<u8>) {
        self.rx.push(frame);
    }

    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        crate::stack::set_clock(now_us);
        let mut body = Body::default().i64(now_us).u32(self.rx.len() as u32);
        for frame in self.rx.drain(..) {
            body = body.u32(frame.len() as u32).bytes(&frame);
        }
        let answer = self.call(Op::Poll, &body);
        let mut a = Answered(&answer);
        for _ in 0..a.u32() {
            let n = a.u32() as usize;
            out.push(a.take(n).to_vec());
        }
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        if !self.rx.is_empty() {
            return Some(now_us);
        }
        let answer = self.call(Op::PollAt, &Body::default().i64(now_us));
        let at = Answered(&answer).u64();
        (at != u64::MAX).then_some(at as i64)
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        let ack = match options.ack_delay {
            AckDelay::Default => -1,
            AckDelay::Off => 0,
            AckDelay::Ms(ms) => ms as i64,
        };
        let body = Body::default()
            .u32(options.rx_bytes as u32)
            .u32(options.tx_bytes as u32)
            .u8(u8::from(options.timestamps))
            .u8(u8::from(options.nagle))
            .i64(ms(options.keep_alive_ms))
            .i64(ms(options.timeout_ms))
            .i64(ack)
            .u8(u8::from(options.congestion == Congestion::Cubic))
            .u16(options.hop_limit.map_or(u16::MAX, u16::from));
        Answered(&self.call(Op::TcpSocket, &body)).u32() as usize
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        let body = Body::default().u32(socket as u32).u16(port);
        refusal(Answered(&self.call(Op::TcpListen, &body)).text().as_str())
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let body = Body::default()
            .u32(socket as u32)
            .addr(remote.ip())
            .u16(remote.port())
            .u16(local_port);
        refusal(Answered(&self.call(Op::TcpConnect, &body)).text().as_str())
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        let body = Body::default().u32(socket as u32).bytes(data);
        Answered(&self.call(Op::TcpSend, &body)).u64() as usize
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let body = Body::default().u32(socket as u32).u32(buffer.len() as u32);
        let answer = self.call(Op::TcpRecv, &body);
        match answer[0] {
            0 => {
                let n = answer.len() - 1;
                buffer[..n].copy_from_slice(&answer[1..]);
                Received::Data(n)
            }
            1 => Received::Nothing,
            2 => Received::Finished,
            _ => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        self.call(Op::TcpClose, &Body::default().u32(socket as u32));
    }

    fn tcp_abort(&mut self, socket: usize) {
        self.call(Op::TcpAbort, &Body::default().u32(socket as u32));
    }

    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        let (kind, value) = match setting {
            TcpSetting::Nagle(on) => (0, i64::from(on)),
            TcpSetting::KeepAlive(v) => (1, ms(v)),
            TcpSetting::Timeout(v) => (2, ms(v)),
            TcpSetting::AckDelay(_) => (3, 0),
            TcpSetting::HopLimit(v) => (4, v.map_or(-1, i64::from)),
            TcpSetting::Congestion(c) => (5, i64::from(c == Congestion::Cubic)),
            TcpSetting::Timestamps(on) => (6, i64::from(on)),
        };
        let body = Body::default().u32(socket as u32).u8(kind).i64(value);
        Answered(&self.call(Op::TcpSet, &body)).u8() != 0
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        match Answered(&self.call(Op::TcpState, &Body::default().u32(socket as u32))).u8() {
            1 => TcpState::Listen,
            2 => TcpState::SynSent,
            3 => TcpState::SynReceived,
            4 => TcpState::Established,
            5 => TcpState::FinWait1,
            6 => TcpState::FinWait2,
            7 => TcpState::CloseWait,
            8 => TcpState::Closing,
            9 => TcpState::LastAck,
            10 => TcpState::TimeWait,
            _ => TcpState::Closed,
        }
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        Answered(&self.call(Op::TcpSendQueue, &Body::default().u32(socket as u32))).u64() as usize
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        Answered(&self.call(Op::UdpSocket, &Body::default().u16(port))).u32() as usize
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let body = Body::default()
            .u32(socket as u32)
            .addr(to.ip())
            .u16(to.port())
            .bytes(data);
        refusal(Answered(&self.call(Op::UdpSend, &body)).text().as_str())
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        let answer = self.call(Op::UdpRecv, &Body::default().u32(socket as u32));
        let mut a = Answered(&answer);
        if a.u8() == 0 {
            return None;
        }
        let ip = a.addr();
        let port = a.u16();
        Some((a.0.to_vec(), SocketAddr::new(ip, port)))
    }

    fn dhcp_socket(&mut self) -> usize {
        0
    }

    fn dhcp_lease(&mut self, _socket: usize) -> Option<Lease> {
        None
    }

    fn dns_socket(&mut self, _servers: &[IpAddr]) -> usize {
        0
    }

    fn dns_query(&mut self, _socket: usize, _name: &str, _v6: bool) -> Result<usize, String> {
        Err("gVisor's netstack has no DNS client".into())
    }

    fn dns_answer(&mut self, _socket: usize, _query: usize) -> Answer {
        Answer::Failed
    }
}
