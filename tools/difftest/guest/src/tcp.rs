//! The Linux side of a TCP scenario: `tcp listen` and `tcp connect`, and
//! `tcp late`, which reads only once its connection is over.
//!
//! Options: `port`, `addr` (connect), `sport` (connect: the local port),
//! `v6`, `mode`, `seed` (the stream this side checks or sends), `bytes`,
//! `timeout_ms`, `hold_ms`, `rcvbuf`, `sndbuf`, `mss`, `nodelay`,
//! `keepalive=IDLE_S:INTERVAL_S:COUNT`, `user_timeout_ms`, `close=rst`,
//! `linger_ms` (wait before closing).
//!
//! Modes: `sink` reads to the end and checks the stream; `source` sends
//! `bytes`, half-closes, reads to the end; `duplex` does both at once (it
//! checks `seed`, sends `seed ^ 1`); `echo` returns what it reads; `rst`
//! resets at once; `hold` waits `hold_ms` before reading (a zero window);
//! `shut` half-closes first, then sinks.
//!
//! The answer: `done rx=N tx=N bad=OFFSET err=KIND`, `bad=-1` when every
//! octet read was the stream's.

use std::io::{self, Read, Write};
use std::net::{IpAddr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::os::fd::{AsRawFd, OwnedFd};
use std::thread;
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{fill, mismatch};
use nix::sys::socket::{
    AddressFamily, Backlog, SockFlag, SockType, SockaddrIn, SockaddrIn6, bind,
    connect as nix_connect, listen as nix_listen, setsockopt, socket, sockopt,
};

use crate::{Options, Reply};

/// The name of an I/O error, as answers report it.
#[must_use]
pub fn kind(error: &io::Error) -> String {
    match error.kind() {
        io::ErrorKind::ConnectionReset => "reset".to_owned(),
        io::ErrorKind::ConnectionRefused => "refused".to_owned(),
        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock => "timeout".to_owned(),
        io::ErrorKind::BrokenPipe => "pipe".to_owned(),
        _ => format!("os:{}", error.raw_os_error().unwrap_or(0)),
    }
}

const fn family(v6: bool) -> AddressFamily {
    if v6 {
        AddressFamily::Inet6
    } else {
        AddressFamily::Inet
    }
}

fn address(ip: IpAddr, port: u16) -> Box<dyn nix::sys::socket::SockaddrLike> {
    match SocketAddr::new(ip, port) {
        SocketAddr::V4(a) => Box::new(SockaddrIn::from(a)),
        SocketAddr::V6(a) => Box::new(SockaddrIn6::from(a)),
    }
}

fn set_before(fd: &OwnedFd, options: &Options) -> nix::Result<()> {
    setsockopt(fd, sockopt::ReuseAddr, &true)?;
    if let Some(n) = options.text("rcvbuf").and_then(|v| v.parse().ok()) {
        setsockopt(fd, sockopt::RcvBuf, &n)?;
    }
    if let Some(n) = options.text("sndbuf").and_then(|v| v.parse().ok()) {
        setsockopt(fd, sockopt::SndBuf, &n)?;
    }
    if let Some(n) = options.text("mss").and_then(|v| v.parse().ok()) {
        setsockopt(fd, sockopt::TcpMaxSeg, &n)?;
    }
    if options.flag("nodelay") {
        setsockopt(fd, sockopt::TcpNoDelay, &true)?;
    }
    if let Some(n) = options.text("user_timeout_ms").and_then(|v| v.parse().ok()) {
        setsockopt(fd, sockopt::TcpUserTimeout, &n)?;
    }
    if let Some(spec) = options.text("keepalive") {
        let parts: Vec<u32> = spec.split(':').filter_map(|p| p.parse().ok()).collect();
        if let [idle, interval, count] = parts[..] {
            setsockopt(fd, sockopt::KeepAlive, &true)?;
            setsockopt(fd, sockopt::TcpKeepIdle, &idle)?;
            setsockopt(fd, sockopt::TcpKeepInterval, &interval)?;
            setsockopt(fd, sockopt::TcpKeepCount, &count)?;
        }
    }
    Ok(())
}

fn new_socket(v6: bool, options: &Options) -> io::Result<OwnedFd> {
    let fd = socket(family(v6), SockType::Stream, SockFlag::empty(), None)?;
    set_before(&fd, options)?;
    Ok(fd)
}

fn timeout(options: &Options) -> Duration {
    Duration::from_millis(options.number("timeout_ms", 15_000))
}

fn accept(listener: &TcpListener, deadline: Instant) -> io::Result<TcpStream> {
    listener.set_nonblocking(true)?;
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                stream.set_nonblocking(false)?;
                return Ok(stream);
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                thread::sleep(Duration::from_millis(1));
            }
            Err(e) => return Err(e),
        }
    }
}

/// A socket listening as `options` says.
fn listener(options: &Options) -> io::Result<TcpListener> {
    let v6 = options.flag("v6");
    let port = options.number("port", 5000) as u16;
    let any = if v6 {
        IpAddr::from([0u16; 8])
    } else {
        IpAddr::from([0u8; 4])
    };
    let fd = new_socket(v6, options)?;
    bind(fd.as_raw_fd(), &*address(any, port))?;
    nix_listen(&fd, Backlog::new(16)?)?;
    Ok(TcpListener::from(fd))
}

/// `tcp late`: accepts a connection, shuts its side down `close_ms` after
/// (when given), and makes four reads `read_ms` after. Answers `ready` once
/// listening, then `done err=A,B,C,D`, each the octets read or the error.
pub fn late(reply: &Reply, options: &Options) {
    let read = || -> io::Result<String> {
        let listener = listener(options)?;
        reply.send("ready");
        let mut stream = accept(&listener, Instant::now() + timeout(options))?;
        let since = Instant::now();
        let wait = |key: &str| {
            let at = since + Duration::from_millis(options.number(key, 0));
            thread::sleep(at.saturating_duration_since(Instant::now()));
        };
        if options.text("close_ms").is_some() {
            wait("close_ms");
            stream.shutdown(Shutdown::Write)?;
        }
        wait("read_ms");
        stream.set_nonblocking(true)?;
        let reads = [(); 4].map(|()| match stream.read(&mut [0; 64]) {
            Ok(n) => n.to_string(),
            Err(e) => kind(&e),
        });
        Ok(reads.join(","))
    };
    let reads = read().unwrap_or_else(|e| kind(&e));
    reply.send(&format!("done err={reads}"));
}

/// `tcp listen`: answers `ready` once listening, then `done` at the end.
pub fn listen(reply: &Reply, options: &Options) {
    let listener = match listener(options) {
        Ok(listener) => listener,
        Err(e) => return reply.send(&format!("done err={}", kind(&e))),
    };
    reply.send("ready");
    let deadline = Instant::now() + timeout(options);
    match accept(&listener, deadline) {
        Ok(stream) => reply.send(&format!("done {}", run_mode(stream, options))),
        Err(e) => reply.send(&format!("done err=accept-{}", kind(&e))),
    }
}

/// `tcp connect`: answers `done` at the end.
pub fn connect(reply: &Reply, options: &Options) {
    let Some(ip) = options.text("addr").and_then(|a| a.parse::<IpAddr>().ok()) else {
        return reply.send("done err=usage");
    };
    let port = options.number("port", 5000) as u16;
    let stream = new_socket(ip.is_ipv6(), options).and_then(|fd| {
        if let Some(sport) = options.text("sport").and_then(|p| p.parse().ok()) {
            let any = if ip.is_ipv6() {
                IpAddr::from([0u16; 8])
            } else {
                IpAddr::from([0u8; 4])
            };
            bind(fd.as_raw_fd(), &*address(any, sport))?;
        }
        nix_connect(fd.as_raw_fd(), &*address(ip, port))?;
        Ok(TcpStream::from(fd))
    });
    match stream {
        Ok(stream) => reply.send(&format!("done {}", run_mode(stream, options))),
        Err(e) => reply.send(&format!("done err=connect-{}", kind(&e))),
    }
}

/// What one side read: octets, the first wrong offset, how it ended.
struct Received {
    bytes: u64,
    bad: Option<u64>,
    end: String,
}

fn sink(stream: &mut TcpStream, seed: u64) -> Received {
    let mut buffer = vec![0u8; 65536];
    let mut read = Received {
        bytes: 0,
        bad: None,
        end: "none".to_owned(),
    };
    loop {
        match stream.read(&mut buffer) {
            Ok(0) => return read,
            Ok(n) => {
                if read.bad.is_none()
                    && let Some(at) = mismatch(seed, read.bytes, &buffer[..n])
                {
                    read.bad = Some(read.bytes + at as u64);
                }
                read.bytes += n as u64;
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => {
                read.end = kind(&e);
                return read;
            }
        }
    }
}

fn write_counted(stream: &mut impl Write, mut buf: &[u8]) -> (u64, Option<io::Error>) {
    let mut written = 0u64;
    while !buf.is_empty() {
        match stream.write(buf) {
            Ok(0) => {
                return (
                    written,
                    Some(io::Error::new(io::ErrorKind::WriteZero, "zero write")),
                );
            }
            Ok(k) => {
                written += k as u64;
                buf = &buf[k..];
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return (written, Some(e)),
        }
    }
    (written, None)
}

fn source(stream: &mut TcpStream, seed: u64, bytes: u64) -> (u64, String) {
    let mut chunk = vec![0u8; 16384];
    let mut sent = 0u64;
    while sent < bytes {
        let n = (bytes - sent).min(chunk.len() as u64) as usize;
        fill(seed, sent, &mut chunk[..n]);
        let (accepted, err) = write_counted(stream, &chunk[..n]);
        sent += accepted;
        if let Some(e) = err {
            return (sent, kind(&e));
        }
    }
    match stream.shutdown(Shutdown::Write) {
        Ok(()) => (sent, "none".to_owned()),
        Err(e) => (sent, kind(&e)),
    }
}

/// `bytes` octets in writes of `write` octets, a millisecond apart, then
/// `SHUT_WR`.
fn trickle(stream: &mut TcpStream, seed: u64, bytes: u64, write: u64) -> (u64, String) {
    let mut chunk = vec![0u8; write.clamp(1, 16384) as usize];
    let mut sent = 0u64;
    while sent < bytes {
        let n = (bytes - sent).min(chunk.len() as u64) as usize;
        fill(seed, sent, &mut chunk[..n]);
        let (accepted, err) = write_counted(stream, &chunk[..n]);
        sent += accepted;
        if let Some(e) = err {
            return (sent, kind(&e));
        }
        thread::sleep(Duration::from_millis(1));
    }
    match stream.shutdown(Shutdown::Write) {
        Ok(()) => (sent, "none".to_owned()),
        Err(e) => (sent, kind(&e)),
    }
}

fn echo(stream: &mut TcpStream) -> (u64, u64, String) {
    let mut buffer = vec![0u8; 65536];
    let mut read_total = 0u64;
    let mut sent_total = 0u64;
    loop {
        match stream.read(&mut buffer) {
            Ok(0) => return (read_total, sent_total, "none".to_owned()),
            Ok(n) => {
                read_total += n as u64;
                let (accepted, err) = write_counted(stream, &buffer[..n]);
                sent_total += accepted;
                if let Some(e) = err {
                    return (read_total, sent_total, kind(&e));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return (read_total, sent_total, kind(&e)),
        }
    }
}

fn duplex(stream: &mut TcpStream, seed: u64, bytes: u64) -> (Received, u64, String) {
    let Ok(mut writer) = stream.try_clone() else {
        return (sink(stream, seed), 0, "clone".to_owned());
    };
    let sender = thread::spawn(move || source(&mut writer, seed ^ 1, bytes));
    let read = sink(stream, seed);
    let (sent, end) = sender.join().unwrap_or_else(|_| (0, "panic".to_owned()));
    (read, sent, end)
}

fn reset(stream: &TcpStream) {
    let linger = nix::libc::linger {
        l_onoff: 1,
        l_linger: 0,
    };
    let _ = setsockopt(stream, sockopt::Linger, &linger);
}

fn report(read: &Received, sent: u64, send_end: &str) -> String {
    let bad = read.bad.map_or_else(|| "-1".to_owned(), |b| b.to_string());
    let end = if read.end == "none" {
        send_end
    } else {
        &read.end
    };
    format!("rx={} tx={sent} bad={bad} err={end}", read.bytes)
}

fn run_mode(mut stream: TcpStream, options: &Options) -> String {
    let limit = timeout(options);
    let _ = stream.set_read_timeout(Some(limit));
    let _ = stream.set_write_timeout(Some(limit));
    let seed = options.number("seed", 1);
    let bytes = options.number("bytes", 0);
    let empty = Received {
        bytes: 0,
        bad: None,
        end: "none".to_owned(),
    };
    let answer = match options.text("mode").unwrap_or("sink") {
        "source" => {
            let (sent, end) = source(&mut stream, seed, bytes);
            report(&sink(&mut stream, seed + 1000), sent, &end)
        }
        "trickle" => {
            let write = options.number("write", 1);
            let (sent, end) = trickle(&mut stream, seed, bytes, write);
            report(&sink(&mut stream, seed + 1000), sent, &end)
        }
        "duplex" => {
            let (read, sent, end) = duplex(&mut stream, seed, bytes);
            report(&read, sent, &end)
        }
        "echo" => {
            let (rx, tx, end) = echo(&mut stream);
            format!("rx={rx} tx={tx} bad=-1 err={end}")
        }
        "rst" => {
            reset(&stream);
            report(&empty, 0, "none")
        }
        "hold" => {
            thread::sleep(Duration::from_millis(options.number("hold_ms", 1000)));
            report(&sink(&mut stream, seed), 0, "none")
        }
        "idle" => {
            thread::sleep(Duration::from_millis(options.number("hold_ms", 1000)));
            let end = stream
                .shutdown(Shutdown::Write)
                .map_or_else(|e| kind(&e), |()| "none".to_owned());
            report(&sink(&mut stream, seed), 0, &end)
        }
        "shut" => {
            let end = stream
                .shutdown(Shutdown::Write)
                .map_or_else(|e| kind(&e), |()| "none".to_owned());
            report(&sink(&mut stream, seed), 0, &end)
        }
        _ => report(&sink(&mut stream, seed), 0, "none"),
    };
    thread::sleep(Duration::from_millis(options.number("linger_ms", 0)));
    if options.text("close") == Some("rst") {
        reset(&stream);
    }
    answer
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    struct ScriptedWriter {
        steps: VecDeque<io::Result<usize>>,
        received: Vec<u8>,
    }

    impl Write for ScriptedWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            match self.steps.pop_front().unwrap_or(Ok(buf.len())) {
                Ok(n) => {
                    let take = n.min(buf.len());
                    self.received.extend_from_slice(&buf[..take]);
                    Ok(take)
                }
                Err(e) => Err(e),
            }
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn partial_write_before_reset_counts_accepted_octets() {
        let mut writer = ScriptedWriter {
            steps: VecDeque::from([
                Ok(4380),
                Err(io::Error::from(io::ErrorKind::Interrupted)),
                Ok(103),
                Err(io::Error::from(io::ErrorKind::ConnectionReset)),
            ]),
            received: Vec::new(),
        };
        let payload = vec![0x5a; 16384];
        let (written, err) = write_counted(&mut writer, &payload);
        assert_eq!(written, 4483);
        assert_eq!(writer.received.len(), 4483);
        assert_eq!(
            err.as_ref().map(io::Error::kind),
            Some(io::ErrorKind::ConnectionReset)
        );
    }

    #[test]
    fn full_write_across_short_writes_returns_no_error() {
        let mut writer = ScriptedWriter {
            steps: VecDeque::from([Ok(3), Ok(5), Ok(8)]),
            received: Vec::new(),
        };
        let payload: Vec<u8> = (0u8..16).collect();
        let (written, err) = write_counted(&mut writer, &payload);
        assert_eq!(written, 16);
        assert!(err.is_none());
        assert_eq!(writer.received, payload);
    }
}
