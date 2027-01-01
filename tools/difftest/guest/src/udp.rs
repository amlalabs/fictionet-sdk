//! The Linux side of the UDP and ICMP scenarios.
//!
//! - `udp echo port= count= [v6] [unroutable]`: returns `count` datagrams to
//!   their senders; with `unroutable`, goes on after one that has no route.
//! - `udp send addr= port= size= count= seed= [sport=] [scope=] [reply]`:
//!   sends `count` datagrams, the k-th the stream `seed + k` (`size` octets);
//!   `scope` is the link of a link-local address;
//!   with `reply`, then reads `count` answers and checks each against the
//!   one sent.
//! - `udp recv port= count= size= seed= [v6]`: reads `count` datagrams and
//!   checks each is one of the streams `seed + k` of `size` octets.
//! - `udp unreach addr= port=`: sends one datagram on a connected socket
//!   and reads: `err=refused` when an ICMP Port Unreachable came back.
//! - `udp reopen addr= port= sport=`: sends `old` from `sport`, closes the
//!   socket, binds another to `sport` at once and sends `new` from it; then
//!   reads for `timeout_ms`, counting the datagrams `new`. `err` is the first
//!   error the new socket was told (`IP_RECVERR`).
//! - `udp short port= size= [v6]`: reads a datagram into a buffer of `size`
//!   octets and the next into a long one: `tx` is what the first read gave,
//!   `rx` the second.
//! - `udp program from= bind_ms= port= to_port= says=MS@N@ADDR,... end_ms=`:
//!   binds `from` and `port` at `bind_ms`, sends the datagram `item N` to each
//!   `ADDR` at its time and reads until `end_ms`. All times are from the
//!   command. Its answer is `taken=N,... told4=N told6=N`: the datagrams that
//!   the kernel took, and how many errors it told.
//! - `udp ping addr= size= count=`: ICMP echo through a ping socket; checks
//!   each reply carries what was sent.
//!
//! The answer of the others: `done tx=N rx=N bad=N err=KIND`.

use std::io;
use std::net::{IpAddr, SocketAddr, UdpSocket};
use std::os::fd::AsRawFd;
use std::thread;
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{fill, mismatch};
use nix::sys::socket::{
    AddressFamily, MsgFlags, SockFlag, SockProtocol, SockType, recv, setsockopt, socket, sockopt,
};

use crate::tcp::kind;
use crate::{Options, Reply};

fn timeout(options: &Options) -> Duration {
    Duration::from_millis(options.number("timeout_ms", 5_000))
}

fn bind(options: &Options, v6: bool, port: u16) -> io::Result<UdpSocket> {
    let any = if v6 {
        IpAddr::from([0u16; 8])
    } else {
        IpAddr::from([0u8; 4])
    };
    let socket = UdpSocket::bind(SocketAddr::new(any, port))?;
    socket.set_read_timeout(Some(timeout(options)))?;
    Ok(socket)
}

fn target(options: &Options) -> Option<SocketAddr> {
    let ip = options.text("addr")?.parse::<IpAddr>().ok()?;
    let mut to = SocketAddr::new(ip, options.number("port", 7000) as u16);
    if let SocketAddr::V6(to) = &mut to {
        to.set_scope_id(options.number("scope", 0) as u32);
    }
    Some(to)
}

fn echo(options: &Options, reply: &Reply) -> io::Result<String> {
    let socket = bind(
        options,
        options.flag("v6"),
        options.number("port", 7000) as u16,
    )?;
    reply.send("ready");
    let mut buffer = vec![0u8; 70000];
    let mut count = 0;
    for _ in 0..options.number("count", 1) {
        let (n, from) = socket.recv_from(&mut buffer)?;
        match socket.send_to(&buffer[..n], from) {
            Err(e) if !options.flag("unroutable") => return Err(e),
            _ => count += 1,
        }
    }
    Ok(format!("tx={count} rx={count} bad=0 err=none"))
}

fn send(options: &Options) -> io::Result<String> {
    let to = target(options).ok_or_else(|| io::Error::other("usage"))?;
    let socket = bind(options, to.is_ipv6(), options.number("sport", 0) as u16)?;
    let size = options.number("size", 100) as usize;
    let seed = options.number("seed", 1);
    let count = options.number("count", 1);
    let mut datagram = vec![0u8; size];
    for k in 0..count {
        fill(seed + k, 0, &mut datagram);
        socket.send_to(&datagram, to)?;
    }
    if !options.flag("reply") {
        return Ok(format!("tx={count} rx=0 bad=0 err=none"));
    }
    let (mut received, mut bad) = (0, 0);
    let mut buffer = vec![0u8; 70000];
    for _ in 0..count {
        match socket.recv_from(&mut buffer) {
            Ok((n, _)) => {
                received += 1;
                if !matches_one(&buffer[..n], seed, count, size) {
                    bad += 1;
                }
            }
            Err(e) => {
                return Ok(format!(
                    "tx={count} rx={received} bad={bad} err={}",
                    kind(&e)
                ));
            }
        }
    }
    Ok(format!("tx={count} rx={received} bad={bad} err=none"))
}

fn matches_one(data: &[u8], seed: u64, count: u64, size: usize) -> bool {
    data.len() == size && (0..count).any(|k| mismatch(seed + k, 0, data).is_none())
}

fn receive(options: &Options, reply: &Reply) -> io::Result<String> {
    let socket = bind(
        options,
        options.flag("v6"),
        options.number("port", 7000) as u16,
    )?;
    reply.send("ready");
    let size = options.number("size", 100) as usize;
    let seed = options.number("seed", 1);
    let count = options.number("count", 1);
    let (mut received, mut bad) = (0, 0);
    let mut buffer = vec![0u8; 70000];
    for _ in 0..count {
        match socket.recv_from(&mut buffer) {
            Ok((n, _)) => {
                received += 1;
                if !matches_one(&buffer[..n], seed, count, size) {
                    bad += 1;
                }
            }
            Err(e) => return Ok(format!("tx=0 rx={received} bad={bad} err={}", kind(&e))),
        }
    }
    Ok(format!("tx=0 rx={received} bad={bad} err=none"))
}

fn unreachable(options: &Options) -> io::Result<String> {
    let to = target(options).ok_or_else(|| io::Error::other("usage"))?;
    let socket = bind(options, to.is_ipv6(), 0)?;
    socket.connect(to)?;
    socket.send(b"anyone there?")?;
    let mut buffer = [0u8; 64];
    let end = match socket.recv(&mut buffer) {
        Ok(_) => "answered".to_owned(),
        Err(e) => kind(&e),
    };
    Ok(format!("tx=1 rx=0 bad=0 err={end}"))
}

fn reopen(options: &Options) -> io::Result<String> {
    let to = target(options).ok_or_else(|| io::Error::other("usage"))?;
    let port = options.number("sport", 0) as u16;
    let old = bind(options, to.is_ipv6(), port)?;
    old.send_to(b"old", to)?;
    drop(old);
    let new = bind(options, to.is_ipv6(), port)?;
    if to.is_ipv6() {
        setsockopt(&new, sockopt::Ipv6RecvErr, &true)?;
    } else {
        setsockopt(&new, sockopt::Ipv4RecvErr, &true)?;
    }
    new.send_to(b"new", to)?;
    let (mut received, mut bad) = (0, 0);
    let mut told = None;
    let mut buffer = [0u8; 64];
    loop {
        match new.recv_from(&mut buffer) {
            Ok((n, _)) => {
                received += 1;
                bad += u64::from(&buffer[..n] != b"new");
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
            Err(e) => {
                let _ = told.get_or_insert_with(|| kind(&e));
            }
        }
    }
    let told = told.unwrap_or_else(|| "none".to_owned());
    Ok(format!("tx=2 rx={received} bad={bad} err={told}"))
}

fn short(options: &Options, reply: &Reply) -> io::Result<String> {
    let port = options.number("port", 7000) as u16;
    let socket = bind(options, options.flag("v6"), port)?;
    reply.send("ready");
    let mut buffer = [0u8; 64];
    let size = options.number("size", 1) as usize;
    let first = socket.recv(&mut buffer[..size])?;
    let second = socket.recv(&mut buffer)?;
    Ok(format!("tx={first} rx={second} bad=0 err=none"))
}

fn ping(options: &Options) -> io::Result<String> {
    let to = target(options).ok_or_else(|| io::Error::other("usage"))?;
    let (family, protocol, request) = if to.is_ipv6() {
        (AddressFamily::Inet6, SockProtocol::IcmpV6, 128u8)
    } else {
        (AddressFamily::Inet, SockProtocol::Icmp, 8u8)
    };
    let socket = UdpSocket::from(socket(
        family,
        SockType::Datagram,
        SockFlag::empty(),
        protocol,
    )?);
    socket.set_read_timeout(Some(timeout(options)))?;
    let size = options.number("size", 56) as usize;
    let count = options.number("count", 1);
    let (mut received, mut bad) = (0, 0);
    let mut answer = vec![0u8; 70000];
    for k in 0..count {
        let mut message = vec![request, 0, 0, 0, 0, 0, 0, k as u8];
        let mut payload = vec![0u8; size];
        fill(k, 0, &mut payload);
        message.extend_from_slice(&payload);
        socket.send_to(&message, to)?;
        match socket.recv(&mut answer) {
            Ok(n) => {
                received += 1;
                if n != 8 + size || answer[8..n] != payload[..] {
                    bad += 1;
                }
            }
            Err(e) => {
                return Ok(format!(
                    "tx={} rx={received} bad={bad} err={}",
                    k + 1,
                    kind(&e)
                ));
            }
        }
    }
    Ok(format!("tx={count} rx={received} bad={bad} err=none"))
}

fn program(options: &Options) -> io::Result<String> {
    let usage = || io::Error::other("usage");
    let start = Instant::now();
    let wait = |ms: u64| {
        let at = start + Duration::from_millis(ms);
        thread::sleep(at.saturating_duration_since(Instant::now()));
    };
    let number = |text: &str| text.parse::<u64>().map_err(|_| usage());
    let from: IpAddr = (options.text("from").and_then(|ip| ip.parse().ok())).ok_or_else(usage)?;
    wait(options.number("bind_ms", 0));
    let socket = UdpSocket::bind(SocketAddr::new(from, options.number("port", 0) as u16))?;
    if from.is_ipv6() {
        setsockopt(&socket, sockopt::Ipv6RecvErr, &true)?;
    } else {
        setsockopt(&socket, sockopt::Ipv4RecvErr, &true)?;
    }
    let port = options.number("to_port", 9) as u16;
    let mut taken = Vec::new();
    for say in options.text("says").ok_or_else(usage)?.split(',') {
        let mut words = say.splitn(3, '@');
        let mut word = || words.next().ok_or_else(usage);
        let (at, item, to) = (number(word()?)?, word()?, word()?);
        let to = SocketAddr::new(to.parse().map_err(|_| usage())?, port);
        wait(at);
        let data = format!("item {item}");
        // An error of a datagram before this one may be told here; then this
        // one did not go.
        if socket.send_to(data.as_bytes(), to).is_ok()
            || socket.send_to(data.as_bytes(), to).is_ok()
        {
            taken.push(item);
        }
    }
    wait(options.number("end_ms", 0));
    let mut told = 0;
    let flags = MsgFlags::MSG_ERRQUEUE | MsgFlags::MSG_DONTWAIT;
    while recv(socket.as_raw_fd(), &mut [0; 64], flags).is_ok() {
        told += 1;
    }
    let family = if from.is_ipv6() { 6 } else { 4 };
    Ok(format!("taken={} told{family}={told}", taken.join(",")))
}

/// Runs `udp <kind>`.
pub fn run(reply: &Reply, kind_: &str, options: &Options) {
    let result = match kind_ {
        "echo" => echo(options, reply),
        "send" => send(options),
        "recv" => receive(options, reply),
        "unreach" => unreachable(options),
        "reopen" => reopen(options),
        "short" => short(options, reply),
        "program" => program(options),
        "ping" => ping(options),
        _ => Err(io::Error::other("usage")),
    };
    match result {
        Ok(answer) => reply.send(&format!("done {answer}")),
        Err(e) => reply.send(&format!("done err={}", kind(&e))),
    }
}
