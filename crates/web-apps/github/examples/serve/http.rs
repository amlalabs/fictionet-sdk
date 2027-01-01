//! Relay a local client to the HTTP server on an in-memory Fictionet network.

#[path = "local.rs"]
mod local;
#[path = "net.rs"]
mod net;

use fictionet_core::Time;
use fictionet_net::time::Instant as Tick;
use fictionet_web::{Turn, Visit};
use fictionet_web_app_github::GitHub;
use local::Local;
use rustls::{ServerConfig, ServerConnection, Stream};
use std::{
    fs::File,
    io::{self, Read, Write},
    net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream},
    num::NonZeroUsize,
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

pub struct Gateway {
    listener: TcpListener,
    stopped: AtomicBool,
}

impl Gateway {
    pub fn bind() -> io::Result<Self> {
        Ok(Self {
            listener: TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?,
            stopped: AtomicBool::new(false),
        })
    }

    pub fn address(&self) -> SocketAddr {
        self.listener.local_addr().unwrap()
    }

    #[cfg(test)]
    pub fn stop(&self) {
        self.stopped.store(true, Ordering::Release);
        // Wake accept even if the last client has already disconnected.
        TcpStream::connect(self.address()).unwrap();
    }

    pub fn serve(&self, site: &Mutex<GitHub>, tls: Option<&Arc<ServerConfig>>) -> io::Result<()> {
        let scheme = if tls.is_some() { "https" } else { "http" };
        std::thread::scope(|scope| {
            for stream in self.listener.incoming() {
                let stream = stream?;
                if self.stopped.load(Ordering::Acquire) {
                    break;
                }
                let mut local = Local {
                    site,
                    origin: format!("{scheme}://{}", self.address()),
                };
                let tls = tls.cloned();
                scope.spawn(move || {
                    if let Err(error) = connect(&stream, &mut local, tls) {
                        eprintln!("Local connection ended with {error}");
                    }
                });
            }
            Ok(())
        })
    }
}

fn connect(
    mut stream: &TcpStream,
    local: &mut Local<'_>,
    tls: Option<Arc<ServerConfig>>,
) -> io::Result<()> {
    stream.set_write_timeout(Some(Duration::from_secs(60)))?;
    stream.set_nodelay(true)?;
    match tls {
        Some(config) => {
            let mut session = ServerConnection::new(config).map_err(io::Error::other)?;
            let mut socket = stream;
            let mut secure = Stream::new(&mut session, &mut socket);
            relay(stream, &mut secure, local)
        }
        None => relay(stream, &mut stream, local),
    }
}

fn relay(
    socket: &TcpStream,
    stream: &mut (impl Read + Write),
    site: &mut Local<'_>,
) -> io::Result<()> {
    let mut random = File::open("/dev/urandom")?;
    let clock = Instant::now();
    let (mut net, mut device, peer, mut server) = net::open();
    let budget = NonZeroUsize::new(32).unwrap();
    loop {
        let now = clock.elapsed().as_micros() as u64;
        let tick = Tick::from_micros(now.cast_signed());
        net.poll(tick, &mut device);
        match server
            .drive(Time(now), &mut net, site, budget)
            .map_err(io::Error::other)?
        {
            Turn::Request(ready) => {
                ready.answer(site, visit(&mut random)?);
                continue;
            }
            Turn::More => continue,
            Turn::Idle => (),
        }
        let status = net.tcp(&peer).status().map_err(io::Error::other)?;
        if status.can_recv {
            let mut tcp = net.tcp_mut(&peer);
            let bytes = tcp.peek(usize::MAX).map_err(io::Error::other)?;
            stream.write_all(bytes)?;
            stream.flush()?;
            let n = bytes.len();
            tcp.consume(n).map_err(io::Error::other)?;
            continue;
        }
        if device.queued() != 0 {
            continue;
        }
        if !status.may_recv {
            return Ok(());
        }
        if !status.can_send {
            continue;
        }
        // Only block on local input when both the server and network are idle.
        let wake = server.wake().map_or(u64::MAX, |t| t.0.saturating_sub(now));
        let delay = net
            .poll_delay(tick)
            .map_or(wake, |d| wake.min(d.total_micros()));
        if delay == 0 {
            continue;
        }
        socket.set_read_timeout(Some(Duration::from_micros(delay)))?;
        let mut tcp = net.tcp_mut(&peer);
        match stream.read(tcp.reserve().map_err(io::Error::other)?) {
            Ok(0) => tcp.shutdown().map_err(io::Error::other)?,
            Ok(n) => tcp.commit(n).map_err(io::Error::other)?,
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                ) => {}
            Err(error) => return Err(error),
        }
    }
}

fn visit(random: &mut File) -> io::Result<Visit<'static>> {
    let mut bytes = [0; 32];
    random.read_exact(&mut bytes)?;
    let time = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    Ok(Visit {
        user: None,
        random: bytes,
        unix_seconds: time.as_secs().cast_signed(),
    })
}
