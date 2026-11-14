//! One measured connection: a fresh server, one lasso sent through the
//! gate over a world TCP connection until the input reaches its size, and
//! the server's CPU and memory read from its scope.

use fictionet::Cx;
use fictionet::prelude::*;
use fictionet::stdlib::network::ConnError;
use fictionet::stdlib::network::tcp;
use serde::{Deserialize, Serialize};
use std::net::SocketAddr;
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};

use crate::gate::{Gate, ServerView, Verdict};
use crate::motif::Lasso;
use crate::target::{self, Dirs, Sandbox, Server, Target};

/// How long a step may wait for the server before the run ends as stalled.
const STALL: Duration = Duration::from_secs(5);
/// The longest a run may send.
const SEND_LIMIT: Duration = Duration::from_secs(300);
/// After sending, the server counts as done once its scope has used less
/// than `IDLE_CPU` in `IDLE_FOR`.
const IDLE_FOR: Duration = Duration::from_millis(300);
const IDLE_CPU: u64 = 1_000;
const DRAIN_LIMIT: Duration = Duration::from_secs(20);

/// Why sending stopped.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", content = "detail")]
pub enum Ending {
    /// The input reached its size.
    Complete,
    /// The server sent GOAWAY with this code.
    GoAway(u32),
    /// The server closed the connection, or reset it.
    Closed,
    /// The next step waited longer than `STALL` for the server.
    Stalled(String),
    /// The next step broke a rule.
    Illegal(String),
    /// Sending took longer than `SEND_LIMIT`.
    TimedOut,
    /// The server process died (its scope's memory cap, or a crash).
    ServerDied,
}

/// One run, as recorded.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Record {
    pub target: String,
    pub lasso: String,
    pub spec: Lasso,
    /// The size the run aimed for, in lasso bytes.
    pub size: u64,
    pub ending: Ending,
    /// Lasso bytes sent (frames of the lead and body).
    pub lasso_bytes: u64,
    /// Body repetitions sent in full.
    pub repetitions: u64,
    /// Every byte the client wrote, the preface and acknowledgments included.
    pub bytes_written: u64,
    /// Bytes the gate let through when the client model reached its own
    /// limit, after which the gate's own rules went on alone.
    pub model_limit: Option<(u64, String)>,
    pub server: ServerView,
    /// User CPU the server's scope used, in microseconds: the cost every
    /// slope is computed from. Kernel time is kept apart, because on a
    /// shared machine it also holds the reclaim other jobs' memory
    /// pressure charges to whoever allocates.
    pub cpu_us: u64,
    /// Kernel CPU the scope used, in microseconds.
    pub system_us: u64,
    /// The most the scope held above what it held before the connection.
    pub peak_bytes: i64,
    /// What it held above that when the client stopped sending.
    pub held_bytes: i64,
    /// Bytes the server had not read when the client stopped sending.
    #[serde(default)]
    pub unread_at_end: u64,
    /// Bytes the server still had not read once it went idle: input it
    /// stopped taking.
    #[serde(default)]
    pub unread: u64,
    /// What it held above that after the client closed the connection.
    pub after_close_bytes: i64,
    pub oom_killed: bool,
    pub send_ms: u64,
    pub total_ms: u64,
    /// The machine's one-minute load average at the start.
    pub load: f64,
    /// Memory pressure on the machine at the start, as `some avg10` in percent.
    pub memory_pressure: f64,
    /// How long the run waited for room below the slice's memory.high.
    pub headroom_wait_ms: u64,
}

/// Runs `lasso` against a fresh `t` until it has sent `size` lasso bytes.
#[allow(clippy::too_many_arguments)]
pub async fn run(
    fcx: &Cx,
    endpoint: &tcp::Endpoint,
    dirs: &Dirs,
    t: &Target,
    sandbox: &Sandbox,
    serial: u64,
    lasso: &Lasso,
    size: u64,
) -> Result<Record, fictionet::Error> {
    // Start only when the shared slice has room for a server at its cap
    // below the slice's memory.high, so the server is not throttled for
    // memory other jobs hold.
    let waiting = Instant::now();
    let mut told = false;
    while let Some((now, high)) = target::slice_memory()
        && now + target::SERVER_MEMORY_BYTES > high
    {
        if !told {
            eprintln!(
                "waiting: the slice holds {} MiB of its {} MiB memory.high",
                now >> 20,
                high >> 20
            );
            told = true;
        }
        fcx.sleep(Duration::from_secs(5)).await?;
    }
    let headroom_wait_ms = waiting.elapsed().as_millis() as u64;
    let start = Instant::now();
    let load = target::load();
    let memory_pressure = target::memory_pressure();
    let mut server = Server::start(dirs, t, sandbox, serial)?;
    let addr: SocketAddr = format!("{}:{}", target::SANDBOX_ADDR, target::PORT).parse()?;
    let connection = loop {
        match fcx.run(endpoint.connect(fcx, addr)).await {
            Ok(c) => break c,
            Err(ConnError::Refused) if start.elapsed() < Duration::from_secs(60) => {
                if !server.alive() {
                    return Err(fictionet::Error::msg(format!("{} exited at start", t.name)));
                }
                fcx.sleep(Duration::from_millis(10)).await?;
            }
            Err(e) => return Err(e.into()),
        }
    };
    let base = server.memory();
    server.reset_peak();
    let base_cpu = server.cpu_us();
    let base_system = server.system_us();
    let io = connection.into_tokio(fcx);
    let (mut rd, mut wr) = tokio::io::split(io);
    let mut gate = Gate::new();
    let mut rbuf = vec![0u8; 64 << 10];

    let preface = gate.preface().map_err(fictionet::Error::msg)?;
    wr.write_all(&preface).await?;
    let mut written = preface.len() as u64;
    let handshake = Instant::now();
    let mut ending = None;
    while !gate.view.settings_seen {
        if handshake.elapsed() > Duration::from_secs(5) {
            ending = Some(Ending::Stalled("the server's SETTINGS".into()));
            break;
        }
        tokio::select! {
            r = rd.read(&mut rbuf) => match r {
                Ok(0) | Err(_) => { ending = Some(Ending::Closed); break; }
                Ok(n) => gate.on_server(&rbuf[..n]),
            },
            _ = fcx.sleep(Duration::from_millis(50)) => {}
        }
    }

    let sending = Instant::now();
    let mut buf: Vec<u8> = Vec::new();
    let mut pos = 0usize;
    let mut index = 0usize;
    let mut lasso_bytes = 0u64;
    let mut waiting: Option<(Instant, &'static str)> = None;
    let lead = lasso.lead.len();
    let body = lasso.body.len();
    while ending.is_none() {
        if pos == buf.len() {
            buf.clear();
            pos = 0;
        }
        buf.extend(gate.take_owed());
        while buf.len() - pos < (64 << 10) {
            let at_boundary = index >= lead && (index - lead).is_multiple_of(body);
            if at_boundary && lasso_bytes >= size {
                break;
            }
            match gate.step(lasso.step(index)) {
                Verdict::Send(frame) => {
                    lasso_bytes += frame.len() as u64;
                    buf.extend_from_slice(&frame);
                    index += 1;
                    waiting = None;
                }
                Verdict::Wait(why) => {
                    waiting.get_or_insert((Instant::now(), why));
                    break;
                }
                Verdict::Illegal(why) => {
                    ending = Some(Ending::Illegal(why));
                    break;
                }
            }
        }
        let at_boundary = index >= lead && (index - lead).is_multiple_of(body);
        let done = at_boundary && lasso_bytes >= size;
        if pos == buf.len() {
            if done {
                ending = Some(Ending::Complete);
                break;
            }
            if ending.is_some() {
                break;
            }
            if let Some((since, why)) = waiting
                && since.elapsed() > STALL
            {
                ending = Some(Ending::Stalled(why.into()));
                break;
            }
        }
        if sending.elapsed() > SEND_LIMIT {
            ending = Some(Ending::TimedOut);
            break;
        }
        tokio::select! {
            r = rd.read(&mut rbuf) => match r {
                Ok(0) | Err(_) => ending = Some(Ending::Closed),
                Ok(n) => {
                    gate.on_server(&rbuf[..n]);
                    if let Some((_, code)) = gate.view.goaway {
                        ending = Some(Ending::GoAway(code));
                    }
                }
            },
            w = wr.write(&buf[pos..]), if pos < buf.len() => match w {
                Ok(n) => { pos += n; written += n as u64; }
                Err(_) => ending = Some(Ending::Closed),
            },
            _ = fcx.sleep(Duration::from_millis(20)), if waiting.is_some() => {}
        }
    }
    let send_ms = sending.elapsed().as_millis() as u64;
    let held = server.memory() as i64 - base as i64;
    let unread_at_end = server.unread();

    // Let the server finish what the input started, reading what it sends.
    let draining = Instant::now();
    let mut mark = (Instant::now(), server.cpu_us());
    let mut open = !matches!(ending, Some(Ending::Closed));
    while draining.elapsed() < DRAIN_LIMIT && server.alive() {
        if mark.0.elapsed() >= IDLE_FOR {
            let now = server.cpu_us();
            if now.saturating_sub(mark.1) < IDLE_CPU {
                break;
            }
            mark = (Instant::now(), now);
        }
        if open {
            tokio::select! {
                r = rd.read(&mut rbuf) => match r {
                    Ok(0) | Err(_) => open = false,
                    Ok(n) => gate.on_server(&rbuf[..n]),
                },
                _ = fcx.sleep(Duration::from_millis(50)) => {}
            }
        } else {
            fcx.sleep(Duration::from_millis(50)).await?;
        }
    }
    let oom_killed = server.oom_killed();
    let unread = server.unread();
    let cpu_us = server.cpu_us().saturating_sub(base_cpu);
    let system_us = server.system_us().saturating_sub(base_system);
    let peak_bytes = server.peak() as i64 - base as i64;
    let mut ending = ending.unwrap_or(Ending::Complete);
    if !server.alive() {
        ending = Ending::ServerDied;
    }
    drop(rd);
    drop(wr);
    fcx.sleep(Duration::from_millis(200)).await?;
    let after_close = server.memory() as i64 - base as i64;
    let record = Record {
        target: t.name.into(),
        lasso: lasso.to_string(),
        spec: lasso.clone(),
        size,
        ending,
        lasso_bytes,
        repetitions: (index.saturating_sub(lead) / body) as u64,
        bytes_written: written,
        model_limit: gate.model_limit.clone(),
        server: gate.view.clone(),
        cpu_us,
        system_us,
        peak_bytes,
        held_bytes: held,
        unread_at_end,
        unread,
        after_close_bytes: after_close,
        oom_killed,
        send_ms,
        total_ms: start.elapsed().as_millis() as u64,
        load,
        memory_pressure,
        headroom_wait_ms,
    };
    drop(server);
    Ok(record)
}
