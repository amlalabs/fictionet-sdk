//! The runners over a simulated network: a TCP client and server, and UDP
//! sockets, on two machines joined by a link. The tests check what the
//! peers see and how a run ends, never fixed bytes.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::future::poll_fn;
use std::net::{IpAddr, Ipv4Addr};
use std::pin::pin;

use std::sync::Arc;

use super::live::READ;
use super::*;
use fictionet::run::{datagrams, stream};
use fictionet::stdlib::layer::framed_echo::{frames, read, stack, wire};
use fictionet::stdlib::layer::{Env, ScopeSource, StreamCommand, StreamEvent};
use fictionet::stdlib::network::{ConnError, Transport};
use fictionet::stdlib::network::{
    Connection, ConnectionExt, DatagramSocket, DatagramSocketExt, ip, tcp, udp,
};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::Env as WorldEnv;
use fictionet::{Cx, RunWork};
use fictionet::{Seed, block_on, lab, pair};

const SERVER: Ipv4Addr = Ipv4Addr::new(10, 9, 0, 1);
const CLIENT: Ipv4Addr = Ipv4Addr::new(10, 9, 0, 2);
const PORT: u16 = 7;
/// The idle limit of a datagram run whose test is about something else: an
/// hour of lab time, far past the few seconds any of these runs lasts, so
/// the limit never ends one.
const PAST_THE_RUN: DatagramLimits = DatagramLimits {
    idle: Duration::from_secs(3600),
};

struct Machine {
    tcp: tcp::Endpoint,
    udp: udp::Endpoint,
}

/// The server's machine and the client's.
fn machines(fcx: &Cx) -> (Machine, Machine) {
    let (a, b) = pair();
    let machine = |side, addr: Ipv4Addr| {
        let (t, u, _icmp, _other) = ip::split_protocols(fcx, side);
        Machine {
            tcp: tcp::endpoint(fcx, t, IpAddr::V4(addr)),
            udp: udp::endpoint(fcx, u, IpAddr::V4(addr)),
        }
    };
    (machine(a, SERVER), machine(b, CLIENT))
}

fn server_addr() -> SocketAddr {
    SocketAddr::new(IpAddr::V4(SERVER), PORT)
}

/// Reads `conn` until the server ends its direction.
async fn read_to_end(fcx: &Cx, conn: &mut tcp::TcpConnection) -> Result<Vec<u8>, ConnError> {
    let mut got = Vec::new();
    let mut buf = [0u8; 512];
    loop {
        let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
        if n == 0 {
            return Ok(got);
        }
        got.extend_from_slice(&buf[..n]);
    }
}

/// Accepts one connection and runs the stack `make` gives over it, while
/// `client` runs on the other machine. Returns how the server's run ended.
fn serve_one<L, F, Fut>(
    limits: StreamLimits,
    budget: Budget,
    make: impl FnOnce(&ScopeSource) -> L + Send + 'static,
    client: F,
) -> Result<StreamEnd, String>
where
    L: Layer<Lower = ByteStream, Upper = Top> + Send + 'static,
    L::Work: RunWork<Output = L::Done>,
    L::Report: Send,
    L::Error: core::fmt::Debug + Send,
    F: FnOnce(Cx, tcp::Endpoint) -> Fut + Send + 'static,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    let ended = Arc::new(fictionet::sync::Mutex::new(None));
    let slot = ended.clone();
    block_on(lab(Seed::from_u64(1), move |fcx| async move {
        let (server, client_machine) = machines(&fcx);
        let mut listener = server.tcp.listen(PORT)?;
        let client = fcx.spawn(move |fcx| client(fcx, client_machine.tcp));
        let conn = fcx.run(listener.accept(&fcx)).await?;
        let info = ConnInfo::new(1, conn.local_addr(), conn.peer_addr());
        let ended = fcx
            .run(stream(
                &fcx,
                conn,
                &info,
                make(fcx.child_scopes()),
                budget,
                limits,
                |_| {},
            ))
            .await;
        *slot.lock() = Some(ended.map_err(|e| format!("{e:?}")));
        client.join(&fcx).await?;
        // The machines run until the world stops.
        fcx.cancel();
        Ok(())
    }))
    .expect("the run finishes");
    let ended = ended.lock().take();
    ended.expect("the server ran")
}

#[test]
fn a_framed_stack_answers_over_tcp_and_finishes_when_the_client_ends() {
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        let sent = frames(5);
        fcx.until_cancelled(conn.write_all(&wire(&sent))).await?;
        fcx.until_cancelled(conn.shutdown()).await?;
        let got = read_to_end(&fcx, &mut conn).await?;
        assert_eq!(read(&got), sent, "every frame comes back, then the end");
        Ok(())
    };
    let ended = serve_one(
        StreamLimits::default(),
        Budget::unlimited(),
        move |_| stack(),
        client,
    );
    assert_eq!(ended, Ok(StreamEnd::Finished));
}

/// A TCP connection hands what it received over as the chunks it came up
/// in, and sends pieces of a chunk the caller gives it: the stream runner
/// moves bytes both ways without copying them.
#[test]
fn tcp_hands_received_chunks_over_and_sends_pieces_of_chunks() {
    use fictionet::stdlib::network::Read;
    let request = vec![7u8; 3000];
    let reply = vec![9u8; 3000];
    let (sent, expected) = (request.clone(), reply.clone());
    block_on(lab(Seed::from_u64(1), move |fcx| async move {
        let (server, client_machine) = machines(&fcx);
        let mut listener = server.tcp.listen(PORT)?;
        let client = fcx.spawn(move |fcx| async move {
            let mut conn = fcx
                .run(client_machine.tcp.connect(&fcx, server_addr()))
                .await?;
            fcx.until_cancelled(conn.write_all(&sent)).await?;
            fcx.until_cancelled(conn.shutdown()).await?;
            assert_eq!(read_to_end(&fcx, &mut conn).await?, expected);
            Ok(())
        });
        let mut conn = fcx.run(listener.accept(&fcx)).await?;
        let budget = Budget::new(request.len());
        let mut got = Vec::new();
        let mut buf = vec![0u8; 1024];
        loop {
            match poll_fn(|cx| {
                fcx.poll_unless_cancelled(cx, |env| conn.poll_read_owned(env, &mut buf))
            })
            .await?
            {
                Read::Copied(0) => break,
                Read::Copied(n) => panic!("{n} bytes were copied out of the chunks"),
                Read::Owned(mut chunk) => {
                    assert!(!chunk.is_empty() && chunk.len() <= buf.len());
                    assert!(chunk.repay(&budget));
                    got.extend_from_slice(&chunk);
                }
            }
        }
        assert_eq!(got, request);
        assert_eq!(budget.used(), 0, "every handed chunk was released");
        let mut reply = Chunk::unpaid(reply);
        while !reply.is_empty() {
            let n = poll_fn(|cx| {
                fcx.poll_unless_cancelled(cx, |env| conn.poll_write_chunk(env, &reply))
            })
            .await?;
            reply.advance(n);
        }
        fcx.until_cancelled(conn.shutdown()).await?;
        client.join(&fcx).await?;
        fcx.cancel();
        Ok(())
    }))
    .expect("the run finishes");
}

#[test]
fn an_idle_connection_has_its_input_ended_after_its_answers() {
    let limits = StreamLimits {
        idle: Some(Duration::from_millis(300)),
        ..StreamLimits::default()
    };
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        let sent = frames(1);
        fcx.until_cancelled(conn.write_all(&wire(&sent))).await?;
        let got = read_to_end(&fcx, &mut conn).await?;
        assert_eq!(read(&got), sent, "the answer comes before the end");
        Ok(())
    };
    let ended = serve_one(limits, Budget::unlimited(), move |_| stack(), client);
    assert_eq!(ended, Ok(StreamEnd::Idle));
}

/// Writes `left` bytes as soon as it runs, a chunk at a time.
#[derive(fictionet_buf::Audit)]
struct Loud {
    left: usize,
}

impl Layer for Loud {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        _event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        let n = self.left.min(64 * 1024);
        self.left -= n;
        (n > 0).then(|| StreamCommand::Write(Chunk::unpaid(vec![b'x'; n])))
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// Takes the first bytes, then refuses input until its own timer goes off
/// `pause` later. Notes when it took the first bytes and when its input
/// ended, and ends its direction then.
#[derive(fictionet_buf::Audit)]
struct Pauses {
    pause: Duration,
    until: Option<Instant>,
    seen: Arc<fictionet::sync::Mutex<(Option<Instant>, Option<Instant>)>>,
    end_sent: bool,
}

impl Layer for Pauses {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        let mut seen = self.seen.lock();
        match event {
            StreamEvent::Data(_) if self.until.is_some() => return Ok(Admit::Blocked(event)),
            StreamEvent::Data(_) if seen.0.is_none() => {
                seen.0 = Some(env.now());
                // A pause of nothing is no pause: the next bytes go in now.
                if !self.pause.is_zero() {
                    let until = env.now() + self.pause;
                    self.until = Some(until);
                    let _ = env.arm((), until);
                }
            }
            StreamEvent::Ended => seen.1 = Some(env.now()),
            _ => {}
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn on_timer(&mut self, _env: &mut Env<'_, Infallible>, _timer: ()) -> Result<(), Infallible> {
        self.until = None;
        Ok(())
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        if self.seen.lock().1.is_some() && !self.end_sent {
            self.end_sent = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// The idle limit counts only time the runner spends waiting for the
/// client. While the stack refuses input the runner does not read, so the
/// client gets the whole idle time again once the stack takes it.
#[test]
fn the_idle_clock_restarts_when_the_stack_takes_input_again() {
    let idle = Duration::from_millis(300);
    let pause = Duration::from_millis(1_000);
    let limits = StreamLimits {
        idle: Some(idle),
        ..StreamLimits::default()
    };
    let seen = Arc::new(fictionet::sync::Mutex::new((None, None)));
    let kept = seen.clone();
    let pauses = move || Pauses {
        pause,
        until: None,
        seen: kept,
        end_sent: false,
    };
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.until_cancelled(conn.write_all(b"a")).await?;
        fcx.sleep_until(fcx.now() + Duration::from_millis(50))
            .await?;
        // The runner reads this, and the stack refuses it until its timer.
        fcx.until_cancelled(conn.write_all(b"b")).await?;
        read_to_end(&fcx, &mut conn).await?;
        Ok(())
    };
    let ended = serve_one(limits, Budget::unlimited(), move |_| pauses(), client);
    assert_eq!(ended, Ok(StreamEnd::Idle));
    let (first, over) = *seen.lock();
    let (first, over) = (first.expect("data came"), over.expect("input ended"));
    assert!(
        over.since_start() >= first.since_start() + pause + idle,
        "input ended {:?} after the stack took input again, before the idle limit",
        over.since_start()
            .saturating_sub(first.since_start() + pause)
    );
}

/// What [`Ticks`] saw: when it last wrote, and when its input ended.
type TickSeen = Arc<fictionet::sync::Mutex<(Option<Instant>, Option<Instant>)>>;

/// Writes one byte every `every` on its own timer, `left` times, then
/// ends its direction. Notes when it last wrote and when its input ended.
#[derive(fictionet_buf::Audit)]
struct Ticks {
    every: Duration,
    left: usize,
    next: Option<Instant>,
    due: bool,
    seen: TickSeen,
    end_sent: bool,
}

impl Layer for Ticks {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if matches!(event, StreamEvent::Ended) {
            self.seen.lock().1.get_or_insert(env.now());
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        if self.left > 0 && self.next.is_none() && !self.due {
            let next = env.now() + self.every;
            self.next = Some(next);
            let _ = env.arm((), next);
        }
        Ok(false)
    }

    fn on_timer(&mut self, _env: &mut Env<'_, Infallible>, _timer: ()) -> Result<(), Infallible> {
        self.next = None;
        self.due = true;
        Ok(())
    }

    fn take_command(&mut self, env: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        if self.due {
            self.due = false;
            self.left -= 1;
            self.seen.lock().0 = Some(env.now());
            return Some(StreamCommand::Write(Chunk::unpaid(vec![b'.'])));
        }
        if self.left == 0 && !self.end_sent {
            self.end_sent = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// A connection is idle only when no byte moved either way: one whose
/// stack keeps sending, more often than the idle limit, to a client that
/// never speaks, is not ended as idle while it sends.
#[test]
fn a_connection_that_only_sends_is_never_idle() {
    let idle = Duration::from_millis(300);
    let every = Duration::from_millis(200);
    let limits = StreamLimits {
        idle: Some(idle),
        ..StreamLimits::default()
    };
    let seen: TickSeen = Arc::default();
    let kept = seen.clone();
    let ticks = move || Ticks {
        every,
        left: 5,
        next: None,
        due: false,
        seen: kept,
        end_sent: false,
    };
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        let got = read_to_end(&fcx, &mut conn).await?;
        assert_eq!(got.len(), 5, "every byte arrives");
        Ok(())
    };
    let ended = serve_one(limits, Budget::unlimited(), move |_| ticks(), client);
    let (last, over) = *seen.lock();
    let (last, over) = (last.expect("it wrote"), over.expect("input ended"));
    assert!(
        over >= last,
        "input ended at {:?}, while the stack was still sending (last byte at {:?})",
        over.since_start(),
        last.since_start()
    );
    // The client closes once it has every byte: the run finishes, never idle.
    assert_eq!(ended, Ok(StreamEnd::Finished));
}

/// Bytes from the client start the idle time again, even when the stack
/// writes nothing back: a client that speaks just inside the limit keeps
/// its connection for a whole limit after it last spoke.
#[test]
fn the_idle_clock_restarts_when_the_client_speaks() {
    let idle = Duration::from_millis(300);
    let later = Duration::from_millis(250);
    let limits = StreamLimits {
        idle: Some(idle),
        ..StreamLimits::default()
    };
    let seen = Arc::new(fictionet::sync::Mutex::new((None, None)));
    let kept = seen.clone();
    // No pause: the stack takes every byte and writes none.
    let quiet = move || Pauses {
        pause: Duration::ZERO,
        until: None,
        seen: kept,
        end_sent: false,
    };
    let client = move |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.until_cancelled(conn.write_all(b"a")).await?;
        fcx.sleep_until(fcx.now() + later).await?;
        fcx.until_cancelled(conn.write_all(b"b")).await?;
        read_to_end(&fcx, &mut conn).await?;
        Ok(())
    };
    let ended = serve_one(limits, Budget::unlimited(), move |_| quiet(), client);
    assert_eq!(ended, Ok(StreamEnd::Idle));
    let (first, over) = *seen.lock();
    let (first, over) = (first.expect("data came"), over.expect("input ended"));
    assert!(
        over.since_start() >= first.since_start() + later + idle,
        "input ended {:?} after the first bytes, within the idle limit of the last",
        over.since_start().saturating_sub(first.since_start())
    );
}

#[test]
fn a_client_that_stops_reading_times_out() {
    let limits = StreamLimits {
        idle: None,
        write_timeout: Some(Duration::from_millis(300)),
    };
    let loud = || Loud { left: 64 << 20 };
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        // Connects and never reads, holding the connection open until
        // well after the server's limit.
        let conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.sleep_until(fcx.now() + Duration::from_secs(5)).await?;
        drop(conn);
        Ok(())
    };
    let ended = serve_one(limits, Budget::unlimited(), move |_| loud(), client);
    assert_eq!(ended, Ok(StreamEnd::Conn(ConnError::TimedOut)));
}

/// Writes forever, takes everything, and notes when it heard a reset.
#[derive(fictionet_buf::Audit)]
struct Floods {
    reset_at: Arc<fictionet::sync::Mutex<Option<Instant>>>,
}

impl Layer for Floods {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if matches!(event, StreamEvent::Reset) {
            self.reset_at.lock().get_or_insert(env.now());
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        Some(StreamCommand::Write(Chunk::unpaid(vec![b'x'; 64 * 1024])))
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// Input is no sign the client reads: a client that keeps sending while it
/// reads nothing still runs into the write limit.
#[test]
fn a_client_that_sends_but_never_reads_times_out() {
    let limit = Duration::from_millis(300);
    let trickle = Duration::from_secs(3);
    let limits = StreamLimits {
        idle: None,
        write_timeout: Some(limit),
    };
    let reset_at = Arc::new(fictionet::sync::Mutex::new(None));
    let seen = reset_at.clone();
    let floods = move || Floods { reset_at: seen };
    let client = move |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        // One byte every 200 ms, never reading, until the server gives up.
        let until = fcx.now() + trickle;
        while fcx.now() < until {
            if fcx.until_cancelled(conn.write_all(b"x")).await.is_err() {
                break;
            }
            fcx.sleep_until(fcx.now() + Duration::from_millis(200))
                .await?;
        }
        // Then quiet, still holding the connection.
        fcx.sleep_until(fcx.now() + Duration::from_secs(5)).await?;
        drop(conn);
        Ok(())
    };
    let ended = serve_one(limits, Budget::unlimited(), move |_| floods(), client);
    assert_eq!(ended, Ok(StreamEnd::Conn(ConnError::TimedOut)));
    let reset_at = reset_at.lock().expect("the stack heard the reset");
    assert!(
        reset_at.since_start() < trickle,
        "the server gave up at {:?}, only once the client stopped sending",
        reset_at.since_start()
    );
}

#[test]
fn a_client_reset_ends_the_run() {
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        // Part of a frame, then a reset.
        fcx.until_cancelled(conn.write_all(&wire(&frames(1))[..5]))
            .await?;
        conn.reset();
        Ok(())
    };
    let ended = serve_one(
        StreamLimits::default(),
        Budget::unlimited(),
        move |_| stack(),
        client,
    );
    assert!(
        matches!(ended, Ok(StreamEnd::Conn(_))),
        "the run ends with the connection: {ended:?}"
    );
}

/// A budget whose whole limit is smaller than the read buffer can never
/// pay for it: the run waits for memory with nothing else outstanding,
/// which is idle, so the idle limit ends it.
#[test]
fn a_budget_smaller_than_the_read_buffer_waits_until_the_idle_limit() {
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.until_cancelled(conn.write_all(&wire(&frames(1))))
            .await?;
        // The server lets the connection go without an answer.
        let got = read_to_end(&fcx, &mut conn).await.unwrap_or_default();
        assert!(got.is_empty(), "nothing is answered");
        Ok(())
    };
    let budget = Budget::new(READ - 1);
    let limits = StreamLimits {
        idle: Some(Duration::from_millis(100)),
        ..StreamLimits::default()
    };
    let ended = serve_one(limits, budget, move |_| stack(), client);
    assert_eq!(ended, Ok(StreamEnd::Idle));
}

/// Bytes read that the budget has no room to pay a copy of go to the stack
/// in the read buffer that paid for them, and the next read waits for
/// memory instead of ending the run: once memory frees, every frame is
/// answered and the run finishes.
#[test]
fn bytes_read_without_room_wait_for_memory() {
    let budget = Budget::new(1 << 20);
    let hogged = budget.clone();
    let client = move |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        // One frame answered: the server runs, with its read buffer.
        let first = frames(1);
        fcx.until_cancelled(conn.write_all(&wire(&first))).await?;
        let mut got = vec![0u8; wire(&first).len()];
        let mut filled = 0;
        while filled < got.len() {
            let n = fcx.until_cancelled(conn.read(&mut got[filled..])).await?;
            assert!(n > 0, "the server answers before it ends");
            filled += n;
        }
        assert_eq!(read(&got), first);
        // Nothing is left for the bytes the server reads next.
        let hog = hogged.charge(hogged.limit() - hogged.used()).unwrap();
        let rest = frames(40);
        fcx.until_cancelled(conn.write_all(&wire(&rest))).await?;
        fcx.until_cancelled(conn.shutdown()).await?;
        fcx.sleep(Duration::from_millis(50)).await?;
        drop(hog);
        let got = read_to_end(&fcx, &mut conn).await?;
        assert_eq!(read(&got), rest, "every frame comes back once memory frees");
        Ok(())
    };
    let ended = serve_one(StreamLimits::default(), budget, move |_| stack(), client);
    assert_eq!(ended, Ok(StreamEnd::Finished));
}

/// A budget with room for the stack but not, at the start, for the read
/// buffer: the run waits for memory instead of ending, and once another
/// holder frees memory within the idle limit the bytes the client sent at
/// the start are read and answered.
#[test]
fn the_first_read_buffer_waits_for_memory() {
    let budget = Budget::new(1 << 20);
    let hog = budget.charge(budget.limit() - READ / 2).unwrap();
    let idle = Duration::from_millis(100);
    let limits = StreamLimits {
        idle: Some(idle),
        ..StreamLimits::default()
    };
    let client = move |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        let sent = frames(3);
        fcx.until_cancelled(conn.write_all(&wire(&sent))).await?;
        // Part of the idle limit passes with the server waiting for memory.
        fcx.sleep(idle / 2).await?;
        drop(hog);
        let mut got = vec![0u8; wire(&sent).len()];
        let mut filled = 0;
        while filled < got.len() {
            let n = fcx.until_cancelled(conn.read(&mut got[filled..])).await?;
            assert!(n > 0, "the server answers before it ends");
            filled += n;
        }
        assert_eq!(
            read(&got),
            sent,
            "every frame is answered once memory frees"
        );
        fcx.until_cancelled(conn.shutdown()).await?;
        read_to_end(&fcx, &mut conn).await?;
        Ok(())
    };
    let ended = serve_one(limits, budget, move |_| stack(), client);
    assert_eq!(ended, Ok(StreamEnd::Finished));
}

/// Counts each sender's datagrams and answers each with the count so far:
/// what it keeps between datagrams is the conversation.
#[derive(Default, fictionet_buf::Audit)]
struct Counter {
    seen: BTreeMap<SocketAddr, u64>,
    reply: Option<Datagram<SocketAddr>>,
}

impl Layer for Counter {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
        match event {
            DatagramEvent::Datagram(d) if self.reply.is_some() => {
                Ok(Admit::Blocked(DatagramEvent::Datagram(d)))
            }
            DatagramEvent::Datagram(d) => {
                let from = *d.meta();
                let count = self.seen.entry(from).or_default();
                *count += 1;
                let payload = Chunk::unpaid(count.to_be_bytes().to_vec());
                self.reply = Some(Datagram::new(payload, from));
                Ok(Admit::Taken)
            }
            DatagramEvent::Ended | DatagramEvent::Sent(_) => Ok(Admit::Taken),
        }
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        self.reply.take().map(DatagramCommand::Send)
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// Sends `payload` from `socket` and reads the count that comes back.
async fn ask(fcx: &Cx, socket: &mut udp::Socket, payload: &[u8]) -> fictionet::Result<u64> {
    socket.send_to(payload, server_addr());
    let (reply, from) = fcx.until_cancelled(socket.recv()).await?;
    assert_eq!(from, server_addr(), "the answer comes from the server");
    let count: [u8; 8] = reply.try_into().expect("a count is eight bytes");
    Ok(u64::from_be_bytes(count))
}

#[test]
fn datagrams_reach_one_conversation_and_answers_go_to_each_sender() {
    block_on(lab(Seed::from_u64(2), |fcx| async move {
        let (server, client) = machines(&fcx);
        let socket = server.udp.bind(PORT)?;
        fcx.spawn(move |fcx| async move {
            let end = fcx
                .run(datagrams(
                    &fcx,
                    socket,
                    server_addr(),
                    Counter::default(),
                    Budget::unlimited(),
                    PAST_THE_RUN,
                    |_| {},
                ))
                .await?;
            assert_eq!(end, DatagramEnd::Finished);
            Ok(())
        });
        let mut a = client.udp.bind(0)?;
        let mut b = client.udp.bind(0)?;
        assert_eq!(ask(&fcx, &mut a, b"one").await?, 1);
        assert_eq!(
            ask(&fcx, &mut a, b"").await?,
            2,
            "an empty datagram is a datagram"
        );
        assert_eq!(
            ask(&fcx, &mut b, b"one").await?,
            1,
            "each sender has its own count"
        );
        assert_eq!(
            ask(&fcx, &mut a, b"three").await?,
            3,
            "the conversation lasts"
        );
        fcx.cancel();
        Ok(())
    }))
    .expect("the run finishes");
}

/// A socket that is already closed, counting what is sent from it.
struct ClosedSocket {
    sent: Arc<fictionet::sync::Mutex<usize>>,
}

impl<S: 'static, P: 'static> DatagramSocket<S, P> for ClosedSocket {
    fn poll_recv(
        &mut self,
        _: &mut WorldEnv<'_, S, P>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
        Poll::Ready(Err(RecvError::Closed))
    }

    fn send_to(&mut self, _: &mut WorldEnv<'_, S, P>, _data: &[u8], _to: SocketAddr) {
        *self.sent.lock() += 1;
    }
}

/// Once its socket closes, sends `left` goodbyes through one slot, one
/// per step of its own.
#[derive(fictionet_buf::Audit)]
struct Goodbyes {
    left: usize,
    closing: bool,
    slot: Option<Datagram<SocketAddr>>,
}

#[test]
fn datagram_send_completion_releases_the_next_send() {
    #[derive(fictionet_buf::Audit)]
    struct CompletionGate {
        handed: u64,
        completed: u64,
        ended: bool,
        socket_sends: Arc<fictionet::sync::Mutex<usize>>,
    }
    impl Layer for CompletionGate {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: DatagramEvent<SocketAddr>,
        ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            if let DatagramEvent::Sent(n) = event {
                self.completed += n;
                assert!(self.completed <= self.handed);
                assert_eq!(self.completed as usize, *self.socket_sends.lock());
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
        ) -> Option<DatagramCommand<SocketAddr>> {
            if self.ended || self.completed != self.handed {
                return None;
            }
            if self.completed == 3 {
                self.ended = true;
                return Some(DatagramCommand::End);
            }
            let data = vec![17; self.handed as usize];
            self.handed += 1;
            Some(DatagramCommand::Send(
                Datagram::new(Chunk::unpaid(data), server_addr()).with_completion(),
            ))
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }
    let sent = Arc::new(fictionet::sync::Mutex::new(0));
    let observed = sent.clone();
    block_on(lab(Seed::from_u64(17), move |fcx| async move {
        let gate = CompletionGate {
            handed: 0,
            completed: 0,
            ended: false,
            socket_sends: sent.clone(),
        };
        let end = fcx
            .run(datagrams(
                &fcx,
                ClosedSocket { sent },
                server_addr(),
                gate,
                Budget::unlimited(),
                PAST_THE_RUN,
                |_| {},
            ))
            .await?;
        assert_eq!(end, DatagramEnd::Finished);
        Ok(())
    }))
    .unwrap();
    assert_eq!(*observed.lock(), 3);
}

impl Layer for Goodbyes {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
        if let DatagramEvent::Ended = event {
            self.closing = true;
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        if !self.closing || self.left == 0 || self.slot.is_some() {
            return Ok(false);
        }
        self.left -= 1;
        self.slot = Some(Datagram::new(Chunk::unpaid(b"bye".to_vec()), server_addr()));
        env.made_output();
        Ok(true)
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        self.slot.take().map(DatagramCommand::Send)
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// When the socket closes the stack sends what it still has, however many
/// rounds that takes the runner.
#[test]
fn a_closed_socket_gets_everything_the_stack_still_has() {
    let sent = Arc::new(fictionet::sync::Mutex::new(0));
    let count = sent.clone();
    block_on(lab(Seed::from_u64(3), move |fcx| async move {
        let socket = ClosedSocket { sent: count };
        let goodbyes = Goodbyes {
            left: 200,
            closing: false,
            slot: None,
        };
        fcx.run(datagrams(
            &fcx,
            socket,
            server_addr(),
            goodbyes,
            Budget::unlimited(),
            PAST_THE_RUN,
            |_| {},
        ))
        .await?;
        Ok(())
    }))
    .expect("the run finishes");
    assert_eq!(*sent.lock(), 200);
}

/// Once its socket closes, sends one goodbye, which it copies onto its
/// budget first.
#[derive(fictionet_buf::Audit)]
struct Goodbye {
    closing: bool,
    said: bool,
}

impl Layer for Goodbye {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
        self.closing |= matches!(event, DatagramEvent::Ended);
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        if !self.closing || self.said {
            return None;
        }
        let payload = Chunk::copy_of(env.budget(), b"bye")?;
        self.said = true;
        Some(DatagramCommand::Send(Datagram::new(payload, server_addr())))
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// When the socket closes while the stack waits for memory to copy what it
/// still has to send, the run waits for that memory and sends it, as it
/// would on an open socket.
#[test]
fn a_closed_socket_waits_for_memory_the_stack_needs_to_send() {
    let sent = Arc::new(fictionet::sync::Mutex::new(0));
    let count = sent.clone();
    block_on(lab(Seed::from_u64(5), move |fcx| async move {
        // Room for the runner's table of work and the goodbye, once the
        // others give it back.
        let budget = Budget::new(4096);
        let others = budget.charge(4096).expect("an empty budget has room");
        fcx.spawn(|fcx| async move {
            fcx.sleep(Duration::from_millis(1)).await?;
            drop(others);
            Ok(())
        });
        let goodbye = Goodbye {
            closing: false,
            said: false,
        };
        let socket = ClosedSocket { sent: count };
        let end = fcx
            .run(datagrams(
                &fcx,
                socket,
                server_addr(),
                goodbye,
                budget,
                PAST_THE_RUN,
                |_| {},
            ))
            .await?;
        assert_eq!(end, DatagramEnd::Finished);
        Ok(())
    }))
    .expect("the run finishes");
    assert_eq!(*sent.lock(), 1, "the goodbye went out once memory freed");
}

/// When the socket closes while the stack waits for memory that never
/// frees to copy its goodbye, nothing else is under way, so the wait is
/// idle: the run ends at its idle limit with the goodbye unsent.
#[test]
fn a_closed_socket_whose_goodbye_never_fits_ends_at_the_idle_limit() {
    let sent = Arc::new(fictionet::sync::Mutex::new(0));
    let count = sent.clone();
    let idle = Duration::from_millis(100);
    block_on(lab(Seed::from_u64(5), move |fcx| async move {
        // Room for the runner's table of work, held by others for good.
        let budget = Budget::new(4096);
        let _others = budget.charge(4096).expect("an empty budget has room");
        let goodbye = Goodbye {
            closing: false,
            said: false,
        };
        let socket = ClosedSocket { sent: count };
        let started = fcx.now();
        let end = fcx
            .run(datagrams(
                &fcx,
                socket,
                server_addr(),
                goodbye,
                budget,
                DatagramLimits { idle },
                |_| {},
            ))
            .await?;
        assert_eq!(end, DatagramEnd::Idle);
        assert!(
            fcx.now() >= started + idle,
            "the run ended at {:?}, within the idle limit",
            fcx.now()
        );
        Ok(())
    }))
    .expect("the run ends");
    assert_eq!(*sent.lock(), 0, "the goodbye never went out");
}

/// Ends its writes immediately, but receives the peer's response afterward.
#[derive(fictionet_buf::Audit)]
struct HalfClosed {
    end: bool,
    received: Arc<fictionet::sync::Mutex<Vec<u8>>>,
}

impl Layer for HalfClosed {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if let StreamEvent::Data(bytes) = event {
            self.received.lock().extend_from_slice(&bytes);
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        std::mem::take(&mut self.end).then_some(StreamCommand::End)
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// Input the stack refuses as closed is over, as it is for an application
/// on a transport child (`session::tests::input_refused_as_closed_is_over`):
/// a stack that also ended its direction finishes without waiting for the
/// idle limit.
#[test]
fn input_refused_as_closed_is_over() {
    let limits = StreamLimits {
        idle: Some(Duration::from_secs(30)),
        ..StreamLimits::default()
    };
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.until_cancelled(conn.write_all(b"x")).await?;
        read_to_end(&fcx, &mut conn).await?;
        let waited = fcx.now().since_start();
        assert!(waited < Duration::from_secs(30), "ended after {waited:?}");
        Ok(())
    };
    let ended = serve_one(
        limits,
        Budget::unlimited(),
        |_| super::session::tests::Closes::default(),
        client,
    );
    assert_eq!(ended, Ok(StreamEnd::Finished));
}

#[test]
fn ending_writes_keeps_reading_the_peers_response() {
    let received = Arc::new(fictionet::sync::Mutex::new(Vec::new()));
    let output = received.clone();
    let response = frames(3);
    let expected = wire(&response);
    let sent = expected.clone();
    let client = move |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        assert!(read_to_end(&fcx, &mut conn).await?.is_empty());
        fcx.until_cancelled(conn.write_all(&sent)).await?;
        fcx.until_cancelled(conn.shutdown()).await?;
        Ok(())
    };
    let ended = serve_one(
        StreamLimits::default(),
        Budget::unlimited(),
        move |_| HalfClosed {
            end: true,
            received: output,
        },
        client,
    );
    assert_eq!(ended, Ok(StreamEnd::Finished));
    assert_eq!(*received.lock(), expected);
}

struct OneDatagram(Option<Vec<u8>>);

impl<S: 'static, P: 'static> DatagramSocket<S, P> for OneDatagram {
    fn poll_recv(
        &mut self,
        _: &mut WorldEnv<'_, S, P>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
        Poll::Ready(
            self.0
                .take()
                .map(|bytes| (bytes, server_addr()))
                .ok_or(RecvError::Closed),
        )
    }

    fn send_to(&mut self, _: &mut WorldEnv<'_, S, P>, _: &[u8], _: SocketAddr) {}
}

#[test]
fn an_oversized_datagram_is_dropped_without_ending_the_conversation() {
    struct DatagramsIn {
        incoming: std::collections::VecDeque<(Vec<u8>, SocketAddr)>,
        sent: Arc<fictionet::sync::Mutex<Vec<(u64, SocketAddr)>>>,
    }
    impl<S: 'static, P: 'static> DatagramSocket<S, P> for DatagramsIn {
        fn poll_recv(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
        ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
            Poll::Ready(self.incoming.pop_front().ok_or(RecvError::Closed))
        }
        fn send_to(&mut self, _: &mut WorldEnv<'_, S, P>, data: &[u8], to: SocketAddr) {
            self.sent
                .lock()
                .push((u64::from_be_bytes(data.try_into().unwrap()), to));
        }
    }
    for limit in [255, 256] {
        // Its storage is one byte past what the budget allows.
        let mut bytes = Vec::with_capacity(limit + 1);
        bytes.push(1);
        let budget = Budget::new(limit);
        let retained = budget.clone();
        let sent = Arc::new(fictionet::sync::Mutex::new(Vec::new()));
        let replies = sent.clone();
        let first = server_addr();
        let second = SocketAddr::new(CLIENT.into(), PORT + 1);
        block_on(lab(Seed::from_u64(4), move |fcx| async move {
            let socket = DatagramsIn {
                incoming: [
                    (vec![1], first),
                    (bytes, first),
                    (Vec::new(), first),
                    (vec![2], second),
                ]
                .into(),
                sent,
            };
            let mut reports = Vec::new();
            let result = fcx
                .run(datagrams(
                    &fcx,
                    socket,
                    server_addr(),
                    Counter::default(),
                    budget,
                    PAST_THE_RUN,
                    |report| reports.push(report),
                ))
                .await;
            assert_eq!(
                reports,
                [DatagramReport::Dropped {
                    from: first,
                    bytes: 1
                }]
            );
            assert!(result.is_ok());
            Ok(())
        }))
        .expect("the run finishes");
        assert_eq!(*replies.lock(), [(1, first), (2, first), (1, second)]);
        assert_eq!(retained.used(), 0);
    }
}

#[derive(fictionet_buf::Audit)]

struct BusyDatagram {
    work: bool,
    done: bool,
    end_sent: bool,
    visits: usize,
}

/// Work that finishes at a later turn of the run: its code yields once.
#[derive(fictionet_buf::Audit)]
struct YieldsOnce(fictionet::Spawned<()>);

impl YieldsOnce {
    fn new() -> YieldsOnce {
        YieldsOnce(fictionet::Spawned::new(|fcx: Cx| async move {
            // A cancelled yield ends the code as well.
            let _ = fcx.yield_now().await;
        }))
    }
}

impl<S: fictionet::Spawn, P> fictionet::world::Step<S, P> for YieldsOnce {
    type Output = ();

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        self.0.step(env).map(|_| ())
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        self.0.cancel(env);
    }
}

impl<S: fictionet::Spawn, P> fictionet::stdlib::layer::LayerWork<S, P> for YieldsOnce {}

impl Layer for BusyDatagram {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = YieldsOnce;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        _: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn advance(&mut self, _: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        self.visits += 1;
        assert!(
            self.visits < 512,
            "productive layers must allow pending work to run"
        );
        Ok(false)
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<YieldsOnce> {
        std::mem::take(&mut self.work).then(YieldsOnce::new)
    }

    fn on_done(&mut self, _: &mut Env<'_, Infallible>, _: ()) -> Result<(), Infallible> {
        self.done = true;
        Ok(())
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        if self.end_sent {
            return None;
        }
        Some(if self.done {
            self.end_sent = true;
            DatagramCommand::End
        } else {
            DatagramCommand::Send(Datagram::new(Chunk::unpaid(Vec::new()), server_addr()))
        })
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

#[test]
fn a_productive_datagram_layer_does_not_starve_its_pending_work() {
    block_on(lab(Seed::from_u64(5), move |fcx| async move {
        fcx.run(datagrams(
            &fcx,
            OneDatagram(None),
            server_addr(),
            BusyDatagram {
                work: true,
                done: false,
                end_sent: false,
                visits: 0,
            },
            Budget::unlimited(),
            PAST_THE_RUN,
            |_| {},
        ))
        .await?;
        Ok(())
    }))
    .expect("the work completes");
}

/// Carries one child over TCP, with a two-byte send window replenished
/// only by actual transport completions.
#[derive(fictionet_buf::Audit)]
struct StreamChild {
    slots: fictionet::stdlib::layer::Slots<()>,
    child: fictionet::stdlib::layer::ChildId,
    opening: Option<fictionet::stdlib::layer::Child>,
    incoming: Option<StreamEvent>,
    outgoing: Option<StreamCommand>,
    receive_credit: u64,
    grant: u64,
    written: u64,
}

impl StreamChild {
    fn new(child_scopes: &ScopeSource) -> Self {
        let mut slots = fictionet::stdlib::layer::Slots::new(child_scopes, 1);
        let handle = slots.insert(()).unwrap();
        Self {
            child: handle.id(),
            slots,
            opening: Some(handle),
            incoming: None,
            outgoing: None,
            receive_credit: 0,
            grant: 2,
            written: 0,
        }
    }
}

impl Layer for StreamChild {
    type Lower = ByteStream;
    type Upper = fictionet::stdlib::layer::Mux<ByteStream, Top, &'static str>;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if let StreamEvent::Written(n) = event {
            self.written += n;
            self.grant += n;
            return Ok(Admit::Taken);
        }
        if self.incoming.is_some() {
            return Ok(Admit::Blocked(event));
        }
        if let StreamEvent::Data(mut bytes) = event {
            if self.receive_credit == 0 {
                return Ok(Admit::Blocked(StreamEvent::Data(bytes)));
            }
            let n = bytes.len().min(self.receive_credit as usize);
            self.receive_credit -= n as u64;
            let prefix = bytes.split_to(n);
            self.incoming = Some(StreamEvent::Data(prefix));
            return Ok(if bytes.is_empty() {
                Admit::Taken
            } else {
                Admit::Partial(StreamEvent::Data(bytes))
            });
        }
        self.incoming = Some(event);
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: fictionet::stdlib::layer::MuxCommand<ByteStream, Top>,
    ) -> Result<Admit<fictionet::stdlib::layer::MuxCommand<ByteStream, Top>>, Infallible> {
        use fictionet::stdlib::layer::MuxOp;
        if matches!(command.op(), MuxOp::Child(..)) && self.outgoing.is_some() {
            return Ok(Admit::Blocked(command));
        }
        match command.into_op() {
            MuxOp::Child(child, command) => {
                assert!(self.slots.contains(child));
                self.outgoing = Some(command);
            }
            MuxOp::Credit(child, n) | MuxOp::Window(child, n, _) => {
                assert_eq!(child, self.child);
                self.receive_credit += n;
            }
            MuxOp::Close(child, _) => {
                self.slots.remove(child);
                self.outgoing = Some(StreamCommand::Reset);
            }
            MuxOp::Control(never) => match never {},
        }
        Ok(Admit::Taken)
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        self.outgoing.take()
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<fictionet::stdlib::layer::MuxEvent<ByteStream, Top, &'static str>> {
        use fictionet::stdlib::layer::MuxEvent;
        if let Some(child) = self.opening.take() {
            return Some(MuxEvent::Opened(child, "http", u64::MAX));
        }
        if let Some(completion) = self.take_urgent(_env) {
            return Some(completion);
        }
        if self.grant > 0 {
            return Some(MuxEvent::Credit(
                self.child,
                std::mem::take(&mut self.grant),
            ));
        }
        self.incoming
            .take()
            .map(|event| MuxEvent::Child(self.child, event))
    }

    fn take_urgent(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<fictionet::stdlib::layer::MuxEvent<ByteStream, Top, &'static str>> {
        (self.written > 0).then(|| {
            fictionet::stdlib::layer::MuxEvent::Child(
                self.child,
                StreamEvent::Written(std::mem::take(&mut self.written)),
            )
        })
    }
}

#[test]
fn an_async_http_child_runs_over_the_live_stream_with_a_small_window() {
    use fictionet::stdlib::layer::{Chain, Children};
    use fictionet::stdlib::web::httpd::{self, Exchange, Handler, Http1, Reply};
    struct Deferred;
    impl Handler for Deferred {
        fn call(&self, request: fictionet::stdlib::web::Request, ex: &mut Exchange<'_>) -> Reply {
            let parts = request.head.to_http().expect("valid request head");
            let request = http::Request::from_parts(parts, request.body);
            let path = request.uri().path().to_owned();
            let responses = ex.responses().clone();
            Reply::Later(Box::new(move |fcx| {
                Box::pin(async move {
                    fcx.yield_now().await?;
                    Ok(httpd::text(&responses, http::StatusCode::OK, &path))
                })
            }))
        }
    }
    let client = |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.until_cancelled(conn.write_all(
            b"GET /child-response HTTP/1.1\r\nHost: example.test\r\nConnection: close\r\n\r\n",
        ))
        .await?;
        fcx.until_cancelled(conn.shutdown()).await?;
        let bytes = read_to_end(&fcx, &mut conn).await?;
        let response =
            fictionet::stdlib::protocols::http1::Response::parse_for(&bytes, "GET").unwrap();
        assert_eq!(response.head.status, 200);
        assert_eq!(response.body, b"/child-response");
        Ok(())
    };
    let result = serve_one(
        StreamLimits::default(),
        Budget::new(1024 * 1024),
        |scopes| {
            Chain::new(
                StreamChild::new(scopes),
                Children::new(1, 65536, |_, context, _| {
                    assert_eq!(context, "http");
                    Some(Http1::new(Deferred))
                }),
            )
        },
        client,
    );
    assert_eq!(result, Ok(StreamEnd::Finished));
}

type FrameWait = std::pin::Pin<Box<dyn Future<Output = Result<(), Cancelled>> + Send>>;

/// The handler returns before this body first uses its context.
#[derive(fictionet_buf::Audit)]
struct LazyFrames {
    context: Cx,
    left: usize,
    #[audit(skip)]
    waiting: Option<FrameWait>,
}

impl fictionet::stdlib::web::httpd::BodyStream for LazyFrames {
    fn poll_next(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> Poll<Option<Result<fictionet::Chunk, fictionet::Error>>> {
        if self.left == 0 {
            return Poll::Ready(None);
        }
        if self.waiting.is_none() {
            let context = self.context.clone();
            self.waiting = Some(Box::pin(async move {
                context.sleep(Duration::from_millis(1)).await
            }));
        }
        match self.waiting.as_mut().unwrap().as_mut().poll(cx) {
            Poll::Pending => Poll::Pending,
            Poll::Ready(result) => {
                self.waiting = None;
                self.left -= 1;
                Poll::Ready(Some(
                    result
                        .map(|()| fictionet::Chunk::unpaid(b"x".to_vec()))
                        .map_err(Into::into),
                ))
            }
        }
    }
}

fn serve_lazy_frames(frames: usize) {
    use fictionet::stdlib::web::httpd::{Body, Exchange, Handler, Http1, Reply};
    struct Lazy(usize);
    impl Handler for Lazy {
        fn call(&self, _: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
            let left = self.0;
            Reply::Later(Box::new(move |context| {
                Box::pin(async move {
                    Ok(fictionet::stdlib::web::Response::new(Body::Stream(
                        Box::pin(LazyFrames {
                            context,
                            left,
                            waiting: None,
                        }),
                    )))
                })
            }))
        }
    }
    let client =
        move |fcx: Cx, tcp: tcp::Endpoint| async move {
            let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
            fcx.until_cancelled(conn.write_all(
                b"GET /lazy HTTP/1.1\r\nHost: example.test\r\nConnection: close\r\n\r\n",
            ))
            .await?;
            let bytes = read_to_end(&fcx, &mut conn).await?;
            let response = fictionet::stdlib::protocols::http1::Response::parse_for(&bytes, "GET")
                .expect("the lazy body completes its HTTP framing");
            assert_eq!(response.head.status, 200);
            assert_eq!(response.body.len(), frames);
            Ok(())
        };
    let result = serve_one(
        StreamLimits::default(),
        Budget::new(1024 * 1024),
        move |_| Http1::new(Lazy(frames)),
        client,
    );
    assert_eq!(result, Ok(StreamEnd::Finished));
}

#[test]
fn a_returned_body_can_start_work_with_its_captured_context() {
    serve_lazy_frames(1);
}

#[test]
fn a_streaming_body_releases_completed_frame_jobs() {
    serve_lazy_frames(130);
}

struct Extraction<P: fictionet::stdlib::layer::Port> {
    command: Option<fictionet::stdlib::layer::CommandOf<P>>,
    extracted: Arc<std::sync::atomic::AtomicUsize>,
}

impl<P: fictionet::stdlib::layer::Port> fictionet_buf::Audit for Extraction<P>
where
    P::Command: fictionet_buf::Audit,
{
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.command.audit(held);
        self.extracted.audit(held);
    }
}

impl<P: fictionet::stdlib::layer::Port> Layer for Extraction<P> {
    type Lower = P;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn report_bytes(_: &()) -> Option<usize> {
        Some(0)
    }

    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        _: fictionet::stdlib::layer::EventOf<P>,
    ) -> Result<Admit<fictionet::stdlib::layer::EventOf<P>>, Infallible> {
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        env: &mut Env<'_, ()>,
    ) -> Option<fictionet::stdlib::layer::CommandOf<P>> {
        self.extracted
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        env.report(());
        self.command.take()
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

struct ExtractionConnection {
    fail: bool,
}

impl<S: 'static, P: 'static> Connection<S, P> for ExtractionConnection {
    fn poll_read(
        &mut self,
        _: &mut WorldEnv<'_, S, P>,
        _: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        Poll::Pending
    }

    fn poll_write(
        &mut self,
        _: &mut WorldEnv<'_, S, P>,
        bytes: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        Poll::Ready(if self.fail {
            Err(ConnError::Broken)
        } else {
            Ok(bytes.len())
        })
    }

    fn poll_shutdown(&mut self, _: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
        Poll::Ready(if self.fail {
            Err(ConnError::Broken)
        } else {
            Ok(())
        })
    }
}

fn check_stream_extraction(command: Option<StreamCommand>, fail: bool) {
    block_on(lab(Seed::from_u64(81), move |fcx| async move {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let reset = matches!(command, Some(StreamCommand::Reset));
        let end = matches!(command, Some(StreamCommand::End));
        let extracted = Arc::new(AtomicUsize::new(0));
        let layer = Extraction::<ByteStream> {
            command,
            extracted: extracted.clone(),
        };
        let mut live = live::Live::new(
            fcx.stream(fictionet::Label::Named("stack test")),
            ExtractionConnection { fail },
            layer,
            Budget::unlimited(),
            StreamLimits::default(),
        );
        let mut reports = 0;
        let cx = &mut std::task::Context::from_waker(std::task::Waker::noop());
        let result = fcx.poll_with(cx, |env| {
            live.poll(env, &mut |event| match event {}, &mut |_| reports += 1)
        });
        let _ = fcx.poll_with(cx, |env| {
            live.cancel(env);
            Poll::Ready(())
        });
        assert!(extracted.load(Ordering::Relaxed) > 0);
        assert_eq!(
            reports,
            extracted.load(Ordering::Relaxed),
            "every extraction report reaches the observer before polling returns"
        );
        if fail {
            assert!(matches!(
                result,
                Poll::Ready(Ok(live::Halt::Conn(ConnError::Broken)))
            ));
        } else if reset {
            assert!(matches!(
                result,
                Poll::Ready(Ok(live::Halt::End(StreamEnd::Reset)))
            ));
        } else {
            assert!(result.is_pending());
            assert_eq!(live.shut(), end);
        }
        Ok(())
    }))
    .unwrap();
}

#[test]
fn stream_extraction_reports_before_waiting() {
    check_stream_extraction(None, false);
}

#[test]
fn stream_extraction_reports_before_ending() {
    check_stream_extraction(Some(StreamCommand::End), false);
}

#[test]
fn stream_extraction_reports_before_reset() {
    check_stream_extraction(Some(StreamCommand::Reset), false);
}

#[test]
fn stream_extraction_reports_before_write_failure() {
    check_stream_extraction(Some(StreamCommand::Write(Chunk::unpaid(vec![1]))), true);
}

#[test]
fn stream_extraction_reports_before_shutdown_failure() {
    check_stream_extraction(Some(StreamCommand::End), true);
}

struct WaitingDatagrams;

#[test]
fn a_panicking_stack_ends_its_run_with_the_stack_connection_and_original_payload() {
    for datagram in [false, true] {
        let original = Arc::new(());
        let payload = original.clone();
        let info = ConnInfo {
            local: Some(server_addr()),
            transport: if datagram {
                Transport::Udp
            } else {
                Transport::Tcp
            },
            ..ConnInfo::default()
        };
        let connection = info.clone();
        let noted = Arc::new(Mutex::new(None));
        let slot = noted.clone();
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let extracted = Arc::new(AtomicUsize::new(0));
            let ended = if datagram {
                fcx.run(datagrams(
                    &fcx,
                    WaitingDatagrams,
                    server_addr(),
                    Extraction::<Datagrams<SocketAddr>> {
                        command: None,
                        extracted,
                    },
                    Budget::unlimited(),
                    PAST_THE_RUN,
                    move |_| std::panic::panic_any(payload.clone()),
                ))
                .await
                .map(|_| ())
            } else {
                fcx.run(stream(
                    &fcx,
                    ExtractionConnection { fail: false },
                    &connection,
                    Extraction::<ByteStream> {
                        command: None,
                        extracted,
                    },
                    Budget::unlimited(),
                    StreamLimits::default(),
                    move |_| std::panic::panic_any(payload.clone()),
                ))
                .await
                .map(|_| ())
            };
            let Err(StackError::Panicked(note)) = ended else {
                panic!("the run ends with the stack's panic: {ended:?}");
            };
            *slot.lock() = Some(note);
            // The world goes on after a stack's panic.
            fcx.sleep(std::time::Duration::from_millis(1)).await?;
            Ok(())
        }))
        .expect("the run goes on after a stack panics");
        let note = noted.lock().take().expect("the run ended with a note");
        assert_eq!(note.conn, info);
        assert_eq!(
            note.service,
            if datagram {
                std::any::type_name::<Extraction<Datagrams<SocketAddr>>>()
            } else {
                std::any::type_name::<Extraction<ByteStream>>()
            }
        );
        let payload = note.payload.lock();
        assert!(Arc::ptr_eq(
            payload.downcast_ref::<Arc<()>>().unwrap(),
            &original
        ));
    }
}

impl<S: 'static, P: 'static> DatagramSocket<S, P> for WaitingDatagrams {
    /// Never ready, so it declares no wait.
    fn poll_recv(
        &mut self,
        _: &mut WorldEnv<'_, S, P>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
        Poll::Pending
    }

    fn send_to(&mut self, _: &mut WorldEnv<'_, S, P>, _: &[u8], _: SocketAddr) {}
}

fn check_datagram_extraction(command: Option<DatagramCommand<SocketAddr>>) {
    block_on(lab(Seed::from_u64(82), move |fcx| async move {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let end = command.is_some();
        let extracted = Arc::new(AtomicUsize::new(0));
        let reported = Arc::new(AtomicUsize::new(0));
        let observed = reported.clone();
        let layer = Extraction::<Datagrams<SocketAddr>> {
            command,
            extracted: extracted.clone(),
        };
        let mut report = move |event| {
            assert!(matches!(event, DatagramReport::Layer(())));
            observed.fetch_add(1, Ordering::Relaxed);
        };
        let mut running = pin!(fcx.run(DatagramRunner::new(
            fcx.stream(fictionet::Label::Named("stack test")),
            WaitingDatagrams,
            layer,
            Budget::unlimited(),
            PAST_THE_RUN,
            &mut report,
        )));
        poll_fn(|cx| {
            let result = running.as_mut().poll(cx);
            assert!(extracted.load(Ordering::Relaxed) > 0);
            assert_eq!(
                reported.load(Ordering::Relaxed),
                extracted.load(Ordering::Relaxed),
                "every extraction report reaches the observer before polling returns"
            );
            if end {
                assert!(matches!(result, Poll::Ready(Ok(DatagramEnd::Finished))));
            } else {
                assert!(result.is_pending());
            }
            Poll::Ready(())
        })
        .await;
        Ok(())
    }))
    .unwrap();
}

#[test]
fn datagram_extraction_reports_before_waiting() {
    check_datagram_extraction(None);
}

#[test]
fn datagram_extraction_reports_before_ending() {
    check_datagram_extraction(Some(DatagramCommand::End));
}

/// A request to stop that another task makes, outside the layer's calls:
/// it wakes the layer through the waker the layer kept.
#[derive(Default, fictionet_buf::Audit)]
struct Stop {
    asked: std::sync::atomic::AtomicBool,
    waker: Mutex<Option<std::task::Waker>>,
}

impl Stop {
    fn ask(&self) {
        self.asked.store(true, Ordering::Release);
        if let Some(waker) = self.waker.lock().clone() {
            waker.wake();
        }
    }

    /// Keeps the layer's waker the first time, then reads the request.
    fn asked(&self, env: &Env<'_, Infallible>) -> bool {
        self.waker.lock().get_or_insert_with(|| env.waker());
        self.asked.load(Ordering::Acquire)
    }
}

/// Reads nothing and says nothing until it is asked to stop, then ends
/// its direction.
struct StopsWhenAsked<P> {
    stop: Arc<Stop>,
    stopping: bool,
    ended: bool,
    port: std::marker::PhantomData<fn() -> P>,
}

impl<P> fictionet_buf::Audit for StopsWhenAsked<P> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.stop.audit(held);
    }
}

impl<P> StopsWhenAsked<P> {
    fn new(stop: Arc<Stop>) -> Self {
        StopsWhenAsked {
            stop,
            stopping: false,
            ended: false,
            port: std::marker::PhantomData,
        }
    }
}

/// The end of a direction, on each port the runners carry.
trait Ends: fictionet::stdlib::layer::Port {
    fn end() -> Self::Command;
}

impl Ends for ByteStream {
    fn end() -> StreamCommand {
        StreamCommand::End
    }
}

impl Ends for Datagrams<SocketAddr> {
    fn end() -> DatagramCommand<SocketAddr> {
        DatagramCommand::End
    }
}

impl<P: Ends> Layer for StopsWhenAsked<P> {
    type Lower = P;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn is_terminal(&self) -> bool {
        self.ended
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        let asked = self.stop.asked(env);
        let moved = asked && !self.stopping;
        self.stopping |= asked;
        if moved {
            // The ask to stop is the input it took.
            env.took_input();
        }
        Ok(moved)
    }

    fn on_event(
        &mut self,
        _: &mut Env<'_, Infallible>,
        _: P::Event,
    ) -> Result<Admit<P::Event>, Infallible> {
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<P::Command> {
        (self.stopping && !self.ended).then(|| {
            self.ended = true;
            P::end()
        })
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// A stream stack that waits for nothing the runner can see, neither
/// input nor a timer, ends when another task wakes it.
#[test]
fn a_stream_stack_woken_from_another_task_runs_and_ends() {
    let stop = Arc::new(Stop::default());
    let asks = stop.clone();
    let client = move |fcx: Cx, tcp: tcp::Endpoint| async move {
        let mut conn = fcx.run(tcp.connect(&fcx, server_addr())).await?;
        fcx.sleep(Duration::from_secs(1)).await?;
        asks.ask();
        assert!(read_to_end(&fcx, &mut conn).await?.is_empty());
        Ok(())
    };
    let ended = serve_one(
        StreamLimits::default(),
        Budget::unlimited(),
        move |_| StopsWhenAsked::<ByteStream>::new(stop),
        client,
    );
    assert_eq!(ended, Ok(StreamEnd::Finished));
}

/// The same for a datagram stack whose socket brings nothing.
#[test]
fn a_datagram_stack_woken_from_another_task_runs_and_ends() {
    block_on(lab(Seed::from_u64(4), |fcx| async move {
        let (server, _client) = machines(&fcx);
        let socket = server.udp.bind(PORT)?;
        let stop = Arc::new(Stop::default());
        let layer = StopsWhenAsked::<Datagrams<SocketAddr>>::new(stop.clone());
        let run = fcx.spawn(move |fcx| async move {
            let end = fcx
                .run(datagrams(
                    &fcx,
                    socket,
                    server_addr(),
                    layer,
                    Budget::unlimited(),
                    PAST_THE_RUN,
                    |_| {},
                ))
                .await?;
            assert_eq!(end, DatagramEnd::Finished);
            Ok(())
        });
        fcx.sleep(Duration::from_secs(1)).await?;
        stop.ask();
        run.join(&fcx).await?;
        fcx.cancel();
        Ok(())
    }))
    .expect("the run finishes");
}

mod flush {
    use std::collections::VecDeque;
    use std::convert::Infallible;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::task::{Context, Poll, Waker};

    use std::time::Duration;

    use fictionet::stdlib::layer::{
        Admit, Budget, ByteStream, Chunk, Env, Layer, StreamCommand, StreamEvent, Top,
    };
    use fictionet::stdlib::network::{ConnError, ConnInfo, Connection};
    use fictionet::world::Env as WorldEnv;
    use fictionet::{Seed, block_on, lab};

    use super::super::{Opened, StreamEnd, StreamLimits};
    use fictionet::run::stream;

    /// Passes writes down and everything from below up, as they are.
    #[derive(Default, fictionet_buf::Audit)]
    struct Pass {
        down: VecDeque<StreamCommand>,
        up: VecDeque<StreamEvent>,
    }

    impl Layer for Pass {
        type Lower = ByteStream;
        type Upper = ByteStream;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = ConnError;

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, ConnError> {
            self.up.push_back(event);
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: StreamCommand,
        ) -> Result<Admit<StreamCommand>, ConnError> {
            self.down.push_back(command);
            Ok(Admit::Taken)
        }

        fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
            self.down.pop_front()
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<StreamEvent> {
            self.up.pop_front()
        }
    }

    /// Takes every write at once, and flushes only once `flushed` is set.
    struct Held {
        taken: Vec<u8>,
        flushed: Arc<AtomicBool>,
    }

    impl<S: 'static, P: 'static> Connection<S, P> for Held {
        fn poll_read(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            _: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            Poll::Pending
        }

        fn poll_write(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            data: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            self.taken.extend_from_slice(data);
            Poll::Ready(Ok(data.len()))
        }

        fn poll_flush(&mut self, _: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
            if self.flushed.load(Ordering::Relaxed) {
                Poll::Ready(Ok(()))
            } else {
                Poll::Pending
            }
        }

        fn poll_shutdown(&mut self, _: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// A stack's bytes count as written only once the connection under it
    /// flushed them, so a flush above waits for the flush below, and the
    /// next write waits with it.
    #[test]
    fn a_flush_waits_for_the_connection_underneath_to_flush() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let flushed = Arc::new(AtomicBool::new(false));
            let conn = Held {
                taken: Vec::new(),
                flushed: flushed.clone(),
            };
            let entropy = fcx.stream(fictionet::Label::Named("stack test"));
            let mut opened = Opened::new(entropy, conn, Pass::default(), Budget::unlimited());
            let mut cx = Context::from_waker(Waker::noop());
            assert_eq!(
                fcx.poll_unless_cancelled(&mut cx, |env| opened.poll_write(env, b"first")),
                Poll::Ready(Ok(5))
            );
            assert!(
                fcx.poll_unless_cancelled(&mut cx, |env| opened.poll_flush(env))
                    .is_pending()
            );
            assert_eq!(opened.conn().taken, b"first");
            assert!(
                fcx.poll_unless_cancelled(&mut cx, |env| opened.poll_write(env, b"second"))
                    .is_pending()
            );
            flushed.store(true, Ordering::Relaxed);
            assert_eq!(
                fcx.poll_unless_cancelled(&mut cx, |env| opened.poll_flush(env)),
                Poll::Ready(Ok(()))
            );
            assert_eq!(
                fcx.poll_unless_cancelled(&mut cx, |env| opened.poll_write(env, b"second")),
                Poll::Ready(Ok(6))
            );
            assert_eq!(
                fcx.poll_unless_cancelled(&mut cx, |env| opened.poll_flush(env)),
                Poll::Ready(Ok(()))
            );
            assert_eq!(opened.conn().taken, b"firstsecond");
            Ok(())
        }))
        .unwrap();
    }

    /// Writes once, then waits for its peer.
    #[derive(Default, fictionet_buf::Audit)]
    struct Once {
        sent: bool,
    }

    impl Layer for Once {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = ConnError;

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            _: StreamEvent,
        ) -> Result<Admit<StreamEvent>, ConnError> {
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, ConnError> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
            (!std::mem::replace(&mut self.sent, true))
                .then(|| StreamCommand::Write(Chunk::unpaid(b"hello".to_vec())))
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// Bytes the connection took but never flushed are a stalled write.
    #[test]
    fn a_write_the_connection_never_flushes_times_out() {
        block_on(lab(Seed::from_u64(2), |fcx| async move {
            let conn = Held {
                taken: Vec::new(),
                flushed: Arc::new(AtomicBool::new(false)),
            };
            let limits = StreamLimits {
                idle: None,
                write_timeout: Some(Duration::from_secs(1)),
            };
            let info = ConnInfo::default();
            let end = fcx
                .run(stream(
                    &fcx,
                    conn,
                    &info,
                    Once::default(),
                    Budget::unlimited(),
                    limits,
                    |_| {},
                ))
                .await
                .expect("the run ends with how it ended");
            assert_eq!(end, StreamEnd::Conn(ConnError::TimedOut));
            Ok(())
        }))
        .unwrap();
    }
}

/// A charge the budget refuses is tried again when memory frees, with no
/// input, output or timer to wake the runner.
mod memory {
    use std::convert::Infallible;
    use std::net::SocketAddr;
    use std::sync::Arc;
    use std::task::Poll;
    use std::time::Duration;

    use fictionet::stdlib::layer::{
        Admit, Budget, ByteStream, Chain, Charge, Children, DatagramCommand, DatagramEvent,
        Datagrams, Env, Layer, Mux, MuxCommand, MuxEvent, ScopeSource, Slots, StreamCommand,
        StreamEvent, Top,
    };
    use fictionet::stdlib::network::{ConnError, ConnInfo, Connection, DatagramSocket};
    use fictionet::sync::Mutex;
    use fictionet::time::Instant;
    use fictionet::world::Env as WorldEnv;
    use fictionet::{Cx, RecvError, Seed, block_on, lab};

    use super::super::{DatagramEnd, DatagramLimits, StreamEnd, StreamLimits};
    use fictionet::run::{datagrams, stream};

    /// The bytes each stack asks for, more than the room left at first.
    const WANT: usize = 128 * 1024;

    /// A connection that never has anything to read and never takes a
    /// write: nothing on it ever wakes the runner.
    struct Silent;

    impl<S: 'static, P: 'static> Connection<S, P> for Silent {
        fn poll_read(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            _: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            Poll::Pending
        }

        fn poll_write(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            _: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            Poll::Pending
        }

        fn poll_shutdown(&mut self, _: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// A connection that has one byte to read, then nothing, and never
    /// takes a write.
    struct OneByte {
        sent: bool,
    }

    impl<S: 'static, P: 'static> Connection<S, P> for OneByte {
        fn poll_read(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            buf: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            if self.sent || buf.is_empty() {
                return Poll::Pending;
            }
            self.sent = true;
            buf[0] = b'x';
            Poll::Ready(Ok(1))
        }

        fn poll_write(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            _: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            Poll::Pending
        }

        fn poll_shutdown(&mut self, _: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// Hands back every byte it is offered. With `pays`, it first charges
    /// more than the budget's whole limit for it, as a parser whose frame
    /// can never fit does, so each hand-back is a refusal for memory;
    /// without, it refuses with no charge. Ends its direction once its
    /// input ends.
    #[derive(fictionet_buf::Audit)]
    struct HandsBack {
        pays: bool,
        over: bool,
        ended: bool,
    }

    impl Layer for HandsBack {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn is_terminal(&self) -> bool {
            self.over
        }

        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            match event {
                StreamEvent::Data(bytes) => {
                    if self.pays {
                        let need = env.budget().limit() + 1;
                        assert!(env.budget().charge(need).is_none(), "it never fits");
                    }
                    Ok(Admit::Blocked(StreamEvent::Data(bytes)))
                }
                StreamEvent::Ended | StreamEvent::Reset => {
                    self.over = true;
                    Ok(Admit::Taken)
                }
                StreamEvent::Written(_) => Ok(Admit::Taken),
                StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => {
                    match never {}
                }
            }
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
            let end = self.over && !self.ended;
            self.ended |= end;
            end.then_some(StreamCommand::End)
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// A socket that never receives.
    struct Quiet;

    impl<S: 'static, P: 'static> DatagramSocket<S, P> for Quiet {
        fn poll_recv(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
        ) -> Poll<Result<(Vec<u8>, SocketAddr), RecvError>> {
            Poll::Pending
        }

        fn send_to(&mut self, _: &mut WorldEnv<'_, S, P>, _: &[u8], _: SocketAddr) {}
    }

    /// When a stack got its memory.
    type Got = Arc<Mutex<Option<Instant>>>;

    /// Asks the budget for [`WANT`] bytes on each advance until it gets
    /// them (rule 9), then notes when and ends its direction. It ends its
    /// direction too once its input ends.
    #[derive(fictionet_buf::Audit)]
    struct Hungry {
        held: Option<Charge>,
        got: Got,
        input_over: bool,
        ended: bool,
    }

    impl Hungry {
        fn new(got: Got) -> Hungry {
            Hungry {
                held: None,
                got,
                input_over: false,
                ended: false,
            }
        }

        fn try_charge<E>(&mut self, env: &mut Env<'_, E>) -> bool {
            if self.held.is_some() {
                return false;
            }
            self.held = env.budget().charge(WANT);
            if self.held.is_some() {
                // With its memory it ends its direction: the end is the
                // output it now hands down.
                env.made_output();
                *self.got.lock() = Some(env.now());
            }
            self.held.is_some()
        }

        /// The end, once, after the memory came or the input ended.
        fn end(&mut self) -> bool {
            let end = (self.held.is_some() || self.input_over) && !self.ended;
            self.ended |= end;
            end
        }
    }

    impl Layer for Hungry {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn is_terminal(&self) -> bool {
            self.held.is_some() || self.input_over
        }

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            self.input_over |= matches!(event, StreamEvent::Ended);
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            Ok(self.try_charge(env))
        }

        fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
            self.end().then_some(StreamCommand::End)
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// The same over datagrams.
    #[derive(fictionet_buf::Audit)]
    struct HungryDatagrams(Hungry);

    impl Layer for HungryDatagrams {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            _: DatagramEvent<SocketAddr>,
        ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            Ok(self.0.try_charge(env))
        }

        fn take_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
        ) -> Option<DatagramCommand<SocketAddr>> {
            self.0.end().then_some(DatagramCommand::End)
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// A budget with room for a runner's own read buffer and job table
    /// but not for [`WANT`], and the charge that takes the rest.
    fn tight() -> (Budget, Charge) {
        let budget = Budget::new(4 * WANT);
        let hog = budget.charge(budget.limit() - WANT / 2).unwrap();
        (budget, hog)
    }

    /// Lets the stack run and be refused, frees memory, and returns when
    /// the stack got its memory and when memory was freed.
    async fn free_after_refusal(fcx: &Cx, hog: Charge, got: &Got) -> fictionet::Result<Instant> {
        fcx.sleep(Duration::from_secs(1)).await?;
        assert!(got.lock().is_none(), "no room for the stack yet");
        let freed = fcx.now();
        drop(hog);
        fcx.sleep(Duration::from_secs(1)).await?;
        Ok(freed)
    }

    #[test]
    fn a_stream_stack_refused_memory_runs_again_when_it_frees() {
        block_on(lab(Seed::from_u64(5), |fcx| async move {
            let (budget, hog) = tight();
            let got = Got::default();
            let stack = Hungry::new(got.clone());
            let run = fcx.spawn(move |fcx| async move {
                let limits = StreamLimits {
                    idle: None,
                    write_timeout: None,
                };
                let info = ConnInfo::default();
                let end = fcx
                    .run(stream(&fcx, Silent, &info, stack, budget, limits, |_| {}))
                    .await;
                assert_eq!(end.ok(), Some(StreamEnd::Finished));
                Ok(())
            });
            let freed = free_after_refusal(&fcx, hog, &got).await?;
            assert_eq!(
                *got.lock(),
                Some(freed),
                "the release woke the run, with no timer"
            );
            run.join(&fcx).await?;
            Ok(())
        }))
        .unwrap();
    }

    /// A stack that waits for memory with nothing else outstanding is
    /// idle: an idle limit far shorter than the wait ends its input, and
    /// the run ends as an idle one does, before the memory comes.
    #[test]
    fn a_stack_waiting_for_memory_is_idle() {
        block_on(lab(Seed::from_u64(7), |fcx| async move {
            let (budget, hog) = tight();
            let got = Got::default();
            let stack = Hungry::new(got.clone());
            let ended: Got = Got::default();
            let ended_at = ended.clone();
            let run = fcx.spawn(move |fcx| async move {
                let limits = StreamLimits {
                    idle: Some(Duration::from_millis(10)),
                    write_timeout: None,
                };
                let info = ConnInfo::default();
                let end = fcx
                    .run(stream(&fcx, Silent, &info, stack, budget, limits, |_| {}))
                    .await;
                *ended_at.lock() = Some(fcx.now());
                assert_eq!(end.ok(), Some(StreamEnd::Idle));
                Ok(())
            });
            let freed = free_after_refusal(&fcx, hog, &got).await?;
            run.join(&fcx).await?;
            let ended = (*ended.lock()).expect("the run ended");
            assert!(
                ended < freed,
                "the run ended at {ended:?}, after the memory came at {freed:?}"
            );
            assert!(got.lock().is_none(), "the stack never got its memory");
            Ok(())
        }))
        .unwrap();
    }

    /// A connection that carries one child, opened at once, and notes
    /// when its input ended.
    #[derive(fictionet_buf::Audit)]
    struct OneChild {
        opened: Option<MuxEvent<ByteStream, Top, ()>>,
        ended: Got,
    }

    impl OneChild {
        fn new(child_scopes: &ScopeSource, ended: Got) -> OneChild {
            let child = Slots::new(child_scopes, 1).insert(()).unwrap();
            OneChild {
                opened: Some(MuxEvent::Opened(child, (), u64::MAX)),
                ended,
            }
        }
    }

    impl Layer for OneChild {
        type Lower = ByteStream;
        type Upper = Mux<ByteStream, Top, ()>;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if matches!(event, StreamEvent::Ended) {
                self.ended.lock().get_or_insert(env.now());
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            _: MuxCommand<ByteStream, Top>,
        ) -> Result<Admit<MuxCommand<ByteStream, Top>>, Infallible> {
            Ok(Admit::Taken)
        }

        fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
            None
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<MuxEvent<ByteStream, Top, ()>> {
            self.opened.take()
        }
    }

    /// A child of a multiplexed connection that waits for memory asks
    /// through a view of its own, which the runner does not read. With
    /// nothing else outstanding the connection is idle while the child
    /// waits: an idle limit far shorter than the wait ends the
    /// connection's input, and the release still gets the child its
    /// memory at once.
    #[test]
    fn a_child_waiting_for_memory_leaves_its_connection_idle() {
        block_on(lab(Seed::from_u64(10), |fcx| async move {
            let (budget, hog) = tight();
            let got = Got::default();
            let ended = Got::default();
            let child = got.clone();
            let stack = Chain::new(
                OneChild::new(fcx.child_scopes(), ended.clone()),
                Children::new(1, 8, move |_, (), _| Some(Hungry::new(child.clone()))),
            );
            let _run = fcx.spawn(move |fcx| async move {
                let limits = StreamLimits {
                    idle: Some(Duration::from_millis(10)),
                    write_timeout: None,
                };
                let info = ConnInfo::default();
                let _ = fcx.run(stream(&fcx, Silent, &info, stack, budget, limits, |_| {})).await;
                Ok(())
            });
            let freed = free_after_refusal(&fcx, hog, &got).await?;
            assert_eq!(*got.lock(), Some(freed), "the release woke the child");
            let ended = *ended.lock();
            assert!(
                ended.is_some_and(|at| at < freed),
                "the idle limit ends input while the child waits: input ended at {ended:?}, memory came at {freed:?}"
            );
            // The run waits on a silent connection for good: stop it.
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// Runs `HandsBack` over one byte for a second, under an idle limit
    /// of 100 ms. Returns when the run started, and when and how it ended,
    /// if it did within that second.
    fn run_handing_back(pays: bool) -> (Instant, Option<(Instant, Option<StreamEnd>)>) {
        let result = Arc::new(Mutex::new(None));
        let out = result.clone();
        block_on(lab(Seed::from_u64(11), move |fcx| async move {
            let ended: Ended<Option<StreamEnd>> = Arc::default();
            let slot = ended.clone();
            let started = fcx.now();
            let _run = fcx.spawn(move |fcx| async move {
                let limits = StreamLimits {
                    idle: Some(Duration::from_millis(100)),
                    write_timeout: None,
                };
                let stack = HandsBack {
                    pays,
                    over: false,
                    ended: false,
                };
                let conn = OneByte { sent: false };
                let budget = Budget::new(4 * WANT);
                let info = ConnInfo::default();
                let end = fcx
                    .run(stream(&fcx, conn, &info, stack, budget, limits, |_| {}))
                    .await;
                *slot.lock() = Some((fcx.now(), end.ok()));
                Ok(())
            });
            fcx.sleep(Duration::from_secs(1)).await?;
            *out.lock() = Some((started, ended.lock().take()));
            // A run still waiting is stopped, so it does not hold the lab.
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
        let ran = result.lock().take();
        ran.expect("the lab ran")
    }

    /// A frame that can never fit: the stack hands its input back because
    /// its charge for it was refused. The input waits for memory, which is
    /// idle, so the idle limit ends the run.
    #[test]
    fn a_frame_that_can_never_fit_ends_at_the_idle_limit() {
        let (started, ended) = run_handing_back(true);
        let (at, end) = ended.expect("the run ended within a second");
        assert_eq!(end, Some(StreamEnd::Idle));
        assert!(
            at >= started + Duration::from_millis(100),
            "the run ended at {at:?}, within the idle limit"
        );
    }

    /// Input the stack hands back with no refusal is input it has yet to
    /// take, not a wait for memory: the idle limit does not end the run.
    #[test]
    fn input_handed_back_without_a_refusal_is_not_idle() {
        let (_, ended) = run_handing_back(false);
        assert!(ended.is_none(), "the run ended: {ended:?}");
    }

    /// When a run ended, and how.
    type Ended<T> = Arc<Mutex<Option<(Instant, T)>>>;

    /// A stack that asks for more than the whole limit can never be given
    /// it: it waits with nothing else outstanding, which is idle, so the
    /// idle limit ends its input no earlier than the whole limit after the
    /// run started, and the run ends as an idle one does.
    #[test]
    fn a_stream_stack_needing_more_than_the_limit_waits_until_the_idle_limit() {
        block_on(lab(Seed::from_u64(8), |fcx| async move {
            let budget = Budget::new(WANT / 2);
            let idle = Duration::from_millis(100);
            let ended: Ended<Option<StreamEnd>> = Arc::default();
            let slot = ended.clone();
            let got = Got::default();
            let stack = Hungry::new(got.clone());
            let started = fcx.now();
            let _run = fcx.spawn(move |fcx| async move {
                let limits = StreamLimits {
                    idle: Some(idle),
                    write_timeout: None,
                };
                let info = ConnInfo::default();
                let end = fcx
                    .run(stream(&fcx, Silent, &info, stack, budget, limits, |_| {}))
                    .await;
                *slot.lock() = Some((fcx.now(), end.ok()));
                Ok(())
            });
            fcx.sleep(Duration::from_secs(1)).await?;
            let outcome = ended.lock().take();
            // A run still waiting is stopped, so a run that never ends
            // fails here instead of hanging the test.
            fcx.cancel();
            let (at, end) = outcome.expect("the run ended within a second");
            assert_eq!(end, Some(StreamEnd::Idle));
            assert!(
                at >= started + idle,
                "the run ended at {at:?}, within the idle limit"
            );
            assert!(got.lock().is_none(), "the stack never got its memory");
            Ok(())
        }))
        .unwrap();
    }

    /// Runs `HungryDatagrams` on a quiet socket for a second, on a budget
    /// that can never hold what it wants, under `limits`. Returns when the
    /// run started, and when and how it ended, if it did within that
    /// second.
    fn hungry_datagrams_past_the_limit(
        limits: DatagramLimits,
    ) -> (Instant, Option<(Instant, Option<DatagramEnd>)>) {
        let result = Arc::new(Mutex::new(None));
        let out = result.clone();
        block_on(lab(Seed::from_u64(12), move |fcx| async move {
            let ended: Ended<Option<DatagramEnd>> = Arc::default();
            let slot = ended.clone();
            let started = fcx.now();
            let local = SocketAddr::from(([10, 9, 0, 1], 53));
            let _run = fcx.spawn(move |fcx| async move {
                let stack = HungryDatagrams(Hungry::new(Got::default()));
                let budget = Budget::new(WANT / 2);
                let end = fcx
                    .run(datagrams(&fcx, Quiet, local, stack, budget, limits, |_| {}))
                    .await;
                *slot.lock() = Some((fcx.now(), end.ok()));
                Ok(())
            });
            fcx.sleep(Duration::from_secs(1)).await?;
            *out.lock() = Some((started, ended.lock().take()));
            // A run still waiting is stopped, so it does not hold the lab.
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
        let ran = result.lock().take();
        ran.expect("the lab ran")
    }

    /// A datagram stack whose charge can never fit, on a socket that
    /// brings nothing, waits for memory with nothing else under way: its
    /// idle limit ends the run.
    #[test]
    fn a_datagram_stack_needing_more_than_the_limit_ends_at_its_idle_limit() {
        let idle = Duration::from_millis(100);
        let (started, ended) = hungry_datagrams_past_the_limit(DatagramLimits { idle });
        let (at, end) = ended.expect("the run ended within a second");
        assert_eq!(end, Some(DatagramEnd::Idle));
        assert!(
            at >= started + idle,
            "the run ended at {at:?}, within the idle limit"
        );
    }

    /// The wait for memory ends at the idle limit the caller chose and not
    /// before: under a limit of half a second, five times the one above,
    /// the run still ends with `Idle`, no earlier than that limit.
    #[test]
    fn a_datagram_stack_waiting_for_memory_ends_at_its_limit_not_before() {
        let idle = Duration::from_millis(500);
        let (started, ended) = hungry_datagrams_past_the_limit(DatagramLimits { idle });
        let (at, end) = ended.expect("the run ended within a second");
        assert_eq!(end, Some(DatagramEnd::Idle));
        assert!(
            at >= started + idle,
            "the run ended at {at:?}, before its limit"
        );
    }

    /// Hands back every datagram it is offered. With `pays`, it first
    /// charges more than the budget's whole limit for it, so each hand-back
    /// is a refusal for memory; without, it refuses with no charge.
    #[derive(fictionet_buf::Audit)]
    struct HandsBackDatagrams {
        pays: bool,
    }

    impl Layer for HandsBackDatagrams {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: DatagramEvent<SocketAddr>,
        ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            if self.pays {
                let need = env.budget().limit() + 1;
                assert!(env.budget().charge(need).is_none(), "it never fits");
            }
            Ok(Admit::Blocked(event))
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
        ) -> Option<DatagramCommand<SocketAddr>> {
            None
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// Runs `HandsBackDatagrams` over one datagram for a second, under an
    /// idle limit of 100 ms. The datagram it holds keeps the socket from
    /// being read again. Returns when the run started, and when and how it
    /// ended, if it did within that second.
    fn datagram_handed_back(pays: bool) -> (Instant, Option<(Instant, Option<DatagramEnd>)>) {
        let result = Arc::new(Mutex::new(None));
        let out = result.clone();
        block_on(lab(Seed::from_u64(13), move |fcx| async move {
            let ended: Ended<Option<DatagramEnd>> = Arc::default();
            let slot = ended.clone();
            let started = fcx.now();
            let local = SocketAddr::from(([10, 9, 0, 1], 53));
            let _run = fcx.spawn(move |fcx| async move {
                let limits = DatagramLimits {
                    idle: Duration::from_millis(100),
                };
                let socket = super::OneDatagram(Some(b"x".to_vec()));
                let stack = HandsBackDatagrams { pays };
                let budget = Budget::new(4 * WANT);
                let end = fcx
                    .run(datagrams(
                        &fcx,
                        socket,
                        local,
                        stack,
                        budget,
                        limits,
                        |_| {},
                    ))
                    .await;
                *slot.lock() = Some((fcx.now(), end.ok()));
                Ok(())
            });
            fcx.sleep(Duration::from_secs(1)).await?;
            *out.lock() = Some((started, ended.lock().take()));
            // A run still waiting is stopped, so it does not hold the lab.
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
        let ran = result.lock().take();
        ran.expect("the lab ran")
    }

    /// A datagram the stack hands back because its charge for it was
    /// refused waits for memory, which is idle: the idle limit ends the
    /// run.
    #[test]
    fn a_datagram_that_can_never_fit_ends_at_the_idle_limit() {
        let (started, ended) = datagram_handed_back(true);
        let (at, end) = ended.expect("the run ended within a second");
        assert_eq!(end, Some(DatagramEnd::Idle));
        assert!(
            at >= started + Duration::from_millis(100),
            "the run ended at {at:?}, within the idle limit"
        );
    }

    /// A datagram the stack hands back with no refusal is input it has yet
    /// to take: the idle limit does not end the run.
    #[test]
    fn a_datagram_handed_back_without_a_refusal_is_not_idle() {
        let (_, ended) = datagram_handed_back(false);
        assert!(ended.is_none(), "the run ended: {ended:?}");
    }

    #[test]
    fn a_datagram_stack_refused_memory_runs_again_when_it_frees() {
        block_on(lab(Seed::from_u64(6), |fcx| async move {
            let (budget, hog) = tight();
            let got = Got::default();
            let stack = HungryDatagrams(Hungry::new(got.clone()));
            let local = SocketAddr::from(([10, 9, 0, 1], 53));
            let run = fcx.spawn(move |fcx| async move {
                fcx.run(datagrams(
                    &fcx,
                    Quiet,
                    local,
                    stack,
                    budget,
                    super::PAST_THE_RUN,
                    |_| {},
                ))
                .await
                .expect("the stack ends the conversation");
                Ok(())
            });
            let freed = free_after_refusal(&fcx, hog, &got).await?;
            assert_eq!(
                *got.lock(),
                Some(freed),
                "the release woke the run, with no timer"
            );
            run.join(&fcx).await?;
            Ok(())
        }))
        .unwrap();
    }

    /// A [`Hungry`] child of `Children` that notes when it hears its input
    /// end.
    #[derive(fictionet_buf::Audit)]
    struct Listens {
        hungry: Hungry,
        heard: Got,
    }

    impl Layer for Listens {
        type Lower = ByteStream;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: StreamEvent,
        ) -> Result<Admit<StreamEvent>, Infallible> {
            if matches!(event, StreamEvent::Ended) {
                self.heard.lock().get_or_insert(env.now());
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            Ok(self.hungry.try_charge(env))
        }

        fn take_command(&mut self, _: &mut Env<'_, Infallible>) -> Option<StreamCommand> {
            self.hungry.end().then_some(StreamCommand::End)
        }

        fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
            None
        }
    }

    /// One [`Listens`] child under `Children`, over a byte stream.
    fn listening(
        scopes: &ScopeSource,
        got: Got,
        heard: Got,
    ) -> Chain<super::StreamChild, Children<Listens, Top, &'static str>> {
        Chain::new(
            super::StreamChild::new(scopes),
            Children::new(1, 1024, move |_, _, _| {
                Some(Listens {
                    hungry: Hungry::new(got.clone()),
                    heard: heard.clone(),
                })
            }),
        )
    }

    /// A child of `Children` asks through a view of its own, which the
    /// runner's view does not see. While the child waits for memory with
    /// nothing else outstanding the connection is idle: an idle limit far
    /// shorter than the wait ends the input before the release, and the
    /// release still gets the child its memory, waking the run with no
    /// packet or timer.
    #[test]
    fn a_child_waiting_for_memory_leaves_the_run_idle() {
        run_waiting_child(listening);
    }

    /// Runs the stack `make` builds, whose child waits for memory, over a
    /// silent connection, and checks when the child heard its input end.
    /// Generic, as `serve_one` is, so the run's future is checked for
    /// `Send` against the bounds rather than the concrete stack.
    fn run_waiting_child<L>(make: impl FnOnce(&ScopeSource, Got, Got) -> L + Send + 'static)
    where
        L: Layer<Lower = ByteStream, Upper = Top> + Send + 'static,
        L::Work: fictionet::RunWork<Output = L::Done>,
        L::Report: Send,
        L::Error: core::fmt::Debug + Send,
    {
        block_on(lab(Seed::from_u64(10), move |fcx| async move {
            let (budget, hog) = tight();
            let got = Got::default();
            let heard = Got::default();
            // The release comes from another task; the run is this one.
            let freed: Got = Got::default();
            let (free_got, free_at) = (got.clone(), freed.clone());
            let freer = fcx.spawn(move |fcx| async move {
                let at = free_after_refusal(&fcx, hog, &free_got).await?;
                *free_at.lock() = Some(at);
                Ok(())
            });
            let limits = StreamLimits {
                idle: Some(Duration::from_millis(10)),
                write_timeout: None,
            };
            let stack = make(fcx.child_scopes(), got.clone(), heard.clone());
            let info = ConnInfo::default();
            // Once the child is done the run idles out, as nothing more
            // comes from the peer.
            let end = fcx
                .run(stream(&fcx, Silent, &info, stack, budget, limits, |_| {}))
                .await;
            assert_eq!(end.ok(), Some(StreamEnd::Idle));
            freer.join(&fcx).await?;
            let freed = (*freed.lock()).expect("memory was freed");
            assert_eq!(
                *got.lock(),
                Some(freed),
                "the release woke the run, with no timer"
            );
            let ended = (*heard.lock()).expect("the idle limit ended the input");
            assert!(
                ended < freed,
                "the input ended at {ended:?}, after the memory came at {freed:?}"
            );
            Ok(())
        }))
        .unwrap();
    }
}
