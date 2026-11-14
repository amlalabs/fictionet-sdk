use std::collections::VecDeque;
use std::convert::Infallible;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Poll, Waker};

use fictionet::run::TaskWaker;
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, ChargedBytes, Chunk, CommandOf, Env, EventOf, Layer, LayerWork,
    StreamCommand, StreamEvent, Successor, Top,
};
use fictionet::stdlib::network::{ConnError, Connection};
use fictionet::sync::Mutex;
use fictionet::world::{Env as WorldEnv, Step};
use fictionet::{BoxedConnection, Cx, Spawn, Spawned};
use fictionet_buf::Audit;

/// The most bytes each way a tunnel holds before it stops taking more.
const ROOM: usize = 64 * 1024;

type Start =
    Box<dyn FnOnce(Cx, BoxedConnection) -> Pin<Box<dyn Future<Output = ()> + Send>> + Send>;

/// Hands a byte stream to async code that wants a [`Connection`]: what
/// runs after a CONNECT or a WebSocket upgrade, written against a
/// connection rather than as a layer.
///
/// The tunnel is a layer with a byte stream below and nothing above. Its one
/// piece of work runs the code with a connection whose reads are the
/// stream's bytes from below and whose writes go down the stream, so the
/// code runs over whatever carries the stream: TCP, TLS, or a CONNECT
/// inside TLS. Each way holds at most 64 KiB; past that, the stream's input
/// waits and the code's writes wait. What the code wrote counts against
/// that until the stream below reports it written, whether it waits in the
/// tunnel or below it. A flush finishes once the stream below reports
/// every byte written, and a shutdown once it has, and the end went down
/// after them. Dropping the connection ends the stream's direction, and
/// the stream's end or reset reaches the code's reads. Run with
/// [`Cx::until_cancelled`], a read, a write that waits for room, a flush
/// and a shutdown each stop with [`ConnError::Cancelled`] when the region
/// they wait in is cancelled.
/// What the code writes is charged to the stack's budget.
#[derive(Audit)]
pub struct Tunnel {
    shared: Arc<Mutex<Shared>>,
    #[audit(skip)]
    takeover: Option<Start>,
}

#[derive(Audit)]
struct Shared {
    /// Bytes from below the code has not read.
    inbound: VecDeque<Chunk>,
    inbound_len: usize,
    /// The peer sent everything.
    ended: bool,
    /// The stream was reset, or the tunnel is gone.
    reset: bool,
    /// Bytes the code wrote that have not gone down.
    outbound: VecDeque<Chunk>,
    /// Bytes the code wrote that the stream below has not reported
    /// written: still queued here, or on their way down. The code's writes
    /// wait while this is at [`ROOM`].
    unwritten: u64,
    /// The code will write nothing more.
    finished: bool,
    /// The application released its connection.
    released: bool,
    /// `End` went down.
    end_sent: bool,
    budget: Option<Budget>,
    reader: Option<Waker>,
    writer: Option<Waker>,
    /// The code's flush or shutdown, waiting for its bytes to go down.
    flusher: Option<Waker>,
    gone: Option<Waker>,
    /// The layer's waker ([`Env::waker`]), which wakes whatever runs the
    /// stack when the code writes from elsewhere.
    runner: Option<Waker>,
}

impl Shared {
    fn wake_code(&mut self) {
        for waker in [
            self.reader.take(),
            self.writer.take(),
            self.flusher.take(),
            self.gone.take(),
        ]
        .into_iter()
        .flatten()
        {
            waker.wake();
        }
    }

    fn wake_runner(&mut self) {
        if let Some(waker) = &self.runner {
            waker.wake_by_ref();
        }
    }
}

impl Tunnel {
    /// A tunnel that runs `takeover` with the context of the world and the
    /// stream as a connection.
    pub fn new<F, Fut>(takeover: F) -> Tunnel
    where
        F: FnOnce(Cx, BoxedConnection) -> Fut + Send + 'static,
        Fut: Future<Output = ()> + Send + 'static,
    {
        Tunnel::with(Some(Box::new(move |fcx, conn| {
            Box::pin(takeover(fcx, conn))
        })))
    }

    /// A tunnel whose connection is handed back now, for code that already
    /// runs, such as a task that accepted the stream, rather than started
    /// as the tunnel's work. The tunnel has no work.
    pub fn bridge() -> (Tunnel, BoxedConnection) {
        let tunnel = Tunnel::with(None);
        let conn = Box::new(TunnelConn {
            shared: tunnel.shared.clone(),
        });
        (tunnel, conn)
    }

    fn with(takeover: Option<Start>) -> Tunnel {
        Tunnel {
            shared: Arc::new(Mutex::new(Shared {
                inbound: VecDeque::new(),
                inbound_len: 0,
                ended: false,
                reset: false,
                outbound: VecDeque::new(),
                unwritten: 0,
                finished: false,
                released: false,
                end_sent: false,
                budget: None,
                reader: None,
                writer: None,
                flusher: None,
                gone: None,
                runner: None,
            })),
            takeover,
        }
    }
}

impl Drop for Tunnel {
    fn drop(&mut self) {
        let mut shared = self.shared.lock();
        shared.reset = true;
        shared.wake_code();
    }
}

/// A protocol that negotiates a tunnel names it as what comes next; the
/// tunnel reads every byte the client sent behind its request.
impl Successor<Tunnel> for Tunnel {
    fn succeed(next: Tunnel) -> Tunnel {
        next
    }
}

impl Layer for Tunnel {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Takeover;
    type Done = ();
    type Error = Infallible;

    fn is_terminal(&self) -> bool {
        self.shared.lock().released
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        let mut shared = self.shared.lock();
        shared.budget.get_or_insert_with(|| env.budget().clone());
        shared.runner.get_or_insert_with(|| env.waker());
        match event {
            StreamEvent::Data(chunk) => {
                if shared.reset || shared.ended {
                    return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                }
                if shared.inbound_len >= ROOM {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                shared.inbound_len += chunk.len();
                shared.inbound.push_back(chunk);
            }
            StreamEvent::Written(n) => shared.unwritten = shared.unwritten.saturating_sub(n),
            StreamEvent::Ended => shared.ended = true,
            StreamEvent::Reset => shared.reset = true,
        }
        shared.wake_code();
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
        command: CommandOf<Top>,
    ) -> Result<Admit<CommandOf<Top>>, Infallible> {
        match command {}
    }

    fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
        let mut shared = self.shared.lock();
        shared.runner.get_or_insert_with(|| env.waker());
        if shared.budget.is_none() {
            shared.budget = Some(env.budget().clone());
            // With the budget known, the takeover goes out as work.
            if self.takeover.is_some() {
                env.made_output();
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<StreamCommand> {
        let mut shared = self.shared.lock();
        // Bytes leaving the queue still count against the code's room
        // until the stream below reports them written.
        if let Some(chunk) = shared.outbound.pop_front() {
            return Some(StreamCommand::Write(chunk));
        }
        if shared.finished && !shared.end_sent && !shared.reset {
            shared.end_sent = true;
            // A shutdown waits for the end to go down.
            if let Some(waker) = shared.flusher.take() {
                waker.wake();
            }
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self) -> Option<EventOf<Top>> {
        None
    }

    fn take_work(&mut self) -> Option<Takeover> {
        // The code starts once the tunnel knows what to charge its writes to.
        self.shared.lock().budget.as_ref()?;
        let takeover = self.takeover.take()?;
        let conn = Box::new(TunnelConn {
            shared: self.shared.clone(),
        });
        Some(Takeover {
            running: Spawned::new(move |fcx| takeover(fcx, conn)),
            shared: self.shared.clone(),
        })
    }
}

/// The work of a [`Tunnel`]: the code that took the stream over, run as a
/// task of the run ([`Spawned`]). Cancelling it drops the code, and with it
/// the connection, which releases the stream.
#[derive(Audit)]
pub struct Takeover {
    #[audit(skip)]
    running: Spawned<()>,
    shared: Arc<Mutex<Shared>>,
}

impl<S: Spawn, P> Step<S, P> for Takeover {
    type Output = ();

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        // Code cancelled before it finished is done with the stream too.
        self.running.step(env).map(|_| ())
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        self.running.cancel(env);
    }
}

impl<S: Spawn, P> LayerWork<S, P> for Takeover {}

/// The stream as the code sees it.
struct TunnelConn {
    shared: Arc<Mutex<Shared>>,
}

impl<S: TaskWaker<P>, P> Connection<S, P> for TunnelConn {
    fn poll_read(
        &mut self,
        env: &mut WorldEnv<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = self.shared.lock();
        if let Some(chunk) = shared.inbound.front_mut() {
            let n = chunk.len().min(buf.len());
            buf[..n].copy_from_slice(&chunk[..n]);
            chunk.advance(n);
            if chunk.is_empty() {
                shared.inbound.pop_front();
            }
            shared.inbound_len -= n;
            // There is room for more from below.
            shared.wake_runner();
            return Poll::Ready(Ok(n));
        }
        if shared.reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if shared.ended {
            return Poll::Ready(Ok(0));
        }
        shared.reader = Some(env.state().task_waker());
        drop(shared);
        Poll::Pending
    }

    fn poll_write(
        &mut self,
        env: &mut WorldEnv<'_, S, P>,
        data: &[u8],
    ) -> Poll<Result<usize, ConnError>> {
        let mut shared = self.shared.lock();
        if shared.reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if shared.finished {
            return Poll::Ready(Err(ConnError::Closed));
        }
        if data.is_empty() {
            return Poll::Ready(Ok(0));
        }
        let held = usize::try_from(shared.unwritten).unwrap_or(usize::MAX);
        let room = ROOM.saturating_sub(held);
        if room == 0 {
            shared.writer = Some(env.state().task_waker());
            drop(shared);
            return Poll::Pending;
        }
        let n = room.min(data.len());
        let chunk = match &shared.budget {
            Some(budget) => match ChargedBytes::copy_of(budget, &data[..n]) {
                Some(bytes) => Chunk::from(bytes),
                None => return Poll::Ready(Err(ConnError::Closed)),
            },
            None => Chunk::unpaid(&data[..n]),
        };
        shared.unwritten += n as u64;
        shared.outbound.push_back(chunk);
        shared.wake_runner();
        Poll::Ready(Ok(n))
    }

    /// Ready once the stream below has reported every byte written:
    /// leaving the queue is not enough, as the bytes may still wait below.
    fn poll_flush(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
        let mut shared = self.shared.lock();
        if shared.unwritten == 0 {
            return Poll::Ready(Ok(()));
        }
        if shared.reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        shared.flusher = Some(env.state().task_waker());
        drop(shared);
        Poll::Pending
    }

    /// Ends the code's writes, and is ready once everything queued before
    /// went down and was reported written, and the end went down after it.
    fn poll_shutdown(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
        let mut shared = self.shared.lock();
        if !shared.finished {
            shared.finished = true;
            shared.wake_runner();
        }
        if shared.end_sent && shared.unwritten == 0 {
            return Poll::Ready(Ok(()));
        }
        if shared.reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        shared.flusher = Some(env.state().task_waker());
        drop(shared);
        Poll::Pending
    }

    fn poll_gone(&self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        let mut shared = self.shared.lock();
        if shared.reset {
            return Poll::Ready(());
        }
        shared.gone = Some(env.state().task_waker());
        Poll::Pending
    }
}

impl Drop for TunnelConn {
    fn drop(&mut self) {
        let mut shared = self.shared.lock();
        shared.finished = true;
        shared.released = true;
        shared.wake_runner();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::Harness;
    use crate::stdlib::network::ConnectionExt;
    use fictionet::{Seed, TaskWorks, block_on, lab};
    use std::task::Context;

    type Outcome = Arc<Mutex<Option<Result<(), ConnError>>>>;

    /// Runs `tunnel` in the world of `fcx`, its writes held back, until
    /// its code waits.
    async fn held(fcx: &Cx, tunnel: Tunnel) -> Harness<Tunnel> {
        let mut harness = Harness::new(Seed::from_u64(1), tunnel).with_worker(TaskWorks::new(fcx));
        harness.withhold();
        harness.settle().unwrap();
        moved(fcx, &mut harness).await;
        harness
    }

    /// Lets the run move the tunnel's code, then runs the stack.
    async fn moved(fcx: &Cx, harness: &mut Harness<Tunnel>) {
        fcx.idle().await.expect("the lab runs");
        harness.settle().unwrap();
    }

    /// Writes `data` and notes how its flush ended.
    fn writes(data: &'static [u8], outcome: Outcome) -> Tunnel {
        Tunnel::new(move |fcx, mut conn| async move {
            let flushed = fcx.until_cancelled(conn.write_all(data)).await;
            *outcome.lock() = Some(flushed);
        })
    }

    /// A flush waits until every byte written has gone down the stream,
    /// not just into the tunnel's queue.
    #[test]
    fn a_flush_waits_until_the_bytes_go_down_the_stream() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let outcome = Outcome::default();
            let mut tunnel = held(&fcx, writes(b"hello", outcome.clone())).await;
            assert!(outcome.lock().is_none(), "nothing went down");
            tunnel.allow(1).unwrap();
            moved(&fcx, &mut tunnel).await;
            assert!(!tunnel.output().is_empty());
            assert!(outcome.lock().is_none(), "only part went down");
            tunnel.allow_all().unwrap();
            moved(&fcx, &mut tunnel).await;
            assert_eq!(*outcome.lock(), Some(Ok(())));
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// A reset while a flush waits fails the flush: the bytes never went
    /// down.
    #[test]
    fn a_reset_fails_a_waiting_flush() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let outcome = Outcome::default();
            let mut tunnel = held(&fcx, writes(b"hello", outcome.clone())).await;
            let _ = tunnel.driver().deliver(StreamEvent::Reset).unwrap();
            tunnel.settle().unwrap();
            moved(&fcx, &mut tunnel).await;
            assert_eq!(*outcome.lock(), Some(Err(ConnError::Reset)));
            assert!(tunnel.output().is_empty());
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// A flush that waits in a cancelled region stops with the cancel.
    #[test]
    fn a_flush_waiting_in_a_cancelled_region_stops() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (tunnel, mut conn) = kept(&fcx).await;
            let conn = &mut conn;
            fcx.region(|region| async move {
                region.until_cancelled(conn.write(b"hello")).await.unwrap();
                region.cancel();
                assert_eq!(
                    region.until_cancelled(conn.flush()).await,
                    Err(ConnError::Cancelled)
                );
                Ok(())
            })
            .await?;
            drop(tunnel);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// The tunnel's connection, taken from the code it was handed to, with
    /// the tunnel running and its writes held back.
    async fn kept(fcx: &Cx) -> (Harness<Tunnel>, BoxedConnection) {
        let slot = Arc::new(Mutex::new(None));
        let kept = slot.clone();
        let tunnel = held(
            fcx,
            Tunnel::new(move |_, conn| {
                *kept.lock() = Some(conn);
                async {}
            }),
        )
        .await;
        let conn = slot.lock().take().expect("the takeover ran");
        (tunnel, conn)
    }

    /// Writes from `conn` until the tunnel takes no more, letting the
    /// stack below take what it will after each write. Returns the bytes
    /// written.
    fn fill(fcx: &Cx, tunnel: &mut Harness<Tunnel>, conn: &mut BoxedConnection) -> usize {
        let piece = [7u8; 16 * 1024];
        let mut cx = Context::from_waker(Waker::noop());
        let mut total = 0;
        while let Poll::Ready(wrote) =
            fcx.poll_unless_cancelled(&mut cx, |env| conn.poll_write(env, &piece))
        {
            total += wrote.expect("the tunnel takes the write");
            tunnel.settle().unwrap();
        }
        total
    }

    /// A read that waits in a cancelled region stops with the cancel; in a
    /// live one it waits.
    #[test]
    fn a_read_waiting_in_a_cancelled_region_stops() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (tunnel, mut conn) = kept(&fcx).await;
            let mut buf = [0; 8];
            {
                let mut cx = Context::from_waker(Waker::noop());
                assert!(
                    fcx.poll_unless_cancelled(&mut cx, |env| conn.poll_read(env, &mut buf))
                        .is_pending()
                );
            }
            let (conn, buf) = (&mut conn, &mut buf);
            fcx.region(|region| async move {
                region.cancel();
                assert_eq!(
                    region.until_cancelled(conn.read(buf)).await,
                    Err(ConnError::Cancelled)
                );
                Ok(())
            })
            .await?;
            drop(tunnel);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// A write that waits for room in a cancelled region stops with the
    /// cancel.
    #[test]
    fn a_write_waiting_for_room_in_a_cancelled_region_stops() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (mut tunnel, mut conn) = kept(&fcx).await;
            assert!(fill(&fcx, &mut tunnel, &mut conn) > 0);
            let conn = &mut conn;
            fcx.region(|region| async move {
                region.cancel();
                assert_eq!(
                    region.until_cancelled(conn.write(b"more")).await,
                    Err(ConnError::Cancelled)
                );
                Ok(())
            })
            .await?;
            drop(tunnel);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// What the code wrote counts against its room until the stream below
    /// reports it written, also once it has left the tunnel's queue to
    /// wait below; the report gives the room back.
    #[test]
    fn the_write_limit_counts_what_waits_below() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (mut tunnel, mut conn) = kept(&fcx).await;
            let wrote = fill(&fcx, &mut tunnel, &mut conn);
            assert!(tunnel.driver().holds_output(), "a write waits below");
            assert!(wrote <= ROOM, "{wrote} bytes held, past the {ROOM} of room");
            tunnel.allow_all().unwrap();
            assert_eq!(tunnel.output().len(), wrote);
            let mut cx = Context::from_waker(Waker::noop());
            assert!(
                matches!(fcx.poll_unless_cancelled(&mut cx, |env| conn.poll_write(env, b"more")), Poll::Ready(Ok(n)) if n > 0),
                "the report gave the room back"
            );
            drop(tunnel);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// A shutdown waits until what was written went down and was reported
    /// written, and the end went down after it.
    #[test]
    fn a_shutdown_waits_for_the_queued_bytes_and_the_end() {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (mut tunnel, mut conn) = kept(&fcx).await;
            fcx.until_cancelled(conn.write(b"hello")).await.unwrap();
            let mut cx = Context::from_waker(Waker::noop());
            assert!(
                fcx.poll_unless_cancelled(&mut cx, |env| conn.poll_shutdown(env))
                    .is_pending()
            );
            tunnel.settle().unwrap();
            assert!(!tunnel.ended(), "the end waits behind the bytes");
            assert!(
                fcx.poll_unless_cancelled(&mut cx, |env| conn.poll_shutdown(env))
                    .is_pending()
            );
            tunnel.allow_all().unwrap();
            assert_eq!(tunnel.output(), b"hello");
            assert!(tunnel.ended());
            assert_eq!(
                fcx.poll_unless_cancelled(&mut cx, |env| conn.poll_shutdown(env)),
                Poll::Ready(Ok(()))
            );
            drop(tunnel);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }

    /// The flush count takes every write completion that reaches the
    /// tunnel as its own. That holds because HTTP/1 hands a CONNECT over
    /// only once its answer is reported written: none of the answer's
    /// completions reach the tunnel, and its code's flush waits for its
    /// own bytes.
    #[test]
    fn after_connect_the_tunnel_counts_only_its_own_bytes() {
        use crate::stdlib::web::httpd::{Body, Exchange, Handler, Http1, Reply, UpgradeHandler};

        struct Connects(Outcome);
        impl Handler for Connects {
            fn call(&self, _: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
                let outcome = self.0.clone();
                let mut response = http::Response::new(Body::empty());
                response.extensions_mut().insert(UpgradeHandler::new(
                    move |fcx, mut conn| async move {
                        let flushed = fcx.until_cancelled(conn.write_all(b"tunnel")).await;
                        *outcome.lock() = Some(flushed);
                    },
                ));
                Reply::Now(fictionet::stdlib::web::Response::from_http(response))
            }
        }

        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let outcome = Outcome::default();
            let mut h = Harness::new(
                Seed::from_u64(1),
                Http1::new(Connects(outcome.clone())).upgradable(),
            )
            .with_worker(TaskWorks::new(&fcx));
            h.withhold();
            h.push(b"CONNECT a.test:443 HTTP/1.1\r\nHost: a.test:443\r\n\r\n")
                .unwrap();
            // The answer goes down a byte at a time, each reported
            // written; HTTP/1 holds on until the last one is.
            while !h.output().ends_with(b"\r\n\r\n") {
                assert!(h.layer().then().is_none(), "handed over too soon");
                h.allow(1).unwrap();
            }
            assert!(h.layer().then().is_some(), "handed over to the tunnel");
            let answer = h.output().len();
            // The tunnel's code runs, and its write waits for the stack.
            fcx.idle().await?;
            h.settle().unwrap();
            assert!(
                outcome.lock().is_none(),
                "the tunnel's bytes are held, so its flush waits"
            );
            h.allow_all().unwrap();
            fcx.idle().await?;
            h.settle().unwrap();
            assert_eq!(&h.output()[answer..], b"tunnel");
            assert_eq!(*outcome.lock(), Some(Ok(())));
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}
