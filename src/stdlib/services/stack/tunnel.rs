use std::collections::VecDeque;
use std::convert::Infallible;
use std::sync::Arc;
use std::task::{Poll, Waker};

use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, ChargedBytes, Chunk, CommandOf, Env, EventOf, Layer, LayerWork,
    StreamCommand, StreamEvent, Successor, Top,
};
use fictionet::stdlib::network::TaskWaker;
use fictionet::stdlib::network::{ConnError, Connection, Read};
use fictionet::sync::Mutex;
use fictionet::world::{Env as WorldEnv, Step};
use fictionet_buf::Audit;

/// The most bytes each way a tunnel holds before it stops taking more.
const ROOM: usize = 64 * 1024;

type Start<W> = Box<dyn FnOnce(TunnelConn) -> W + Send>;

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
/// [`Cx::until_cancelled`](crate::Cx::until_cancelled), a read, a write that waits for room, a flush
/// and a shutdown each stop with [`ConnError::Cancelled`] when the region
/// they wait in is cancelled.
/// What the code writes is charged to the stack's budget.
pub struct Tunnel<W = Infallible> {
    shared: Arc<Mutex<Shared>>,
    takeover: Option<Start<W>>,
}

impl<W> Audit for Tunnel<W> {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.shared.audit(held);
        if self.takeover.is_some() {
            held.unseen::<Start<W>>();
        }
    }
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
    fn take_code(&mut self) -> [Option<Waker>; 4] {
        [
            self.reader.take(),
            self.writer.take(),
            self.flusher.take(),
            self.gone.take(),
        ]
    }
}

fn wake(wakers: impl IntoIterator<Item = Option<Waker>>) {
    for waker in wakers.into_iter().flatten() {
        waker.wake();
    }
}

impl Tunnel {
    /// Hands the typed connection back immediately. This bridge asks for
    /// no work; its caller drives the connection in its own world.
    pub fn bridge() -> (Tunnel, TunnelConn) {
        let tunnel = Tunnel::with(None);
        let conn = TunnelConn {
            shared: tunnel.shared.clone(),
        };
        (tunnel, conn)
    }
}

impl<W> Tunnel<W> {
    /// Hands the connection to a step of the caller's choosing.
    pub fn with_step(make: impl FnOnce(TunnelConn) -> W + Send + 'static) -> Self {
        Self::with(Some(Box::new(make)))
    }

    fn with(takeover: Option<Start<W>>) -> Self {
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

impl<W> Drop for Tunnel<W> {
    fn drop(&mut self) {
        let mut shared = self.shared.lock();
        shared.reset = true;
        let wakers = shared.take_code();
        drop(shared);
        wake(wakers);
    }
}

/// A protocol that negotiates a tunnel names it as what comes next; the
/// tunnel reads every byte the client sent behind its request.
impl<W> Successor<Tunnel<W>> for Tunnel<W> {
    fn succeed(next: Tunnel<W>) -> Tunnel<W> {
        next
    }
}

impl<W> Layer for Tunnel<W> {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Takeover<W>;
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
            StreamEvent::Reset => {
                shared.reset = true;
                shared.inbound.clear();
                shared.inbound_len = 0;
                shared.outbound.clear();
            }
        }
        let wakers = shared.take_code();
        drop(shared);
        wake(wakers);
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
        if shared.released && shared.inbound_len != 0 {
            shared.inbound.clear();
            shared.inbound_len = 0;
            shared.outbound.clear();
            shared.unwritten = 0;
            shared.reset = true;
            shared.end_sent = true;
            return Some(StreamCommand::Reset);
        }
        // Bytes leaving the queue still count against the code's room
        // until the stream below reports them written.
        if let Some(chunk) = shared.outbound.pop_front() {
            return Some(StreamCommand::Write(chunk));
        }
        if shared.finished && !shared.end_sent && !shared.reset {
            shared.end_sent = true;
            // A shutdown waits for the end to go down.
            let waker = shared.flusher.take();
            drop(shared);
            wake([waker]);
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<Top>> {
        None
    }

    fn take_work(&mut self, _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Takeover<W>> {
        // The code starts once the tunnel knows what to charge its writes to.
        self.shared.lock().budget.as_ref()?;
        let takeover = self.takeover.take()?;
        let conn = TunnelConn {
            shared: self.shared.clone(),
        };
        let running = takeover(conn);
        Some(Takeover {
            running,
            shared: self.shared.clone(),
        })
    }
}

/// The work of a [`Tunnel`]: the step that took the stream over.
/// Cancelling it drops the step, and with it
/// the connection, which releases the stream.
#[derive(Audit)]
pub struct Takeover<W> {
    running: W,
    shared: Arc<Mutex<Shared>>,
}

impl<S, P, W: Step<S, P, Output = ()>> Step<S, P> for Takeover<W> {
    type Output = ();

    fn step(&mut self, env: &mut WorldEnv<'_, S, P>) -> Poll<()> {
        // Code cancelled before it finished is done with the stream too.
        self.running.step(env)
    }

    fn cancel(self, env: &mut WorldEnv<'_, S, P>) {
        self.running.cancel(env)
    }
}

impl<S, P, W: Step<S, P, Output = ()> + Audit> LayerWork<S, P> for Takeover<W> {}

/// The stream as the code sees it.
#[derive(Audit)]
pub struct TunnelConn {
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
            let waker = shared.runner.clone();
            drop(shared);
            wake([waker]);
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

    fn poll_read_owned(
        &mut self,
        env: &mut WorldEnv<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<Read, ConnError>> {
        if buf.is_empty() {
            return Poll::Ready(Ok(Read::Copied(0)));
        }
        let mut shared = self.shared.lock();
        if let Some(chunk) = shared.inbound.front_mut() {
            let chunk = chunk.split_to(chunk.len().min(buf.len()));
            if shared.inbound.front().is_some_and(|chunk| chunk.is_empty()) {
                shared.inbound.pop_front();
            }
            shared.inbound_len -= chunk.len();
            let waker = shared.runner.clone();
            drop(shared);
            wake([waker]);
            return Poll::Ready(Ok(Read::Owned(chunk)));
        }
        if shared.reset {
            return Poll::Ready(Err(ConnError::Reset));
        }
        if shared.ended {
            return Poll::Ready(Ok(Read::Copied(0)));
        }
        shared.reader = Some(env.state().task_waker());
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
        let waker = shared.runner.clone();
        drop(shared);
        wake([waker]);
        Poll::Ready(Ok(n))
    }

    fn poll_write_chunk(
        &mut self,
        env: &mut WorldEnv<'_, S, P>,
        data: &Chunk,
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
        let n = ROOM.saturating_sub(held).min(data.len());
        if n == 0 {
            shared.writer = Some(env.state().task_waker());
            return Poll::Pending;
        }
        let mut chunk = data.slice(0..n);
        if let Some(budget) = &shared.budget
            && !chunk.repay(budget)
        {
            return Poll::Ready(Err(ConnError::Closed));
        }
        shared.unwritten += n as u64;
        shared.outbound.push_back(chunk);
        let waker = shared.runner.clone();
        drop(shared);
        wake([waker]);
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
        let waker = (!shared.finished).then(|| shared.runner.clone()).flatten();
        shared.finished = true;
        let result = if shared.end_sent && shared.unwritten == 0 {
            Poll::Ready(Ok(()))
        } else if shared.reset {
            Poll::Ready(Err(ConnError::Reset))
        } else {
            shared.flusher = Some(env.state().task_waker());
            Poll::Pending
        };
        drop(shared);
        wake([waker]);
        result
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
        let waker = shared.runner.clone();
        drop(shared);
        wake([waker]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::layer::Harness;
    use crate::stdlib::network::ConnectionExt;
    use fictionet::run::RunTunnel;
    use fictionet::{BoxedConnection, Cx};
    use fictionet::{Seed, TaskWorks, block_on, lab};
    use std::task::Context;

    type Outcome = Arc<Mutex<Option<Result<(), ConnError>>>>;

    #[test]
    fn reset_releases_buffered_input_while_a_peer_end_keeps_it_readable() {
        for reset in [false, true] {
            let budget = Budget::new(4096);
            let (tunnel, conn) = Tunnel::bridge();
            let mut driver = crate::stdlib::layer::Driver::new(
                tunnel,
                fictionet::Stream::new(Seed::from_u64(18)),
                budget.clone(),
                fictionet::time::Instant::ZERO,
            );
            let bytes = Chunk::copy_of(&budget, b"waiting for the reader").unwrap();
            assert!(matches!(
                driver.deliver(StreamEvent::Data(bytes)).unwrap(),
                Admit::Taken
            ));
            assert!(budget.used() > 0);
            let event = if reset {
                StreamEvent::Reset
            } else {
                StreamEvent::Ended
            };
            assert!(matches!(driver.deliver(event).unwrap(), Admit::Taken));
            assert_eq!(budget.used() == 0, reset);
            assert_eq!(conn.shared.lock().inbound.is_empty(), reset);
        }
    }

    #[test]
    fn tunnel_callbacks_run_after_its_state_is_unlocked() {
        struct Check(
            std::sync::Weak<Mutex<Shared>>,
            Arc<std::sync::atomic::AtomicUsize>,
        );
        impl std::task::Wake for Check {
            fn wake(self: Arc<Self>) {
                let shared = self.0.upgrade().unwrap();
                assert!(
                    shared.try_lock().is_some(),
                    "callback ran under the tunnel lock"
                );
                self.1.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
        let tunnel = Tunnel::bridge().0;
        let shared = tunnel.shared.clone();
        let count = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let waker = Waker::from(Arc::new(Check(Arc::downgrade(&shared), count.clone())));
        let mut driver = crate::stdlib::layer::Driver::new(
            tunnel,
            fictionet::Stream::new(Seed::from_u64(18)),
            Budget::new(1 << 20),
            fictionet::time::Instant::ZERO,
        );
        for ending in [false, true] {
            {
                let mut state = shared.lock();
                state.reader = Some(waker.clone());
                state.writer = Some(waker.clone());
                state.flusher = Some(waker.clone());
                state.gone = Some(waker.clone());
            }
            let event = if ending {
                StreamEvent::Ended
            } else {
                StreamEvent::Data(Chunk::unpaid(b"data"))
            };
            assert!(matches!(driver.deliver(event).unwrap(), Admit::Taken));
        }
        assert_eq!(count.load(std::sync::atomic::Ordering::Relaxed), 8);
    }

    async fn held(fcx: &Cx, tunnel: RunTunnel) -> Harness<RunTunnel> {
        let mut harness = Harness::new(Seed::from_u64(1), tunnel).with_worker(TaskWorks::new(fcx));
        harness.withhold();
        harness.settle().unwrap();
        moved(fcx, &mut harness).await;
        harness
    }

    /// Lets the run move the tunnel's code, then runs the stack.
    async fn moved(fcx: &Cx, harness: &mut Harness<RunTunnel>) {
        fcx.idle().await.expect("the lab runs");
        harness.settle().unwrap();
    }

    /// Writes `data` and notes how its flush ended.
    fn writes(data: &'static [u8], outcome: Outcome) -> RunTunnel {
        fictionet::run::tunnel(move |fcx, mut conn| async move {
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
            let _ = tunnel.driver(|driver, room| driver.deliver(room, StreamEvent::Reset)).unwrap().unwrap();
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
    async fn kept(fcx: &Cx) -> (Harness<RunTunnel>, BoxedConnection) {
        let slot = Arc::new(Mutex::new(None));
        let kept = slot.clone();
        let tunnel = held(
            fcx,
            fictionet::run::tunnel(move |_, conn| {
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
    fn fill(fcx: &Cx, tunnel: &mut Harness<RunTunnel>, conn: &mut BoxedConnection) -> usize {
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
            assert!(tunnel.view().holds_output(), "a write waits below");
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
