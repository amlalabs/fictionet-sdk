//! What a stack and its work leave behind when their run is dropped,
//! cancelled or finished, and how a run ends when its connection's
//! shutdown waits, fails or is cancelled.

use crate::common::echo_stack::{Echo, Then};
use crate::common::line_stack::{DatagramApp, Datagrammed, LineApp, LineOut, Lined, Sends};
use fictionet::run::RunTunnel as Tunnel;

use std::convert::Infallible;
use std::future::{Future, pending, poll_fn};
use std::net::SocketAddr;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::task::Poll;
use std::time::Duration;

use fictionet::prelude::*;
use fictionet::stdlib::codec::LineError;
use fictionet::stdlib::layer::{Budget, Harness, LayerWork, Switch};
use fictionet::stdlib::network::{ConnError, ConnInfo, Connection, tcp};
use fictionet::stdlib::services::stack::{self, StackError, StreamEnd, StreamLimits};
use fictionet::world::{Env, Step};
use fictionet::{Cancelled, Cx, Seed, Spawn, Spawned, TaskWorks};

/// A stack's work that runs async code as a task of the run.
#[derive(fictionet_buf::Audit)]
struct Code(Spawned<()>);

impl<S: Spawn, P> Step<S, P> for Code {
    type Output = Result<(), Cancelled>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<(), Cancelled>> {
        self.0.step(env)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.0.cancel(env);
    }
}

impl<S: Spawn, P> LayerWork<S, P> for Code {}

/// Counts the work and stacks dropped.
#[derive(fictionet_buf::Audit, Default)]
struct Lifetime {
    work_dropped: AtomicUsize,
    stacks_dropped: AtomicUsize,
}

/// Work that never finishes.
#[derive(fictionet_buf::Audit)]
struct RetainedWork(Arc<Lifetime>);

impl<S, P> Step<S, P> for RetainedWork {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<()> {
        Poll::Pending
    }
}

impl<S, P> LayerWork<S, P> for RetainedWork {}

impl Drop for RetainedWork {
    fn drop(&mut self) {
        self.0.work_dropped.fetch_add(1, Ordering::SeqCst);
    }
}

/// Starts two pieces of work that never finish as soon as it opens.
#[derive(fictionet_buf::Audit)]
struct Retaining(Arc<Lifetime>);

impl LineApp for Retaining {
    type Timer = ();
    type Work = RetainedWork;
    type Done = ();
    type Next = Infallible;
    type Error = Infallible;

    fn open(&mut self, out: &mut LineOut<'_, Self>) -> Result<(), Infallible> {
        out.start_in_order(RetainedWork(self.0.clone()));
        out.start(RetainedWork(self.0.clone()));
        Ok(())
    }

    fn line(
        &mut self,
        _: Result<Vec<u8>, LineError>,
        _: &mut LineOut<'_, Self>,
    ) -> Result<(), Infallible> {
        Ok(())
    }
}

impl Drop for Retaining {
    fn drop(&mut self) {
        self.0.stacks_dropped.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn dropping_a_harness_drops_the_stack_and_its_work() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(0), |fcx| async move {
        let lifetime = Arc::new(Lifetime::default());
        let mut harness = Harness::new(Seed::from_u64(0), Lined::new(Retaining(lifetime.clone())))
            .with_worker(TaskWorks::new(&fcx));
        harness.settle()?;
        assert_eq!(harness.jobs(), 2);
        assert_eq!(lifetime.work_dropped.load(Ordering::SeqCst), 0);
        drop(harness);
        assert_eq!(lifetime.work_dropped.load(Ordering::SeqCst), 2);
        assert_eq!(lifetime.stacks_dropped.load(Ordering::SeqCst), 1);
        Ok(())
    }))
    .unwrap();
}

/// A connection that never sends and takes every write.
struct Idle;

impl<S: 'static, P: 'static> Connection<S, P> for Idle {
    fn poll_read(&mut self, _: &mut Env<'_, S, P>, _: &mut [u8]) -> Poll<Result<usize, ConnError>> {
        Poll::Pending
    }
    fn poll_write(&mut self, _: &mut Env<'_, S, P>, data: &[u8]) -> Poll<Result<usize, ConnError>> {
        Poll::Ready(Ok(data.len()))
    }
    fn poll_shutdown(&mut self, _: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        Poll::Ready(Ok(()))
    }
}

#[test]
fn dropping_a_stream_run_drops_the_stack_and_its_work() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(0), |fcx| async move {
        let lifetime = Arc::new(Lifetime::default());
        let stack = Lined::new(Retaining(lifetime.clone()));
        let info = ConnInfo::default();
        let (budget, limits) = (Budget::unlimited(), StreamLimits::default());
        let mut run = Box::pin(fcx.run(fictionet::run::stream(
            &fcx,
            Idle,
            &info,
            stack,
            budget,
            limits,
            |_| {},
        )));
        poll_fn(|cx| {
            assert!(run.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        })
        .await;
        assert_eq!(lifetime.work_dropped.load(Ordering::SeqCst), 0);
        drop(run);
        assert_eq!(lifetime.work_dropped.load(Ordering::SeqCst), 2);
        assert_eq!(lifetime.stacks_dropped.load(Ordering::SeqCst), 1);
        Ok(())
    }))
    .unwrap();
}

impl<S: 'static, P: 'static> fictionet::stdlib::network::DatagramSocket<S, P> for Idle {
    fn poll_recv(
        &mut self,
        _: &mut Env<'_, S, P>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), fictionet::RecvError>> {
        Poll::Pending
    }
    fn send_to(&mut self, _: &mut Env<'_, S, P>, _: &[u8], _: SocketAddr) {}
}

/// Answers nothing, and counts its drop.
struct Silent(Arc<Lifetime>);

impl DatagramApp for Silent {
    type Timer = ();

    fn line(&mut self, _: Result<Vec<u8>, LineError>, _: SocketAddr, _: &mut Sends<'_, ()>) {}
}

impl Drop for Silent {
    fn drop(&mut self) {
        self.0.stacks_dropped.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn dropping_a_datagram_run_drops_the_stack() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(0), |fcx| async move {
        let lifetime = Arc::new(Lifetime::default());
        let local: SocketAddr = "127.0.0.1:7".parse()?;
        let stack = Datagrammed::new(Silent(lifetime.clone()), Some(local));
        let mut run = Box::pin(fcx.run(fictionet::run::datagrams(
            &fcx,
            Idle,
            local,
            stack,
            Budget::unlimited(),
            // The run is polled once and dropped: its limit never comes.
            stack::DatagramLimits {
                idle: std::time::Duration::from_secs(3600),
            },
            |_| {},
        )));
        poll_fn(|cx| {
            assert!(run.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        })
        .await;
        assert_eq!(lifetime.stacks_dropped.load(Ordering::SeqCst), 0);
        drop(run);
        assert_eq!(lifetime.stacks_dropped.load(Ordering::SeqCst), 1);
        Ok(())
    }))
    .unwrap();
}

/// Work that never finishes and cancels its own region as it starts, as a
/// stdlib timeout inside work may.
fn cancels_itself() -> Code {
    Code(Spawned::new(|job: Cx| async move {
        job.cancel();
        pending::<()>().await
    }))
}

/// Closes on its first line, and starts work that writes a goodbye
/// later, which it never does.
struct Goodbye;

impl LineApp for Goodbye {
    type Timer = ();
    type Work = Code;
    type Done = Result<(), Cancelled>;
    type Next = Infallible;
    type Error = Infallible;

    fn line(
        &mut self,
        _: Result<Vec<u8>, LineError>,
        out: &mut LineOut<'_, Self>,
    ) -> Result<(), Infallible> {
        out.start(cancels_itself());
        out.close();
        Ok(())
    }
}

#[test]
fn work_that_cancels_its_own_region_keeps_the_world_running() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let r = fictionet::block_on(fictionet::lab(Seed::from_u64(1), |fcx| async move {
            let (a, b) = fictionet::pair();
            let client = tcp::endpoint(&fcx, a, "10.0.0.2".parse()?);
            let server = tcp::endpoint(&fcx, b, "10.0.0.1".parse()?);
            crate::common::line_stack::listen(
                &fcx,
                server.listen(7)?,
                StreamLimits::default(),
                || Lined::new(Goodbye),
            );
            let mut conn = fcx.run(client.connect(&fcx, "10.0.0.1:7".parse()?)).await?;
            fcx.until_cancelled(conn.write_all(b"bye\n")).await?;
            assert_eq!(fcx.until_cancelled(conn.read(&mut [0; 1])).await?, 0);
            fcx.cancel();
            Ok(())
        }));
        let _ = tx.send(r.map_err(|e| e.to_string()));
    });
    rx.recv_timeout(Duration::from_secs(20))
        .expect("lab finishes")
        .expect("the world survives work cancelling its own region");
}

/// Work that spawns a task waiting for its cancel, and finishes at once.
fn spawn_work(stopped: Arc<AtomicBool>) -> Code {
    Code(Spawned::new(move |job: Cx| async move {
        job.spawn(move |fcx| async move {
            fcx.cancelled().await;
            stopped.store(true, Ordering::SeqCst);
            Ok(())
        });
    }))
}

/// Starts work that spawns a task on its first line, and closes.
struct Spawning(Arc<AtomicBool>);

impl LineApp for Spawning {
    type Timer = ();
    type Work = Code;
    type Done = Result<(), Cancelled>;
    type Next = Infallible;
    type Error = Infallible;

    fn line(
        &mut self,
        _: Result<Vec<u8>, LineError>,
        out: &mut LineOut<'_, Self>,
    ) -> Result<(), Infallible> {
        out.start(spawn_work(self.0.clone()));
        out.close();
        Ok(())
    }
}

#[test]
fn finishing_a_run_cancels_and_joins_its_spawned_work() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(2), |fcx| async move {
        let (a, b) = fictionet::pair();
        let client = tcp::endpoint(&fcx, a, "10.0.0.2".parse()?);
        let server = tcp::endpoint(&fcx, b, "10.0.0.1".parse()?);
        let mut listener = server.listen(7)?;
        fcx.spawn(move |fcx| async move {
            let mut conn = fcx.run(client.connect(&fcx, "10.0.0.1:7".parse()?)).await?;
            fcx.until_cancelled(conn.write_all(b"bye\n")).await?;
            fcx.cancelled().await;
            Ok(())
        });
        let conn = fcx.run(listener.accept(&fcx)).await?;
        let info = ConnInfo::new(1, conn.local_addr(), conn.peer_addr());
        let stopped = Arc::new(AtomicBool::new(false));
        let stack = Lined::new(Spawning(stopped.clone()));
        let (budget, limits) = (Budget::unlimited(), StreamLimits::default());
        let ended = fcx
            .run(fictionet::run::stream(
                &fcx,
                conn,
                &info,
                stack,
                budget,
                limits,
                |_| {},
            ))
            .await;
        assert!(matches!(ended, Ok(StreamEnd::Finished)), "{ended:?}");
        assert!(stopped.load(Ordering::SeqCst));
        assert!(!fcx.is_cancelled());
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// Work that spawns a task that fails, and never finishes itself.
fn background_failure() -> Code {
    Code(Spawned::new(|job: Cx| async move {
        job.spawn(|_| async { Err(fictionet::Error::msg("boom")) });
        pending::<()>().await
    }))
}

/// A stack over a connection with nothing to read: it may fail as it
/// opens, may start failing work, and counts how often it heard the end.
#[derive(Default)]
struct Terminal {
    background: bool,
    fail: bool,
    ended: Arc<AtomicUsize>,
}

impl LineApp for Terminal {
    type Timer = ();
    type Work = Code;
    type Done = Result<(), Cancelled>;
    type Next = Infallible;
    type Error = std::io::Error;

    fn open(&mut self, out: &mut LineOut<'_, Self>) -> Result<(), std::io::Error> {
        if self.background {
            out.start(background_failure());
        }
        if self.fail {
            return Err(std::io::Error::other("the stack failed first"));
        }
        Ok(())
    }

    fn line(
        &mut self,
        _: Result<Vec<u8>, LineError>,
        _: &mut LineOut<'_, Self>,
    ) -> Result<(), std::io::Error> {
        panic!("the terminal connection sends no lines")
    }

    fn ended(&mut self, _: &mut LineOut<'_, Self>) -> Result<(), std::io::Error> {
        self.ended.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Shutdown {
    Ready(Result<(), ConnError>),
    Pending,
}

/// A connection whose peer has already sent everything, and whose
/// shutdown behaves as `shutdown` says.
struct TerminalConn {
    shutdown: Shutdown,
    /// Set each time the shutdown is polled.
    polled: Arc<AtomicBool>,
}

impl<S: 'static, P: 'static> Connection<S, P> for TerminalConn {
    fn poll_read(&mut self, _: &mut Env<'_, S, P>, _: &mut [u8]) -> Poll<Result<usize, ConnError>> {
        Poll::Ready(Ok(0))
    }

    fn poll_write(&mut self, _: &mut Env<'_, S, P>, _: &[u8]) -> Poll<Result<usize, ConnError>> {
        panic!("these stacks write nothing")
    }

    fn poll_shutdown(&mut self, _: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        self.polled.store(true, Ordering::SeqCst);
        match self.shutdown {
            Shutdown::Ready(result) => Poll::Ready(result),
            Shutdown::Pending => Poll::Pending,
        }
    }
}

/// Runs a [`Terminal`] over a [`TerminalConn`] with `shutdown`.
fn terminal_run(
    stack: Terminal,
    shutdown: Shutdown,
    cancel: bool,
) -> (
    Result<StreamEnd, StackError<String>>,
    Duration,
    Arc<AtomicUsize>,
) {
    let ended = stack.ended.clone();
    let out = Arc::new(std::sync::Mutex::new(None));
    let slot = out.clone();
    fictionet::block_on(fictionet::lab(Seed::from_u64(4), move |fcx| async move {
        let polled = Arc::new(AtomicBool::new(false));
        let conn = TerminalConn {
            shutdown,
            polled: polled.clone(),
        };
        let info = ConnInfo::new(42, "10.0.0.1:7".parse()?, "10.0.0.2:1234".parse()?);
        let started = fcx.now();
        let (budget, limits) = (Budget::unlimited(), StreamLimits::default());
        let mut result = None;
        // The run goes in a region of its own, which holds the run's region
        // and is cancelled with it.
        let slot_ref = &mut result;
        fcx.region(|region| async move {
            let mut run = std::pin::pin!(region.run(fictionet::run::stream(
                &region,
                conn,
                &info,
                Lined::new(stack),
                budget,
                limits,
                |_| {}
            )));
            *slot_ref = Some(
                poll_fn(|cx| {
                    let result = run.as_mut().poll(cx);
                    if result.is_pending() && cancel && polled.swap(false, Ordering::SeqCst) {
                        // Cancel only once shutdown has actually waited.
                        region.cancel();
                    }
                    result
                })
                .await,
            );
            Ok(())
        })
        .await?;
        let result = result.expect("the run ended");
        let took = fcx.now().since_start() - started.since_start();
        let result = result.map_err(|e| match e {
            StackError::Layer(e) => StackError::Layer(fictionet::ErrorChain(&e).to_string()),
            StackError::Timer { layer, refused } => StackError::Timer { layer, refused },
            StackError::Unmoved { layer } => StackError::Unmoved { layer },
            StackError::Panicked(note) => StackError::Panicked(note),
            StackError::Cancelled => StackError::Cancelled,
        });
        assert!(!fcx.is_cancelled(), "the caller's region is untouched");
        *slot.lock().unwrap() = Some((result, took));
        Ok(())
    }))
    .unwrap();
    let (result, took) = out.lock().unwrap().take().expect("the run ended");
    (result, took, ended)
}

/// A task of the stack's work that fails ends that work and the run, as a
/// cancel of the run's region, and leaves the caller's region alone. Before,
/// work whose task failed was polled for ever and the run never ended.
#[test]
fn a_background_failure_ends_the_run_and_spares_the_caller() {
    let stack = Terminal {
        background: true,
        ..Terminal::default()
    };
    let (result, _, _) = terminal_run(stack, Shutdown::Ready(Ok(())), false);
    assert!(matches!(result, Err(StackError::Cancelled)), "{result:?}");
}

#[test]
fn a_stack_error_stays_primary_when_background_work_fails() {
    let stack = Terminal {
        background: true,
        fail: true,
        ..Terminal::default()
    };
    let (result, _, ended) = terminal_run(stack, Shutdown::Ready(Ok(())), false);
    match result {
        Err(StackError::Layer(e)) => assert!(e.contains("the stack failed first"), "{e}"),
        other => panic!("{other:?}"),
    }
    assert_eq!(
        ended.load(Ordering::SeqCst),
        0,
        "a failed stack hears nothing more"
    );
}

#[test]
fn a_shutdown_cancelled_while_it_waits_returns_the_cancel() {
    let (result, _, ended) = terminal_run(Terminal::default(), Shutdown::Pending, true);
    assert!(matches!(result, Err(StackError::Cancelled)), "{result:?}");
    assert_eq!(
        ended.load(Ordering::SeqCst),
        1,
        "the stack heard the end once"
    );
}

#[test]
fn a_shutdown_that_never_finishes_times_out() {
    let (result, took, ended) = terminal_run(Terminal::default(), Shutdown::Pending, false);
    assert!(
        matches!(result, Ok(StreamEnd::Conn(ConnError::TimedOut))),
        "{result:?}"
    );
    assert_eq!(took, StreamLimits::default().write_timeout.unwrap());
    assert_eq!(ended.load(Ordering::SeqCst), 1);
}

#[test]
fn a_shutdown_that_fails_ends_the_run_with_its_error() {
    for error in [
        ConnError::Reset,
        ConnError::Closed,
        ConnError::TimedOut,
        ConnError::Broken,
    ] {
        let (result, _, ended) =
            terminal_run(Terminal::default(), Shutdown::Ready(Err(error)), false);
        assert!(
            matches!(result, Ok(StreamEnd::Conn(e)) if e == error),
            "{error:?}: {result:?}"
        );
        assert_eq!(ended.load(Ordering::SeqCst), 1);
    }
}

#[test]
fn a_stack_error_stays_primary_when_shutdown_is_cancelled() {
    let stack = Terminal {
        fail: true,
        ..Terminal::default()
    };
    let (result, _, _) = terminal_run(stack, Shutdown::Pending, true);
    assert!(matches!(result, Err(StackError::Layer(_))), "{result:?}");
}

#[test]
fn a_successful_shutdown_finishes_the_run() {
    let (result, _, ended) = terminal_run(Terminal::default(), Shutdown::Ready(Ok(())), false);
    assert!(matches!(result, Ok(StreamEnd::Finished)), "{result:?}");
    assert_eq!(ended.load(Ordering::SeqCst), 1);
}

/// A connection that hands the runner every byte at once and cancels the
/// run's region as it does: a stop that lands between reads. It cancels
/// `region`, which holds the run's region.
struct Feed {
    bytes: Option<Vec<u8>>,
    region: Cx,
}

impl<S: 'static, P: 'static> Connection<S, P> for Feed {
    fn poll_read(
        &mut self,
        _: &mut Env<'_, S, P>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, ConnError>> {
        let Some(bytes) = self.bytes.take() else {
            return Poll::Pending;
        };
        self.region.cancel();
        let n = buf.len().min(bytes.len());
        buf[..n].copy_from_slice(&bytes[..n]);
        if n < bytes.len() {
            self.bytes = Some(bytes[n..].to_vec());
        }
        Poll::Ready(Ok(n))
    }
    fn poll_write(&mut self, _: &mut Env<'_, S, P>, data: &[u8]) -> Poll<Result<usize, ConnError>> {
        Poll::Ready(Ok(data.len()))
    }
    fn poll_shutdown(&mut self, _: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
        Poll::Ready(Ok(()))
    }
}

/// Once the run's region is cancelled, nothing is handed on: the run
/// returns the cancel, however many lines come before the handover, and
/// the next protocol's code never runs.
#[test]
fn a_cancelled_region_hands_no_connection_off() {
    for lines in 0..70 {
        let mut input = b"x\n".repeat(lines);
        input.extend_from_slice(b"handoff\n");
        let took_over = Arc::new(AtomicBool::new(false));
        let flag = took_over.clone();
        let then: Then = Arc::new(move || {
            let flag = flag.clone();
            fictionet::run::tunnel(move |_, _| async move { flag.store(true, Ordering::SeqCst) })
        });
        let served = Arc::new(std::sync::Mutex::new(None));
        let slot = served.clone();
        fictionet::block_on(fictionet::lab(Seed::from_u64(0), |fcx| async move {
            let stack: Switch<Lined<Echo>, Tunnel> =
                Switch::new(Lined::new(Echo { then: Some(then) }));
            let (budget, limits) = (Budget::unlimited(), StreamLimits::default());
            let info = ConnInfo::default();
            fcx.region(|region| async move {
                let feed = Feed {
                    bytes: Some(input),
                    region: region.clone(),
                };
                let result = region
                    .run(fictionet::run::stream(
                        &region,
                        feed,
                        &info,
                        stack,
                        budget,
                        limits,
                        |_| {},
                    ))
                    .await;
                *slot.lock().unwrap() = Some(matches!(result, Err(StackError::Cancelled)));
                Ok(())
            })
            .await
        }))
        .unwrap();
        assert_eq!(
            served.lock().unwrap().take(),
            Some(true),
            "{lines} lines before the handover"
        );
        assert!(
            !took_over.load(Ordering::SeqCst),
            "{lines} lines before the handover"
        );
    }
}
