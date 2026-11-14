use fictionet::sync::Mutex;
use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::Poll;

use crate::packet_queue::cost;
use crate::run::{AsyncState, OUTSIDE, Release, RunProc, RunShared};
use crate::world::{Env, LinkEnd, Step};
use crate::{Cancelled, Cx, Packet};

/// Makes two connected [`End`]s and returns them.
///
/// A packet sent into one end comes out of the other, in order. Think of
/// the pair as a network cable with a plug at each end, as the diagram
/// below shows. Inside, it is a link of the run's world, with one queue
/// each way. The queues have no size limit. Dropping either end closes
/// both directions.
///
#[doc = include_str!("../docs/diagrams/pair.svg")]
///
/// A pair belongs to one run: the first time one of its ends is received
/// from in a run's task, its link is made in that run's world, and both
/// ends are that run's from then on. Packets sent before that wait in
/// the pair, and go into the link first. Once the link is made, both ends
/// work only inside that run's tasks, while the run polls them: used
/// anywhere else, or in another run, they panic with a message that says
/// so.
///
/// `pair` is the basic building block: everything in
/// [`stdlib`](crate::stdlib) is wired together with it. A world uses it to
/// connect two pieces by hand, for example a route of the network's
/// [fabric](crate::fabric::wire) and the machine behind it. Sandboxes do not come from `pair`: each one reaches the
/// world as an [`Attachment`](crate::Attachment).
pub fn pair() -> (End, End) {
    make(None, None)
}

/// Makes a cable that drops `guard` when the cable closes, from either end.
/// [`Attacher`](crate::Attacher) uses this to hold a name until then.
pub(crate) fn pair_with_guard(guard: Option<Box<dyn Send>>) -> (End, End) {
    make(guard, None)
}

/// What a queued packet costs against a limit beyond its bytes: its
/// backing's record ([`Chunk::HEADER`](crate::Chunk::HEADER))
/// and its place in the queue, the packet beside the word that says its
/// slot is written and its share of the block of slots it sits in, at most
/// two words. So a flood of tiny packets is bounded by what it keeps alive
/// too.
pub const PACKET_COST: usize = crate::Chunk::HEADER + size_of::<Packet>() + 2 * size_of::<usize>();

/// Makes a [`pair`] whose queues each hold at most `limit` bytes, counting
/// each packet's allocated capacity plus [`PACKET_COST`]. A packet sent
/// past that is dropped, as on a congested link. Use it for links on the
/// agent's path, where an unlimited queue would let the agent grow the
/// world's memory without end.
pub fn pair_with_limit(limit: usize) -> (End, End) {
    make(None, Some(limit))
}

fn make(guard: Option<Box<dyn Send>>, limit: Option<usize>) -> (End, End) {
    let pair = Arc::new(Pair {
        state: Mutex::new(State::Unbound {
            toward: [VecDeque::new(), VecDeque::new()],
            held: [0, 0],
        }),
        guard: Mutex::new(guard),
        limit,
        dropped: [AtomicBool::new(false), AtomicBool::new(false)],
    });
    (
        End {
            pair: pair.clone(),
            side: 0,
            bound: None,
            handed: false,
        },
        End {
            pair,
            side: 1,
            bound: None,
            handed: false,
        },
    )
}

/// What both ends share.
struct Pair {
    state: Mutex<State>,
    /// Dropped when the first end is dropped.
    guard: Mutex<Option<Box<dyn Send>>>,
    /// The most bytes each queue may hold, if limited.
    limit: Option<usize>,
    /// Which ends were dropped.
    dropped: [AtomicBool; 2],
}

/// Where a pair's packets are.
enum State {
    /// No run has made its link yet: the packets sent toward each end, and
    /// what they count against the limit.
    Unbound {
        toward: [VecDeque<Packet>; 2],
        held: [usize; 2],
    },
    /// Its link, in the world of `run`.
    Bound {
        run: std::sync::Weak<RunShared>,
        ends: [LinkEnd; 2],
    },
}

/// One end of a two-way packet link, made by [`pair`]: something that
/// sends and receives packets.
///
/// Whatever is sent into one end comes out of the other. An end is the one
/// shape every part of a world shares. A sandbox reaches the world as an
/// [`Attachment`](crate::Attachment), which carries an end. Every stdlib
/// function that moves packets takes ends and returns new ones, so the
/// pieces of a network plug into each other. A piece that changes packets
/// on their way, such as a [`tap`](crate::stdlib::network::tap), is a task
/// between two links: it receives on one end and sends on another.
///
/// Receive with [`Cx::recv`] and `.await` it. Send with
/// [`send`](End::send), which never waits.
///
/// An end belongs to one task at a time: the task that last received or
/// sent on it. It may move to another task, as any value does, but two
/// tasks may not use it at once. A receive that waits leaves its task
/// waiting at the end, and a receive or send on the end from another task
/// while it waits panics, naming both tasks, since it would take the end
/// from the waiting task, which would then never be woken. To share a
/// link between tasks, give its end to one task and pass packets to it.
///
/// Dropping one end closes the link. Packets still queued for it are
/// lost. The other end then receives every packet that was already sent to
/// it, and after that [`Cx::recv`] returns [`RecvError::Closed`]. That
/// holds for one link. A chain of them, such as a sandbox behind a
/// [`stdlib::network::delay`](crate::stdlib::network::delay), may lose
/// packets on the way: each stdlib task stops when its region is
/// cancelled, and on `Closed` by its own rule. A `delay` stops as soon as
/// either side closes, and drops what it still holds. [Three kinds of
/// functions](crate::stdlib#three-kinds-of-functions) lists the rule of
/// each.
///
/// An end holds no borrowed references, because most ends end up inside
/// background tasks. Such a task can outlive the function that started
/// it, but not its owning [region](Cx#regions) (see [What ends
/// what](crate::guide::running#what-ends-what)). An end is `Send`, so a
/// run's future that holds it is.
pub struct End {
    pair: Arc<Pair>,
    /// Which end this is: 0 or 1.
    side: usize,
    /// Its run and its end of the link, once the link is made.
    bound: Option<(Arc<RunShared>, LinkEnd)>,
    /// Its link end was handed to the world with [`into_link`](End::into_link):
    /// dropping it closes nothing.
    handed: bool,
}

impl End {
    /// This end of the pair's link in `run`'s world, which `env` is a step
    /// of, made now if no run has made it.
    ///
    /// # Panics
    ///
    /// If another run made the link.
    fn bind(&mut self, run: &Arc<RunShared>, env: &mut Env<'_, AsyncState, RunProc>) -> LinkEnd {
        if let Some((_, end)) = &self.bound {
            return *end;
        }
        let mut state = self.pair.state.lock();
        let ends = match &mut *state {
            State::Bound { run: made_in, ends } => {
                assert!(
                    std::ptr::eq(made_in.as_ptr(), Arc::as_ptr(run)),
                    "a pair is used inside one run"
                );
                *ends
            }
            State::Unbound { toward, .. } => {
                let (a, b) = env.link(self.pair.limit);
                let ends = [a, b];
                for (to, queued) in toward.iter_mut().enumerate() {
                    for packet in queued.drain(..) {
                        // It was counted against the limit when it was
                        // sent, so it fits.
                        let _ = env.send(ends[1 - to], packet);
                    }
                }
                for (side, &end) in ends.iter().enumerate() {
                    if self.pair.dropped[side].load(Ordering::Acquire) {
                        env.close(end);
                    }
                    env.let_go(end);
                }
                *state = State::Bound {
                    run: Arc::downgrade(run),
                    ends,
                };
                ends
            }
        };
        drop(state);
        let end = ends[self.side];
        self.bound = Some((run.clone(), end));
        end
    }

    /// The bytes waiting for this end to read, counted as for a limit: in
    /// the pair before its link is made, in the link after. A pair without
    /// a limit counts nothing before its link is made.
    #[cfg(test)]
    pub(crate) fn queued(&self) -> usize {
        match &*self.pair.state.lock() {
            State::Unbound { held, .. } => held[self.side],
            State::Bound { run, ends } => {
                let run = run.upgrade().unwrap_or_else(|| panic!("{OUTSIDE}"));
                let end = ends[self.side];
                run.lend
                    .borrow(|env| env.queued(end))
                    .unwrap_or_else(|| panic!("{OUTSIDE}"))
            }
        }
    }

    /// Whether the other end is gone.
    pub(crate) fn peer_gone(&self) -> bool {
        self.pair.dropped[1 - self.side].load(Ordering::Acquire)
    }

    /// Takes the next packet sent to this end, as a step of the task being
    /// polled in `run`'s world: `Ok(None)` when there is none yet, which
    /// leaves the task waiting at the end until a packet comes or the link
    /// closes, and [`RecvError::Closed`] once the link is closed and every
    /// packet sent here has been taken.
    pub(crate) fn take(
        &mut self,
        run: &Arc<RunShared>,
        env: &mut Env<'_, AsyncState, RunProc>,
    ) -> Result<Option<Packet>, RecvError> {
        let end = self.bind(run, env);
        // The end is the task's while it uses it: for the rest of its step,
        // or, when it finds nothing, until a packet comes, the link closes,
        // or the receive is dropped. Another task may take it over only
        // when this one no longer waits there; while it does, that panics.
        AsyncState::hold_to_use(env, end);
        env.recv(end).map_err(|_| RecvError::Closed)
    }

    /// Ready while fewer than `under` packets this end sent wait at the
    /// other end to be taken. Otherwise it waits for the other end to take
    /// one, in a step of the task polled with `cx`: a take there, or the
    /// link closing, polls the task again. For a reader of an outside
    /// source that sends here only what the world takes, so that what the
    /// world does not take is left at the source.
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run the end's link was made in.
    pub(crate) fn poll_taken(
        &mut self,
        fcx: &Cx,
        cx: &mut std::task::Context<'_>,
        under: usize,
    ) -> Poll<()> {
        fcx.run.step_in(cx, |env| {
            let end = self.bind(&fcx.run, env);
            // The end is the task's while it uses it, for the rest of its
            // step, and while it waits there, as for a receive.
            AsyncState::hold_to_use(env, end);
            if env.waiting(end.other()) < under {
                return Poll::Ready(());
            }
            env.wait_taken(end);
            Poll::Pending
        })
    }

    /// Sends a packet to the other end.
    ///
    /// This never waits, so it takes no context and cannot be cancelled.
    /// If the other end is gone, the packet is lost, as on an unplugged
    /// network link.
    ///
    /// An end from [`pair`] has no size limit, so its `send` never drops a
    /// packet while the other end exists. To model a link whose queue
    /// fills up and drops packets, add one on purpose with
    /// [`stdlib::network::bottleneck`](crate::stdlib::network::bottleneck),
    /// or make the pair with [`pair_with_limit`].
    ///
    /// # Panics
    ///
    /// Outside the tasks of the run the end's link was made in, and when
    /// another task waits to receive at this end: an end belongs to one
    /// task at a time (see [`End`]).
    pub fn send(&mut self, packet: Packet) {
        if self.pair.dropped[1 - self.side].load(Ordering::Acquire) {
            return;
        }
        if self.bound.is_none() {
            let mut state = self.pair.state.lock();
            match &mut *state {
                State::Unbound { toward, held } => {
                    let to = 1 - self.side;
                    if let Some(limit) = self.pair.limit {
                        let Some(total) = cost(&packet).and_then(|cost| held[to].checked_add(cost))
                        else {
                            return;
                        };
                        if total > limit {
                            return;
                        }
                        held[to] = total;
                    }
                    toward[to].push_back(packet);
                    return;
                }
                State::Bound { run, ends } => {
                    let run = run.upgrade().unwrap_or_else(|| panic!("{OUTSIDE}"));
                    self.bound = Some((run, ends[self.side]));
                }
            }
        }
        let (run, end) = self.bound.as_ref().expect("bound above");
        let end = *end;
        let sent = run.lend.borrow(|env| {
            let held = AsyncState::hold_to_use(env, end);
            // A packet the other end's queue has no room for is dropped,
            // as on a congested link: an end's send never waits. An end
            // used where no task is stepped, as when a task's future is
            // dropped, is let go at once.
            if env.send(end, packet).is_err() || !held {
                AsyncState::let_go(env, end);
            }
            // The task waiting at the other end is woken now, at the send,
            // so that it is polled in the next turn in the order it was
            // woken.
            if let Some(waiter) = env.recv_waiter(end.other()) {
                env.state().wake_task(waiter);
            }
        });
        if sent.is_none() {
            panic!("{OUTSIDE}");
        }
    }

    /// Hands this end's link end to the world, as a step of the task
    /// being polled in `fcx`'s run: the step makes the link if no run has,
    /// and its output is the link end, which then belongs to no proc, for
    /// a proc of the world such as the network to take. The `End` is used
    /// up, and the link lives on in the world: it closes when the proc
    /// that takes the end closes it or retires.
    ///
    /// # Panics
    ///
    /// When another task waits to receive at this end (see [`End`]).
    pub fn into_link(self, fcx: &Cx) -> IntoLink {
        IntoLink {
            run: fcx.run.clone(),
            end: Some(self),
        }
    }
}

/// The step of [`End::into_link`].
pub struct IntoLink {
    run: Arc<RunShared>,
    end: Option<End>,
}

impl Step<AsyncState, RunProc> for IntoLink {
    type Output = LinkEnd;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<LinkEnd> {
        let mut end = self.end.take().expect("the hand-over is stepped once");
        let link = end.bind(&self.run, env);
        AsyncState::hold_to_use(env, link);
        AsyncState::let_go(env, link);
        end.handed = true;
        Poll::Ready(link)
    }
}

impl Drop for End {
    fn drop(&mut self) {
        if self.handed {
            return;
        }
        self.pair.dropped[self.side].store(true, Ordering::Release);
        let guard = self.pair.guard.lock().take();
        drop(guard);
        let bound = self
            .bound
            .take()
            .or_else(|| match &*self.pair.state.lock() {
                State::Bound { run, ends } => Some((run.upgrade()?, ends[self.side])),
                State::Unbound { .. } => None,
            });
        let Some((run, end)) = bound else {
            // Not made yet: the link is made closed at this end.
            return;
        };
        let closed = run.lend.borrow(|env| {
            // The tasks waiting at either end are woken now, at the close.
            let waiters = [end, end.other()].map(|end| env.recv_waiter(end));
            AsyncState::hold(env, end);
            env.close(end);
            AsyncState::let_go(env, end);
            for waiter in waiters.into_iter().flatten() {
                env.state().wake_task(waiter);
            }
        });
        if closed.is_none() {
            run.release(Release::End(end));
        }
    }
}

impl std::fmt::Debug for End {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("End").field("side", &self.side).finish()
    }
}

/// The step behind [`Cx::recv`]: the next packet sent to an end.
pub struct Recv<'a> {
    fcx: &'a Cx,
    end: &'a mut End,
}

impl<'a> Recv<'a> {
    pub(crate) fn new(fcx: &'a Cx, end: &'a mut End) -> Recv<'a> {
        Recv { fcx, end }
    }
}

impl Step<AsyncState, RunProc> for Recv<'_> {
    type Output = Result<Packet, RecvError>;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        if self.fcx.is_cancelled() {
            return Poll::Ready(Err(RecvError::Cancelled));
        }
        match self.end.take(&self.fcx.run, env) {
            Ok(Some(packet)) => Poll::Ready(Ok(packet)),
            Ok(None) => Poll::Pending,
            Err(closed) => Poll::Ready(Err(closed)),
        }
    }

    /// A receive dropped before it got a packet waits no more: the task
    /// lets go of the end, so the end may move to another task.
    fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
        if let Some((_, end)) = self.end.bound
            && env.holds(end)
        {
            AsyncState::let_go(env, end);
        }
    }
}

/// Why [`Cx::recv`] returned no packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecvError {
    /// The other end is gone, and every packet it sent has been received.
    Closed,
    /// The [region](Cx#regions) of the `Cx` passed to `recv` was cancelled.
    Cancelled,
}

impl std::fmt::Display for RecvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RecvError::Closed => f.write_str("the other end of the link is gone"),
            RecvError::Cancelled => f.write_str("the receive stopped"),
        }
    }
}

impl std::error::Error for RecvError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            RecvError::Closed => None,
            RecvError::Cancelled => Some(&Cancelled),
        }
    }
}

impl From<Cancelled> for RecvError {
    fn from(_: Cancelled) -> Self {
        RecvError::Cancelled
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Packets sent before any run made the link go into it first, and the
    /// limit counts them.
    #[test]
    fn packets_sent_before_the_link_is_made_arrive_first_and_count() {
        let limit = 2 * (PACKET_COST + 8);
        let (mut a, mut b) = pair_with_limit(limit);
        let packet = |tag: u8| {
            let mut bytes = Vec::with_capacity(8);
            bytes.push(tag);
            Packet::new(bytes)
        };
        for tag in 0..3 {
            b.send(packet(tag));
        }
        crate::block_on(crate::lab(crate::Seed::from_u64(0), |fcx| async move {
            assert_eq!(fcx.recv(&mut a).await?, [0]);
            assert_eq!(fcx.recv(&mut a).await?, [1]);
            b.send(packet(3));
            assert_eq!(
                fcx.recv(&mut a).await?,
                [3],
                "the third packet was past the limit"
            );
            drop(b);
            assert_eq!(fcx.recv(&mut a).await, Err(RecvError::Closed));
            Ok(())
        }))
        .unwrap();
    }

    /// An end dropped before the link is made leaves it closed that way.
    #[test]
    fn an_end_dropped_before_the_link_is_made_is_closed() {
        let (mut a, mut b) = pair();
        b.send(Packet::new(vec![7]));
        drop(b);
        assert!(a.peer_gone());
        crate::block_on(crate::lab(crate::Seed::from_u64(0), |fcx| async move {
            assert_eq!(fcx.recv(&mut a).await?, [7]);
            assert_eq!(fcx.recv(&mut a).await, Err(RecvError::Closed));
            Ok(())
        }))
        .unwrap();
    }

    /// A task waiting to receive is readied by a send from another task,
    /// and by the other end's drop.
    #[test]
    fn a_waiting_receiver_is_readied_by_a_send_and_by_the_close() {
        crate::block_on(crate::lab(crate::Seed::from_u64(0), |fcx| async move {
            let (mut a, mut b) = pair();
            let reader = fcx.spawn(move |fcx| async move {
                assert_eq!(fcx.recv(&mut a).await?, [1]);
                assert_eq!(fcx.recv(&mut a).await, Err(RecvError::Closed));
                Ok(())
            });
            fcx.idle().await?;
            b.send(Packet::new(vec![1]));
            fcx.idle().await?;
            drop(b);
            reader.join(&fcx).await?;
            Ok(())
        }))
        .unwrap();
    }

    /// Runs `world` in a lab, and gives back the message it panicked with.
    fn panic_of(world: impl FnOnce(Cx) -> crate::Result + Send + 'static) -> String {
        let run = std::panic::AssertUnwindSafe(move || {
            crate::block_on(crate::lab(
                crate::Seed::from_u64(0),
                move |fcx| async move { world(fcx) },
            ))
        });
        let payload = std::panic::catch_unwind(run).expect_err("the world panics");
        match payload.downcast::<String>() {
            Ok(message) => *message,
            Err(payload) => (*payload.downcast::<&str>().expect("a panic message")).to_owned(),
        }
    }

    /// An end shared between a task that waits to receive on it and a task
    /// that sends on it panics at the send, naming both tasks, where the
    /// waiting task would otherwise lose its wait and never be woken.
    #[test]
    fn an_end_used_while_another_task_waits_on_it_panics_naming_both() {
        let message = panic_of(move |fcx| {
            let (shared, far) = pair();
            let shared = Arc::new(Mutex::new(shared));
            let waiter = shared.clone();
            // The receiver waits at the end and gives the lock back.
            fcx.spawn(move |fcx| {
                std::future::poll_fn(move |cx| {
                    let mut end = waiter.lock();
                    fcx.poll_recv(&mut end, cx).map(|_| Ok(()))
                })
            });
            // The world function's task sends once the receiver waits.
            fcx.spawn(move |fcx| async move {
                let _far = far;
                fcx.idle().await?;
                shared.lock().send(Packet::new(vec![1]));
                Ok(())
            });
            Ok(())
        });
        // Tasks are named by spawn order: the world function is task 0, the
        // receiver task 1, the sender task 2.
        assert!(
            message.contains("task 2") && message.contains("task 1"),
            "the panic names the sending and the waiting task: {message}"
        );
    }

    /// A receive dropped while it waits forgets its wait, so the end can
    /// move to another task, which receives on it without a panic.
    #[test]
    fn a_dropped_receive_lets_the_end_move_to_another_task() {
        crate::block_on(crate::lab(crate::Seed::from_u64(0), |fcx| async move {
            let (mut mine, mut far) = pair();
            {
                let mut recv = std::pin::pin!(fcx.recv(&mut mine));
                let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
                assert!(std::future::Future::poll(recv.as_mut(), &mut cx).is_pending());
            }
            let reader = fcx.spawn(move |fcx| async move {
                assert_eq!(fcx.recv(&mut mine).await?, [5]);
                Ok(())
            });
            fcx.idle().await?;
            far.send(Packet::new(vec![5]));
            reader.join(&fcx).await?;
            Ok(())
        }))
        .unwrap();
    }
}
