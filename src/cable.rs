use fictionet::sync::Mutex;
use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll};

use crate::packet_queue::cost;
use crate::run::{AsyncState, OUTSIDE, Release, RunProc, RunShared};
use crate::world::{Env, LinkEnd};
use crate::{Cx, Interface, Packet, RecvError};

/// Makes two connected [`Interface`]s and returns them.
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
/// connect two pieces by hand, for example a
/// [router](crate::stdlib::network::route::router) and the machine behind one of its
/// routes. Sandboxes do not come from `pair`: each one reaches the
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
        },
        End {
            pair,
            side: 1,
            bound: None,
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

/// One of the two connected [`Interface`]s made by [`pair`].
///
/// Dropping it closes the link. Packets still queued for this end are
/// lost. The other end receives what was already sent to it, and then
/// [`RecvError::Closed`].
pub struct End {
    pair: Arc<Pair>,
    /// Which end this is: 0 or 1.
    side: usize,
    /// Its run and its end of the link, once the link is made.
    bound: Option<(Arc<RunShared>, LinkEnd)>,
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
}

impl Interface for End {
    fn poll_recv(&mut self, fcx: &Cx, cx: &mut Context<'_>) -> Poll<Result<Packet, RecvError>> {
        if fcx.is_cancelled() {
            return Poll::Ready(Err(RecvError::Cancelled));
        }
        let run = &fcx.run;
        let polled = run.lend.borrow(|env| {
            let end = self.bind(run, env);
            // The end belongs to the task only for the rest of its step: it
            // moves with the interface from task to task, and closes when
            // that is dropped.
            AsyncState::hold(env, end);
            match env.recv(end) {
                Ok(Some(packet)) => Poll::Ready(Ok(packet)),
                // The waker waits at the end until the next send to it or
                // its close, as a waker does, however long that is.
                Ok(None) => {
                    AsyncState::let_go(env, end);
                    env.state().wait_at(end, cx.waker());
                    Poll::Pending
                }
                Err(_) => Poll::Ready(Err(RecvError::Closed)),
            }
        });
        polled.unwrap_or_else(|| panic!("{OUTSIDE}"))
    }

    fn send(&mut self, packet: Packet) {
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
            AsyncState::hold(env, end);
            // A packet the other end's queue has no room for is dropped,
            // as on a congested link: an interface's send never waits.
            if env.send(end, packet).is_err() {
                AsyncState::let_go(env, end);
            }
            env.state().woke_at(end.other());
        });
        if sent.is_none() {
            panic!("{OUTSIDE}");
        }
    }
}

impl Drop for End {
    fn drop(&mut self) {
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
            AsyncState::hold(env, end);
            env.close(end);
            AsyncState::let_go(env, end);
            env.state().closed_at(end);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::InterfaceExt;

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
            assert_eq!(a.recv(&fcx).await?, [0]);
            assert_eq!(a.recv(&fcx).await?, [1]);
            b.send(packet(3));
            assert_eq!(
                a.recv(&fcx).await?,
                [3],
                "the third packet was past the limit"
            );
            drop(b);
            assert_eq!(a.recv(&fcx).await, Err(RecvError::Closed));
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
            assert_eq!(a.recv(&fcx).await?, [7]);
            assert_eq!(a.recv(&fcx).await, Err(RecvError::Closed));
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
                assert_eq!(a.recv(&fcx).await?, [1]);
                assert_eq!(a.recv(&fcx).await, Err(RecvError::Closed));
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
}
