//! Tests of a run: its turns and their order, lab time, idle waits, the
//! end-of-lab budget check, steps run through the lend, and what a `Cx`
//! does outside its run.

use std::future::Future;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Waker};

use crate::sync::Mutex;
use crate::time::{Instant, ms};
use crate::{Seed, block_on, lab, run};

/// The message of the panic `call` makes, if it makes one.
fn panic_of(call: impl FnOnce()) -> Option<String> {
    let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(call)).err()?;
    panic
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
}

/// A lab whose world gives back every byte its budgets counted ends as
/// usual, whatever its tasks charged on the way.
#[test]
fn a_lab_whose_budgets_end_at_zero_ends_as_usual() {
    let out = block_on(lab(Seed::from_u64(0), |fcx| async move {
        let budget = fcx.budget(1024);
        let held = budget.charge(100).unwrap();
        let task = fcx.spawn(move |fcx| async move {
            fcx.sleep(ms(5)).await?;
            drop(held);
            Ok(())
        });
        task.join(&fcx).await?;
        Ok(())
    }));
    assert!(out.is_ok(), "{out:?}");
}

#[test]
fn a_spawned_step_releases_its_charge_when_its_region_is_cancelled() {
    use crate::world::{Charge, Env, Step};

    struct Holding {
        charge: Option<Charge>,
        cancelled: Arc<AtomicBool>,
    }

    impl Step<crate::AsyncState, crate::RunProc> for Holding {
        type Output = crate::Result;

        fn step(&mut self, env: &mut Env<'_, crate::AsyncState, crate::RunProc>) -> Poll<Self::Output> {
            assert!(self.charge.is_none());
            self.charge = Some(env.charge(64).expect("the task has room"));
            Poll::Pending
        }

        fn cancel(mut self, env: &mut Env<'_, crate::AsyncState, crate::RunProc>) {
            env.release(self.charge.take().expect("the step ran before cancellation"));
            assert!(!self.cancelled.swap(true, Ordering::SeqCst));
        }
    }

    let cancelled = Arc::new(AtomicBool::new(false));
    let observed = cancelled.clone();
    block_on(lab(Seed::from_u64(0), move |fcx| async move {
        fcx.region(move |inner| async move {
            inner.spawn_step(|_| Holding {
                charge: None,
                cancelled,
            });
            inner.idle().await?;
            inner.cancel();
            Ok(())
        })
        .await?;
        Ok(())
    }))
    .unwrap();
    assert!(observed.load(Ordering::SeqCst));
}

/// A charge lost in a lab's world, here forgotten by a task, is still
/// counted when the lab ends with nothing left to hold it: the lab panics
/// and names where the budget was made and what it counts.
#[test]
fn a_lab_that_ends_with_bytes_still_charged_names_the_budget() {
    let message = panic_of(|| {
        let _ = block_on(lab(Seed::from_u64(0), |fcx| async move {
            let budget = fcx.budget(1024);
            std::mem::forget(budget.charge(100).unwrap());
            Ok(())
        }));
    })
    .expect("the lost bytes fail the lab");
    assert!(message.contains(file!()), "{message}");
    assert!(message.contains("still counts 100 bytes"), "{message}");
}

/// A task that waits on `Cx::idle` until another task's timer has done
/// its work is waiting too. Once it has seen the run idle, the lab must
/// jump its clock, or the timer never comes and the lab spins forever.
#[test]
fn a_lab_jumps_its_clock_while_a_task_waits_on_idle_in_a_loop() {
    let out = block_on(lab(Seed::from_u64(0), |fcx| async move {
        let fired = Arc::new(AtomicBool::new(false));
        let set = fired.clone();
        fcx.spawn(move |fcx| async move {
            fcx.sleep(ms(10)).await?;
            set.store(true, Ordering::SeqCst);
            Ok(())
        });
        while !fired.load(Ordering::SeqCst) {
            fcx.idle().await?;
        }
        assert_eq!(fcx.now().since_start(), ms(10));
        Ok(())
    }));
    assert_eq!(out.map_err(|e| e.to_string()), Ok(()));
}

/// Tasks that end free their procs' slots, and the tasks spawned after
/// reuse them. A wake kept from a task that ended never polls the task in
/// its slot now, and a cancel polls the live tasks in spawn order.
#[test]
fn reused_slots_keep_wakes_apart_and_cancels_in_spawn_order() {
    block_on(lab(Seed::from_u64(0), |fcx| async move {
        let kept = Arc::new(Mutex::new(Vec::<Waker>::new()));
        for _ in 0..4 {
            let kept = kept.clone();
            let task = fcx.spawn(move |_| {
                std::future::poll_fn(move |cx| {
                    kept.lock().push(cx.waker().clone());
                    Poll::Ready(Ok(()))
                })
            });
            assert!(task.join(&fcx).await.is_ok());
        }
        let polls = Arc::new(Mutex::new(0usize));
        let cancels = Arc::new(Mutex::new(Vec::<usize>::new()));
        let (p, c) = (polls.clone(), cancels.clone());
        fcx.region(move |inner| async move {
            // Tasks 1 and 3 end at once; 6 and 7 take their slots.
            let spawn = |n: usize| {
                let (polls, cancels) = (p.clone(), c.clone());
                inner.spawn(move |fcx| {
                    std::future::poll_fn(move |_| {
                        *polls.lock() += 1;
                        if n == 1 || n == 3 {
                            return Poll::Ready(Ok(()));
                        }
                        if fcx.is_cancelled() {
                            cancels.lock().push(n);
                            return Poll::Ready(Ok(()));
                        }
                        Poll::Pending
                    })
                });
            };
            (0..6).for_each(spawn);
            inner.yield_now().await?;
            inner.yield_now().await?;
            (6..8).for_each(spawn);
            inner.yield_now().await?;
            inner.yield_now().await?;
            let before = *p.lock();
            assert_eq!(before, 8, "each task was polled once");
            for waker in kept.lock().iter() {
                waker.wake_by_ref();
            }
            inner.yield_now().await?;
            inner.yield_now().await?;
            assert_eq!(*p.lock(), before, "a stale wake polled a task");
            inner.cancel();
            Ok(())
        })
        .await?;
        assert_eq!(*cancels.lock(), [0, 2, 4, 5, 6, 7]);
        drop(polls);
        Ok(())
    }))
    .unwrap();
}

/// Each turn steps the tasks woken since the last, in the order they were
/// woken, then the tasks spawned since, in the order they were spawned.
#[test]
fn a_turn_steps_woken_tasks_in_wake_order_then_new_ones_in_spawn_order() {
    let order = Arc::new(Mutex::new(Vec::new()));
    let seen = order.clone();
    block_on(lab(Seed::from_u64(0), move |fcx| async move {
        // Three tasks that wait to be woken, then note their names.
        let wakers = Arc::new(Mutex::new(Vec::<(char, Waker)>::new()));
        for name in ['a', 'b', 'c'] {
            let (wakers, seen) = (wakers.clone(), seen.clone());
            let mut waited = false;
            fcx.spawn(move |_| {
                std::future::poll_fn(move |cx| {
                    if waited {
                        seen.lock().push(name);
                        return Poll::Ready(Ok(()));
                    }
                    waited = true;
                    wakers.lock().push((name, cx.waker().clone()));
                    Poll::Pending
                })
            });
        }
        // The next turn steps this task, woken, then the three, new.
        fcx.yield_now().await?;
        fcx.yield_now().await?;
        // Woken c, a, b; then two new tasks spawned, x and y.
        let waiting = std::mem::take(&mut *wakers.lock());
        for want in ['c', 'a', 'b'] {
            let (_, waker) = waiting.iter().find(|(name, _)| *name == want).unwrap();
            waker.wake_by_ref();
        }
        for name in ['x', 'y'] {
            let seen = seen.clone();
            fcx.spawn(move |_| async move {
                seen.lock().push(name);
                Ok(())
            });
        }
        Ok(())
    }))
    .unwrap();
    assert_eq!(*order.lock(), ['c', 'a', 'b', 'x', 'y']);
}

/// A step of the world, run with `Cx::run`, reaches the world through the
/// task's lent `Env`: its wait readies the task, on the lab's clock.
#[test]
fn a_step_run_by_a_task_waits_on_the_world() {
    block_on(lab(Seed::from_u64(0), |fcx| async move {
        fcx.run(crate::world::sleep(ms(7))).await;
        assert_eq!(fcx.now(), Instant::from_since_start(ms(7)));
        let charge = fcx.run(crate::world::charge(64)).await;
        fcx.run(Release(Some(charge))).await;
        Ok(())
    }))
    .unwrap();
}

/// Gives a charge back, as one step.
struct Release(Option<crate::world::Charge>);

impl<S, P> crate::world::Step<S, P> for Release {
    type Output = ();

    fn step(&mut self, env: &mut crate::world::Env<'_, S, P>) -> Poll<()> {
        if let Some(charge) = self.0.take() {
            env.release(charge);
        }
        Poll::Ready(())
    }
}

/// Polls its future only when its own waker was woken.
struct OnlyWhenWoken<F> {
    inner: std::pin::Pin<Box<F>>,
    woken: Arc<AtomicBool>,
}
struct Mark(Arc<AtomicBool>, Waker);
impl std::task::Wake for Mark {
    fn wake(self: Arc<Self>) {
        self.0.store(true, Ordering::SeqCst);
        self.1.wake_by_ref();
    }
}
impl<F: Future> Future for OnlyWhenWoken<F> {
    type Output = F::Output;
    fn poll(mut self: std::pin::Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
        if !self.woken.swap(false, Ordering::SeqCst) {
            return Poll::Pending;
        }
        let mark = Waker::from(Arc::new(Mark(self.woken.clone(), cx.waker().clone())));
        self.inner.as_mut().poll(&mut Context::from_waker(&mark))
    }
}
/// A step polled under a combinator's waker keeps its wait.
#[test]
fn a_step_polled_under_another_waker_is_polled_again() {
    block_on(lab(Seed::from_u64(0), |fcx| async move {
        let sleep = fcx.run(crate::world::sleep(ms(3)));
        OnlyWhenWoken {
            inner: Box::pin(sleep),
            woken: Arc::new(AtomicBool::new(true)),
        }
        .await;
        assert_eq!(fcx.now(), Instant::from_since_start(ms(3)));
        Ok(())
    }))
    .unwrap();
}

/// Timer expiry wakes the run's own waker through a selective combinator.
#[test]
fn a_real_run_under_a_selective_combinator_wakes_for_its_timer() {
    block_on(OnlyWhenWoken {
        inner: Box::pin(run(Seed::from_u64(0), |fcx| async move {
            let started = fcx.now();
            fcx.sleep(ms(2)).await?;
            assert!(fcx.now() >= started + ms(2));
            Ok(())
        })),
        woken: Arc::new(AtomicBool::new(true)),
    })
    .unwrap();
}

/// An unwoken sibling retains its deadline while another run completes.
#[test]
fn selective_sibling_runs_keep_each_pending_deadline() {
    let mut worlds = [2, 20].map(|delay| {
        Some(Box::pin(OnlyWhenWoken {
            inner: Box::pin(run(Seed::from_u64(0), move |fcx| async move {
                let started = fcx.now();
                fcx.sleep(ms(delay)).await?;
                assert!(fcx.now() >= started + ms(delay));
                Ok(())
            })),
            woken: Arc::new(AtomicBool::new(true)),
        }))
    });
    block_on(std::future::poll_fn(|cx| {
        for world in &mut worlds {
            if let Some(pending) = world
                && let Poll::Ready(result) = pending.as_mut().poll(cx)
            {
                result.unwrap();
                *world = None;
            }
        }
        if worlds.iter().all(Option::is_none) {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    }));
}

/// A `Cx` used outside its run's tasks says so, rather than waiting for
/// good.
#[test]
fn a_cx_used_outside_its_run_says_so() {
    let (tx, rx) = std::sync::mpsc::channel();
    block_on(lab(Seed::from_u64(0), move |fcx| async move {
        tx.send(fcx.clone()).unwrap();
        Ok(())
    }))
    .unwrap();
    let fcx = rx.recv().unwrap();
    let message = panic_of(|| drop(fcx.spawn(|_| async { Ok(()) }))).expect("it panics");
    assert!(
        message.contains("only inside the tasks of their run"),
        "{message}"
    );
}

/// The executor waits for a real deadline without repeatedly polling the run.
#[test]
fn a_real_run_waits_for_its_deadline() {
    let started = std::time::Instant::now();
    let mut world = std::pin::pin!(run(Seed::from_u64(0), |fcx| async move {
        let start = fcx.now();
        fcx.sleep(ms(20)).await?;
        assert!(fcx.now() >= start + ms(20));
        Ok(())
    }));
    let mut polls = 0;
    let slept = block_on(std::future::poll_fn(|cx| {
        polls += 1;
        assert!(polls < 100, "the executor spun while waiting for a timer");
        world.as_mut().poll(cx)
    }));
    assert!(slept.is_ok(), "{slept:?}");
    assert!(started.elapsed() >= std::time::Duration::from_millis(20));
}

/// A pending wall timer requires the executor that drives its deadline.
#[test]
fn a_real_timer_without_block_on_explains_how_to_drive_it() {
    let message = panic_of(|| {
        let mut world = std::pin::pin!(run(Seed::from_u64(0), |fcx| async move {
            fcx.sleep(ms(60_000)).await?;
            Ok(())
        }));
        let _ = world.as_mut().poll(&mut Context::from_waker(Waker::noop()));
    })
    .expect("a wall timer needs a deadline driver");
    assert!(message.contains("fictionet::block_on"), "{message}");
    assert!(message.contains("std::thread::spawn"), "{message}");
}

/// A run with no timer can wait under another executor without waking itself.
#[test]
fn an_untimed_real_run_waits_for_its_task_waker_on_any_executor() {
    let ready = Arc::new(AtomicBool::new(false));
    let task_ready = ready.clone();
    let (send, receive) = std::sync::mpsc::channel();
    let mut world = std::pin::pin!(run(Seed::from_u64(0), move |_| {
        std::future::poll_fn(move |cx| {
            if task_ready.load(Ordering::SeqCst) {
                Poll::Ready(Ok(()))
            } else {
                send.send(cx.waker().clone()).unwrap();
                Poll::Pending
            }
        })
    }));
    let woken = Arc::new(AtomicBool::new(false));
    let waker = Waker::from(Arc::new(Mark(woken.clone(), Waker::noop().clone())));
    let mut cx = Context::from_waker(&waker);
    assert!(world.as_mut().poll(&mut cx).is_pending());
    assert!(!woken.load(Ordering::SeqCst));
    let task_waker = receive.recv().unwrap();
    std::thread::spawn(move || {
        ready.store(true, Ordering::SeqCst);
        task_waker.wake();
    })
    .join()
    .unwrap();
    assert!(woken.load(Ordering::SeqCst));
    assert!(matches!(world.as_mut().poll(&mut cx), Poll::Ready(Ok(()))));
}

/// Entering another executor preserves the enclosing poll's timer, even
/// when the inner future panics and the caller catches that panic.
#[test]
fn a_nested_executor_preserves_the_outer_deadline_after_a_panic() {
    let started = std::time::Instant::now();
    let mut world = std::pin::pin!(run(Seed::from_u64(0), |fcx| async move {
        fcx.sleep(ms(20)).await?;
        Ok(())
    }));
    let mut nested = false;
    block_on(std::future::poll_fn(|cx| {
        let result = world.as_mut().poll(cx);
        if result.is_pending() && !nested {
            nested = true;
            block_on(async {});
            assert!(panic_of(|| block_on(async { panic!("inner future failed") })).is_some());
        }
        result
    }))
    .unwrap();
    assert!(nested);
    assert!(started.elapsed() >= ms(20));
}

/// A nested executor cannot consume a wake intended for its caller.
#[test]
fn a_nested_executor_preserves_the_outer_wake() {
    let mut outer_polled = false;
    block_on(std::future::poll_fn(|cx| {
        if outer_polled {
            return Poll::Ready(());
        }
        outer_polled = true;
        cx.waker().wake_by_ref();
        let mut inner_polled = false;
        block_on(std::future::poll_fn(|inner| {
            if inner_polled {
                Poll::Ready(())
            } else {
                inner_polled = true;
                inner.waker().wake_by_ref();
                Poll::Pending
            }
        }));
        Poll::Pending
    }));
}

/// A nested run inside a task leaves that task's wake and context usable.
#[test]
fn a_task_can_drive_a_nested_real_run_and_resume_its_outer_run() {
    block_on(run(Seed::from_u64(0), |fcx| async move {
        let mut nested = false;
        std::future::poll_fn(|cx| {
            if nested {
                return Poll::Ready(());
            }
            nested = true;
            cx.waker().wake_by_ref();
            block_on(run(Seed::from_u64(1), |inner| async move {
                let start = inner.now();
                inner.sleep(ms(2)).await?;
                assert!(inner.now() >= start + ms(2));
                Ok(())
            }))
            .unwrap();
            Poll::Pending
        })
        .await;
        let start = fcx.now();
        fcx.sleep(ms(2)).await?;
        assert!(fcx.now() >= start + ms(2));
        Ok(())
    }))
    .unwrap();
}

/// A later timer from a sibling cannot replace the first run's earlier one.
#[test]
fn sibling_runs_keep_the_earliest_deadline() {
    let started = std::time::Instant::now();
    let mut early = std::pin::pin!(run(Seed::from_u64(0), |fcx| async move {
        fcx.sleep(ms(20)).await?;
        Ok(())
    }));
    let mut late = std::pin::pin!(run(Seed::from_u64(1), |fcx| async move {
        fcx.sleep(ms(60_000)).await?;
        Ok(())
    }));
    block_on(std::future::poll_fn(|cx| {
        let result = early.as_mut().poll(cx);
        if result.is_pending() {
            assert!(late.as_mut().poll(cx).is_pending());
        }
        result
    }))
    .unwrap();
    assert!(started.elapsed() >= ms(20));
    assert!(started.elapsed() < ms(60_000));
}

/// An external task wake ends a timed wait before a distant deadline.
#[test]
fn a_cross_thread_wake_interrupts_a_long_timer() {
    for duration in [ms(60_000), std::time::Duration::from_secs(u64::MAX - 1)] {
        let started = std::time::Instant::now();
        let out = block_on(run(Seed::from_u64(0), move |fcx| async move {
            let timer_fired = Arc::new(AtomicBool::new(false));
            let fired = timer_fired.clone();
            fcx.spawn(move |fcx| async move {
                fcx.sleep(duration).await?;
                fired.store(true, Ordering::SeqCst);
                Ok(())
            });
            let woken = Arc::new(AtomicBool::new(false));
            let mut worker = None;
            std::future::poll_fn(|cx| {
                if woken.load(Ordering::SeqCst) {
                    return Poll::Ready(());
                }
                if worker.is_none() {
                    let (woken, waker) = (woken.clone(), cx.waker().clone());
                    worker = Some(std::thread::spawn(move || {
                        std::thread::sleep(ms(20));
                        woken.store(true, Ordering::SeqCst);
                        waker.wake();
                    }));
                }
                Poll::Pending
            })
            .await;
            worker.unwrap().join().unwrap();
            assert!(!timer_fired.load(Ordering::SeqCst));
            fcx.cancel();
            Ok(())
        }));
        assert!(out.is_ok(), "{out:?}");
        assert!(started.elapsed() < ms(60_000));
    }
}

/// A task's waker woken from another thread wakes a real run that waits
/// on its thread with no deadline.
#[test]
fn a_waker_on_another_thread_wakes_a_waiting_real_run() {
    let out = block_on(run(Seed::from_u64(0), |_| async move {
        let woken = Arc::new(AtomicBool::new(false));
        let mut started = false;
        std::future::poll_fn(|cx| {
            if woken.load(Ordering::SeqCst) {
                return Poll::Ready(());
            }
            if !started {
                started = true;
                let (woken, waker) = (woken.clone(), cx.waker().clone());
                std::thread::spawn(move || {
                    std::thread::sleep(std::time::Duration::from_millis(10));
                    woken.store(true, Ordering::SeqCst);
                    waker.wake();
                });
            }
            Poll::Pending
        })
        .await;
        Ok(())
    }));
    assert!(out.is_ok(), "{out:?}");
}

/// The world function sets the run up before any task is polled: what it
/// does with its `Cx` there, such as spawning a task or making a region's
/// work, reaches the run, and the tasks it spawned run first.
#[test]
fn the_world_function_sets_the_run_up_before_its_first_turn() {
    let order = Arc::new(Mutex::new(Vec::new()));
    let seen = order.clone();
    block_on(lab(Seed::from_u64(0), move |fcx| {
        let early = seen.clone();
        fcx.spawn(move |fcx| async move {
            fcx.sleep(ms(1)).await?;
            early.lock().push("spawned");
            Ok(())
        });
        assert!(!fcx.is_cancelled());
        async move {
            seen.lock().push("world");
            Ok(())
        }
    }))
    .unwrap();
    assert_eq!(*order.lock(), ["world", "spawned"]);
}

/// A packet sent into a chain of three tasks reaches the last of them in
/// the turn it was sent: each is polled in the turn the world readies it.
/// A task whose waker was woken just after the send runs in the next turn,
/// so it sees the packet already arrived.
#[test]
fn a_packet_crosses_three_tasks_in_a_row_in_the_turn_it_was_sent() {
    use crate::Packet;
    let order = Arc::new(Mutex::new(Vec::new()));
    let seen = order.clone();
    block_on(lab(Seed::from_u64(0), move |fcx| async move {
        let (mut first, mut b0) = crate::pair();
        let (mut a1, mut b1) = crate::pair();
        let (mut a2, mut b2) = crate::pair();
        fcx.spawn(move |fcx| async move {
            let packet = fcx.recv(&mut b0).await?;
            a1.send(packet);
            Ok(())
        });
        fcx.spawn(move |fcx| async move {
            let packet = fcx.recv(&mut b1).await?;
            a2.send(packet);
            Ok(())
        });
        let arrived = seen.clone();
        fcx.spawn(move |fcx| async move {
            fcx.recv(&mut b2).await?;
            arrived.lock().push("arrived");
            Ok(())
        });
        let waker = Arc::new(Mutex::new(None::<Waker>));
        let (woken, waiter) = (seen.clone(), waker.clone());
        let mut waited = false;
        fcx.spawn(move |_| {
            std::future::poll_fn(move |cx| {
                if waited {
                    woken.lock().push("woken");
                    return Poll::Ready(Ok(()));
                }
                waited = true;
                *waiter.lock() = Some(cx.waker().clone());
                Poll::Pending
            })
        });
        // Every task waits: the three at their ends, the other on its
        // waker.
        fcx.yield_now().await?;
        fcx.yield_now().await?;
        first.send(Packet::new(vec![1]));
        waker.lock().take().expect("the task waits").wake();
        Ok(())
    }))
    .unwrap();
    assert_eq!(*order.lock(), ["arrived", "woken"]);
}

/// Two tasks that answer each other over a pair forever still end their
/// turns, so a real run reads its clock, a third task's timer comes, and
/// its cancel ends the run.
#[test]
fn tasks_that_echo_forever_let_a_timer_come_and_cancel_the_run() {
    let out = block_on(run(Seed::from_u64(0), |fcx| {
        echo_forever_then(fcx, Some(ms(1)))
    }));
    assert!(out.is_ok(), "{out:?}");
}

/// The same in a lab, whose clock does not move while tasks are ready: a
/// third task that yields and then cancels gets its next turn while the
/// two echo, and the cancel ends the lab.
#[test]
fn tasks_that_echo_forever_leave_turns_for_a_task_that_cancels_a_lab() {
    let out = block_on(lab(Seed::from_u64(0), |fcx| echo_forever_then(fcx, None)));
    assert!(out.is_ok(), "{out:?}");
}

/// A world of two tasks that echo one packet back and forth over a pair
/// until cancelled, and a third that sleeps for `sleep`, or yields once
/// without it, and then cancels the run.
async fn echo_forever_then(fcx: crate::Cx, sleep: Option<crate::time::Duration>) -> crate::Result {
    let (mut a, b) = crate::pair();
    a.send(crate::Packet::new(vec![0]));
    for mut end in [a, b] {
        fcx.spawn(move |fcx| async move {
            while let Ok(packet) = fcx.recv(&mut end).await {
                end.send(packet);
            }
            Ok(())
        });
    }
    fcx.spawn(move |fcx| async move {
        match sleep {
            Some(sleep) => fcx.sleep(sleep).await?,
            None => fcx.yield_now().await?,
        }
        fcx.cancel();
        Ok(())
    });
    Ok(())
}

/// Two tasks that answer each other over a pair answer many times in one
/// turn, since each is polled in the turn the world readies it, and yet
/// the turn ends while they still have work: a task polled as often as a
/// turn allows waits for the next turn.
#[test]
fn a_task_polled_as_often_as_a_turn_allows_waits_for_the_next_turn() {
    use crate::Packet;
    use std::sync::atomic::AtomicUsize;
    const HOPS: usize = 10_000;
    let hops = Arc::new(AtomicUsize::new(0));
    let counted = hops.clone();
    let run = lab(Seed::from_u64(0), move |fcx| async move {
        let (mut a, mut b) = crate::pair();
        fcx.spawn(move |fcx| async move {
            for _ in 0..HOPS {
                a.send(Packet::new(vec![0]));
                fcx.recv(&mut a).await?;
                counted.fetch_add(1, Ordering::Relaxed);
            }
            Ok(())
        });
        fcx.spawn(move |fcx| async move {
            while let Ok(packet) = fcx.recv(&mut b).await {
                b.send(packet);
            }
            Ok(())
        });
        Ok(())
    });
    let mut run = std::pin::pin!(run);
    let mut cx = Context::from_waker(Waker::noop());
    // The turns before the two tasks are placed and have sent.
    let first = loop {
        if let Poll::Ready(result) = run.as_mut().poll(&mut cx) {
            panic!("the run ended before any answer: {result:?}");
        }
        let first = hops.load(Ordering::Relaxed);
        if first > 0 {
            break first;
        }
    };
    assert!(first > 1, "the answers waited a turn each");
    assert!(first < HOPS, "one turn took every answer");
    loop {
        if let Poll::Ready(result) = run.as_mut().poll(&mut cx) {
            result.unwrap();
            break;
        }
    }
    assert_eq!(hops.load(Ordering::Relaxed), HOPS);
}

/// Two tasks that answer each other over a pair do not hold the run: it
/// returns to whatever polls it while they go on, and a wake from outside
/// gets in long before they are done.
#[test]
fn tasks_answering_over_a_pair_let_an_outside_wake_in() {
    use crate::Packet;
    use std::sync::atomic::AtomicUsize;
    const HOPS: usize = 10_000;
    let hops = Arc::new(AtomicUsize::new(0));
    let seen_at = Arc::new(Mutex::new(None));
    let outside = Arc::new(Mutex::new(None::<Waker>));
    let (counted, noted, waiter) = (hops.clone(), seen_at.clone(), outside.clone());
    let run = lab(Seed::from_u64(0), move |fcx| async move {
        let (mut a, mut b) = crate::pair();
        fcx.spawn(move |fcx| async move {
            for _ in 0..HOPS {
                a.send(Packet::new(vec![0]));
                fcx.recv(&mut a).await?;
                counted.fetch_add(1, Ordering::Relaxed);
            }
            Ok(())
        });
        fcx.spawn(move |fcx| async move {
            while let Ok(packet) = fcx.recv(&mut b).await {
                b.send(packet);
            }
            Ok(())
        });
        let mut waited = false;
        fcx.spawn(move |_| {
            std::future::poll_fn(move |cx| {
                if waited {
                    *noted.lock() = Some(hops.load(Ordering::Relaxed));
                    return Poll::Ready(Ok(()));
                }
                waited = true;
                *waiter.lock() = Some(cx.waker().clone());
                Poll::Pending
            })
        });
        Ok(())
    });
    let mut run = std::pin::pin!(run);
    let mut cx = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(result) = run.as_mut().poll(&mut cx) {
            result.unwrap();
            break;
        }
        if let Some(waker) = outside.lock().take() {
            waker.wake();
        }
    }
    let seen_at = seen_at.lock().expect("the outside wake got in");
    assert!(seen_at < HOPS, "the outside wake waited for every hop");
}

/// A proc that gives one charge back twice, which the world ends.
#[derive(fictionet_buf::Fork)]
struct Twice;

impl crate::world::Step<(), Twice> for Twice {
    type Output = ();

    fn step(&mut self, env: &mut crate::world::Env<'_, (), Twice>) -> Poll<()> {
        use fictionet_buf::Fork;
        let charge = env.charge(1).expect("the root has room");
        let again = charge.fork();
        env.release(charge);
        env.release(again);
        Poll::Pending
    }
}

/// A turn a world ended for a misstep stops a run's turn with a panic: a
/// run's tasks cannot misstep, so one marks a bug in the runtime.
#[test]
fn a_turn_ended_for_a_misstep_panics_in_a_run() {
    let mut world: crate::world::World<(), Twice> = crate::world::World::new(());
    let stray = world.spawn(None, Twice);
    let turned = world.step(world.now()).unwrap();
    assert_eq!(
        turned,
        crate::world::Turn::Ended(stray, crate::world::Misstep::ForeignCharge)
    );
    assert!(
        panic_of(|| super::settled(turned)).is_some(),
        "a misstep in a run panics"
    );
    assert!(panic_of(|| super::settled(crate::world::Turn::Settled)).is_none());
}

#[test]
fn dropping_an_independent_region_hold_keeps_the_live_context() {
    struct Retain;
    impl crate::world::Step<crate::AsyncState, crate::RunProc> for Retain {
        type Output = crate::JobRegion;
        fn step(&mut self, env: &mut crate::world::Env<'_, crate::AsyncState, crate::RunProc>) -> Poll<Self::Output> {
            Poll::Ready(crate::JobRegion::current(env.state()).expect("a task has a region"))
        }
    }
    block_on(lab(Seed::from_u64(0), |cx| async move {
        drop(cx.run(Retain).await);
        let work = cx.spawn(|_| async { Ok(()) });
        work.join(&cx).await?;
        Ok(())
    })).unwrap();
}
