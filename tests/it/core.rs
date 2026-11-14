//! The core: cables, the context, regions, `run` and `block_on`.

use fictionet_test_support::within;
use fictionet_test_support::world::lab_world;

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;

use fictionet::time::ms;
use fictionet::{
    AttachError, Cancelled, JoinError, Packet, RecvError, Seed, attachments, block_on, lab, pair,
    run,
};

#[derive(Debug)]
struct Boom(&'static str);
impl std::fmt::Display for Boom {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}
impl std::error::Error for Boom {}

#[test]
fn the_run_future_is_send() {
    fn assert_send<T: Send>(_: &T) {}
    let future = run(Seed::random(), |_fcx| async { Ok(()) });
    assert_send(&future);
}

#[test]
fn sleeps_end_in_deadline_order() {
    let order = Arc::new(Mutex::new(Vec::new()));
    let o = order.clone();
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        move |fcx| async move {
            for d in [30u64, 10, 20] {
                let o = o.clone();
                fcx.spawn(move |fcx| async move {
                    fcx.sleep(ms(d)).await?;
                    assert_eq!(fcx.now().since_start(), ms(d));
                    o.lock().unwrap().push(d);
                    Ok(())
                });
            }
            Ok(())
        },
    )
    .unwrap();
    assert_eq!(*order.lock().unwrap(), [10, 20, 30]);
}

#[test]
fn now_follows_sleep() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            let t0 = fcx.now();
            fcx.sleep(ms(20)).await?;
            let t1 = fcx.now();
            assert_eq!(t1.since_start() - t0.since_start(), ms(20));
            // A deadline in the past returns at once.
            fcx.sleep_until(t0).await?;
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn real_sleep_uses_the_host_clock() {
    // A real-time world: it reads the host clock.
    within(Duration::from_secs(5), || {
        block_on(run(Seed::from_u64(1), |fcx| async move {
            let host = std::time::Instant::now();
            let start = fcx.now();
            fcx.sleep(ms(10)).await?;
            assert!(host.elapsed() >= ms(10));
            assert!(fcx.now() >= start + ms(10));
            Ok(())
        }))
    })
    .unwrap();
}

#[test]
fn random_numbers_differ() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            let a: Vec<u64> = (0..8).map(|_| fcx.random_u64()).collect();
            assert!(a.windows(2).any(|w| w[0] != w[1]));
            for _ in 0..1000 {
                let f = fcx.random_f64();
                assert!((0.0..1.0).contains(&f));
            }
            Ok(())
        },
    )
    .unwrap();
}

/// A region ends only after all of its work has ended, and `Ok` from the
/// world does not cancel that work.
#[test]
fn ok_does_not_cancel_and_the_run_waits_for_all_work() {
    let finished = Arc::new(AtomicBool::new(false));
    let saw_cancel = Arc::new(AtomicBool::new(true));
    let (f, c) = (finished.clone(), saw_cancel.clone());
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        move |fcx| async move {
            fcx.spawn(move |fcx| async move {
                fcx.sleep(ms(50)).await?;
                assert_eq!(fcx.now().since_start(), ms(50));
                c.store(fcx.is_cancelled(), Ordering::SeqCst);
                f.store(true, Ordering::SeqCst);
                Ok(())
            });
            Ok(())
        },
    )
    .unwrap();
    assert!(finished.load(Ordering::SeqCst));
    assert!(!saw_cancel.load(Ordering::SeqCst));
}

/// Every kind of wait ends with `Cancelled` when the region fails.
#[test]
fn cancellation_ends_every_wait() {
    let results = Arc::new(Mutex::new(Vec::<String>::new()));
    let r = results.clone();
    // Its sleeps of 60 seconds are cancelled at once.
    let out = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(120),
        move |fcx| async move {
            let (mut a, b) = pair();
            let r1 = r.clone();
            fcx.spawn(move |fcx| async move {
                let res = fcx.sleep(Duration::from_secs(60)).await;
                r1.lock().unwrap().push(format!("sleep {res:?}"));
                Ok(())
            });
            let r2 = r.clone();
            fcx.spawn(move |fcx| async move {
                let _b = b;
                let res = fcx.recv(&mut a).await;
                r2.lock().unwrap().push(format!("recv {res:?}"));
                Ok(())
            });
            let r3 = r.clone();
            fcx.spawn(move |fcx| async move {
                fcx.cancelled().await;
                r3.lock().unwrap().push("cancelled".into());
                Ok(())
            });
            // Work that outlives the cancel until its joiner has seen it.
            let joined = Arc::new(AtomicBool::new(false));
            let j = joined.clone();
            let forever = fcx.spawn(move |_fcx| async move {
                std::future::poll_fn(|cx| {
                    if j.load(Ordering::SeqCst) {
                        return std::task::Poll::Ready(Ok(()));
                    }
                    cx.waker().wake_by_ref();
                    std::task::Poll::Pending
                })
                .await
            });
            let r4 = r.clone();
            fcx.spawn(move |fcx| async move {
                let res = forever.join(&fcx).await;
                joined.store(true, Ordering::SeqCst);
                r4.lock().unwrap().push(format!("join {res:?}"));
                Ok(())
            });
            let (_attacher, mut attachments) = attachments();
            let r5 = r.clone();
            fcx.spawn(move |fcx| async move {
                let res = attachments.get(&fcx, "nope", &fcx.unlimited_budget()).await;
                r5.lock().unwrap().push(format!("get {:?}", res.err()));
                let res = attachments.next(&fcx, &fcx.unlimited_budget()).await;
                r5.lock().unwrap().push(format!("next {:?}", res.err()));
                Ok(())
            });
            let r7 = r.clone();
            fcx.spawn(move |fcx| async move {
                let res = fcx.race(None, std::future::pending::<()>()).await;
                r7.lock().unwrap().push(format!("race {res:?}"));
                Ok(())
            });
            let (port, _other) = pair();
            let r8 = r.clone();
            fcx.spawn(move |fcx| async move {
                let mut ports = fictionet::stdlib::network::ports::Ports::new(vec![port]);
                let res = ports.next(&fcx, None, |_| std::task::Poll::Pending).await;
                r8.lock().unwrap().push(format!("ports {:?}", res.err()));
                Ok(())
            });
            let r6 = r.clone();
            fcx.spawn(move |fcx| async move {
                // Busy: yield_now itself reports the cancel.
                loop {
                    if let Err(c) = fcx.yield_now().await {
                        r6.lock().unwrap().push(format!("yield {c:?}"));
                        return Ok(());
                    }
                }
            });
            fcx.yield_now().await?;
            Err(Boom("stop").into())
        },
    );
    assert_eq!(out.unwrap_err().to_string(), "stop");
    let mut results = results.lock().unwrap().clone();
    results.sort();
    assert_eq!(
        results,
        [
            "cancelled",
            "get Some(Cancelled)",
            "join Err(Cancelled)",
            "next Some(Cancelled)",
            "ports Some(Cancelled)",
            "race Err(Cancelled)",
            "recv Err(Cancelled)",
            "sleep Err(Cancelled)",
            "yield Cancelled",
        ]
    );
}

/// A spawned task's error fails the region: siblings and the world are
/// cancelled, and the task's own error comes out of `run`.
#[test]
fn task_error_cancels_siblings_and_comes_out_of_run() {
    let sibling = Arc::new(Mutex::new(None));
    let s = sibling.clone();
    // The world sleeps 60 seconds unless a task's error cancels it at 10 ms.
    let out = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(120),
        move |fcx| async move {
            fcx.spawn(move |fcx| async move {
                *s.lock().unwrap() = Some(fcx.sleep(Duration::from_secs(60)).await);
                Ok(())
            });
            fcx.spawn(|fcx| async move {
                fcx.sleep(ms(10)).await?;
                Err(Boom("task failed").into())
            });
            // The world waits too, and stops with `?` on Cancelled. The
            // task's error is the one that comes out.
            fcx.sleep(Duration::from_secs(60)).await?;
            Ok(())
        },
    );
    let err = out.unwrap_err();
    assert!(err.downcast_ref::<Boom>().is_some(), "{err}");
    assert_eq!(*sibling.lock().unwrap(), Some(Err(Cancelled)));
}

#[test]
fn join_returns_what_the_work_returned() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            let ok = fcx.spawn(|fcx| async move {
                fcx.sleep(ms(5)).await?;
                Ok(())
            });
            ok.join(&fcx).await?;
            // An already finished task joins at once.
            let quick = fcx.spawn(|_fcx| async { Ok(()) });
            fcx.idle().await?;
            quick.join(&fcx).await?;
            Ok(())
        },
    )
    .unwrap();

    let joined = Arc::new(Mutex::new(None));
    let j = joined.clone();
    let out = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        move |fcx| async move {
            let bad = fcx.spawn(|_fcx| async { Err(Boom("bad").into()) });
            // The join gets the error, though the failure also cancels the
            // region the joiner waits in.
            *j.lock().unwrap() = Some(bad.join(&fcx).await);
            Ok(())
        },
    );
    let joined = joined.lock().unwrap().take();
    // The joiner holds the task's own error, the one `run` returns: the
    // same value, not a copy of its message.
    let out = out.unwrap_err();
    let Some(Err(JoinError::Failed(e))) = joined else {
        panic!("{joined:?}")
    };
    assert_eq!(e.downcast_ref::<Boom>().map(|b| b.0), Some("bad"));
    assert!(std::ptr::addr_eq(&*e, &*out));
    let joined = JoinError::Failed(e);
    assert_eq!(joined.to_string(), "the task failed");
    assert_eq!(
        fictionet::ErrorChain(&joined).to_string(),
        "the task failed: bad"
    );
    assert!(std::error::Error::source(&joined).is_some_and(|s| s.is::<Boom>()));
}

/// A task that is always ready but yields every 64 packets cannot starve
/// another task.
#[test]
fn a_busy_task_cannot_starve_another() {
    let spins = Arc::new(AtomicU64::new(0));
    let s = spins.clone();
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        move |fcx| async move {
            let stop = Arc::new(AtomicBool::new(false));
            let st = stop.clone();
            fcx.spawn(move |fcx| async move {
                // A cable that loops back into itself: recv is always ready.
                let (mut a, mut b) = pair();
                b.send(Packet::new(vec![0]));
                let mut n = 0u32;
                while !st.load(Ordering::SeqCst) {
                    let p = fcx.recv(&mut a).await?;
                    a.send(p.clone());
                    std::mem::swap(&mut a, &mut b);
                    s.fetch_add(1, Ordering::SeqCst);
                    n += 1;
                    if n.is_multiple_of(64) {
                        fcx.yield_now().await?;
                    }
                }
                Ok(())
            });
            let mut turns = 0;
            while turns < 100 {
                fcx.yield_now().await?;
                turns += 1;
            }
            fcx.yield_now().await?;
            stop.store(true, Ordering::SeqCst);
            Ok(())
        },
    )
    .unwrap();
    assert!(spins.load(Ordering::SeqCst) > 64);
}

#[test]
fn cable_delivers_in_order_then_closed() {
    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            let (mut a, mut b) = pair();
            for i in 0..3u8 {
                a.send(Packet::new(vec![i]));
            }
            b.send(Packet::new(vec![9]));
            drop(a);
            for i in 0..3u8 {
                assert_eq!(fcx.recv(&mut b).await, Ok(Packet::new(vec![i])));
            }
            assert_eq!(fcx.recv(&mut b).await, Err(RecvError::Closed));
            assert_eq!(fcx.recv(&mut b).await, Err(RecvError::Closed));
            // Sending into a closed cable loses the packet quietly.
            b.send(Packet::new(vec![1]));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn attacher_name_rules() {
    let (attacher, mut attachments) = attachments();
    assert_eq!(attacher.attach("").unwrap_err(), AttachError::BadName);
    assert_eq!(
        attacher.attach(&"x".repeat(256)).unwrap_err(),
        AttachError::BadName
    );
    let long = attacher.attach(&"x".repeat(255)).unwrap();
    let abc = attacher.attach("abc").unwrap();
    let clone = attacher.clone();
    assert_eq!(clone.attach("abc").unwrap_err(), AttachError::Taken);
    // Freed when the sandbox's end closes.
    drop(abc);
    let mut abc = clone.attach("abc").unwrap();
    drop(long);

    lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        move |fcx| async move {
            // `get` skips other names, and sandboxes that detached before
            // they were handed out: the first "abc", and the long name.
            let mut second = attachments
                .get(&fcx, "abc", &fcx.unlimited_budget())
                .await?;
            assert_eq!(second.name(), "abc");
            assert_eq!(second.mtu(), 1500);
            let kept = attacher.attach("kept").unwrap();
            let first = attachments
                .next(&fcx, &fcx.unlimited_budget())
                .await
                .unwrap();
            assert_eq!(first.name(), "kept");
            drop((first, kept));

            abc.send(Packet::new(vec![1]));
            assert_eq!(fcx.recv(second.end()).await?, Packet::new(vec![1]));
            second.end().send(Packet::new(vec![2]));
            assert_eq!(fcx.recv(&mut abc).await?, Packet::new(vec![2]));

            // Freed when the world's end closes, too.
            assert_eq!(attacher.attach("abc").unwrap_err(), AttachError::Taken);
            drop(second);
            assert_eq!(fcx.recv(&mut abc).await, Err(RecvError::Closed));
            let _again = attacher.attach("abc").unwrap();

            // A sandbox can attach while the world waits.
            let a2 = attacher.clone();
            fcx.spawn(move |fcx| async move {
                fcx.sleep(ms(10)).await?;
                let end = a2.attach("late").unwrap();
                std::mem::forget(end);
                Ok(())
            });
            let late = attachments
                .get(&fcx, "late", &fcx.unlimited_budget())
                .await?;
            assert_eq!(late.name(), "late");
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn block_on_wakes_from_another_thread() {
    let (tx, rx) = mpsc::channel::<()>();
    let flag = Arc::new(AtomicBool::new(false));
    let f = flag.clone();
    let waker_slot: Arc<Mutex<Option<std::task::Waker>>> = Arc::default();
    let ws = waker_slot.clone();
    std::thread::spawn(move || {
        rx.recv().unwrap();
        f.store(true, Ordering::SeqCst);
        if let Some(w) = ws.lock().unwrap().take() {
            w.wake();
        }
    });
    let mut sent = false;
    // Not a world: another host thread wakes this block_on.
    let value = within(Duration::from_secs(5), move || {
        block_on(std::future::poll_fn(move |cx| {
            if flag.load(Ordering::SeqCst) {
                return std::task::Poll::Ready(42);
            }
            *waker_slot.lock().unwrap() = Some(cx.waker().clone());
            if !sent {
                sent = true;
                tx.send(()).unwrap();
            }
            std::task::Poll::Pending
        }))
    });
    assert_eq!(value, 42);
    assert_eq!(block_on(async { 7 }), 7);
}

#[derive(Default)]
struct CancellationWake(AtomicU64);

impl std::task::Wake for CancellationWake {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// A sleep too long for the clock to represent waits until cancelled. It
/// does not panic.
#[test]
fn a_sleep_without_end_waits_until_cancelled() {
    let res = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            fcx.spawn(|fcx| async move {
                assert_eq!(fcx.sleep(Duration::MAX).await, Err(Cancelled));
                let far = fcx.now() + Duration::from_secs(u64::MAX / 2);
                assert_eq!(fcx.sleep_until(far).await, Err(Cancelled));
                Ok(())
            });
            fcx.idle().await?;
            Err(Boom("stop").into())
        },
    );
    assert_eq!(res.unwrap_err().to_string(), "stop");
}

/// Many waits polled from the world task under one foreign waker. The
/// task keeps that waker once, however many waits left it, and wakes it
/// at the start of its next step, so the waker is woken at most once per
/// step of the world task, not once per wait. After a packet is sent to
/// one wait's end, the waker is woken at the task's next step, and that
/// wait is ready while the others stay pending. When another task cancels
/// the run, the cancel steps the world task, which wakes the waker, and
/// every wait still open ends with `Cancelled`. This checks
/// through the task's next step what the per-end wakers once checked: a
/// receive waited under a foreign waker wakes that waker when it can make
/// progress, and stays pending otherwise.
#[test]
fn many_waits_outside_the_run_are_woken_and_cancelled() {
    const WAITERS: usize = 1500;
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut mine, mut far): (Vec<_>, Vec<_>) = (0..WAITERS).map(|_| pair()).unzip();
        let wake = Arc::new(CancellationWake::default());
        let waker = std::task::Waker::from(wake.clone());
        let mut waits: Vec<_> = mine.iter_mut().map(|end| Box::pin(fcx.recv(end))).collect();
        for wait in &mut waits {
            assert!(
                wait.as_mut()
                    .poll(&mut std::task::Context::from_waker(&waker))
                    .is_pending()
            );
        }
        // One await, so at most one more step of the world task.
        fcx.idle().await?;
        assert!(wake.0.load(Ordering::SeqCst) <= 1);

        // Woken, whatever polls the waits polls them again, and they wait
        // afresh, which leaves the waker with the task once more.
        for wait in &mut waits {
            assert!(
                wait.as_mut()
                    .poll(&mut std::task::Context::from_waker(&waker))
                    .is_pending()
            );
        }
        let before = wake.0.load(Ordering::SeqCst);
        far[0].send(Packet::new(vec![7]));
        fcx.yield_now().await?;
        assert!(wake.0.load(Ordering::SeqCst) > before);
        assert_eq!(
            waits[0]
                .as_mut()
                .poll(&mut std::task::Context::from_waker(&waker)),
            std::task::Poll::Ready(Ok(Packet::new(vec![7])))
        );
        for wait in &mut waits[1..] {
            assert!(
                wait.as_mut()
                    .poll(&mut std::task::Context::from_waker(&waker))
                    .is_pending()
            );
        }

        // Another task cancels the run while this one sleeps; the cancel
        // steps this task, which wakes the waker.
        let before = wake.0.load(Ordering::SeqCst);
        fcx.spawn(|fcx| async move {
            fcx.cancel();
            Ok(())
        });
        assert!(fcx.sleep(Duration::from_secs(3600)).await.is_err());
        assert!(wake.0.load(Ordering::SeqCst) > before);
        for wait in &mut waits[1..] {
            assert_eq!(
                wait.as_mut()
                    .poll(&mut std::task::Context::from_waker(&waker)),
                std::task::Poll::Ready(Err(RecvError::Cancelled))
            );
        }
        Ok(())
    }))
    .unwrap();
}

#[test]
fn cancel_stops_the_world_cleanly() {
    let (attacher, attachments) = attachments();
    let mut agent = attacher.attach("agent").unwrap();
    let ended = Arc::new(AtomicU64::new(0));
    let e = ended.clone();
    // The sleep of 60 seconds is cancelled after one echo.
    let out = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(120),
        move |fcx| async move {
            // An echo world: it passes the cancel up with `?`.
            fcx.spawn(move |fcx| async move {
                let mut attachments = attachments;
                let mut sandbox = attachments
                    .get(&fcx, "agent", &fcx.unlimited_budget())
                    .await?;
                loop {
                    let packet = fcx.recv(sandbox.end()).await?;
                    sandbox.end().send(packet);
                }
            });
            // A task that would sleep for a minute.
            fcx.spawn(move |fcx| async move {
                let r = fcx.sleep(Duration::from_secs(60)).await;
                e.fetch_add(1, Ordering::SeqCst);
                r?;
                Ok(())
            });
            agent.send(Packet::new(vec![0x45, 0, 0, 20]));
            assert_eq!(
                fcx.recv(&mut agent).await?,
                Packet::new(vec![0x45, 0, 0, 20])
            );
            fcx.cancel();
            assert!(fcx.is_cancelled());
            Ok(())
        },
    );
    out.unwrap();
    assert_eq!(ended.load(Ordering::SeqCst), 1);
}

#[test]
fn an_error_before_cancel_is_still_reported() {
    let out = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            let failing = fcx.spawn(|_fcx| async { Err(Boom("first").into()) });
            assert!(failing.join(&fcx).await.is_err());
            fcx.cancel();
            Ok(())
        },
    );
    assert_eq!(out.unwrap_err().to_string(), "first");
}

#[test]
fn errors_after_cancel_are_dropped_even_when_not_cancellations() {
    let out = lab_world(
        Seed::from_u64(1),
        Duration::from_secs(1),
        |fcx| async move {
            fcx.spawn(|fcx| async move {
                fcx.cancelled().await;
                Err(Boom("after").into())
            });
            fcx.cancel();
            Ok(())
        },
    );
    out.unwrap();
}

#[test]
fn cancel_from_another_thread_stops_the_run() {
    let (tx, rx) = mpsc::channel();
    let stopper = std::thread::spawn(move || {
        let fcx: fictionet::Cx = rx.recv().unwrap();
        fcx.cancel();
    });
    // A real-time world: another host thread cancels it.
    let out = within(Duration::from_secs(5), move || {
        block_on(run(Seed::random(), move |fcx| async move {
            tx.send(fcx.clone()).unwrap();
            fcx.sleep(Duration::from_secs(60)).await?;
            Ok(())
        }))
    });
    out.unwrap();
    stopper.join().unwrap();
}

#[test]
fn an_outside_wait_raced_against_cancelled_ends() {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let out = runtime.block_on(async {
        let world = lab(Seed::from_u64(1), |fcx| async move {
            fcx.spawn(|fcx| async move {
                // A wait Fictionet knows nothing about.
                let never = std::future::pending::<()>();
                tokio::select! {
                    _ = never => {}
                    _ = fcx.cancelled() => {}
                }
                Ok(())
            });
            fcx.idle().await?;
            fcx.cancel();
            Ok(())
        });
        tokio::time::timeout(Duration::from_secs(5), world).await
    });
    out.expect("the run did not end").unwrap();
}

#[test]
fn dropping_the_run_drops_tasks_in_spawn_order() {
    struct RecordDrop(usize, Arc<Mutex<Vec<usize>>>);
    impl Drop for RecordDrop {
        fn drop(&mut self) {
            self.1.lock().unwrap().push(self.0);
        }
    }
    let log = Arc::new(Mutex::new(Vec::new()));
    let inside = log.clone();
    let mut future = Box::pin(run(Seed::random(), move |fcx| async move {
        for id in [8, 3, 12, 1, 9] {
            let guard = RecordDrop(id, inside.clone());
            fcx.spawn(move |_fcx| async move {
                let _guard = guard;
                std::future::pending::<()>().await;
                Ok(())
            });
        }
        Ok(())
    }));
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    assert!(future.as_mut().poll(&mut cx).is_pending());
    assert!(future.as_mut().poll(&mut cx).is_pending());
    assert!(log.lock().unwrap().is_empty());
    drop(future);
    assert_eq!(*log.lock().unwrap(), [8, 3, 12, 1, 9]);
}
