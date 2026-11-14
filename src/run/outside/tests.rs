//! Tests of [`Outside`]: work done on the run's side, its answer, and its
//! cancel.

use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

use super::outside;
use crate::sync::Mutex;
use crate::time::{Instant, ms};
use crate::world::timeout;
use crate::{Seed, block_on, lab};

/// A value a host thread hands over, as a future: what a request to the
/// real internet looks like from the run.
#[derive(Clone, Default)]
struct Handoff(Arc<Mutex<(Option<u32>, Option<Waker>)>>);

impl Handoff {
    fn give(&self, value: u32) {
        let waker = {
            let mut slot = self.0.lock();
            slot.0 = Some(value);
            slot.1.take()
        };
        if let Some(waker) = waker {
            waker.wake();
        }
    }
}

impl Future for Handoff {
    type Output = u32;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        let mut slot = self.0.lock();
        match slot.0.take() {
            Some(value) => Poll::Ready(value),
            None => {
                slot.1 = Some(cx.waker().clone());
                Poll::Pending
            }
        }
    }
}

/// The step gets what a host thread answered, and a lab waits for it
/// without moving its clock.
#[test]
fn a_step_gets_the_answer_of_work_on_a_host_thread() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let handoff = Handoff::default();
        let giver = handoff.clone();
        let thread = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(20));
            giver.give(7);
        });
        assert_eq!(fcx.run(outside(handoff)).await, 7);
        assert_eq!(fcx.now(), Instant::ZERO);
        thread.join().unwrap();
        Ok(())
    }))
    .unwrap();
}

/// Holds work that never finishes, and notes when the run drops it.
struct Never(Arc<AtomicBool>);

impl Future for Never {
    type Output = u32;

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<u32> {
        Poll::Pending
    }
}

impl Drop for Never {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

/// A step that is cancelled has the run drop its work, and nothing
/// answers it.
#[test]
fn a_cancelled_step_has_the_run_drop_its_work() {
    block_on(lab(Seed::from_u64(2), |fcx| async move {
        let dropped = Arc::new(AtomicBool::new(false));
        let waited = fcx
            .run(timeout(ms(5), outside(Never(dropped.clone()))))
            .await;
        assert!(waited.is_err(), "work that never finishes gave an answer");
        fcx.sleep(ms(1)).await?;
        assert!(
            dropped.load(Ordering::SeqCst),
            "the run kept the work of a cancelled step"
        );
        Ok(())
    }))
    .unwrap();
}
