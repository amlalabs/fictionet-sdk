//! Tests of [`Spawned`]: async code run as a task for a step, its output,
//! its region's errors, its cancel, and contexts it lends out.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::Spawned;
use crate::time::{Instant, ms};
use crate::{Cancelled, Cx, Seed, block_on, lab};

/// The code runs as a task, with a context whose waits work, and the step
/// gives its output once it is in.
#[test]
fn a_step_gets_the_output_of_code_that_waits_on_the_clock() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let output = fcx
            .run(Spawned::new(|job: Cx| async move {
                job.sleep(ms(5)).await.expect("not cancelled");
                7_u32
            }))
            .await;
        assert_eq!(output, Ok(7));
        assert_eq!(fcx.now(), Instant::from_since_start(ms(5)));
        Ok(())
    }))
    .unwrap();
}

/// A task of the job that fails after the output is in fails the region
/// the step ran in.
#[test]
fn a_failure_in_the_jobs_region_fails_the_region_around_it() {
    let ended = block_on(lab(Seed::from_u64(2), |fcx| async move {
        fcx.region(|region| async move {
            let output = region
                .run(Spawned::new(|job: Cx| async move {
                    job.spawn(|job| async move {
                        job.sleep(ms(1)).await?;
                        Err(std::io::Error::other("the job's task failed").into())
                    });
                    3_u32
                }))
                .await;
            assert_eq!(output, Ok(3));
            region.sleep(ms(10)).await?;
            Ok(())
        })
        .await
    }));
    let error = ended.expect_err("the job's failure reaches the region");
    assert!(error.to_string().contains("the job's task failed"));
}

/// Counts drops of itself.
struct Dropped(Arc<AtomicUsize>);

impl Drop for Dropped {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

/// A step cancelled before its output comes cancels its job: the code is
/// dropped, and its task ends, so the lab ends.
#[test]
fn cancelling_the_step_drops_the_code() {
    let dropped = Arc::new(AtomicUsize::new(0));
    let count = dropped.clone();
    block_on(lab(Seed::from_u64(3), |fcx| async move {
        let guard = Dropped(count);
        let step = fcx.run(Spawned::new(move |_: Cx| async move {
            let _guard = guard;
            std::future::pending::<()>().await
        }));
        let late = fcx.race(Some(fcx.now() + ms(2)), step).await;
        assert!(late.is_err(), "the code never finishes");
        fcx.sleep(ms(1)).await?;
        Ok(())
    }))
    .unwrap();
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
}

/// A context the output carries keeps the job's region open: work started
/// with it after the output came runs.
#[test]
fn a_context_in_the_output_starts_work_later() {
    let ran = Arc::new(AtomicUsize::new(0));
    let count = ran.clone();
    block_on(lab(Seed::from_u64(4), |fcx| async move {
        let job = fcx
            .run(Spawned::new(|job: Cx| async move { job }))
            .await
            .expect("the job gives its context");
        fcx.sleep(ms(3)).await?;
        job.spawn(move |_| async move {
            count.fetch_add(1, Ordering::Relaxed);
            Ok(())
        })
        .join(&fcx)
        .await
        .expect("the job's region admits the task");
        Ok(())
    }))
    .unwrap();
    assert_eq!(ran.load(Ordering::Relaxed), 1);
}

/// A job given a region that takes no more tasks never starts: its code
/// never runs, and the step gives a cancel rather than wait for an answer
/// that never comes.
#[test]
fn a_job_in_a_region_that_takes_no_more_tasks_never_starts() {
    let ran = Arc::new(AtomicUsize::new(0));
    let count = ran.clone();
    block_on(lab(Seed::from_u64(5), |fcx| async move {
        // A region whose tasks have all ended, kept by its handle.
        let kept = Arc::new(std::sync::Mutex::new(None));
        let keep = kept.clone();
        fcx.region(|region| async move {
            *keep.lock().unwrap() = Some(region.job_region());
            Ok(())
        })
        .await?;
        let ended = kept.lock().unwrap().take().expect("the region was kept");
        let code = Spawned::new(move |_: Cx| async move {
            count.fetch_add(1, Ordering::Relaxed);
        });
        assert_eq!(fcx.run(code.within(ended)).await, Err(Cancelled));
        Ok(())
    }))
    .unwrap();
    assert_eq!(ran.load(Ordering::Relaxed), 0);
}

/// A job whose region is cancelled before the code has its output gives
/// the step a cancel, and fails nothing around it.
#[test]
fn a_job_cancelled_before_its_output_gives_a_cancel() {
    block_on(lab(Seed::from_u64(6), |fcx| async move {
        let output = fcx
            .run(Spawned::new(|job: Cx| async move {
                job.cancel();
                std::future::pending::<u32>().await
            }))
            .await;
        assert_eq!(output, Err(Cancelled));
        Ok(())
    }))
    .unwrap();
}


/// Drops a started step directly, while its owning task remains live.
struct DropPending<T>(Option<T>);

impl<T: crate::RunStep> crate::world::Step<crate::AsyncState, crate::RunProc> for DropPending<T> {
    type Output = ();

    fn step(&mut self, env: &mut crate::world::Env<'_, crate::AsyncState, crate::RunProc>) -> std::task::Poll<()> {
        let mut step = self.0.take().unwrap();
        assert!(step.step(env).is_pending());
        drop(step);
        std::task::Poll::Ready(())
    }
}

#[test]
fn dropping_started_work_releases_jobs_without_ending_its_owner() {
    let dropped = Arc::new(AtomicUsize::new(0));
    let count = dropped.clone();
    block_on(lab(Seed::from_u64(7), |fcx| async move {
        let guard = Dropped(count.clone());
        let spawned = Spawned::new(move |_| async move {
            let _guard = guard;
            std::future::pending::<()>().await
        });
        fcx.run(DropPending(Some(spawned))).await;
        let guard = Dropped(count);
        let outside = crate::outside(async move {
            let _guard = guard;
            std::future::pending::<()>().await
        });
        fcx.run(DropPending(Some(outside))).await;
        fcx.idle().await?;
        assert!(dropped.load(Ordering::Relaxed) > 1, "dropped work kept running");
        Ok(())
    })).unwrap();
}
