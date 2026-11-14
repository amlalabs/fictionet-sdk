//! Worlds a test runs to their end: a lab world on virtual time, within a
//! limit of that time, and required to end with [`Done`].
//!
//! The limit is the world's time, not the machine's: how long a world
//! takes on the host depends on what else the host runs, and a test that
//! hangs is stopped by the test runner.

use std::future::Future;
use std::time::Duration;

use fictionet::{Cancelled, Cx, RaceError, block_on, lab};

use crate::{Done, ended_with_done};

/// Runs a closed lab world for at most `limit` of its time and requires
/// Done.
pub fn world<F, Fut>(limit: Duration, f: F)
where
    F: FnOnce(Cx) -> Fut + Send + 'static,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    seeded_world(fictionet::Seed::from_u64(1), limit, f)
}

/// Runs a seeded lab world for at most `limit` of its time and requires
/// Done.
pub fn seeded_world<F, Fut>(options: fictionet::Seed, limit: Duration, f: F)
where
    F: FnOnce(Cx) -> Fut + Send + 'static,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    let result = lab_world(options, limit, move |fcx| async move {
        f(fcx).await?;
        Err(fictionet::Error::from(Done))
    });
    ended_with_done(result).unwrap_or_else(|e| panic!("the world failed: {e}"));
}

/// Runs a lab world on this thread and returns how it ended. Its world
/// function gets at most `limit` of world time: past that, the run ends
/// with an error that says so. Tasks it spawns and leaves running when it
/// returns are not limited.
pub fn lab_world<F, Fut>(seed: fictionet::Seed, limit: Duration, f: F) -> fictionet::Result
where
    F: FnOnce(Cx) -> Fut + Send,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    block_on(lab(seed, move |fcx| {
        let clock = fcx.clone();
        let world = f(fcx);
        async move {
            match clock.race(Some(clock.now() + limit), world).await {
                Ok(outcome) => outcome,
                Err(RaceError::Cancelled) => Err(Cancelled.into()),
                Err(RaceError::Deadline) => Err(fictionet::Error::msg(format!(
                    "the world ran past its limit of {limit:?} of world time"
                ))),
            }
        }
    }))
}
