//! Worlds a test runs to their end: a lab world on virtual time, within a
//! limit of that time, and required to end with [`Done`].
//!
//! The limit is the world's time, not the machine's: how long a world
//! takes on the host depends on what else the host runs, and a test that
//! hangs is stopped by the test runner.

use std::future::Future;
use std::time::Duration;

use fictionet::{Cx, block_on, lab};

use crate::{Done, ended_with_done, timeout};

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
    let result = block_on(lab(options, move |fcx| async move {
        let clock = fcx.clone();
        match timeout(&clock, limit, f(fcx)).await {
            Some(outcome) => outcome?,
            None => {
                return Err(fictionet::Error::msg(format!(
                    "the world ran past its limit of {limit:?} of world time"
                )));
            }
        }
        Err(fictionet::Error::from(Done))
    }));
    ended_with_done(result).unwrap_or_else(|e| panic!("the world failed: {e}"));
}
