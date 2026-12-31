//! How many requests a program can make.

use crate::shared::Shared;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};

use crate::reply::{Reply, Respond};

/// The seconds after which the count starts again.
const WINDOW: i64 = 600;

/// The limit, and who made how many requests. It is no part of what happens on
/// the site, so no event has it, and a site made again from its events counts
/// from 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limit {
    /// How many requests each can make in a window.
    most: u32,
    /// Which window it is, counted from 1970.
    window: i64,
    /// How many requests each made in it.
    used: Shared<BTreeMap<String, u32>>,
}

/// What one is told with the answer to a request.
#[derive(Clone, Copy)]
pub struct Count {
    most: u32,
    used: u32,
    reset: i64,
}

impl Limit {
    pub(crate) fn new(most: u32) -> Self {
        Self {
            most,
            window: 0,
            used: Shared::default(),
        }
    }

    /// Counts a request of `who` at `time`. One that is too many is not counted.
    pub(crate) fn count(&mut self, who: String, time: i64) -> Result<Count, Count> {
        let window = time.div_euclid(WINDOW);
        if window != self.window {
            self.window = window;
            self.used.clear();
        }
        let used = self.used.entry(who).or_default();
        let count = |used| Count {
            most: self.most,
            used,
            reset: WINDOW - time.rem_euclid(WINDOW),
        };
        if *used >= self.most {
            return Err(count(*used));
        }
        *used += 1;
        Ok(count(*used))
    }
}

impl Count {
    /// `reply` with the fields that tell this.
    pub(crate) fn on(self, reply: Reply) -> Reply {
        reply
            .with("x-ratelimit-used", self.used.to_string())
            .with(
                "x-ratelimit-remaining",
                format!("{}.0", self.most - self.used),
            )
            .with("x-ratelimit-reset", self.reset.to_string())
    }
}
