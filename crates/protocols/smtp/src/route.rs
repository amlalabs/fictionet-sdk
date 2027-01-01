use crate::domain;
use alloc::vec::Vec;

/// An MX answer tagged by the resolver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mx<'a> {
    /// DNS preference. Lower values are tried first.
    pub preference: u16,
    /// Exchange domain, with or without a final dot.
    pub host: &'a str,
    /// Set when a name or resolved address belongs to this relay.
    pub local: bool,
    /// Independent caller-supplied random rank, used only for ties.
    pub rank: u64,
}

/// Why no destination remains.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RouteError {
    /// Explicit null MX.
    NoMail,
    /// No route better than the local host.
    Loop,
    /// No usable name.
    Invalid,
}

/// Order a successful MX lookup. Only an empty answer implies the destination
/// itself. For each host use resolver address order. Keep DNS errors distinct
/// from an empty answer and supply ASCII DNS names.
///
/// # Errors
/// A null MX, invalid name or relay loop.
pub fn exchangers<'a>(
    destination: &'a str,
    answers: &[Mx<'a>],
) -> Result<Vec<&'a str>, RouteError> {
    if answers.is_empty() {
        let name = destination.strip_suffix('.').unwrap_or(destination);
        if !domain(name, false) || name.starts_with('[') {
            return Err(RouteError::Invalid);
        }
        return Ok(alloc::vec![destination]);
    }
    if answers.len() == 1 && answers[0].preference == 0 && answers[0].host == "." {
        return Err(RouteError::NoMail);
    }
    let mut cutoff = u32::MAX;
    for mx in answers {
        if mx.local {
            cutoff = cutoff.min(u32::from(mx.preference));
        }
    }
    let mut routes = Vec::new();
    for mx in answers {
        let host = mx.host.strip_suffix('.').unwrap_or(mx.host);
        if u32::from(mx.preference) < cutoff && domain(host, false) && !host.starts_with('[') {
            routes.push(mx);
        }
    }
    if routes.is_empty() {
        return Err(if cutoff == u32::MAX {
            RouteError::Invalid
        } else {
            RouteError::Loop
        });
    }
    routes.sort_unstable_by_key(|mx| (mx.preference, mx.rank));
    let mut out = Vec::new();
    for r in routes {
        out.push(r.host);
    }
    Ok(out)
}

/// A sending queue policy in caller clock seconds.
#[derive(Clone, Copy, Debug)]
pub struct Retry {
    /// Initial retry interval, 30 minutes by default.
    pub interval: u64,
    /// Maximum interval, four hours by default.
    pub maximum: u64,
    /// Lifetime since enqueue, five days by default.
    pub lifetime: u64,
}
impl Default for Retry {
    fn default() -> Self {
        Self {
            interval: 1800,
            maximum: 14400,
            lifetime: 432_000,
        }
    }
}
impl Retry {
    /// Absolute next attempt after a temporary failure. Count the first
    /// failure as one. None means the queue entry has expired or cannot
    /// be retried within the lifetime. Never retry permanent failures.
    #[must_use]
    pub fn next(self, queued: u64, failed: u64, failures: u32) -> Option<u64> {
        let mut delay = self.interval.max(1);
        let mut n = 1;
        while n < failures && delay < self.maximum {
            delay = delay.saturating_mul(2);
            n += 1;
        }
        let Some(next) = failed
            .max(queued)
            .checked_add(delay.min(self.maximum.max(1)))
        else {
            return None;
        };
        if next <= queued.saturating_add(self.lifetime) {
            Some(next)
        } else {
            None
        }
    }
}
