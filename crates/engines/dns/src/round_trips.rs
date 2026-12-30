//! How long replies took, by server (RFC 1035 section 7.2).

use fictionet_core::{Address, Endpoint};

use crate::NO_ENDPOINT;

/// How many pairs of an address of this host and a server are remembered.
pub const ROUND_TRIPS: usize = 1024;

/// The time from a query to its reply between one address and one server, in
/// milliseconds: the mean of the last one and the mean before it.
#[derive(Clone, Copy, Debug)]
pub struct RoundTrip {
    local: Address,
    remote: Endpoint,
    mean: u64,
}

impl RoundTrip {
    /// Of no server: none has port 0.
    pub const EMPTY: Self = Self {
        local: NO_ENDPOINT.address,
        remote: NO_ENDPOINT,
        mean: 0,
    };
}

/// The place of the pair.
fn place(rows: &[RoundTrip], local: &Address, remote: &Endpoint) -> Option<usize> {
    let mut at = 0;
    while at < rows.len() {
        if (rows[at].local == *local) & (rows[at].remote == *remote) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// The mean for the pair, if there is one.
pub(crate) fn mean(rows: &[RoundTrip], local: &Address, remote: &Endpoint) -> Option<u64> {
    match place(rows, local, remote) {
        Some(own) => Some(rows[own].mean),
        None => None,
    }
}

/// Counts one more sample. A new pair takes the place `oldest`. Gives the
/// oldest place after that.
pub(crate) fn remember(
    rows: &mut [RoundTrip],
    oldest: usize,
    local: Address,
    remote: Endpoint,
    sample: u64,
) -> usize {
    match place(rows, &local, &remote) {
        Some(at) => {
            rows[at].mean = (rows[at].mean + sample) / 2;
            oldest
        }
        None => {
            rows[oldest] = RoundTrip {
                local,
                remote,
                mean: sample,
            };
            if oldest + 1 < rows.len() {
                oldest + 1
            } else {
                0
            }
        }
    }
}
