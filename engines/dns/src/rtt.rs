//! The RTT prediction cache (`rtts`, RFC 1035 section 7.2): one row per
//! local address and server, newest first, at most `RTT_ROWS` rows. A
//! reply on UDP gives a sample only when its lookup has exactly one
//! transmission on the reply's route (`recordRtt`: a reply that could
//! answer a retransmission gives none, RFC 1035 sections 7.2 and 7.3).

use crate::table::Test;
use crate::{Attempt, Dns, Endpoint, Pending, RTT_ROWS, Route, Rtt};

/// The RTT row for a query from `local`'s address to `remote` (`rttKey`).
pub(crate) struct RttFor {
    pub(crate) local: Endpoint,
    pub(crate) remote: Endpoint,
}

impl Test<Rtt> for RttFor {
    fn test(&self, row: &Rtt) -> bool {
        row.is_for(&self.local, &self.remote)
    }
}

/// The count and the last send time of the transmissions on `route`,
/// with transmission `row` counted.
fn tally(found: usize, sent: u64, row: &Attempt, route: &Route) -> (usize, u64) {
    if row.route.same(route) {
        (found + 1, row.sent)
    } else {
        (found, sent)
    }
}

/// The send time of lookup `p`'s one transmission on `route`, or none
/// when it has none or several there. A live lookup holds at most `A`
/// transmissions.
fn sole_send<const S: usize, const A: usize>(p: &Pending<S, A>, route: &Route) -> Option<u64> {
    let mut found: usize = 0;
    let mut sent: u64 = 0;
    let mut at = 0;
    while at < p.attempt_count {
        let (count, last) = tally(found, sent, &p.attempts[at], route);
        found = count;
        sent = last;
        at += 1;
    }
    if found == 1 { Some(sent) } else { None }
}

impl<
    B,
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> Dns<B, L, S, A, C, Q, P, X>
{
    /// The newest remembered RTT for `local`'s address and `remote`.
    fn remembered(&self, local: &Endpoint, remote: &Endpoint) -> Option<u64> {
        let at = self.rtts.find(&RttFor {
            local: *local,
            remote: *remote,
        });
        if at < self.rtts.count {
            let slot = self.rtts.slot(at);
            if slot < RTT_ROWS {
                return Some(self.rtts.rows[slot].value);
            }
        }
        None
    }

    /// The RTT cache's prediction for `local`'s address and `remote`: the
    /// newest row for the pair, or `no_history`.
    pub(crate) fn predicted(&self, local: &Endpoint, remote: &Endpoint) -> u64 {
        match self.remembered(local, remote) {
            Some(value) => value,
            None => self.config.no_history as u64,
        }
    }

    /// The new estimate for a reply on `route` to the lookup in slot
    /// `slot`: the sample (the time since its one transmission there),
    /// averaged with the remembered RTT for `local`'s address and
    /// `remote` when there is one. None when there is no sample.
    fn rtt_mean(
        &self,
        slot: usize,
        route: &Route,
        local: &Endpoint,
        remote: &Endpoint,
    ) -> Option<u64> {
        if slot >= L {
            return None;
        }
        match sole_send(&self.lookups.rows[slot], route) {
            None => None,
            Some(sent) => {
                let sample = self.now.saturating_sub(sent);
                match self.remembered(local, remote) {
                    None => Some(sample),
                    Some(old) => Some((old + sample) / 2),
                }
            }
        }
    }

    /// Keep `value` as the newest row for `local`'s address and `remote`:
    /// the pair's old rows go, then the oldest row when the cache is
    /// full, and the new row goes first.
    fn remember(&mut self, local: Endpoint, remote: Endpoint, value: u64) {
        self.rtts.remove_all(&RttFor { local, remote });
        if self.rtts.count >= RTT_ROWS {
            self.rtts.remove_at(RTT_ROWS - 1);
        }
        self.rtts.push_front(Rtt {
            local,
            remote,
            value,
        });
    }

    /// `recordRtt`: a reply on `route` to the lookup in slot `slot`
    /// updates the RTT cache when the route is UDP and the lookup has
    /// exactly one transmission on it.
    // The reply step (`Input::Message`, brief step 4) is its caller; until
    // it lands only the tests call it.
    #[allow(dead_code)]
    pub(crate) fn record_rtt(&mut self, slot: usize, route: &Route) {
        let here = *route;
        match here {
            Route::Tcp { .. } => {}
            Route::Udp { local, remote } => match self.rtt_mean(slot, &here, &local, &remote) {
                None => {}
                Some(mean) => self.remember(local, remote, mean),
            },
        }
    }
}
