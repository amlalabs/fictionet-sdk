//! The places kept in step with the tables: each change to a binding, a
//! held offer or a declined address marks its address's place, and the
//! clock's passing unmarks the leases that end, the offers let go and the
//! declined addresses whose probation is over.

use super::config::Config;
use super::places::{self, Mark};
use super::table::{self, active, probation_over, replaced};
use super::{Binding, Key, Memory, Offer, State};

impl<M: Memory> State<M> {
    /// Applies `mark` to the place of `a`.
    pub(super) fn mark(&mut self, config: Config<'_>, a: u32, mark: Mark) {
        let heads = self.heads;
        places::mark(self.places.as_mut(), config.pools, heads, a, mark);
    }

    /// The places from the tables given to [`Builder::build_in`]: every
    /// recorded, live and declined address marked, and every place on its
    /// list in address order.
    pub(super) fn build_places(&mut self, config: Config<'_>) {
        let pools = config.pools;
        let heads = self.heads;
        places::reset(self.places.as_mut(), pools, heads);
        let now_s = self.now_s();
        let mut i = 0;
        while i < self.bindings_len {
            let b = self.bindings.as_ref()[i];
            places::note(
                self.places.as_mut(),
                pools,
                b.address.to_bits(),
                Mark::Recorded,
            );
            if active(&b, now_s) {
                places::note(self.places.as_mut(), pools, b.address.to_bits(), Mark::Live);
            }
            i += 1;
        }
        let mut j = 0;
        while j < self.declined_len {
            let a = self.declined.as_ref()[j].address.to_bits();
            places::note(self.places.as_mut(), pools, a, Mark::Declined);
            j += 1;
        }
        places::link_all(self.places.as_mut(), pools, heads);
    }

    /// Unmarks the leases live at second `before_s` that have ended by
    /// `now_s`.
    pub(super) fn unmark_expired(&mut self, config: Config<'_>, before_s: u64, now_s: u64) {
        let mut i = 0;
        while i < self.bindings_len {
            let b = self.bindings.as_ref()[i];
            if active(&b, before_s) & !active(&b, now_s) {
                self.mark(config, b.address.to_bits(), Mark::Unlive);
            }
            i += 1;
        }
    }

    /// Unmarks the offers whose hold has ended at `now_ms`.
    pub(super) fn unmark_ended_offers(&mut self, config: Config<'_>, now_ms: u64) {
        let mut i = 0;
        while i < self.offers_len {
            let o = self.offers.as_ref()[i];
            if now_ms >= o.held_until_ms {
                self.mark(config, o.address.to_bits(), Mark::Unheld);
            }
            i += 1;
        }
    }

    /// Unmarks the declined addresses whose probation is over at `now_s`.
    pub(super) fn unmark_probation_over(
        &mut self,
        config: Config<'_>,
        now_s: u64,
        probation: Option<u64>,
    ) {
        let mut i = 0;
        while i < self.declined_len {
            let d = self.declined.as_ref()[i];
            if probation_over(&d, now_s, probation) {
                self.mark(config, d.address.to_bits(), Mark::Undeclined);
            }
            i += 1;
        }
    }

    /// Unmarks the offers [`table::hold`] lets go for `offer`: the
    /// client's earlier offer and any other offer of its address.
    pub(super) fn unmark_replaced(&mut self, config: Config<'_>, offer: &Offer) {
        let mut i = 0;
        while i < self.offers_len {
            let o = self.offers.as_ref()[i];
            if replaced(&o, offer.pool, &offer.key, offer.address.to_bits()) {
                self.mark(config, o.address.to_bits(), Mark::Unheld);
            }
            i += 1;
        }
    }

    /// Unmarks the offers of `key` on every pool.
    pub(super) fn unmark_key_offers(&mut self, config: Config<'_>, key: &Key) {
        let mut i = 0;
        while i < self.offers_len {
            let o = self.offers.as_ref()[i];
            if table::same_key(&o.key, key) {
                self.mark(config, o.address.to_bits(), Mark::Unheld);
            }
            i += 1;
        }
    }

    /// Unmarks binding row `row`'s live lease, when it is one, before the
    /// row is written over or released.
    pub(super) fn unmark_live(&mut self, config: Config<'_>, row: usize) {
        let b = self.bindings.as_ref()[row];
        if active(&b, self.now_s()) {
            self.mark(config, b.address.to_bits(), Mark::Unlive);
        }
    }

    /// Unmarks binding row `row`'s record of its address, before the row
    /// is written over.
    pub(super) fn unmark_recorded(&mut self, config: Config<'_>, row: usize) {
        let a = self.bindings.as_ref()[row].address.to_bits();
        self.mark(config, a, Mark::Unrecorded);
    }

    /// Marks `binding`, just written.
    pub(super) fn mark_binding(&mut self, config: Config<'_>, binding: &Binding) {
        self.mark(config, binding.address.to_bits(), Mark::Recorded);
        if active(binding, self.now_s()) {
            self.mark(config, binding.address.to_bits(), Mark::Live);
        }
    }

    /// The address of `key`'s held offer on pool `pool`.
    pub(super) fn own_offer(&self, pool: usize, key: &Key) -> Option<u32> {
        let rows = self.offers.as_ref();
        held_offer(rows, self.offers_len, self.now_ms, pool, key)
    }

    /// The first free address of pool `pool` (RFC 2131 section 2.2): one
    /// no binding records, else one some binding records.
    pub(super) fn first_free(&self, pool: usize) -> Option<u32> {
        places::take(self.places.as_ref(), self.heads, pool)
    }
}

/// The address of the first of the first `len` offers held at `now_ms`
/// for `key` on `pool`.
fn held_offer(rows: &[Offer], len: usize, now_ms: u64, pool: usize, key: &Key) -> Option<u32> {
    let mut i = 0;
    while i < len {
        let o = rows[i];
        if (o.pool == pool) & (now_ms < o.held_until_ms) {
            if table::same_key(&o.key, key) {
                return Some(o.address.to_bits());
            }
        }
        i += 1;
    }
    None
}
