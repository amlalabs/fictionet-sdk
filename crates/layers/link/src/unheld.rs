//! When the neighbours without an entry were last asked for.
//!
//! RFC 4861 section 7.3.3: "A node MUST NOT send Neighbor Solicitations to
//! the same neighbor more frequently than once every `RetransTimer`
//! milliseconds." That holds for a neighbour that lost its entry too.

use crate::{When, when_latest};

/// How many of them are kept by address.
const PLACES: usize = 8;

/// A neighbour that lost its entry. The address zero is an empty place.
#[derive(Clone, Copy, Debug)]
struct Lost {
    address: u128,
    /// A time no earlier than its last solicitation.
    asked: When,
}

/// The neighbours that lost their entry, the latest asked by address.
#[derive(Clone, Copy, Debug)]
pub struct Unheld {
    places: [Lost; PLACES],
    /// A time no earlier than the last solicitation of any other.
    others: When,
}

impl Unheld {
    /// None was asked for.
    pub(crate) const NONE: Self = Self {
        places: [Lost {
            address: 0,
            asked: When::Never,
        }; PLACES],
        others: When::Never,
    };

    /// A time no earlier than the last solicitation of `address`.
    pub(crate) const fn asked(&self, address: u128) -> When {
        let at = self.place(address);
        if at < PLACES {
            self.places[at].asked
        } else {
            self.others
        }
    }

    /// `address` loses its entry, last asked for at `asked` or before. Of it
    /// and the neighbours kept, the one asked the longest ago goes to the
    /// others.
    pub(crate) const fn note(&mut self, address: u128, asked: When) {
        let at = self.place(address);
        if at < PLACES {
            let asked = when_latest(self.places[at].asked, asked);
            self.places[at] = Lost { address, asked };
            return;
        }
        let at = self.oldest();
        let oldest = self.places[at].asked;
        if before(asked, oldest) {
            self.others = when_latest(self.others, asked);
        } else {
            self.others = when_latest(self.others, oldest);
            self.places[at] = Lost { address, asked };
        }
    }

    /// The place of `address`, or `PLACES`.
    const fn place(&self, address: u128) -> usize {
        let mut at = 0;
        while at < PLACES {
            if self.places[at].address == address {
                return at;
            }
            at += 1;
        }
        PLACES
    }

    /// The place of the one asked for the longest ago, an empty one first.
    const fn oldest(&self) -> usize {
        let mut oldest = 0;
        let mut at = 1;
        while at < PLACES {
            if before(self.places[at].asked, self.places[oldest].asked) {
                oldest = at;
            }
            at += 1;
        }
        oldest
    }
}

/// Whether `a` is the earlier one. `Never` is before every time.
const fn before(a: When, b: When) -> bool {
    match (a, b) {
        (_, When::Never) => false,
        (When::Never, When::At(_)) => true,
        (When::At(x), When::At(y)) => x < y,
    }
}
