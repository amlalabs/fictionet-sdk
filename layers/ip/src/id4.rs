//! Identifications for non-atomic IPv4 datagrams, scoped to each source,
//! destination and protocol (RFC 6864 section 4.1).

const SLOTS: usize = 64;
const IDS: u32 = 1 << 16;

/// The IPv4 fields that scope identification uniqueness.
#[derive(Clone, Copy)]
pub struct Tuple {
    pub(crate) source: u32,
    pub(crate) destination: u32,
    pub(crate) protocol: u8,
}

impl Tuple {
    const fn matches(self, other: Self) -> bool {
        (self.source == other.source)
            & (self.destination == other.destination)
            & (self.protocol == other.protocol)
    }

    const fn bucket(self) -> usize {
        ((self.source ^ self.destination ^ self.protocol as u32) as usize) % SLOTS
    }
}

#[derive(Clone, Copy)]
struct Entry {
    last_at: u64,
    tuple: Tuple,
    issued: u32,
}

const EMPTY: Entry = Entry {
    last_at: 0,
    tuple: Tuple {
        source: 0,
        destination: 0,
        protocol: 0,
    },
    issued: 0,
};

/// Bounded storage for the identification sequences of active tuples.
pub struct Identifications {
    entries: [Entry; SLOTS],
}

impl Identifications {
    pub(crate) const fn new() -> Self {
        Self {
            entries: [EMPTY; SLOTS],
        }
    }

    /// An available slot or the first time one can become available. Search
    /// for the matching tuple before recycling an idle slot, so a live tuple
    /// always has a single sequence, even when several keys hash together.
    const fn slot(&self, tuple: Tuple, now: u64, lifetime: u64) -> Result<usize, u64> {
        let start = tuple.bucket();
        let mut probe = 0;
        let mut available = SLOTS;
        let mut wake = u64::MAX;
        while probe < SLOTS {
            let at = (start + probe) % SLOTS;
            let entry = self.entries[at];
            let deadline = entry.last_at.saturating_add(lifetime);
            if entry.issued != 0 && entry.tuple.matches(tuple) {
                return if entry.issued < IDS || now >= deadline {
                    Ok(at)
                } else {
                    Err(deadline)
                };
            }
            if (entry.issued == 0 || now >= deadline) && available == SLOTS {
                available = at;
            }
            if deadline < wake {
                wake = deadline;
            }
            probe += 1;
        }
        if available == SLOTS {
            Err(wake)
        } else {
            Ok(available)
        }
    }

    /// The time to retry when this tuple cannot send yet.
    pub(crate) const fn wait(&self, tuple: Tuple, now: u64, lifetime: u64) -> Option<u64> {
        match self.slot(tuple, now, lifetime) {
            Ok(_) => None,
            Err(deadline) => Some(deadline),
        }
    }

    /// Draw an ID from the tuple's current sequence. A new sequence starts
    /// only after the last datagram of the old one has aged out.
    #[allow(
        clippy::cast_possible_truncation,
        reason = "the on-wire ID is the low sixteen bits, with zero the last ID of a full sequence"
    )]
    pub(crate) const fn take(&mut self, tuple: Tuple, now: u64, lifetime: u64) -> Option<u16> {
        let Ok(at) = self.slot(tuple, now, lifetime) else {
            return None;
        };
        let prior = self.entries[at];
        let issued = if prior.tuple.matches(tuple) && now.saturating_sub(prior.last_at) < lifetime {
            prior.issued + 1
        } else {
            1
        };
        self.entries[at] = Entry {
            last_at: now,
            tuple,
            issued,
        };
        Some(issued as u16)
    }
}
