//! Resumption ticket retention (RFC 8446, section 4.6.1).

use fictionet_core::{Table, Time, TimerTable};

/// Times are expressed in milliseconds, except the ticket lifetime from
/// `NewSessionTicket`. The authentication lifetime belongs to local policy.
pub struct Lifetime {
    /// Local time at which the ticket was issued.
    pub issued_at_ms: u64,
    /// Peer-advertised ticket lifetime in seconds.
    pub ticket_lifetime_s: u32,
    /// Local time of the authentication supporting this ticket.
    pub authenticated_at_ms: u64,
    /// Local policy lifetime of the authentication material.
    pub material_lifetime_ms: u64,
}

impl Lifetime {
    /// First tick at which the ticket is too old. If the mathematical
    /// deadline lies beyond the clock's range, it cannot be due on this clock.
    #[must_use]
    pub fn deadline(&self) -> Option<Time> {
        let seconds = u128::from(self.ticket_lifetime_s.min(604_800));
        let ticket = u128::from(self.issued_at_ms) + seconds * 1000;
        let material = u128::from(self.authenticated_at_ms) + u128::from(self.material_lifetime_ms);
        let end = ticket.min(material) + 1;
        if end > u128::from(u64::MAX) {
            return None;
        }
        Some(Time(end as u64))
    }
}

/// At most `N` tickets. Timers and tickets share stable physical slots.
/// The order array retains the insertion order of the surviving tickets.
pub struct Tickets<T, const N: usize> {
    rows: Table<(), T, N>,
    deadlines: TimerTable<N>,
    order: [usize; N],
    len: usize,
}

impl<T, const N: usize> Default for Tickets<T, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const N: usize> Tickets<T, N> {
    /// Creates an empty fixed-capacity ticket cache.
    #[must_use]
    pub fn new() -> Self {
        Self {
            rows: Table::new(),
            deadlines: TimerTable::new(),
            order: [0; N],
            len: 0,
        }
    }

    /// Looks up a ticket by insertion order, oldest first.
    pub const fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len {
            return None;
        }
        self.rows.get(self.order[index])
    }

    /// Stores a ticket as the newest (`Ok(true)`) or discards a zero-lifetime
    /// ticket (`Ok(false)`). A full cache returns the live ticket's owner.
    ///
    /// # Errors
    ///
    /// Returns the supplied ticket if no cache or timer slot is available.
    pub fn insert(&mut self, ticket: T, lifetime: &Lifetime) -> Result<bool, T> {
        if lifetime.ticket_lifetime_s == 0 {
            return Ok(false);
        }
        let row = match self.rows.insert((), ticket) {
            Ok(row) => row,
            Err(((), ticket)) => return Err(ticket),
        };
        if let Some(time) = lifetime.deadline() {
            match self.deadlines.arm(row, time) {
                Ok(()) => (),
                Err(_) => match self.rows.remove(row) {
                    Some(((), ticket)) => return Err(ticket),
                    None => unreachable!("the row was inserted above"),
                },
            }
        }
        self.order[self.len] = row;
        self.len += 1;
        Ok(true)
    }

    /// Returns the earliest retained ticket deadline.
    pub const fn next_expiry(&self) -> Option<Time> {
        self.deadlines.next_deadline()
    }

    /// Drops expired tickets. When nothing is due, this examines one timer
    /// and does not scan the ticket array.
    pub fn expire(&mut self, now: Time) {
        if !self.remove_due(now) {
            return;
        }
        while self.remove_due(now) {}
        self.compact();
    }

    fn remove_due(&mut self, now: Time) -> bool {
        let Some((row, _)) = self.deadlines.pop_due(now) else {
            return false;
        };
        match self.rows.remove(row) {
            Some(_) => true,
            None => unreachable!("a timer names a live ticket row"),
        }
    }

    const fn retained(&self, row: usize) -> bool {
        self.rows.get(row).is_some()
    }

    const fn compact(&mut self) {
        let mut read = 0;
        let mut write = 0;
        while read < self.len {
            let row = self.order[read];
            if self.retained(row) {
                self.order[write] = row;
                write += 1;
            }
            read += 1;
        }
        self.len = write;
    }
}
