//! [`Basis`]: how a world's state is read up to relabeling, for a checker
//! that keys states on what they mean.

use std::time::Duration;

use fictionet_buf::{Id, Seq, Table};

use super::budget::Held;
use super::link::Link;
use super::{AskId, AttachId, BudgetId, LinkEnd, ProcId};
use crate::time::Instant;

/// What a world's times and ids are taken relative to, when a checker
/// reads a state as what it means rather than how it came about.
///
/// Times are taken relative to the world's clock: each moves by the same
/// amount, so two worlds that differ only in when they are read alike,
/// and a time already past stays apart from now and from other past
/// times. Ids are taken relative to the values they name: an id of a value
/// still there is renumbered to generation zero, and an id of a value
/// gone is renumbered by the order it is first met in, so it stays apart
/// from the live value in its slot and from other gone ones. Two worlds
/// that differ only in how many values their slots held before read
/// alike. A held charge is also given its slot afresh, by its node and
/// its bytes, so two worlds that differ only in which other charges were
/// held when each of theirs was made read alike too.
///
/// [`World::rebased`](super::World::rebased) reads a world through one,
/// and every type with times or ids in it says where they are, through
/// [`Rebase`](super::Rebase).
pub struct Basis {
    now: Instant,
    procs: Lives,
    links: Lives,
    nodes: Lives,
    attachments: Lives,
    asks: Lives,
    charges: Places,
    /// The buffer table's buffers, windows and pools.
    buffers: [Lives; 3],
}

/// Where each held charge sits once rebased, and the gone ones met so
/// far. A held charge's slot says only which charges were held when it
/// was made, so the live ones are placed afresh, in an order read from
/// the charges themselves ([`Budgets::charge_places`](super::budget::Budgets::charge_places)).
pub(super) struct Places {
    live: Table<Id<Held>, Id<Held>>,
    gone: Lives,
}

impl Places {
    /// The places of the live charges: each id, and the id it reads as.
    pub(super) fn of(live: Table<Id<Held>, Id<Held>>) -> Places {
        Places {
            live,
            gone: Lives::default(),
        }
    }
}

/// The slots of one arena: the generation of the value in each, if there
/// is one, and the gone ids met so far, each with the number it is given.
#[derive(Default)]
pub(super) struct Lives {
    live: Seq<Option<u32>>,
    gone: Table<(usize, u32), u32>,
}

impl Lives {
    /// The slots of the arena whose values have the ids `ids`.
    pub(super) fn of<T>(ids: impl Iterator<Item = Id<T>>) -> Lives {
        let mut lives = Lives::default();
        for id in ids {
            for _ in lives.live.len()..=id.index() {
                lives.live.push(None);
            }
            *lives.live.get_mut(id.index()).expect("placed above") = Some(id.generation());
        }
        lives
    }

    /// `id` renumbered: zero for the value in its slot, and for an id of a
    /// value gone, one more than the number of gone ids of its slot met
    /// before it.
    fn relabel<T>(&mut self, id: Id<T>) -> Id<T> {
        let key = (id.index(), id.generation());
        if self.live.get(id.index()) == Some(&Some(id.generation())) {
            return id.renumbered(0);
        }
        if let Some(&number) = self.gone.get(&key) {
            return id.renumbered(number);
        }
        let number = u32::try_from(self.gone.len() + 1).expect("fewer gone ids than u32::MAX");
        self.gone.insert(key, number);
        id.renumbered(number)
    }
}

/// Where a time `now` sits once rebased: far enough from zero that every
/// earlier time keeps its distance from now.
const ORIGIN: Duration = Duration::from_secs(u64::MAX / 4);

impl Basis {
    /// The basis of a world at time `now` whose arenas have these slots.
    pub(super) fn new(
        now: Instant,
        procs: Lives,
        links: Lives,
        nodes: Lives,
        attachments: Lives,
        asks: Lives,
        charges: Places,
    ) -> Basis {
        Basis {
            now,
            procs,
            links,
            nodes,
            attachments,
            asks,
            charges,
            buffers: Default::default(),
        }
    }

    /// This basis, with the slots of the buffer table's three arenas.
    pub(super) fn with_buffers(mut self, buffers: [Lives; 3]) -> Basis {
        self.buffers = buffers;
        self
    }

    /// Renumbers an id into the buffer table's arena `which`: its
    /// buffers, its windows or its pools.
    pub(super) fn relabel_buffer<T>(&mut self, which: usize, id: Id<T>) -> Id<T> {
        self.buffers[which].relabel(id)
    }

    /// The time that `now` reads as once rebased: every rebased time is as
    /// far from it as it was from now.
    pub fn origin() -> Instant {
        Instant::from_since_start(ORIGIN)
    }

    /// Takes `at` relative to now.
    pub fn time(&mut self, at: &mut Instant) {
        let (at_since, now_since) = (at.since_start(), self.now.since_start());
        let since = match at_since.checked_sub(now_since) {
            Some(later) => ORIGIN.saturating_add(later),
            None => ORIGIN.saturating_sub(now_since - at_since),
        };
        *at = Instant::from_since_start(since);
    }

    /// Renumbers a proc's id.
    pub fn proc(&mut self, id: &mut ProcId) {
        id.0 = self.procs.relabel(id.0);
    }

    /// Renumbers a link end.
    pub fn end(&mut self, end: &mut LinkEnd) {
        self.link(&mut end.link);
    }

    /// Renumbers a link's id.
    pub(super) fn link(&mut self, id: &mut Id<Link>) {
        *id = self.links.relabel(*id);
    }

    /// Renumbers a budget node's id.
    pub fn budget(&mut self, id: &mut BudgetId) {
        id.0 = self.nodes.relabel(id.0);
    }

    /// Renumbers an attachment's id.
    pub fn attachment(&mut self, id: &mut AttachId) {
        id.0 = self.attachments.relabel(id.0);
    }

    /// Renumbers an ask's id.
    pub fn ask(&mut self, id: &mut AskId) {
        id.0 = self.asks.relabel(id.0);
    }

    /// Renumbers where the budget tree holds a charge.
    pub(super) fn charge(&mut self, id: &mut Id<Held>) {
        *id = match self.charges.live.get(id) {
            Some(&placed) => placed,
            None => self.charges.gone.relabel(*id),
        };
    }
}
