//! Verus specifications and lemmas for the core in `src/world/core.rs`:
//! the order of proc ids and of the keys procs are found by, which the
//! procs' arena needs to obey the order laws, the order of the keys the
//! posts table is kept by, and what every call on the core keeps.

use std::cmp::Ordering;
#[cfg(verus_world)]
use std::ops::{Bound, RangeInclusive};

#[cfg(verus_world)]
use fictionet_buf::Id;
#[cfg(verus_world)]
use fictionet_buf::indexed_specs::{arena_fits, bounds_cross};
use fictionet_buf::indexed_specs::{first_of, ordered, pairs_of};
use vstd::prelude::*;
#[cfg(verus_world)]
use vstd::std_specs::cmp::PartialOrdIs;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec};
#[cfg(verus_world)]
use vstd::std_specs::range::{RangeBoundsSpec, RangeInclusiveView};

#[cfg(verus_world)]
use super::super::Arena as WorldArena;
#[cfg(verus_world)]
use super::super::budget::verus_proofs::held_under;
#[cfg(verus_world)]
use super::super::budget::verus_proofs::ledger::{
    held_joined, listed, listed_covers, listed_live, listed_nothing_added, nothing_listed,
    recounted_live,
};
#[cfg(verus_world)]
use super::super::link::End;
#[cfg(verus_world)]
use super::BudgetId;
#[cfg(verus_world)]
use super::{
    ATTACHMENTS, Arena, Asked, AttachId, Attached, Core, Ends, Fifo, LINKS, Link, LinkEnd, PROCS,
    PairedArena, PostKey, ProcRest, Queued, Side,
};
use super::{ProcId, ProcKey, ProcKeyed};
#[cfg(verus_world)]
use crate::AttachError;
use crate::time::Instant;
#[cfg(verus_world)]
use fictionet_buf::indexed_specs::id_of;
#[cfg(verus_world)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
    impl vstd::std_specs::cmp::PartialEqSpecImpl for ProcId {
        open spec fn obeys_eq_spec() -> bool { true }
        open(super) spec fn eq_spec(&self, other: &Self) -> bool {
            PartialEqSpec::eq_spec(&self.0, &other.0)
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for ProcId {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(OrdSpec::cmp_spec(&self.0, &other.0))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for ProcId {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            OrdSpec::cmp_spec(&self.0, &other.0)
        }
    }

    /// The order of two keys: every wake before every parent, wakes by
    /// time and then arming, parents by proc id.
    pub open(super) spec fn key_order(first: ProcKey, second: ProcKey) -> Ordering {
        match (first, second) {
            (ProcKey::Wake(at, arming), ProcKey::Wake(other_at, other_arming)) =>
                match OrdSpec::cmp_spec(&at, &other_at) {
                    Ordering::Equal => OrdSpec::cmp_spec(&arming, &other_arming),
                    order => order,
                },
            (ProcKey::Wake(..), ProcKey::Parent(_)) => Ordering::Less,
            (ProcKey::Parent(_), ProcKey::Wake(..)) => Ordering::Greater,
            (ProcKey::Parent(parent), ProcKey::Parent(other_parent)) =>
                OrdSpec::cmp_spec(&parent.0, &other_parent.0),
        }
    }

    impl vstd::std_specs::cmp::PartialEqSpecImpl for ProcKey {
        open spec fn obeys_eq_spec() -> bool { true }
        open(super) spec fn eq_spec(&self, other: &Self) -> bool {
            match (*self, *other) {
                (ProcKey::Wake(at, arming), ProcKey::Wake(other_at, other_arming)) =>
                    PartialEqSpec::eq_spec(&at, &other_at) && arming == other_arming,
                (ProcKey::Parent(parent), ProcKey::Parent(other_parent)) =>
                    PartialEqSpec::eq_spec(&parent, &other_parent),
                _ => false,
            }
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for ProcKey {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(key_order(*self, *other))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for ProcKey {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            key_order(*self, *other)
        }
    }

    impl ProcKey {
        /// Proc ids and the keys procs are found by obey the order laws, as
        /// the arena ids and instants in them do.
        #[verifier::spinoff_prover]
        pub(in crate::world) proof fn ordered()
            ensures ordered::<ProcId>(), ordered::<ProcKey>(),
        {
            fictionet_buf::indexed_specs::ids_in_order::<ProcKeyed>();
            Instant::ordered();
            broadcast use vstd::laws_cmp::group_laws_cmp;
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert(vstd::laws_cmp::obeys_cmp::<u64>());
        }
    }

    impl ProcKeyed {
        /// Two procs' keys compare equal exactly when they are the same.
        pub(in crate::world) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<ProcKey>; 2]>(),
        {
            ProcKey::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<ProcKey>>());
            assert forall|x: [Option<ProcKey>; 2], y: [Option<ProcKey>; 2]|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0] && x[1] == y[1]);
            }
        }
    }

    /// The order of two post keys: by inbox, and then by arming.
    #[cfg(verus_world)]
    pub open(super) spec fn post_order(first: PostKey, second: PostKey) -> Ordering {
        match OrdSpec::cmp_spec(&first.link, &second.link) {
            Ordering::Equal => OrdSpec::cmp_spec(&first.armed, &second.armed),
            order => order,
        }
    }

    #[cfg(verus_world)]
    impl vstd::std_specs::cmp::PartialEqSpecImpl for PostKey {
        open spec fn obeys_eq_spec() -> bool { true }
        open(super) spec fn eq_spec(&self, other: &Self) -> bool {
            PartialEqSpec::eq_spec(&self.link, &other.link) && self.armed == other.armed
        }
    }

    #[cfg(verus_world)]
    impl vstd::std_specs::cmp::PartialOrdSpecImpl for PostKey {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(post_order(*self, *other))
        }
    }

    #[cfg(verus_world)]
    impl vstd::std_specs::cmp::OrdSpecImpl for PostKey {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            post_order(*self, *other)
        }
    }

    #[cfg(verus_world)]
    impl PostKey {
        /// Post keys obey the order laws, as the link ids and armings in
        /// them do.
        pub(in crate::world) proof fn ordered()
            ensures ordered::<PostKey>(),
        {
            fictionet_buf::indexed_specs::ids_in_order::<Link>();
            broadcast use vstd::laws_cmp::group_laws_cmp;
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert(vstd::laws_cmp::obeys_cmp::<u64>());
        }
    }

    /// The ready queue names each proc at most once, and a live proc is in
    /// it exactly when its rest says it is queued. A proc that retired
    /// while queued may still be named; `next_ready` passes over it.
    #[cfg(verus_world)]
    pub open(super) spec fn queued_kept(
        procs: PairedArena<ProcKeyed, ProcRest, PROCS>,
        ready: Seq<ProcId>,
    ) -> bool {
        &&& ready.no_duplicates()
        &&& forall|id: ProcId| #[trigger] procs.rest_at(id.0) is Some
            ==> (procs.rest_at(id.0)->0.queued <==> ready.contains(id))
    }

    /// Every proc that has not retired charges a node that is there: its
    /// own, which goes when it retires and not before.
    #[cfg(verus_world)]
    pub open(super) spec fn budgeted(
        procs: PairedArena<ProcKeyed, ProcRest, PROCS>,
        budgets: super::super::budget::Budgets,
    ) -> bool {
        forall|id: Id<ProcKeyed>| #[trigger] procs.rest_at(id) is Some ==>
            budgets.node_map().contains_key(procs.rest_at(id)->0.budget.identity())
    }

    /// Every link end that belongs to a proc belongs to one that has not
    /// retired.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn owned(
        links: PairedArena<Link, Ends, LINKS>,
        procs: PairedArena<ProcKeyed, ProcRest, PROCS>,
    ) -> bool {
        forall|id: Id<Link>, side: Side| links.keyed_arena().resolve(id) is Some
            && (#[trigger] links.keyed_arena().resolve(id)->0.owner_at(side)) is Some
            ==> procs.rest_at(links.keyed_arena().resolve(id)->0.owner_at(side).unwrap().0) is Some
    }

    /// What readying procs leaves of them: the same procs, each as it was
    /// but for whether it is queued.
    #[cfg(verus_world)]
    pub open(super) spec fn readied(
        before: PairedArena<ProcKeyed, ProcRest, PROCS>,
        after: PairedArena<ProcKeyed, ProcRest, PROCS>,
    ) -> bool {
        &&& after.keyed_arena() == before.keyed_arena()
        &&& forall|id: Id<ProcKeyed>| (#[trigger] after.rest_at(id) is Some) == (before.rest_at(id) is Some)
        &&& forall|id: Id<ProcKeyed>| #[trigger] after.rest_at(id) is Some ==>
            after.rest_at(id)->0 == (ProcRest { queued: after.rest_at(id)->0.queued, ..before.rest_at(id)->0 })
    }

    /// A change at one proc keeps the ready queue's invariant: the rests
    /// of the other procs and whether the queue names them stay as they
    /// were, the proc stays live or gone, and if live, it is queued
    /// exactly when the queue names it.
    #[cfg(verus_world)]
    pub(super) proof fn requeued(
        before: PairedArena<ProcKeyed, ProcRest, PROCS>,
        after: PairedArena<ProcKeyed, ProcRest, PROCS>,
        ready_before: Seq<ProcId>,
        ready_after: Seq<ProcId>,
        id: ProcId,
    )
        requires queued_kept(before, ready_before),
            forall|other: Id<ProcKeyed>| other != id.0 ==> after.rest_at(other) == before.rest_at(other),
            (after.rest_at(id.0) is Some) == (before.rest_at(id.0) is Some),
            ready_after.no_duplicates(),
            forall|other: ProcId| other != id ==> (ready_after.contains(other) <==> ready_before.contains(other)),
            after.rest_at(id.0) is Some ==> (after.rest_at(id.0)->0.queued <==> ready_after.contains(id)),
        ensures queued_kept(after, ready_after),
    {
        assert forall|other: ProcId| #[trigger] after.rest_at(other.0) is Some
            implies (after.rest_at(other.0)->0.queued <==> ready_after.contains(other)) by {
            if other != id {
                assert(other.0 != id.0);
                assert(before.rest_at(other.0) is Some);
            }
        }
    }

    /// A change at one proc's rest that keeps whether it is queued keeps
    /// the ready queue's invariant.
    #[cfg(verus_world)]
    pub(super) proof fn rest_changed(
        before: PairedArena<ProcKeyed, ProcRest, PROCS>,
        after: PairedArena<ProcKeyed, ProcRest, PROCS>,
        ready: Seq<ProcId>,
        id: ProcId,
    )
        requires queued_kept(before, ready),
            forall|other: Id<ProcKeyed>| other != id.0 ==> after.rest_at(other) == before.rest_at(other),
            (after.rest_at(id.0) is Some) == (before.rest_at(id.0) is Some),
            after.rest_at(id.0) is Some ==> after.rest_at(id.0)->0.queued == before.rest_at(id.0)->0.queued,
        ensures queued_kept(after, ready),
    {
        if before.rest_at(id.0) is Some {
            assert(before.rest_at(id.0)->0.queued <==> ready.contains(id));
        }
        requeued(before, after, ready, ready, id);
    }

    /// A proc put at the back of a queue that does not name it is named
    /// once, beside the procs named before.
    #[cfg(verus_world)]
    pub(super) proof fn queue_pushed(ready: Seq<ProcId>, id: ProcId)
        ensures ready.no_duplicates() && !ready.contains(id) ==> {
            &&& ready.push(id).no_duplicates()
            &&& forall|other: ProcId| #[trigger] ready.push(id).contains(other)
                <==> ready.contains(other) || other == id
        },
    {
        if ready.no_duplicates() && !ready.contains(id) {
            let pushed = ready.push(id);
            assert forall|i: int, j: int| 0 <= i < pushed.len() && 0 <= j < pushed.len() && i != j
                implies pushed[i] != pushed[j] by {
                if i < ready.len() && j == ready.len() {
                    assert(ready.contains(pushed[i]));
                }
                if j < ready.len() && i == ready.len() {
                    assert(ready.contains(pushed[j]));
                }
            }
            assert forall|other: ProcId| #[trigger] pushed.contains(other)
                <==> ready.contains(other) || other == id by {
                if ready.contains(other) {
                    let k = choose|k: int| 0 <= k < ready.len() && ready[k] == other;
                    assert(pushed[k] == other);
                }
                if other == id {
                    assert(pushed[ready.len() as int] == id);
                }
                if pushed.contains(other) {
                    let k = choose|k: int| 0 <= k < pushed.len() && pushed[k] == other;
                    if k < ready.len() {
                        assert(ready[k] == other);
                    }
                }
            }
        }
    }

    /// Taking the front of a queue that names each proc once leaves every
    /// proc but the front named as it was, and the front named no more.
    #[cfg(verus_world)]
    pub(super) proof fn queue_popped(ready: Seq<ProcId>)
        ensures ready.len() > 0 && ready.no_duplicates() ==> {
            &&& ready.drop_first().no_duplicates()
            &&& forall|other: ProcId| #[trigger] ready.drop_first().contains(other)
                <==> ready.contains(other) && other != ready[0]
        },
    {
        if ready.len() > 0 && ready.no_duplicates() {
            let rest = ready.drop_first();
            assert forall|other: ProcId| #[trigger] rest.contains(other)
                <==> ready.contains(other) && other != ready[0] by {
                if rest.contains(other) {
                    let k = choose|k: int| 0 <= k < rest.len() && rest[k] == other;
                    assert(ready[k + 1] == other);
                }
                if ready.contains(other) && other != ready[0] {
                    let k = choose|k: int| 0 <= k < ready.len() && ready[k] == other;
                    assert(k != 0);
                    assert(rest[k - 1] == other);
                }
            }
        }
    }

    #[cfg(verus_world)]
    impl Asked {
        /// Two asks' keys compare equal exactly when they are the same.
        pub(in crate::world) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<ProcId>; 1]>(),
        {
            ProcKey::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<ProcId>>());
            assert forall|x: [Option<ProcId>; 1], y: [Option<ProcId>; 1]|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0]);
            }
        }
    }

    /// `range` holds every post key under the inbox `link`, from the
    /// first arming to the last, and its bounds do not cross.
    #[cfg(verus_world)]
    pub open(super) spec fn all_of(link: Id<Link>, range: RangeInclusive<PostKey>) -> bool {
        &&& range.spec_start_bound() == Bound::Included(&PostKey { link, armed: 0 })
        &&& range.spec_end_bound() == Bound::Included(&PostKey { link, armed: u64::MAX })
        &&& !bounds_cross(range.spec_start_bound(), range.spec_end_bound())
    }

    /// The range from an inbox's first arming to its last is in order, so
    /// its bounds are those two keys, included.
    #[cfg(verus_world)]
    pub(super) proof fn all_of_bounds(link: Id<Link>, range: RangeInclusive<PostKey>)
        requires range@ == (RangeInclusiveView {
            start: PostKey { link, armed: 0 }, end: PostKey { link, armed: u64::MAX }, exhausted: false }),
        ensures all_of(link, range),
    {
        PostKey::ordered();
        broadcast use vstd::std_specs::range::axiom_range_inclusive_out_of_order;
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        let (low, high) = (PostKey { link, armed: 0 }, PostKey { link, armed: u64::MAX });
        assert(OrdSpec::cmp_spec(&link, &link) == Ordering::Equal);
        assert(post_order(low, high) == Ordering::Less);
        assert(low.is_le(&high));
    }

    /// What the packets in `queue` counted, together.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn queued_bytes(queue: Seq<Queued>) -> nat
        decreases queue.len(),
    {
        if queue.len() == 0 {
            0
        } else {
            queued_bytes(queue.drop_last()) + queue.last().counted as nat
        }
    }

    /// The front packet's count and the rest's make the whole queue's.
    #[cfg(verus_world)]
    pub(super) proof fn queued_front(queue: Seq<Queued>)
        requires queue.len() > 0,
        ensures queued_bytes(queue)
            == queue[0].counted as nat + queued_bytes(queue.subrange(1, queue.len() as int)),
        decreases queue.len(),
    {
        let rest = queue.subrange(1, queue.len() as int);
        if queue.len() > 1 {
            let shorter = queue.drop_last();
            queued_front(shorter);
            assert(shorter.subrange(1, shorter.len() as int) =~= rest.drop_last());
            assert(rest.last() == queue.last());
            assert(shorter[0] == queue[0]);
            assert(queued_bytes(rest) == queued_bytes(rest.drop_last()) + rest.last().counted as nat);
        } else {
            assert(queue.drop_last().len() == 0);
            assert(queued_bytes(queue.drop_last()) == 0);
            assert(rest.len() == 0);
            assert(queued_bytes(rest) == 0);
            assert(queue.last() == queue[0]);
        }
    }

    /// A packet put at the back adds its count to the queue's.
    #[cfg(verus_world)]
    pub(super) proof fn queued_pushed(queue: Seq<Queued>, last: Queued)
        ensures queued_bytes(queue.push(last)) == queued_bytes(queue) + last.counted as nat,
    {
        assert(queue.push(last).drop_last() =~= queue);
    }

    /// An end's count is what its queued packets counted, and on a link
    /// with a limit it is within the limit. A closed end holds no packet.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn end_kept(link: Link, end: End) -> bool {
        &&& end.held as nat == queued_bytes(end.inbox@)
        &&& link.limit is Some ==> end.held <= link.limit->0
        &&& !end.open ==> end.inbox@.len() == 0
    }

    /// Both ends of a link keep their counts.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn link_kept(link: Link, ends: Ends) -> bool {
        &&& end_kept(link, ends.end_at(Side::Inside))
        &&& end_kept(link, ends.end_at(Side::Outside))
    }

    /// Every link keeps its counts.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn links_kept(links: PairedArena<Link, Ends, LINKS>) -> bool {
        forall|id: Id<Link>| #[trigger] links.rest_at(id) is Some
            && links.keyed_arena().resolve(id) is Some
            ==> link_kept(links.keyed_arena().resolve(id)->0, links.rest_at(id)->0)
    }

    /// Two ids that name values in one arena's slot are one id.
    #[cfg(verus_world)]
    pub(super) proof fn same_slot<T, const N: usize>(arena: Arena<T, N>, first: Id<T>, second: Id<T>)
        requires arena.resolve(first) is Some, arena.resolve(second) is Some,
            first.slot_index() == second.slot_index(),
        ensures first == second,
    {
        broadcast use fictionet_buf::indexed_specs::id_of_names;
        arena.resolve_slot(first);
        arena.resolve_slot(second);
        assert(id_of::<T>((first.slot_index(), first.slot_generation())) == first);
        assert(id_of::<T>((second.slot_index(), second.slot_generation())) == second);
    }

    /// Every link's ends but `id`'s are as they were, and `id`'s, if it
    /// is there, hold the queues and counts they held.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn queues_same(
        before: PairedArena<Link, Ends, LINKS>,
        after: PairedArena<Link, Ends, LINKS>,
        id: Id<Link>,
    ) -> bool {
        &&& forall|other: Id<Link>| other != id ==> #[trigger] after.rest_at(other) == before.rest_at(other)
        &&& (after.rest_at(id) is Some) == (before.rest_at(id) is Some)
        &&& after.rest_at(id) is Some ==> forall|side: Side|
            same_queue(#[trigger] before.rest_at(id)->0.end_at(side), after.rest_at(id)->0.end_at(side))
    }

    /// Two ends hold the same queue and count, and both are open or both
    /// closed.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn same_queue(before: End, after: End) -> bool {
        after.inbox@ == before.inbox@ && after.held == before.held && after.open == before.open
    }

    /// What the ends at `side` hold against their links' paying nodes, by
    /// the link's place.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn end_holdings(
        links: PairedArena<Link, Ends, LINKS>,
        side: Side,
    ) -> Map<(usize, u32), ((usize, u32), nat)> {
        Map::new(
            links.keyed_arena().values().dom().filter(
                |key: (usize, u32)| links.rest_at(id_of::<Link>(key)) is Some),
            |key: (usize, u32)| (
                links.keyed_arena().values()[key].payer.identity(),
                links.rest_at(id_of::<Link>(key))->0.end_at(side).held as nat,
            ),
        )
    }

    /// A change at one link's ends that keeps both queues and counts, with
    /// the links themselves as they were, keeps every link's counts.
    #[cfg(verus_world)]
    pub(super) proof fn queues_unchanged(
        before: PairedArena<Link, Ends, LINKS>,
        after: PairedArena<Link, Ends, LINKS>,
        id: Id<Link>,
    )
        requires links_kept(before),
            after.keyed_arena() == before.keyed_arena(),
            forall|other: Id<Link>| other != id ==> after.rest_at(other) == before.rest_at(other),
            (after.rest_at(id) is Some) == (before.rest_at(id) is Some),
            after.rest_at(id) is Some ==>
                same_queue(before.rest_at(id)->0.end_at(Side::Inside), after.rest_at(id)->0.end_at(Side::Inside))
                && same_queue(before.rest_at(id)->0.end_at(Side::Outside), after.rest_at(id)->0.end_at(Side::Outside)),
        ensures links_kept(after),
            end_holdings(after, Side::Inside) == end_holdings(before, Side::Inside),
            end_holdings(after, Side::Outside) == end_holdings(before, Side::Outside),
    {
        assert forall|other: Id<Link>| #[trigger] after.rest_at(other) is Some
            && after.keyed_arena().resolve(other) is Some
            implies link_kept(after.keyed_arena().resolve(other)->0, after.rest_at(other)->0) by {
            assert(before.rest_at(other) is Some);
        }
        assert(end_holdings(after, Side::Inside) =~= end_holdings(before, Side::Inside));
        assert(end_holdings(after, Side::Outside) =~= end_holdings(before, Side::Outside));
    }

    /// A change at any links' ends that keeps every queue and count, with
    /// the links themselves as they were, keeps every link's counts.
    #[cfg(verus_world)]
    pub(super) proof fn queues_kept(
        before: PairedArena<Link, Ends, LINKS>,
        after: PairedArena<Link, Ends, LINKS>,
    )
        requires links_kept(before),
            after.keyed_arena() == before.keyed_arena(),
            forall|id: Id<Link>| (#[trigger] after.rest_at(id) is Some) == (before.rest_at(id) is Some),
            forall|id: Id<Link>| #[trigger] after.rest_at(id) is Some ==>
                same_queue(before.rest_at(id)->0.end_at(Side::Inside), after.rest_at(id)->0.end_at(Side::Inside))
                && same_queue(before.rest_at(id)->0.end_at(Side::Outside), after.rest_at(id)->0.end_at(Side::Outside)),
        ensures links_kept(after),
            end_holdings(after, Side::Inside) == end_holdings(before, Side::Inside),
            end_holdings(after, Side::Outside) == end_holdings(before, Side::Outside),
    {
        assert forall|id: Id<Link>| #[trigger] after.rest_at(id) is Some
            && after.keyed_arena().resolve(id) is Some
            implies link_kept(after.keyed_arena().resolve(id)->0, after.rest_at(id)->0) by {
            assert(before.rest_at(id) is Some);
        }
        assert forall|key: (usize, u32)| after.rest_at(id_of::<Link>(key)) is Some implies
            #[trigger] after.rest_at(id_of::<Link>(key))->0.end_at(Side::Inside).held
                == before.rest_at(id_of::<Link>(key))->0.end_at(Side::Inside).held
            && after.rest_at(id_of::<Link>(key))->0.end_at(Side::Outside).held
                == before.rest_at(id_of::<Link>(key))->0.end_at(Side::Outside).held by {}
        assert(end_holdings(after, Side::Inside) =~= end_holdings(before, Side::Inside));
        assert(end_holdings(after, Side::Outside) =~= end_holdings(before, Side::Outside));
    }

    /// Trusted standard library contract: two strings are equal exactly
    /// when they hold the same characters, as vstd's own contract says of
    /// `String`.
    #[cfg(verus_world)]
    #[verifier::external_fn_specification]
    pub fn str_eq(a: &str, b: &str) -> (equal: bool)
        ensures equal == (a@ == b@),
    {
        <str as PartialEq>::eq(a, b)
    }

    /// No two attachments have the same name.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn names_unique(attachments: Arena<Attached, ATTACHMENTS>) -> bool {
        forall|a: (usize, u32), b: (usize, u32)|
            #[trigger] attachments.values().contains_key(a) && #[trigger] attachments.values().contains_key(b)
            && attachments.values()[a].name@ == attachments.values()[b].name@ ==> a == b
    }

    /// `found` is the attachment called `name`, or, if it is none, no
    /// attachment is called `name`.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn named(
        attachments: Arena<Attached, ATTACHMENTS>,
        name: Seq<char>,
        found: Option<AttachId>,
    ) -> bool {
        match found {
            Some(id) => attachments.resolve(id.0) is Some && attachments.resolve(id.0)->0.name@ == name,
            None => forall|id: Id<Attached>| #[trigger] attachments.resolve(id) is Some
                ==> attachments.resolve(id)->0.name@ != name,
        }
    }

    /// A walk over every attachment that found none called `name` finds
    /// that none is.
    #[cfg(verus_world)]
    pub(super) broadcast proof fn none_named(
        attachments: Arena<Attached, ATTACHMENTS>,
        items: Seq<(Id<Attached>, &Attached)>,
        name: Seq<char>,
    )
        ensures #[trigger] attachments.iteration_from(items, 0)
            && (forall|k: int| 0 <= k < items.len() ==> (#[trigger] items[k]).1.name@ != name)
            ==> #[trigger] named(attachments, name, None),
    {
        if attachments.iteration_from(items, 0)
            && (forall|k: int| 0 <= k < items.len() ==> (#[trigger] items[k]).1.name@ != name) {
            assert forall|id: Id<Attached>| #[trigger] attachments.resolve(id) is Some
                implies attachments.resolve(id)->0.name@ != name by {
                attachments.resolve_slot(id);
                let k = choose|k: int| 0 <= k < items.len() && items[k].0.slot_index() == id.slot_index();
                attachments.resolve_slot(items[k].0);
                assert(attachments.resolve(items[k].0) == Some(*items[k].1));
            }
        }
    }

    /// An attachment with a name no other has keeps the names unique.
    #[cfg(verus_world)]
    pub(super) proof fn names_kept(
        before: Arena<Attached, ATTACHMENTS>,
        after: Arena<Attached, ATTACHMENTS>,
        key: (usize, u32),
        attached: Attached,
    )
        requires names_unique(before), before.fits(), named(before, attached.name@, None),
            after.values() == before.values().insert(key, attached),
        ensures names_unique(after),
    {
        assert forall|a: (usize, u32)| #[trigger] before.values().contains_key(a)
            implies before.values()[a].name@ != attached.name@ by {
            before.values_id(a);
            let id = choose|id: Id<Attached>| id.slot_index() == a.0 && id.slot_generation() == a.1
                && before.resolve(id) == Some(before.values()[a]);
            assert(before.resolve(id) is Some);
        }
    }

    /// A new link whose ends hold nothing, paid for by a live node, keeps
    /// the ledger: each side's map of holdings gains a holding of nothing.
    #[cfg(verus_world)]
    pub(super) proof fn empty_link_tracks(before: Core, after: Core, key: (usize, u32), payer: (usize, u32))
        requires before.budgets.tracks(before.holdings(), before.root),
            after.budgets == before.budgets, after.root == before.root,
            before.budgets.node_map().contains_key(payer),
            !end_holdings(before.links, Side::Inside).dom().contains(key),
            !end_holdings(before.links, Side::Outside).dom().contains(key),
            end_holdings(after.links, Side::Inside)
                == end_holdings(before.links, Side::Inside).insert(key, (payer, 0nat)),
            end_holdings(after.links, Side::Outside)
                == end_holdings(before.links, Side::Outside).insert(key, (payer, 0nat)),
        ensures after.budgets.tracks(after.holdings(), after.root),
    {
        let nodes = before.budgets.node_map();
        let charges = listed(before.budgets.charge_holdings());
        let (inside, outside) = (end_holdings(before.links, Side::Inside), end_holdings(before.links, Side::Outside));
        let (first, second) = (listed(inside), listed(outside));
        let (more_first, more_second) = (listed(inside.insert(key, (payer, 0nat))), listed(outside.insert(key, (payer, 0nat))));
        assert(before.holdings() == charges + first + second);
        assert(after.holdings() == charges + more_first + more_second);
        listed_nothing_added(nodes, inside, key, payer);
        listed_nothing_added(nodes, outside, key, payer);
        assert forall|id: (usize, u32)| held_under(nodes, after.holdings(), id)
            == #[trigger] held_under(nodes, before.holdings(), id) by {
            held_joined(nodes, charges + first, second, id);
            held_joined(nodes, charges, first, id);
            held_joined(nodes, charges + more_first, more_second, id);
            held_joined(nodes, charges, more_first, id);
        }
        let all = before.holdings();
        before.budgets.tracks_live(all, before.root);
        assert forall|i: int| 0 <= i < first.len() implies nodes.contains_key(#[trigger] first[i].0) by {
            assert(all[charges.len() + i] == first[i]);
        }
        assert forall|i: int| 0 <= i < second.len() implies nodes.contains_key(#[trigger] second[i].0) by {
            assert(all[charges.len() + first.len() + i] == second[i]);
        }
        let more = after.holdings();
        assert forall|i: int| 0 <= i < more.len() implies nodes.contains_key(#[trigger] more[i].0) by {
            if i < charges.len() {
                assert(more[i] == all[i]);
            } else if i < charges.len() + more_first.len() {
                assert(more[i] == more_first[i - charges.len()]);
            } else {
                assert(more[i] == more_second[i - charges.len() - more_first.len()]);
            }
        }
        before.budgets.tracks_alike(before.holdings(), after.holdings(), before.root);
    }

    /// A link whose ends hold nothing, taken out, keeps the ledger: each
    /// side's map of holdings loses a holding of nothing.
    #[cfg(verus_world)]
    pub(super) proof fn empty_link_gone_tracks(before: Core, after: Core, key: (usize, u32), payer: (usize, u32))
        requires before.budgets.tracks(before.holdings(), before.root),
            after.budgets == before.budgets, after.root == before.root,
            !end_holdings(after.links, Side::Inside).dom().contains(key),
            !end_holdings(after.links, Side::Outside).dom().contains(key),
            end_holdings(before.links, Side::Inside)
                == end_holdings(after.links, Side::Inside).insert(key, (payer, 0nat)),
            end_holdings(before.links, Side::Outside)
                == end_holdings(after.links, Side::Outside).insert(key, (payer, 0nat)),
        ensures after.budgets.tracks(after.holdings(), after.root),
    {
        let nodes = before.budgets.node_map();
        let charges = listed(before.budgets.charge_holdings());
        let (inside, outside) = (end_holdings(after.links, Side::Inside), end_holdings(after.links, Side::Outside));
        let (more_inside, more_outside) = (inside.insert(key, (payer, 0nat)), outside.insert(key, (payer, 0nat)));
        let (first, second) = (listed(inside), listed(outside));
        let (more_first, more_second) = (listed(more_inside), listed(more_outside));
        assert(after.holdings() == charges + first + second);
        assert(before.holdings() == charges + more_first + more_second);
        listed_nothing_added(nodes, inside, key, payer);
        listed_nothing_added(nodes, outside, key, payer);
        assert forall|id: (usize, u32)| held_under(nodes, after.holdings(), id)
            == #[trigger] held_under(nodes, before.holdings(), id) by {
            held_joined(nodes, charges + first, second, id);
            held_joined(nodes, charges, first, id);
            held_joined(nodes, charges + more_first, more_second, id);
            held_joined(nodes, charges, more_first, id);
        }
        let all = before.holdings();
        before.budgets.tracks_live(all, before.root);
        assert forall|other: (usize, u32)| #[trigger] inside.dom().contains(other)
            implies nodes.contains_key(inside[other].0) by {
            listed_covers(more_inside, other);
            let i = choose|i: int| 0 <= i < more_first.len() && more_first[i] == more_inside[other];
            assert(all[charges.len() + i] == more_first[i]);
        }
        listed_live(inside, nodes);
        assert forall|other: (usize, u32)| #[trigger] outside.dom().contains(other)
            implies nodes.contains_key(outside[other].0) by {
            listed_covers(more_outside, other);
            let i = choose|i: int| 0 <= i < more_second.len() && more_second[i] == more_outside[other];
            assert(all[charges.len() + more_first.len() + i] == more_second[i]);
        }
        listed_live(outside, nodes);
        let fewer = after.holdings();
        assert forall|i: int| 0 <= i < fewer.len() implies nodes.contains_key(#[trigger] fewer[i].0) by {
            if i < charges.len() {
                assert(fewer[i] == all[i]);
            } else if i < charges.len() + first.len() {
                assert(fewer[i] == first[i - charges.len()]);
            } else {
                assert(fewer[i] == second[i - charges.len() - first.len()]);
            }
        }
        before.budgets.tracks_alike(before.holdings(), after.holdings(), before.root);
    }

    /// A link both of whose ends are closed, taken out, with every other
    /// link and the rest of the core as they were, keeps what every call
    /// on the core keeps: its ends held nothing.
    #[cfg(verus_world)]
    pub(super) proof fn unlinked_kept(before: Core, after: Core, id: Id<Link>)
        requires before.kept(), after == (Core { links: after.links, ..before }),
            after.links.paired(),
            before.links.keyed_arena().resolve(id) is Some,
            before.links.rest_at(id) is Some,
            forall|side: Side| !(#[trigger] before.links.rest_at(id)->0.end_at(side)).open,
            after.links.keyed_arena().values() == before.links.keyed_arena().values().remove(
                (id.slot_index(), id.slot_generation())),
            forall|other: Id<Link>| other.slot_index() != id.slot_index() ==>
                after.links.keyed_arena().resolve(other) == before.links.keyed_arena().resolve(other)
                && after.links.rest_at(other) == before.links.rest_at(other),
        ensures after.kept(),
    {
        broadcast use fictionet_buf::indexed_specs::id_of_names;
        let key = (id.slot_index(), id.slot_generation());
        let gone = before.links.keyed_arena().resolve(id)->0;
        before.links.paired_valid();
        after.links.paired_valid();
        arena_fits(before.links.keyed_arena());
        arena_fits(after.links.keyed_arena());
        before.links.keyed_arena().values_slots();
        before.links.keyed_arena().values_resolve(id);
        // No link is left in the slot.
        assert forall|other: Id<Link>| after.links.keyed_arena().resolve(other) is Some
            implies other.slot_index() != id.slot_index() by {
            after.links.keyed_arena().values_resolve(other);
        }
        assert forall|other: Id<Link>| #[trigger] after.links.rest_at(other) is Some
            && after.links.keyed_arena().resolve(other) is Some
            implies link_kept(after.links.keyed_arena().resolve(other)->0, after.links.rest_at(other)->0) by {
            assert(before.links.rest_at(other) is Some);
        }
        assert forall|other: Id<Link>, side: Side| after.links.keyed_arena().resolve(other) is Some
            && (#[trigger] after.links.keyed_arena().resolve(other)->0.owner_at(side)) is Some
            implies after.procs.rest_at(after.links.keyed_arena().resolve(other)->0.owner_at(side).unwrap().0) is Some by {
            after.links.keyed_arena().values_resolve(other);
            assert(other.slot_index() != id.slot_index());
            assert(after.links.keyed_arena().resolve(other) == before.links.keyed_arena().resolve(other));
            assert(before.links.keyed_arena().resolve(other)->0.owner_at(side) is Some);
        }
        // Each side's holdings lose the link's, of nothing.
        assert forall|other: (usize, u32)| #[trigger] after.links.keyed_arena().values().contains_key(other)
            implies after.links.rest_at(id_of::<Link>(other)) == before.links.rest_at(id_of::<Link>(other)) by {
            before.links.keyed_arena().values_id(other);
            fictionet_buf::indexed_specs::id_of_names::<Link>(other, id);
            assert(id_of::<Link>(other).slot_index() != id.slot_index());
        }
        assert(id_of::<Link>(key) == id);
        assert(link_kept(gone, before.links.rest_at(id)->0));
        assert(queued_bytes(Seq::<Queued>::empty()) == 0);
        assert(before.links.rest_at(id)->0.end_at(Side::Inside).inbox@ =~= Seq::<Queued>::empty());
        assert(before.links.rest_at(id)->0.end_at(Side::Outside).inbox@ =~= Seq::<Queued>::empty());
        assert(end_holdings(before.links, Side::Inside) =~= end_holdings(after.links, Side::Inside)
            .insert(key, (gone.payer.identity(), 0nat)));
        assert(end_holdings(before.links, Side::Outside) =~= end_holdings(after.links, Side::Outside)
            .insert(key, (gone.payer.identity(), 0nat)));
        empty_link_gone_tracks(before, after, key, gone.payer.identity());
    }

    /// Whether `name` is one an attachment may have: 1 to 255 bytes, as
    /// `str::len` counts them.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn name_fits(name: &str) -> bool {
        name@.len() != 0 && name.spec_bytes().len() as usize <= 255
    }

    /// Why `core` refuses to attach `name`, if it does: a name that does not
    /// fit, a name taken, then a full arena of links or of attachments.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn attach_refused(core: Core, name: &str) -> Option<AttachError> {
        if !name_fits(name) {
            Some(AttachError::BadName)
        } else if !named(core.attachments, name@, None) {
            Some(AttachError::Taken)
        } else if !core.links.keyed_arena().has_room() {
            Some(AttachError::ArenaFull(WorldArena::Links))
        } else if !core.attachments.has_room() {
            Some(AttachError::ArenaFull(WorldArena::Attachments))
        } else {
            None
        }
    }

    /// The arena among the budget nodes', the links' and the attachments'
    /// that is full, if one is, for an attachment from outside the world:
    /// the attachments' does not count when it `replaces` a stale one.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn outside_full(core: Core, replaces: bool) -> Option<WorldArena> {
        if !core.budgets.can_add() {
            Some(WorldArena::BudgetNodes)
        } else if !core.links.keyed_arena().has_room() {
            Some(WorldArena::Links)
        } else if !replaces && !core.attachments.has_room() {
            Some(WorldArena::Attachments)
        } else {
            None
        }
    }

    /// The full arena that refuses an attachment from outside called
    /// `name`, if one does: a stale attachment of that name gives up its
    /// place in the attachments' arena.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn outside_refused(core: Core, name: &str) -> Option<WorldArena> {
        outside_full(core, !named(core.attachments, name@, None))
    }

    /// The link of a new attachment `id`, paid for by `payer`: its ends
    /// belong to no proc, and it has no limit.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn attachment_link(id: AttachId, payer: BudgetId) -> Link {
        Link { limit: None, owners: [None, None], payer, inbox: false, attachment: Some(id) }
    }

    /// What attaching `name` with `mtu`, paid for by `payer`, leaves of
    /// `before` in `after`: when nothing refuses it, a new attachment `id`
    /// of that name and MTU, whose new link is paid for by `payer`, holds
    /// nothing, and has ends that belong to no proc; and the rest of the
    /// core as it was. When something refuses it, the core as it was and
    /// the refusal.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn attach_done(
        before: Core, after: Core, name: &str, mtu: u16, payer: BudgetId, result: Result<AttachId, AttachError>,
    ) -> bool {
        match result {
            Err(error) => after == before && attach_refused(before, name) == Some(error),
            Ok(id) => {
                let attached = after.attachments.resolve(id.0)->0;
                &&& attach_refused(before, name) is None
                &&& after.attachments.resolve(id.0) is Some
                &&& attached.name@ == name@ && attached.mtu == mtu
                &&& attached.refused is None && attached.dropped == 0
                &&& after.attachments.values() == before.attachments.values().insert(
                    (id.0.slot_index(), id.0.slot_generation()), attached)
                &&& before.links.keyed_arena().resolve(attached.link) is None
                &&& after.links.keyed_arena().resolve(attached.link) == Some(attachment_link(id, payer))
                &&& after.links.rest_at(attached.link) is Some
                &&& after.links.rest_at(attached.link)->0.hold_nothing()
                &&& forall|other: Id<Link>| other.slot_index() != attached.link.slot_index() ==>
                    after.links.keyed_arena().resolve(other) == before.links.keyed_arena().resolve(other)
                    && after.links.rest_at(other) == before.links.rest_at(other)
                &&& after == (Core { links: after.links, attachments: after.attachments, ..before })
            },
        }
    }

    /// The two ends of `link`, its inside end first.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn ends_of(link: Id<Link>) -> (LinkEnd, LinkEnd) {
        (LinkEnd { link, side: Side::Inside }, LinkEnd { link, side: Side::Outside })
    }

    /// What a new link leaves of the core: the link `made` at an id that
    /// named nothing, with both ends holding nothing, and every other link
    /// and the rest of the core as they were.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn linked(before: Core, after: Core, link: Id<Link>, made: Link) -> bool {
        &&& after == (Core { links: after.links, ..before })
        &&& before.links.keyed_arena().resolve(link) is None
        &&& after.links.keyed_arena().resolve(link) == Some(made)
        &&& after.links.rest_at(link) is Some
        &&& after.links.rest_at(link)->0.hold_nothing()
        &&& forall|other: Id<Link>| other.slot_index() != link.slot_index() ==>
            after.links.keyed_arena().resolve(other) == before.links.keyed_arena().resolve(other)
            && after.links.rest_at(other) == before.links.rest_at(other)
    }

    /// A new link that holds nothing, belongs to no proc and is paid for
    /// by a live node keeps what every call on the core keeps.
    #[cfg(verus_world)]
    pub(super) proof fn linked_kept(before: Core, after: Core, link: Id<Link>, made: Link)
        requires before.kept(),
            before.budgets.node_map().contains_key(made.payer.identity()),
            made.owner_at(Side::Inside) is None, made.owner_at(Side::Outside) is None,
            linked(before, after, link, made),
            after.links.paired(),
            forall|other: Id<Link>| before.links.keyed_arena().resolve(other) is Some ==>
                other.slot_index() != link.slot_index(),
            after.links.keyed_arena().values() == before.links.keyed_arena().values().insert(
                (link.slot_index(), link.slot_generation()), made),
        ensures after.kept(),
    {
        broadcast use fictionet_buf::indexed_specs::id_of_names;
        let key = (link.slot_index(), link.slot_generation());
        let payer = made.payer;
        // Every link keeps its counts: the new one holds nothing.
        assert forall|other: Id<Link>| #[trigger] after.links.rest_at(other) is Some
            && after.links.keyed_arena().resolve(other) is Some
            implies link_kept(after.links.keyed_arena().resolve(other)->0, after.links.rest_at(other)->0) by {
            if other.slot_index() == link.slot_index() {
                after.links.keyed_arena().resolve_slot(other);
                after.links.keyed_arena().resolve_slot(link);
                assert(other.slot_generation() == link.slot_generation());
                assert(id_of::<Link>((other.slot_index(), other.slot_generation())) == other);
                assert(id_of::<Link>((link.slot_index(), link.slot_generation())) == link);
                assert(queued_bytes(Seq::<Queued>::empty()) == 0);
            } else {
                assert(before.links.rest_at(other) is Some);
            }
        }
        // The new link's ends belong to no proc, and the others' owners
        // are as they were.
        assert forall|other: Id<Link>, side: Side| after.links.keyed_arena().resolve(other) is Some
            && (#[trigger] after.links.keyed_arena().resolve(other)->0.owner_at(side)) is Some
            implies after.procs.rest_at(after.links.keyed_arena().resolve(other)->0.owner_at(side).unwrap().0) is Some by {
            if other.slot_index() == link.slot_index() {
                after.links.keyed_arena().resolve_slot(other);
                after.links.keyed_arena().resolve_slot(link);
                assert(other.slot_generation() == link.slot_generation());
                assert(id_of::<Link>((other.slot_index(), other.slot_generation())) == other);
                assert(id_of::<Link>((link.slot_index(), link.slot_generation())) == link);
                assert(after.links.keyed_arena().resolve(other) == Some(made));
            } else {
                assert(after.links.rest_at(other) == before.links.rest_at(other));
                assert(after.links.keyed_arena().resolve(other) == before.links.keyed_arena().resolve(other));
                assert(before.links.keyed_arena().resolve(other)->0.owner_at(side) is Some);
            }
        }
        // Each side's holdings gain the new link's, of nothing.
        before.links.paired_valid();
        after.links.paired_valid();
        arena_fits(before.links.keyed_arena());
        before.links.keyed_arena().values_slots();
        after.links.keyed_arena().values_slots();
        assert forall|other: (usize, u32)| #[trigger] before.links.keyed_arena().values().contains_key(other)
            implies other.0 != link.slot_index() by {
            before.links.keyed_arena().values_id(other);
            let found = choose|found: Id<Link>| found.slot_index() == other.0
                && found.slot_generation() == other.1
                && before.links.keyed_arena().resolve(found) == Some(before.links.keyed_arena().values()[other]);
            assert(before.links.keyed_arena().resolve(found) is Some);
        }
        assert forall|other: (usize, u32)| #[trigger] before.links.keyed_arena().values().contains_key(other)
            implies after.links.rest_at(id_of::<Link>(other)) == before.links.rest_at(id_of::<Link>(other)) by {
            assert(other.0 <= u32::MAX);
            fictionet_buf::indexed_specs::id_of_names::<Link>(other, link);
            assert(id_of::<Link>(other).slot_index() != link.slot_index());
        }
        assert(id_of::<Link>(key) == link);
        assert(!before.links.keyed_arena().values().contains_key(key));
        assert(end_holdings(after.links, Side::Inside) =~= end_holdings(before.links, Side::Inside)
            .insert(key, (payer.identity(), 0nat)));
        assert(end_holdings(after.links, Side::Outside) =~= end_holdings(before.links, Side::Outside)
            .insert(key, (payer.identity(), 0nat)));
        empty_link_tracks(before, after, key, payer.identity());
    }

    /// A link put back with the limit and the paying node it had, each of
    /// whose ends belongs to the proc it belonged to, to another live
    /// proc, or to none, with every queue and the rest of the core as they
    /// were, keeps what every call on the core keeps.
    #[cfg(verus_world)]
    pub(super) proof fn relinked_kept(before: Core, after: Core, id: Id<Link>)
        requires before.kept(), after == (Core { links: after.links, ..before }),
            after.links.paired(),
            before.links.keyed_arena().resolve(id) is Some,
            ({
                let (was, now) = (before.links.keyed_arena().resolve(id)->0,
                    after.links.keyed_arena().resolve(id));
                &&& now is Some
                &&& now->0.limit == was.limit
                &&& now->0.payer == was.payer
                &&& forall|side: Side| (#[trigger] now->0.owner_at(side)) == was.owner_at(side)
                    || now->0.owner_at(side) is None
                    || before.procs.rest_at(now->0.owner_at(side).unwrap().0) is Some
                &&& after.links.keyed_arena().values() == before.links.keyed_arena().values().insert(
                    (id.slot_index(), id.slot_generation()), now->0)
            }),
            forall|other: Id<Link>| other.slot_index() != id.slot_index() ==>
                after.links.keyed_arena().resolve(other) == before.links.keyed_arena().resolve(other),
            forall|other: Id<Link>| after.links.rest_at(other) == before.links.rest_at(other),
        ensures after.kept(),
    {
        broadcast use fictionet_buf::indexed_specs::id_of_names;
        let end = LinkEnd { link: id, side: Side::Inside };
        let key = (end.link.slot_index(), end.link.slot_generation());
        let was = before.links.keyed_arena().resolve(end.link)->0;
        let now = after.links.keyed_arena().resolve(end.link)->0;
        before.links.both_parts(end.link);
        assert(before.links.rest_at(end.link) is Some);
        // Every link keeps its counts: the limit and the queues are as
        // they were.
        assert forall|other: Id<Link>| #[trigger] after.links.rest_at(other) is Some
            && after.links.keyed_arena().resolve(other) is Some
            implies link_kept(after.links.keyed_arena().resolve(other)->0, after.links.rest_at(other)->0) by {
            assert(before.links.rest_at(other) is Some);
            if other.slot_index() == end.link.slot_index() {
                same_slot(after.links.keyed_arena(), other, end.link);
                assert(link_kept(was, before.links.rest_at(end.link)->0));
            }
        }
        // The end's new owner is live, and the other owners are as they
        // were.
        assert forall|other: Id<Link>, side: Side| after.links.keyed_arena().resolve(other) is Some
            && (#[trigger] after.links.keyed_arena().resolve(other)->0.owner_at(side)) is Some
            implies after.procs.rest_at(after.links.keyed_arena().resolve(other)->0.owner_at(side).unwrap().0) is Some by {
            if other.slot_index() == end.link.slot_index() {
                same_slot(after.links.keyed_arena(), other, end.link);
                if now.owner_at(side) == was.owner_at(side) {
                    assert(before.links.keyed_arena().resolve(end.link)->0.owner_at(side) is Some);
                }
            } else {
                assert(before.links.keyed_arena().resolve(other)->0.owner_at(side) is Some);
            }
        }
        // Each end counts what it counted against the node that paid.
        before.links.paired_valid();
        arena_fits(before.links.keyed_arena());
        before.links.keyed_arena().values_resolve(end.link);
        assert(id_of::<Link>(key) == end.link);
        assert(end_holdings(after.links, Side::Inside) =~= end_holdings(before.links, Side::Inside));
        assert(end_holdings(after.links, Side::Outside) =~= end_holdings(before.links, Side::Outside));
        assert(after.holdings() == before.holdings());
    }

    /// A new attachment, with a name no other has, and its new link, which
    /// holds nothing and is paid for by a live node, keep what every call
    /// on the core keeps.
    #[cfg(verus_world)]
    pub(super) proof fn attach_kept(
        before: Core, after: Core, name: &str, mtu: u16, payer: BudgetId, id: AttachId,
    )
        requires before.kept(),
            before.budgets.node_map().contains_key(payer.identity()),
            attach_done(before, after, name, mtu, payer, Ok(id)),
            after.links.paired(), after.attachments.valid(),
            ({
                let link = after.attachments.resolve(id.0)->0.link;
                &&& forall|other: Id<Link>| before.links.keyed_arena().resolve(other) is Some ==>
                    other.slot_index() != link.slot_index()
                &&& after.links.keyed_arena().values() == before.links.keyed_arena().values().insert(
                    (link.slot_index(), link.slot_generation()), attachment_link(id, payer))
            }),
        ensures after.kept(),
    {
        let link = after.attachments.resolve(id.0)->0.link;
        arena_fits(before.attachments);
        before.attachments.values_resolve(id.0);
        names_kept(before.attachments, after.attachments,
            (id.0.slot_index(), id.0.slot_generation()), after.attachments.resolve(id.0)->0);
        let between = Core { attachments: before.attachments, ..after };
        linked_kept(before, between, link, attachment_link(id, payer));
        assert(after.holdings() == between.holdings());
    }

    /// A new core keeps what every call on the core keeps: its procs, ready
    /// queue, links and attachments are empty, its budget tree is its root
    /// alone with nothing held, and its asks and posts are new.
    #[cfg(verus_world)]
    pub(super) proof fn new_kept(made: Core)
        requires made.procs.paired(), made.procs.rest_arena().slot_view().len() == 0,
            made.links.paired(), made.links.keyed_arena().slot_view().len() == 0,
            made.links.rest_arena().slot_view().len() == 0,
            made.ready@ == Seq::<ProcId>::empty(),
            made.asks.arena().valid(), made.asks.indexed(), made.posts.indexed(),
            made.budgets.charges_kept(), made.budgets.waits_kept(),
            made.budgets.charge_holdings() == Map::<(usize, u32), ((usize, u32), nat)>::empty(),
            made.budgets.tracks(Seq::empty(), made.root),
            made.attachments.valid(), made.attachments.slot_view().len() == 0,
        ensures made.kept(),
    {
        made.attachments.values_slots();
        assert(made.attachments.values() =~= Map::<(usize, u32), Attached>::empty());
        assert forall|id: ProcId| #[trigger] made.procs.rest_at(id.0) is None by {
            made.procs.rest_arena().resolve_slot(id_of::<ProcRest>((id.0.slot_index(), id.0.slot_generation())));
        }
        assert forall|id: Id<Link>| #[trigger] made.links.rest_at(id) is None by {
            made.links.rest_arena().resolve_slot(id_of::<Ends>((id.slot_index(), id.slot_generation())));
        }
        assert forall|id: Id<ProcKeyed>| #[trigger] made.procs.rest_at(id) is None by {
            made.procs.rest_arena().resolve_slot(id_of::<ProcRest>((id.slot_index(), id.slot_generation())));
        }
        assert forall|id: Id<Link>| #[trigger] made.links.keyed_arena().resolve(id) is None by {
            made.links.keyed_arena().resolve_slot(id);
        }
        made.links.paired_valid();
        made.links.keyed_arena().values_slots();
        let empty = Map::<(usize, u32), ((usize, u32), nat)>::empty();
        assert(end_holdings(made.links, Side::Inside) =~= empty);
        assert(end_holdings(made.links, Side::Outside) =~= empty);
        nothing_listed::<(usize, u32)>();
        assert(made.holdings() =~= Seq::<((usize, u32), nat)>::empty());
    }

    #[cfg(verus_world)]
    impl Core {
        /// What every call on the core keeps: the procs' and links' paired
        /// arenas, the asks' arena and the posts table each keep their
        /// own invariant, and each link end's count is what its queued
        /// packets counted, within the link's limit. The budget tree's
        /// held charges keep their arena's invariant, and its counts are
        /// exactly the holdings: each held charge, and each link end's
        /// count against its link's paying node. The attachments' arena
        /// keeps its invariant, and no two attachments have the same name.
        pub open(in crate::world) spec fn kept(&self) -> bool {
            &&& self.procs.paired()
            &&& self.links.paired()
            &&& self.attachments.valid()
            &&& names_unique(self.attachments)
            &&& self.asks.arena().valid()
            &&& self.asks.indexed()
            &&& self.posts.indexed()
            &&& queued_kept(self.procs, self.ready@)
            &&& links_kept(self.links)
            &&& self.budgets.charges_kept()
            &&& self.budgets.waits_kept()
            &&& self.budgets.tracks(self.holdings(), self.root)
            &&& budgeted(self.procs, self.budgets)
            &&& owned(self.links, self.procs)
        }

        /// What a charge made or given back leaves of the core, apart from
        /// the budget tree: the procs as they were but for which are
        /// queued, and the links, attachments, asks and posts as they were.
        pub open(in crate::world) spec fn paid(&self, after: Core) -> bool {
            &&& after == (Core {
                arming: after.arming, procs: after.procs, ready: after.ready, budgets: after.budgets, ..*self })
            &&& readied(self.procs, after.procs)
        }

        /// A call for room after a charge made or given back leaves what
        /// the charge left, and the tree holds what it held.
        pub(super) proof fn paid_roomed(&self, between: Core, after: Core, charge: super::super::Charge)
            requires self.paid(between), between.roomed(after),
            ensures self.paid(after), after.budgets.holds(charge) == between.budgets.holds(charge),
        {
            between.budgets.rewatched_holds(after.budgets);
            assert forall|id: Id<ProcKeyed>| #[trigger] after.procs.rest_at(id) is Some implies
                after.procs.rest_at(id)->0
                    == (ProcRest { queued: after.procs.rest_at(id)->0.queued, ..self.procs.rest_at(id)->0 }) by {
                assert(between.procs.rest_at(id) is Some);
            }
        }

        /// A new charge of a live proc's, counted against its node and
        /// every node above it and held by the tree, keeps what every call
        /// on the core keeps.
        pub(super) proof fn charge_kept(&self, after: Core, charge: super::super::Charge)
            requires self.kept(), after == (Core { budgets: after.budgets, ..*self }),
                self.budgets.charged(after.budgets, charge.node_of(), charge.bytes_of()),
                after.budgets.valid_tree(), after.budgets.charges_kept(),
                self.budgets.held_added(after.budgets, charge),
                self.budgets.node_map().contains_key(charge.node_of().identity()),
            ensures after.kept(), self.paid(after),
        {
            let rest = listed(end_holdings(self.links, Side::Inside)) + listed(end_holdings(self.links, Side::Outside));
            assert(self.holdings() =~= listed(self.budgets.charge_holdings()) + rest);
            super::super::budget::Budgets::charge_held_tracks(self.budgets, after.budgets, charge, rest, self.root);
            assert(after.holdings() =~= listed(after.budgets.charge_holdings()) + rest);
        }

        /// A charge the tree was made to let go of can be given back.
        pub(super) proof fn let_go_ready(&self, after: Core, charge: super::super::Charge)
            requires self.kept(), after == (Core { budgets: after.budgets, ..*self }),
                self.budgets.lookup(charge.node_of()) is None || self.budgets.holds(charge),
                self.budgets.holds(charge) ==> self.budgets.held_removed(after.budgets, charge),
                !self.budgets.holds(charge) ==> after.budgets == self.budgets,
            ensures after.budgets.valid_tree(), after.budgets.charge_returnable(charge),
        {
            let rest = listed(end_holdings(self.links, Side::Inside)) + listed(end_holdings(self.links, Side::Outside));
            assert(self.holdings() =~= listed(self.budgets.charge_holdings()) + rest);
            self.budgets.let_go_returnable(after.budgets, charge, rest, self.root);
        }

        /// A charge given back, after the tree let go of it, keeps what
        /// every call on the core keeps, and the tree holds it no more.
        pub(super) proof fn release_kept(
            &self, between: Core, after: Core, charge: super::super::Charge, freed: bool,
        )
            requires self.kept(), between == (Core { budgets: between.budgets, ..*self }),
                after == (Core { budgets: after.budgets, ..*self }),
                self.budgets.lookup(charge.node_of()) is None || self.budgets.holds(charge),
                self.budgets.holds(charge) ==> self.budgets.held_removed(between.budgets, charge),
                !self.budgets.holds(charge) ==> between.budgets == self.budgets,
                between.budgets.charges_kept(), !between.budgets.holds(charge),
                between.budgets.returned_charge(after.budgets, charge, freed),
                between.budgets.nodes_only(after.budgets), after.budgets.valid_tree(),
            ensures after.kept(), !after.budgets.holds(charge), self.paid(after),
        {
            let rest = listed(end_holdings(self.links, Side::Inside)) + listed(end_holdings(self.links, Side::Outside));
            assert(self.holdings() =~= listed(self.budgets.charge_holdings()) + rest);
            super::super::budget::Budgets::release_held_tracks(
                self.budgets, between.budgets, after.budgets, charge, freed, rest, self.root);
            assert(after.holdings() =~= listed(after.budgets.charge_holdings()) + rest);
        }

        /// What a call that makes, renews or ends waits for room leaves of
        /// the core: the procs as they were but for which are queued, the
        /// budget tree as a call on its waits leaves it, and the rest as
        /// it was. Such a call takes and gives back no byte.
        pub open(in crate::world) spec fn roomed(&self, after: Core) -> bool {
            &&& after == (Core {
                arming: after.arming, procs: after.procs, ready: after.ready, budgets: after.budgets, ..*self })
            &&& readied(self.procs, after.procs)
            &&& self.budgets.rewatched(after.budgets)
        }

        /// The core as it is, is the core as such a call leaves it.
        pub(super) proof fn roomed_same(&self)
            ensures self.roomed(*self),
        {
            self.budgets.rewatched_same();
        }

        /// Such a call after another leaves what one leaves.
        pub(super) proof fn roomed_on(&self, between: Core, after: Core)
            requires self.roomed(between), between.roomed(after),
            ensures self.roomed(after),
        {
            self.budgets.rewatched_on(between.budgets, after.budgets);
            assert forall|id: Id<ProcKeyed>| #[trigger] after.procs.rest_at(id) is Some implies
                after.procs.rest_at(id)->0
                    == (ProcRest { queued: after.procs.rest_at(id)->0.queued, ..self.procs.rest_at(id)->0 }) by {
                assert(between.procs.rest_at(id) is Some);
            }
        }

        /// A call on the budget tree's waits alone keeps what every call
        /// on the core keeps, and leaves the core as a call for room does.
        pub(super) proof fn rewaited(&self, after: Core)
            requires self.kept(), after == (Core { budgets: after.budgets, ..*self }),
                self.budgets.rewatched(after.budgets), after.budgets.kept(),
            ensures after.kept(), self.roomed(after),
        {
            after.budgets.kept_parts();
            self.budgets.rewatched_holds(after.budgets);
            self.budgets.rewatched_tracks(after.budgets, self.holdings(), self.root);
            assert(after.holdings() == self.holdings());
        }

        /// Folding one held charge into another on its node keeps what
        /// every call on the core keeps.
        pub(super) proof fn absorb_kept(
            &self, after: Core, into: super::super::Charge, from: super::super::Charge, grown: super::super::Charge,
        )
            requires self.kept(), after == (Core { budgets: after.budgets, ..*self }),
                self.budgets.absorbed(after.budgets, into, from, grown), after.budgets.charges_kept(),
            ensures after.kept(),
        {
            let rest = listed(end_holdings(self.links, Side::Inside)) + listed(end_holdings(self.links, Side::Outside));
            assert(self.holdings() =~= listed(self.budgets.charge_holdings()) + rest);
            super::super::budget::Budgets::absorb_tracks(self.budgets, after.budgets, into, from, grown, rest, self.root);
            after.budgets.charges_alone(self.budgets);
            assert(after.holdings() =~= listed(after.budgets.charge_holdings()) + rest);
        }

        /// Readying a proc leaves the core as a call for room does.
        pub(super) proof fn readied_roomed(&self, after: Core)
            requires after == (Core { procs: after.procs, ready: after.ready, ..*self }),
                readied(self.procs, after.procs),
            ensures self.roomed(after),
        {
            self.budgets.rewatched_same();
        }

        /// What forgetting a proc's waits leaves of the core: the budget
        /// tree, the attachments, the clock and the arming count as they
        /// were, each link as it was, with the same procs, each charging
        /// the node it charged. What changes is what the procs wait for,
        /// and which are queued.
        pub open(super) spec fn unwaited(&self, after: Core) -> bool {
            &&& after == (Core {
                procs: after.procs, ready: after.ready, links: after.links, asks: after.asks,
                posts: after.posts, ..*self })
            &&& after.links.keyed_arena() == self.links.keyed_arena()
            &&& forall|id: Id<ProcKeyed>| (#[trigger] after.procs.rest_at(id) is Some) == (self.procs.rest_at(id) is Some)
            &&& forall|id: Id<ProcKeyed>| #[trigger] after.procs.rest_at(id) is Some ==>
                after.procs.rest_at(id)->0.budget == self.procs.rest_at(id)->0.budget
        }

        /// Forgetting more waits after some leaves what forgetting leaves.
        pub(super) proof fn unwaited_on(&self, between: Core, after: Core)
            requires self.unwaited(between), between.unwaited(after),
            ensures self.unwaited(after),
        {
            assert forall|id: Id<ProcKeyed>| #[trigger] after.procs.rest_at(id) is Some implies
                after.procs.rest_at(id)->0.budget == self.procs.rest_at(id)->0.budget by {
                assert(between.procs.rest_at(id) is Some);
            }
        }

        /// Readying procs after forgetting waits leaves what forgetting
        /// leaves.
        pub(super) proof fn unwaited_roomed(&self, between: Core, after: Core)
            requires self.unwaited(between), between.roomed(after),
                after.budgets == between.budgets, after.arming == between.arming,
            ensures self.unwaited(after),
        {
            assert forall|id: Id<ProcKeyed>| #[trigger] after.procs.rest_at(id) is Some implies
                after.procs.rest_at(id)->0.budget == self.procs.rest_at(id)->0.budget by {
                assert(between.procs.rest_at(id) is Some);
            }
        }

        /// What handing `end` over to `to` leaves of the core: its link,
        /// if it is there, as it was but for that end's owner, which is
        /// `to`; every queue and count as it was; and the rest as a call
        /// for room leaves it, since the last owner's wait for room to
        /// send from the end is over.
        pub open(in crate::world) spec fn handed(&self, after: Core, end: LinkEnd, to: Option<ProcId>) -> bool {
            let (was, now) = (self.links.keyed_arena().resolve(end.link), after.links.keyed_arena().resolve(end.link));
            &&& after == (Core {
                arming: after.arming, procs: after.procs, ready: after.ready, budgets: after.budgets,
                links: after.links, ..*self })
            &&& readied(self.procs, after.procs)
            &&& self.budgets.rewatched(after.budgets)
            &&& forall|other: Id<Link>| other.slot_index() != end.link.slot_index() ==>
                #[trigger] after.links.keyed_arena().resolve(other) == self.links.keyed_arena().resolve(other)
            &&& queues_same(self.links, after.links, end.link)
            &&& match was {
                Some(link) => now == Some(Link { owners: now->0.owners, ..link })
                    && now->0.owner_at(end.side) == to
                    && forall|side: Side| side != end.side ==> #[trigger] now->0.owner_at(side) == link.owner_at(side),
                None => now is None,
            }
        }

        /// One end of one link counts what it counted but for `bytes`, with
        /// the links themselves, every other link's ends and the other
        /// end's queue as they were.
        pub open(in crate::world) spec fn recounted(&self, after: Core, at: LinkEnd, bytes: usize, fewer: bool) -> bool {
            let (was, now) = (self.links.rest_at(at.link), after.links.rest_at(at.link));
            &&& after == (Core { links: after.links, budgets: after.budgets, ..*self })
            &&& after.links.paired()
            &&& after.links.keyed_arena() == self.links.keyed_arena()
            &&& forall|other: Id<Link>| other != at.link ==>
                #[trigger] after.links.rest_at(other) == self.links.rest_at(other)
            &&& self.links.keyed_arena().resolve(at.link) is Some
            &&& was is Some
            &&& now is Some
            &&& forall|side: Side| side != at.side ==>
                same_queue(#[trigger] was->0.end_at(side), now->0.end_at(side))
            &&& end_kept(self.links.keyed_arena().resolve(at.link)->0, now->0.end_at(at.side))
            &&& if fewer {
                now->0.end_at(at.side).held + bytes == was->0.end_at(at.side).held
            } else {
                now->0.end_at(at.side).held == was->0.end_at(at.side).held + bytes
            }
            &&& self.budgets.nodes_only(after.budgets)
            &&& after.budgets.valid_tree()
        }

        /// Whether `bytes` more fit at `at` under its link's limit: the
        /// link has none, or is gone, or the end's count with them is
        /// within it.
        pub open(in crate::world) spec fn fits_limit(&self, at: LinkEnd, bytes: usize) -> bool {
            match (self.links.keyed_arena().resolve(at.link), self.links.rest_at(at.link)) {
                (Some(link), Some(ends)) => match link.limit {
                    Some(limit) => ends.end_at(at.side).held + bytes <= limit,
                    None => true,
                },
                _ => true,
            }
        }

        /// What a take at `at` leaves: the links themselves as they were,
        /// and either the front packet taken, with the packets behind it
        /// still queued in their order and the end counting what it
        /// counted less what that packet counted, or no packet and both
        /// of the link's queues as they were.
        pub open(in crate::world) spec fn took(&self, after: Core, at: LinkEnd, taken: super::Taken) -> bool {
            let (was, now) = (self.links.rest_at(at.link), after.links.rest_at(at.link));
            &&& after.links.keyed_arena() == self.links.keyed_arena()
            &&& match taken {
                super::Taken::Packet(packet) => {
                    let queue = was->0.end_at(at.side).inbox@;
                    &&& was is Some
                    &&& now is Some
                    &&& queue.len() > 0
                    &&& packet == queue[0].packet
                    &&& now->0.end_at(at.side).inbox@ == queue.subrange(1, queue.len() as int)
                    &&& now->0.end_at(at.side).held + queue[0].counted == was->0.end_at(at.side).held
                },
                _ => (now is Some) == (was is Some) && (now is Some ==> forall|side: Side|
                    same_queue(#[trigger] was->0.end_at(side), now->0.end_at(side))),
            }
        }

        /// What queueing `packet` for `to` with the count `counted` leaves.
        /// If `to`'s link is there, the end is open and the paying node
        /// took the count, the packet is at the back of `to`'s queue behind
        /// the packets that were there, in their order, the end counts
        /// `counted` more, and every other queue is as it was. If not,
        /// nothing is queued or counted, no proc is readied, and the
        /// packet is handed back when the node refused the count.
        pub open(in crate::world) spec fn queue_left(
            &self, after: Core, to: LinkEnd, packet: crate::Packet, counted: usize, result: Result<(), crate::Packet>,
        ) -> bool {
            let (was, now) = (self.links.rest_at(to.link), after.links.rest_at(to.link));
            let lands = self.links.keyed_arena().resolve(to.link) is Some && was is Some
                && was->0.end_at(to.side).open && result is Ok;
            &&& after == (Core {
                links: after.links, budgets: after.budgets, procs: after.procs, ready: after.ready, ..*self })
            &&& after.links.keyed_arena() == self.links.keyed_arena()
            &&& readied(self.procs, after.procs)
            &&& result is Err ==> result->Err_0 == packet
            &&& if lands {
                &&& now is Some
                &&& now->0.end_at(to.side).inbox@ == was->0.end_at(to.side).inbox@.push(Queued { packet, counted })
                &&& now->0.end_at(to.side).held == was->0.end_at(to.side).held + counted
                &&& forall|side: Side| side != to.side ==>
                    same_queue(#[trigger] was->0.end_at(side), now->0.end_at(side))
                &&& forall|other: Id<Link>| other != to.link ==>
                    #[trigger] after.links.rest_at(other) == self.links.rest_at(other)
            } else {
                &&& after.budgets == self.budgets
                &&& after.procs == self.procs
                &&& after.ready == self.ready
                &&& queues_same(self.links, after.links, to.link)
            }
        }

        /// What a packet sent from `from` leaves. Refused, it is handed
        /// back with every queue and count as it was: for the link's
        /// limit, with nothing changed at all. Taken, it is dropped with
        /// nothing changed, or it is at the back of the other end's queue
        /// behind the packets that were there, in their order, with every
        /// other queue as it was.
        pub open(in crate::world) spec fn put_left(
            &self, after: Core, from: LinkEnd, packet: crate::Packet, result: Result<(), super::Refused>,
        ) -> bool {
            let to = LinkEnd {
                link: from.link,
                side: match from.side { Side::Inside => Side::Outside, Side::Outside => Side::Inside },
            };
            let (was, now) = (self.links.rest_at(to.link), after.links.rest_at(to.link));
            match result {
                Err(super::Refused::Link { packet: back, need }) => back == packet && after == *self,
                Err(super::Refused::Room { packet: back, need, want, through }) => {
                    &&& back == packet
                    &&& after == (Core { links: after.links, ..*self })
                    &&& after.links.keyed_arena() == self.links.keyed_arena()
                    &&& queues_same(self.links, after.links, to.link)
                },
                Ok(()) => after == *self || {
                    &&& was is Some
                    &&& now is Some
                    &&& after.links.keyed_arena() == self.links.keyed_arena()
                    &&& now->0.end_at(to.side).inbox@ == was->0.end_at(to.side).inbox@.push(
                        now->0.end_at(to.side).inbox@.last())
                    &&& now->0.end_at(to.side).inbox@.last().packet == packet
                    &&& forall|side: Side| side != to.side ==>
                        same_queue(#[trigger] was->0.end_at(side), now->0.end_at(side))
                    &&& forall|other: Id<Link>| other != to.link ==>
                        #[trigger] after.links.rest_at(other) == self.links.rest_at(other)
                },
            }
        }

        /// The place a link's holdings are kept under in each side's map.
        pub open(in crate::world) spec fn link_place(at: LinkEnd) -> (usize, u32) {
            (at.link.slot_index(), at.link.slot_generation())
        }

        /// A live link's end has its holding in its side's map: its count,
        /// against the link's paying node.
        pub(super) proof fn end_held(&self, at: LinkEnd)
            requires self.links.paired(), self.links.keyed_arena().resolve(at.link) is Some,
            ensures self.links.rest_at(at.link) is Some,
                end_holdings(self.links, at.side).dom().contains(Self::link_place(at)),
                end_holdings(self.links, at.side)[Self::link_place(at)] == (
                    self.links.keyed_arena().resolve(at.link)->0.payer.identity(),
                    self.links.rest_at(at.link)->0.end_at(at.side).held as nat),
        {
            self.links.both_parts(at.link);
            self.links.paired_valid();
            self.links.keyed_arena().values_facts(at.link);
            broadcast use fictionet_buf::indexed_specs::id_of_names;
            assert(id_of::<Link>(Self::link_place(at)) == at.link);
        }

        /// Part of what a live link's end counts can be given back to the
        /// link's paying node.
        pub(super) proof fn end_refundable(&self, at: LinkEnd, bytes: usize)
            requires self.kept(), self.links.keyed_arena().resolve(at.link) is Some,
                self.links.rest_at(at.link) is Some,
                bytes <= self.links.rest_at(at.link)->0.end_at(at.side).held,
            ensures self.budgets.valid_tree(),
                self.budgets.refundable(self.links.keyed_arena().resolve(at.link)->0.payer, bytes),
        {
            let charges = listed(self.budgets.charge_holdings());
            let (inside, outside) = (end_holdings(self.links, Side::Inside), end_holdings(self.links, Side::Outside));
            let payer = self.links.keyed_arena().resolve(at.link)->0.payer;
            self.end_held(at);
            self.budgets.tracks_kept(self.holdings(), self.root);
            self.budgets.kept_parts();
            match at.side {
                Side::Inside => {
                    self.budgets.held_refundable(
                        charges, inside, listed(outside), self.root, Self::link_place(at), payer, bytes);
                }
                Side::Outside => {
                    assert(self.holdings() =~= charges + listed(inside) + listed(outside) + Seq::empty());
                    self.budgets.held_refundable(
                        charges + listed(inside), outside, Seq::empty(), self.root, Self::link_place(at), payer, bytes);
                }
            }
        }

        /// The node that pays for a live link is there.
        pub(super) proof fn payer_live(&self, at: LinkEnd)
            requires self.kept(), self.links.keyed_arena().resolve(at.link) is Some,
            ensures self.budgets.node_map().contains_key(
                self.links.keyed_arena().resolve(at.link)->0.payer.identity()),
        {
            let charges = listed(self.budgets.charge_holdings());
            let (inside, outside) = (end_holdings(self.links, Side::Inside), end_holdings(self.links, Side::Outside));
            let at = LinkEnd { link: at.link, side: Side::Inside };
            self.end_held(at);
            self.budgets.tracks_live(self.holdings(), self.root);
            recounted_live(self.budgets.node_map(), charges, inside, inside, listed(outside));
        }

        /// Bytes counted at a live link's paying node fit beside what an
        /// end of the link counts already.
        pub(super) proof fn end_countable(&self, counted: super::super::budget::Budgets, at: LinkEnd, bytes: usize)
            requires self.kept(), self.links.keyed_arena().resolve(at.link) is Some,
                self.links.rest_at(at.link) is Some,
                self.budgets.charged(counted, self.links.keyed_arena().resolve(at.link)->0.payer, bytes),
            ensures self.links.rest_at(at.link)->0.end_at(at.side).held + bytes <= usize::MAX,
        {
            let payer = self.links.keyed_arena().resolve(at.link)->0.payer;
            let held = self.links.rest_at(at.link)->0.end_at(at.side).held;
            self.end_refundable(at, held);
            self.payer_live(at);
            super::super::budget::Budgets::counted_fits(self.budgets, counted, payer, held, bytes);
        }

        /// One side's map of holdings after one end is counted again: as
        /// it was but at the link's place, on the end's side, and as it
        /// was on the other.
        pub(super) proof fn recounted_holdings(&self, after: Core, at: LinkEnd, bytes: usize, fewer: bool, side: Side)
            requires self.links.paired(), self.recounted(after, at, bytes, fewer),
            ensures end_holdings(after.links, side).dom() == end_holdings(self.links, side).dom(),
                forall|other: (usize, u32)| #[trigger] end_holdings(self.links, side).dom().contains(other)
                    && (other != Self::link_place(at) || side != at.side) ==>
                    end_holdings(after.links, side)[other] == end_holdings(self.links, side)[other],
        {
            let (was, now) = (end_holdings(self.links, side), end_holdings(after.links, side));
            self.links.paired_valid();
            arena_fits(self.links.keyed_arena());
            broadcast use fictionet_buf::indexed_specs::id_of_names;
            assert forall|other: (usize, u32)| was.dom().contains(other) == now.dom().contains(other) by {
                if id_of::<Link>(other) != at.link {
                    assert(after.links.rest_at(id_of::<Link>(other)) == self.links.rest_at(id_of::<Link>(other)));
                }
            }
            assert(was.dom() =~= now.dom());
            assert forall|other: (usize, u32)| #[trigger] was.dom().contains(other)
                && (other != Self::link_place(at) || side != at.side) implies now[other] == was[other] by {
                if id_of::<Link>(other) != at.link {
                    assert(after.links.rest_at(id_of::<Link>(other)) == self.links.rest_at(id_of::<Link>(other)));
                } else {
                    self.links.keyed_arena().values_id(other);
                    assert(other == Self::link_place(at));
                    assert(same_queue(
                        self.links.rest_at(at.link)->0.end_at(side), after.links.rest_at(at.link)->0.end_at(side)));
                }
            }
        }

        /// An end that counts `bytes` fewer or more, with those bytes given
        /// back to its link's paying node or counted there, keeps what
        /// every call on the core keeps.
        pub(super) proof fn recounted_kept(&self, after: Core, at: LinkEnd, bytes: usize, fewer: bool)
            requires self.kept(), self.recounted(after, at, bytes, fewer),
                fewer ==> self.budgets.released(
                    after.budgets, self.links.keyed_arena().resolve(at.link)->0.payer, bytes),
                !fewer ==> self.budgets.charged(
                    after.budgets, self.links.keyed_arena().resolve(at.link)->0.payer, bytes),
            ensures after.kept(),
        {
            let payer = self.links.keyed_arena().resolve(at.link)->0.payer;
            let place = Self::link_place(at);
            let charges = listed(self.budgets.charge_holdings());
            let (inside, outside) = (end_holdings(self.links, Side::Inside), end_holdings(self.links, Side::Outside));
            let (inside_now, outside_now) =
                (end_holdings(after.links, Side::Inside), end_holdings(after.links, Side::Outside));
            self.budgets.nodes_only_frame(after.budgets);
            self.end_held(at);
            after.end_held(at);
            self.recounted_holdings(after, at, bytes, fewer, Side::Inside);
            self.recounted_holdings(after, at, bytes, fewer, Side::Outside);
            self.budgets.tracks_live(self.holdings(), self.root);
            match at.side {
                Side::Inside => {
                    assert(outside_now =~= outside);
                    assert(after.holdings() == charges + listed(inside_now) + listed(outside));
                    if fewer {
                        super::super::budget::Budgets::uncount_tracks(
                            self.budgets, after.budgets, charges, inside, inside_now, listed(outside),
                            self.root, place, payer, bytes);
                    } else {
                        recounted_live(self.budgets.node_map(), charges, inside, inside, listed(outside));
                        super::super::budget::Budgets::count_tracks(
                            self.budgets, after.budgets, charges, inside, inside_now, listed(outside),
                            self.root, place, payer, bytes);
                    }
                }
                Side::Outside => {
                    assert(inside_now =~= inside);
                    assert(self.holdings() =~= charges + listed(inside) + listed(outside) + Seq::empty());
                    assert(after.holdings() =~= charges + listed(inside) + listed(outside_now) + Seq::empty());
                    if fewer {
                        super::super::budget::Budgets::uncount_tracks(
                            self.budgets, after.budgets, charges + listed(inside), outside, outside_now,
                            Seq::empty(), self.root, place, payer, bytes);
                    } else {
                        recounted_live(self.budgets.node_map(), charges + listed(inside), outside, outside, Seq::empty());
                        super::super::budget::Budgets::count_tracks(
                            self.budgets, after.budgets, charges + listed(inside), outside, outside_now,
                            Seq::empty(), self.root, place, payer, bytes);
                    }
                }
            }
            assert forall|id: Id<Link>| #[trigger] after.links.rest_at(id) is Some
                && after.links.keyed_arena().resolve(id) is Some
                implies link_kept(after.links.keyed_arena().resolve(id)->0, after.links.rest_at(id)->0) by {
                if id != at.link {
                    assert(self.links.rest_at(id) is Some);
                } else {
                    assert(forall|side: Side| side != at.side ==> same_queue(
                        #[trigger] self.links.rest_at(at.link)->0.end_at(side),
                        after.links.rest_at(at.link)->0.end_at(side)));
                }
            }
        }

        /// Everything held against a budget node: each held charge, and
        /// each link end's count against its link's paying node.
        pub open(in crate::world) spec fn holdings(&self) -> Seq<((usize, u32), nat)> {
            listed(self.budgets.charge_holdings())
                + listed(end_holdings(self.links, Side::Inside))
                + listed(end_holdings(self.links, Side::Outside))
        }

        /// Whether `id` may use `end`: it belongs to `id`, or its link is
        /// gone.
        pub open(in crate::world) spec fn uses(&self, id: ProcId, end: LinkEnd) -> bool {
            match self.links.keyed_arena().resolve(end.link) {
                Some(link) => link.owner_at(end.side) == Some(id),
                None => true,
            }
        }

        /// Whether `id` may take `end`: it belongs to no proc or to `id`,
        /// or its link is gone.
        pub open(in crate::world) spec fn takes(&self, id: ProcId, end: LinkEnd) -> bool {
            match self.links.keyed_arena().resolve(end.link) {
                Some(link) => match link.owner_at(end.side) {
                    Some(owner) => owner == id,
                    None => true,
                },
                None => true,
            }
        }

        /// Whether `end` is the post end of an inbox.
        pub open(in crate::world) spec fn posts_to(&self, end: LinkEnd) -> bool {
            &&& end.side is Outside
            &&& match self.links.keyed_arena().resolve(end.link) {
                Some(link) => link.inbox,
                None => false,
            }
        }

        /// The budget node `id` charges, its own, if it has not retired.
        pub open(super) spec fn own_node(&self, id: ProcId) -> Option<BudgetId> {
            match self.procs.rest_at(id.0) {
                Some(rest) => Some(rest.budget),
                None => None,
            }
        }

        /// Whether `id` names a proc that has not retired.
        pub open(in crate::world) spec fn has_proc(&self, id: ProcId) -> bool {
            self.procs.rest_at(id.0).is_some()
        }

        /// The earliest wake time of any proc: the time of the least key
        /// the procs name, if that key is a wake.
        pub open(in crate::world) spec fn first_wake_spec(&self) -> Option<Instant> {
            match first_of(pairs_of(self.procs.keyed_arena())) {
                Some((ProcKey::Wake(at, _), _)) => Some(at),
                _ => None,
            }
        }
    }

    impl ProcKeyed {
        /// The keys a proc names, as a specification.
        pub(super) open spec fn key_places(&self) -> [Option<ProcKey>; 2] {
            [
                match self.wake {
                    Some(wake) => Some(ProcKey::Wake(wake.at, wake.arming)),
                    None => None,
                },
                match self.parent {
                    Some(parent) => Some(ProcKey::Parent(parent)),
                    None => None,
                },
            ]
        }
    }
}
