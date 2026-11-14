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
use fictionet_buf::indexed_specs::bounds_cross;
use fictionet_buf::indexed_specs::{first_of, ordered, pairs_of};
use vstd::prelude::*;
#[cfg(verus_world)]
use vstd::std_specs::cmp::PartialOrdIs;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec};
#[cfg(verus_world)]
use vstd::std_specs::range::{RangeBoundsSpec, RangeInclusiveView};

#[cfg(verus_world)]
use super::super::budget::verus_proofs::ledger::{listed, nothing_listed};
#[cfg(verus_world)]
use super::super::link::End;
#[cfg(verus_world)]
use super::{
    Asked, Core, Ends, Fifo, LINKS, Link, LinkEnd, PROCS, PairedArena, PostKey, ProcRest, Queued,
    Side,
};
use super::{ProcId, ProcKey, ProcKeyed};
use crate::time::Instant;
#[cfg(verus_world)]
use fictionet_buf::indexed_specs::id_of;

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

    /// An end's count is what its queued packets counted, and on a link
    /// with a limit it is within the limit.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn end_kept(link: Link, end: End) -> bool {
        &&& end.held as nat == queued_bytes(end.inbox@)
        &&& link.limit is Some ==> end.held <= link.limit->0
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

    /// Two ends hold the same queue and count.
    #[cfg(verus_world)]
    pub open(in crate::world) spec fn same_queue(before: End, after: End) -> bool {
        after.inbox@ == before.inbox@ && after.held == before.held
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

    /// A new core keeps what every call on the core keeps: its procs, ready
    /// queue and links are empty, its budget tree is its root alone with
    /// nothing held, and its asks and posts are new.
    #[cfg(verus_world)]
    pub(super) proof fn new_kept(made: Core)
        requires made.procs.paired(), made.procs.rest_arena().slot_view().len() == 0,
            made.links.paired(), made.links.keyed_arena().slot_view().len() == 0,
            made.links.rest_arena().slot_view().len() == 0,
            made.ready@ == Seq::<ProcId>::empty(),
            made.asks.arena().valid(), made.asks.indexed(), made.posts.indexed(),
            made.budgets.charges_kept(),
            made.budgets.charge_holdings() == Map::<(usize, u32), ((usize, u32), nat)>::empty(),
            made.budgets.tracks(Seq::empty(), made.root),
        ensures made.kept(),
    {
        assert forall|id: ProcId| #[trigger] made.procs.rest_at(id.0) is None by {
            made.procs.rest_arena().resolve_slot(id_of::<ProcRest>((id.0.slot_index(), id.0.slot_generation())));
        }
        assert forall|id: Id<Link>| #[trigger] made.links.rest_at(id) is None by {
            made.links.rest_arena().resolve_slot(id_of::<Ends>((id.slot_index(), id.slot_generation())));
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
        /// count against its link's paying node.
        pub open(in crate::world) spec fn kept(&self) -> bool {
            &&& self.procs.paired()
            &&& self.links.paired()
            &&& self.asks.arena().valid()
            &&& self.asks.indexed()
            &&& self.posts.indexed()
            &&& queued_kept(self.procs, self.ready@)
            &&& links_kept(self.links)
            &&& self.budgets.charges_kept()
            &&& self.budgets.tracks(self.holdings(), self.root)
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
}
