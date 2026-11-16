//! The allocator's ledger, as a model, and the proof that every call keeps
//! it.
//!
//! The model is the allocator of `core/src/mem.rs` with its lists and
//! indexes taken away. An account is a number. What it sits under is the
//! set `up`: itself and every account above it. A holding is one thing an
//! account is charged for: a buffer's span on a slab, or a plain count.
//! `used` is what each account is charged, and `refs` is what each slab
//! counts.
//!
//! `kept` is the ledger:
//! - an account's charge is the sum of the holdings of it and of the
//!   accounts under it, and is within its limit;
//! - a slab's count is the number of buffers that refer to it.
//!
//! For each call there is a function that says what the call does to the
//! model and a proof that `kept` before gives `kept` after: `take` (a
//! fresh buffer, a share, or a plain charge), `give` (a free), `shrink`
//! (a plain count released in part), `adopt`, `split`, `open` and
//! `close`. `close` is also proved to leave nothing of the account:
//! no holding and no account under it. `within_charges` proves that the
//! bytes buffers refer to are never more than the root is charged, which
//! is never more than its limit.
//!
//! Run with `verus core/verification/verus/ledger.rs`.

use vstd::prelude::*;

verus! {

/// One thing an account is charged for.
pub struct Holding {
    /// False once it was given back.
    pub alive: bool,
    /// The account that holds it.
    pub account: nat,
    /// The bytes of its span, or of the plain count.
    pub bytes: nat,
    /// The slab a buffer is on. A plain count is on none.
    pub slab: Option<nat>,
}

pub struct Ledger {
    /// For each open account, itself and every account above it.
    pub up: Map<nat, Set<nat>>,
    pub limit: Map<nat, nat>,
    pub used: Map<nat, nat>,
    pub holdings: Seq<Holding>,
    /// For each slab a buffer refers to, how many do.
    pub refs: Map<nat, nat>,
}

/// What a holding adds to the charge of account `a`.
pub open spec fn share(up: Map<nat, Set<nat>>, h: Holding, a: nat) -> nat {
    if h.alive && up.dom().contains(h.account) && up[h.account].contains(a) {
        h.bytes
    } else {
        0
    }
}

/// The sum of what the holdings add to the charge of account `a`.
pub open spec fn held(up: Map<nat, Set<nat>>, hs: Seq<Holding>, a: nat) -> nat
    decreases hs.len(),
{
    if hs.len() == 0 {
        0
    } else {
        held(up, hs.drop_last(), a) + share(up, hs.last(), a)
    }
}

/// One when the holding is a buffer on slab `s`.
pub open spec fn on(h: Holding, s: nat) -> nat {
    if h.alive && h.slab == Some(s) {
        1
    } else {
        0
    }
}

/// The buffers that refer to slab `s`.
pub open spec fn count(hs: Seq<Holding>, s: nat) -> nat
    decreases hs.len(),
{
    if hs.len() == 0 {
        0
    } else {
        count(hs.drop_last(), s) + on(hs.last(), s)
    }
}

/// What slab `s` counts.
pub open spec fn refs_of(refs: Map<nat, nat>, s: nat) -> nat {
    if refs.dom().contains(s) {
        refs[s]
    } else {
        0
    }
}

/// The accounts are a tree: each is under itself, what is above an account
/// is open, what is above one of those is above the account too, and of
/// two accounts above an account one is above the other.
pub open spec fn tree(up: Map<nat, Set<nat>>) -> bool {
    &&& forall|a: nat| #[trigger] up.dom().contains(a) ==> up[a].contains(a)
    &&& forall|a: nat, b: nat|
        up.dom().contains(a) && #[trigger] up[a].contains(b) ==> up.dom().contains(b)
    &&& forall|a: nat, b: nat, c: nat|
        up.dom().contains(a) && #[trigger] up[a].contains(b) && #[trigger] up[b].contains(c)
            ==> up[a].contains(c)
    &&& forall|a: nat, b: nat, c: nat|
        up.dom().contains(a) && #[trigger] up[a].contains(b) && #[trigger] up[a].contains(c)
            ==> up[b].contains(c) || up[c].contains(b)
}

/// The ledger.
pub open spec fn kept(l: Ledger) -> bool {
    &&& tree(l.up)
    &&& l.limit.dom() == l.up.dom()
    &&& l.used.dom() == l.up.dom()
    &&& forall|i: int|
        0 <= i < l.holdings.len() && #[trigger] l.holdings[i].alive ==> l.up.dom().contains(
            l.holdings[i].account,
        )
    &&& forall|a: nat| #[trigger]
        l.up.dom().contains(a) ==> l.used[a] == held(l.up, l.holdings, a) && l.used[a]
            <= l.limit[a]
    &&& forall|s: nat| #[trigger] refs_of(l.refs, s) == count(l.holdings, s)
}

/// Adding a holding adds its share.
pub proof fn held_push(up: Map<nat, Set<nat>>, hs: Seq<Holding>, h: Holding, a: nat)
    ensures
        held(up, hs.push(h), a) == held(up, hs, a) + share(up, h, a),
{
    assert(hs.push(h).drop_last() =~= hs);
}

pub proof fn count_push(hs: Seq<Holding>, h: Holding, s: nat)
    ensures
        count(hs.push(h), s) == count(hs, s) + on(h, s),
{
    assert(hs.push(h).drop_last() =~= hs);
}

/// Changing one holding changes the sum by the difference of the shares.
pub proof fn held_update(up: Map<nat, Set<nat>>, hs: Seq<Holding>, i: int, h: Holding, a: nat)
    requires
        0 <= i < hs.len(),
    ensures
        held(up, hs.update(i, h), a) + share(up, hs[i], a) == held(up, hs, a) + share(up, h, a),
    decreases hs.len(),
{
    let new = hs.update(i, h);
    if i == hs.len() - 1 {
        assert(new.drop_last() =~= hs.drop_last());
    } else {
        assert(new.drop_last() =~= hs.drop_last().update(i, h));
        held_update(up, hs.drop_last(), i, h, a);
    }
}

pub proof fn count_update(hs: Seq<Holding>, i: int, h: Holding, s: nat)
    requires
        0 <= i < hs.len(),
    ensures
        count(hs.update(i, h), s) + on(hs[i], s) == count(hs, s) + on(h, s),
    decreases hs.len(),
{
    let new = hs.update(i, h);
    if i == hs.len() - 1 {
        assert(new.drop_last() =~= hs.drop_last());
    } else {
        assert(new.drop_last() =~= hs.drop_last().update(i, h));
        count_update(hs.drop_last(), i, h, s);
    }
}

/// A holding's share is part of the sum.
pub proof fn held_has(up: Map<nat, Set<nat>>, hs: Seq<Holding>, i: int, a: nat)
    requires
        0 <= i < hs.len(),
    ensures
        share(up, hs[i], a) <= held(up, hs, a),
{
    let dead = Holding { alive: false, ..hs[i] };
    held_update(up, hs, i, dead, a);
}

pub proof fn count_has(hs: Seq<Holding>, i: int, s: nat)
    requires
        0 <= i < hs.len(),
    ensures
        on(hs[i], s) <= count(hs, s),
{
    let dead = Holding { alive: false, ..hs[i] };
    count_update(hs, i, dead, s);
}

/// A new allocator: the root account alone, with its limit, holding
/// nothing.
pub open spec fn start(root: nat, limit: nat) -> Ledger {
    Ledger {
        up: Map::empty().insert(root, Set::empty().insert(root)),
        limit: Map::empty().insert(root, limit),
        used: Map::empty().insert(root, 0),
        holdings: Seq::empty(),
        refs: Map::empty(),
    }
}

/// The ledger holds at the start, and every account that is ever opened
/// from there is under the root.
pub proof fn start_keeps(root: nat, limit: nat)
    ensures
        kept(start(root, limit)),
        forall|a: nat| #[trigger]
            start(root, limit).up.dom().contains(a) ==> start(root, limit).up[a].contains(root),
{
    let l = start(root, limit);
    assert(l.limit.dom() =~= l.up.dom());
    assert(l.used.dom() =~= l.up.dom());
}

/// The charges after `bytes` more are charged to account `x`.
pub open spec fn charged(l: Ledger, x: nat, bytes: nat) -> Map<nat, nat> {
    Map::new(
        l.up.dom(),
        |a: nat|
            if l.up[x].contains(a) {
                l.used[a] + bytes
            } else {
                l.used[a]
            },
    )
}

/// The charges after `bytes` fewer are charged to account `x`.
pub open spec fn released(l: Ledger, x: nat, bytes: nat) -> Map<nat, nat> {
    Map::new(
        l.up.dom(),
        |a: nat|
            if l.up[x].contains(a) {
                (l.used[a] - bytes) as nat
            } else {
                l.used[a]
            },
    )
}

/// The counts after one more buffer refers to a slab.
pub open spec fn counted(refs: Map<nat, nat>, slab: Option<nat>) -> Map<nat, nat> {
    match slab {
        Some(s) => refs.insert(s, refs_of(refs, s) + 1),
        None => refs,
    }
}

/// The counts after one buffer fewer refers to a slab.
pub open spec fn uncounted(refs: Map<nat, nat>, slab: Option<nat>) -> Map<nat, nat> {
    match slab {
        Some(s) => refs.insert(s, (refs_of(refs, s) - 1) as nat),
        None => refs,
    }
}

/// True when account `x` and every account above it has room for `bytes`
/// more.
pub open spec fn fits(l: Ledger, x: nat, bytes: nat) -> bool {
    forall|a: nat| #[trigger] l.up[x].contains(a) ==> l.used[a] + bytes <= l.limit[a]
}

/// A fresh buffer, a share, or a plain charge: account `x` holds `bytes`
/// more, on `slab` when it is a buffer.
pub open spec fn take(l: Ledger, x: nat, bytes: nat, slab: Option<nat>) -> Ledger {
    Ledger {
        used: charged(l, x, bytes),
        holdings: l.holdings.push(Holding { alive: true, account: x, bytes, slab }),
        refs: counted(l.refs, slab),
        ..l
    }
}

pub proof fn take_keeps(l: Ledger, x: nat, bytes: nat, slab: Option<nat>)
    requires
        kept(l),
        l.up.dom().contains(x),
        fits(l, x, bytes),
    ensures
        kept(take(l, x, bytes, slab)),
{
    let h = Holding { alive: true, account: x, bytes, slab };
    let new = take(l, x, bytes, slab);
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_push(l.up, l.holdings, h, a);
    }
    assert forall|s: nat| #[trigger] refs_of(new.refs, s) == count(new.holdings, s) by {
        count_push(l.holdings, h, s);
        assert(refs_of(l.refs, s) == count(l.holdings, s));
    }
    assert forall|i: int| 0 <= i < new.holdings.len() && #[trigger] new.holdings[i].alive implies
        new.up.dom().contains(new.holdings[i].account) by {
        if i < l.holdings.len() {
            assert(l.holdings[i].alive);
        }
    }
}

/// A free: holding `i` is given back.
pub open spec fn give(l: Ledger, i: int) -> Ledger {
    let h = l.holdings[i];
    Ledger {
        used: released(l, h.account, h.bytes),
        holdings: l.holdings.update(i, Holding { alive: false, ..h }),
        refs: uncounted(l.refs, h.slab),
        ..l
    }
}

pub proof fn give_keeps(l: Ledger, i: int)
    requires
        kept(l),
        0 <= i < l.holdings.len(),
        l.holdings[i].alive,
    ensures
        kept(give(l, i)),
        !give(l, i).holdings[i].alive,
{
    let h = l.holdings[i];
    let dead = Holding { alive: false, ..h };
    let new = give(l, i);
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_update(l.up, l.holdings, i, dead, a);
    }
    assert forall|s: nat| #[trigger] refs_of(new.refs, s) == count(new.holdings, s) by {
        count_update(l.holdings, i, dead, s);
        assert(refs_of(l.refs, s) == count(l.holdings, s));
    }
    assert forall|j: int| 0 <= j < new.holdings.len() && #[trigger] new.holdings[j].alive implies
        new.up.dom().contains(new.holdings[j].account) by {
        assert(l.holdings[j].alive);
    }
}

/// A plain count released in part: holding `i` is `less` bytes smaller.
pub open spec fn shrink(l: Ledger, i: int, less: nat) -> Ledger {
    let h = l.holdings[i];
    Ledger {
        used: released(l, h.account, less),
        holdings: l.holdings.update(i, Holding { bytes: (h.bytes - less) as nat, ..h }),
        ..l
    }
}

pub proof fn shrink_keeps(l: Ledger, i: int, less: nat)
    requires
        kept(l),
        0 <= i < l.holdings.len(),
        l.holdings[i].alive,
        less <= l.holdings[i].bytes,
    ensures
        kept(shrink(l, i, less)),
{
    let h = l.holdings[i];
    let small = Holding { bytes: (h.bytes - less) as nat, ..h };
    let new = shrink(l, i, less);
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_update(l.up, l.holdings, i, small, a);
    }
    assert forall|s: nat| #[trigger] refs_of(new.refs, s) == count(new.holdings, s) by {
        count_update(l.holdings, i, small, s);
        assert(refs_of(l.refs, s) == count(l.holdings, s));
    }
    assert forall|j: int| 0 <= j < new.holdings.len() && #[trigger] new.holdings[j].alive implies
        new.up.dom().contains(new.holdings[j].account) by {
        assert(l.holdings[j].alive);
    }
}

/// What account `a` is charged once holding `i` is held by account `y`.
pub open spec fn moved(l: Ledger, i: int, y: nat, a: nat) -> int {
    let h = l.holdings[i];
    l.used[a] - share(l.up, h, a) + share(l.up, Holding { account: y, ..h }, a)
}

/// Holding `i` crosses to account `y`.
pub open spec fn adopt(l: Ledger, i: int, y: nat) -> Ledger {
    let h = l.holdings[i];
    Ledger {
        used: Map::new(l.up.dom(), |a: nat| moved(l, i, y, a) as nat),
        holdings: l.holdings.update(i, Holding { account: y, ..h }),
        ..l
    }
}

pub proof fn adopt_keeps(l: Ledger, i: int, y: nat)
    requires
        kept(l),
        0 <= i < l.holdings.len(),
        l.holdings[i].alive,
        l.up.dom().contains(y),
        forall|a: nat| #[trigger] l.up[y].contains(a) ==> moved(l, i, y, a) <= l.limit[a],
    ensures
        kept(adopt(l, i, y)),
{
    let h = l.holdings[i];
    let there = Holding { account: y, ..h };
    let new = adopt(l, i, y);
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_update(l.up, l.holdings, i, there, a);
        held_has(l.up, l.holdings, i, a);
        if !l.up[y].contains(a) {
            assert(share(l.up, there, a) == 0);
        }
    }
    assert forall|s: nat| #[trigger] refs_of(new.refs, s) == count(new.holdings, s) by {
        count_update(l.holdings, i, there, s);
        assert(refs_of(l.refs, s) == count(l.holdings, s));
    }
    assert forall|j: int| 0 <= j < new.holdings.len() && #[trigger] new.holdings[j].alive implies
        new.up.dom().contains(new.holdings[j].account) by {
        assert(l.holdings[j].alive);
    }
}

/// Holding `i` is cut in two: it keeps `first` bytes, and a new holding of
/// the same account on the same slab has the rest.
pub open spec fn split(l: Ledger, i: int, first: nat) -> Ledger {
    let h = l.holdings[i];
    Ledger {
        holdings: l.holdings.update(i, Holding { bytes: first, ..h }).push(
            Holding { bytes: (h.bytes - first) as nat, ..h },
        ),
        refs: counted(l.refs, h.slab),
        ..l
    }
}

pub proof fn split_keeps(l: Ledger, i: int, first: nat)
    requires
        kept(l),
        0 <= i < l.holdings.len(),
        l.holdings[i].alive,
        first <= l.holdings[i].bytes,
    ensures
        kept(split(l, i, first)),
        forall|a: nat| split(l, i, first).used[a] == l.used[a],
{
    let h = l.holdings[i];
    let head = Holding { bytes: first, ..h };
    let rest = Holding { bytes: (h.bytes - first) as nat, ..h };
    let cut = l.holdings.update(i, head);
    let new = split(l, i, first);
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_update(l.up, l.holdings, i, head, a);
        held_push(l.up, cut, rest, a);
    }
    assert forall|s: nat| #[trigger] refs_of(new.refs, s) == count(new.holdings, s) by {
        count_update(l.holdings, i, head, s);
        count_push(cut, rest, s);
        assert(refs_of(l.refs, s) == count(l.holdings, s));
    }
    assert forall|j: int| 0 <= j < new.holdings.len() && #[trigger] new.holdings[j].alive implies
        new.up.dom().contains(new.holdings[j].account) by {
        if j < l.holdings.len() {
            assert(l.holdings[j].alive);
        } else {
            assert(l.holdings[i].alive);
        }
    }
}

/// An account `c` is opened under account `p`.
pub open spec fn open(l: Ledger, c: nat, p: nat, limit: nat) -> Ledger {
    Ledger {
        up: l.up.insert(c, l.up[p].insert(c)),
        limit: l.limit.insert(c, limit),
        used: l.used.insert(c, 0),
        ..l
    }
}

/// With a new account that holds nothing, every sum is what it was, and
/// the new account's is zero.
proof fn held_open(l: Ledger, c: nat, p: nat, hs: Seq<Holding>, a: nat)
    requires
        tree(l.up),
        l.up.dom().contains(p),
        !l.up.dom().contains(c),
        forall|i: int| 0 <= i < hs.len() && #[trigger] hs[i].alive ==> l.up.dom().contains(
            hs[i].account,
        ),
    ensures
        held(l.up.insert(c, l.up[p].insert(c)), hs, a) == if a == c {
            0
        } else {
            held(l.up, hs, a)
        },
    decreases hs.len(),
{
    if hs.len() > 0 {
        let h = hs.last();
        let front = hs.drop_last();
        assert forall|i: int| 0 <= i < front.len() && #[trigger] front[i].alive implies
            l.up.dom().contains(front[i].account) by {
            assert(hs[i].alive);
        }
        held_open(l, c, p, front, a);
        if h.alive {
            assert(hs[hs.len() - 1].alive);
            assert(l.up.dom().contains(h.account));
            if l.up[h.account].contains(c) {
                assert(l.up.dom().contains(c));
            }
        }
    }
}

pub proof fn open_keeps(l: Ledger, c: nat, p: nat, limit: nat)
    requires
        kept(l),
        l.up.dom().contains(p),
        !l.up.dom().contains(c),
    ensures
        kept(open(l, c, p, limit)),
        open(l, c, p, limit).used[c] == 0,
{
    let new = open(l, c, p, limit);
    assert(tree(new.up)) by {
        assert(l.up[p].contains(p));
        assert forall|a: nat, b: nat| new.up.dom().contains(a) && #[trigger] new.up[a].contains(
            b,
        ) implies new.up.dom().contains(b) by {
            if a != c {
                assert(l.up[a].contains(b));
            } else if b != c {
                assert(l.up[p].contains(b));
            }
        }
        assert forall|a: nat, b: nat, d: nat|
            new.up.dom().contains(a) && #[trigger] new.up[a].contains(b)
                && #[trigger] new.up[b].contains(d) implies new.up[a].contains(d) by {
            if b == c {
                assert(a == c) by {
                    if a != c {
                        assert(l.up[a].contains(c));
                    }
                }
            } else if a == c {
                assert(l.up[p].contains(b));
                assert(l.up[b].contains(d));
            } else {
                assert(l.up[a].contains(b));
                assert(l.up[b].contains(d));
            }
        }
        assert forall|a: nat, b: nat, d: nat|
            new.up.dom().contains(a) && #[trigger] new.up[a].contains(b)
                && #[trigger] new.up[a].contains(d) implies new.up[b].contains(d)
            || new.up[d].contains(b) by {
            if a != c {
                assert(l.up[a].contains(b) && l.up[a].contains(d));
            } else if b == c {
                assert(new.up[c].contains(d));
            } else if d == c {
                assert(new.up[c].contains(b));
            } else {
                assert(l.up[p].contains(b) && l.up[p].contains(d));
            }
        }
    }
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_open(l, c, p, l.holdings, a);
    }
    assert forall|i: int| 0 <= i < new.holdings.len() && #[trigger] new.holdings[i].alive implies
        new.up.dom().contains(new.holdings[i].account) by {
        assert(l.holdings[i].alive);
    }
}

/// True when account `y` is account `x` or under it.
pub open spec fn under(up: Map<nat, Set<nat>>, y: nat, x: nat) -> bool {
    up.dom().contains(y) && up[y].contains(x)
}

/// The holdings once account `x` is closed: those of `x` and of the
/// accounts under it are given back.
pub open spec fn dropped(up: Map<nat, Set<nat>>, hs: Seq<Holding>, x: nat) -> Seq<Holding> {
    Seq::new(
        hs.len(),
        |i: int|
            if hs[i].alive && under(up, hs[i].account, x) {
                Holding { alive: false, ..hs[i] }
            } else {
                hs[i]
            },
    )
}

/// Account `x` is closed, with every account under it.
pub open spec fn close(l: Ledger, x: nat) -> Ledger {
    let stays = l.up.dom().filter(|a: nat| !l.up[a].contains(x));
    let holdings = dropped(l.up, l.holdings, x);
    Ledger {
        up: l.up.restrict(stays),
        limit: l.limit.restrict(stays),
        used: Map::new(
            stays,
            |a: nat|
                if l.up[x].contains(a) {
                    (l.used[a] - l.used[x]) as nat
                } else {
                    l.used[a]
                },
        ),
        holdings,
        refs: Map::new(l.refs.dom(), |s: nat| count(holdings, s)),
    }
}

/// What closing `x` takes from the sum of an account that stays: all that
/// `x` was charged when the account is above `x`, and nothing otherwise.
proof fn held_close(up: Map<nat, Set<nat>>, hs: Seq<Holding>, x: nat, a: nat)
    requires
        tree(up),
        up.dom().contains(x),
        up.dom().contains(a),
        !up[a].contains(x),
        forall|i: int| 0 <= i < hs.len() && #[trigger] hs[i].alive ==> up.dom().contains(
            hs[i].account,
        ),
    ensures
        held(
            up.restrict(up.dom().filter(|b: nat| !up[b].contains(x))),
            dropped(up, hs, x),
            a,
        ) + (if up[x].contains(a) {
            held(up, hs, x)
        } else {
            0
        }) == held(up, hs, a),
    decreases hs.len(),
{
    let stays = up.dom().filter(|b: nat| !up[b].contains(x));
    let after = up.restrict(stays);
    if hs.len() > 0 {
        let h = hs.last();
        let front = hs.drop_last();
        assert forall|i: int| 0 <= i < front.len() && #[trigger] front[i].alive implies
            up.dom().contains(front[i].account) by {
            assert(hs[i].alive);
        }
        held_close(up, front, x, a);
        assert(dropped(up, hs, x).drop_last() =~= dropped(up, front, x));
        let now = dropped(up, hs, x).last();
        if h.alive {
            assert(hs[hs.len() - 1].alive);
            let y = h.account;
            assert(up.dom().contains(y));
            if up[y].contains(x) {
                assert(!now.alive);
                if up[x].contains(a) {
                    assert(up[y].contains(a));
                } else if up[y].contains(a) {
                    assert(up[x].contains(a) || up[a].contains(x));
                }
            } else {
                assert(now == h);
                assert(stays.contains(y));
                assert(after.dom().contains(y) && after[y] == up[y]);
            }
        } else {
            assert(now == h);
        }
    }
}

/// Closing an account keeps the ledger and leaves nothing of the account:
/// no account that was it or under it is open, and no holding of such an
/// account is alive.
pub proof fn close_keeps(l: Ledger, x: nat)
    requires
        kept(l),
        l.up.dom().contains(x),
    ensures
        kept(close(l, x)),
        forall|y: nat| under(l.up, y, x) ==> !close(l, x).up.dom().contains(y),
        forall|i: int|
            0 <= i < l.holdings.len() && #[trigger] close(l, x).holdings[i].alive ==> !under(
                l.up,
                l.holdings[i].account,
                x,
            ),
{
    let new = close(l, x);
    let stays = l.up.dom().filter(|a: nat| !l.up[a].contains(x));
    assert(new.up.dom() =~= stays);
    assert(new.limit.dom() =~= stays);
    assert(new.used.dom() =~= stays);
    assert(tree(new.up)) by {
        assert forall|a: nat, b: nat| new.up.dom().contains(a) && #[trigger] new.up[a].contains(
            b,
        ) implies new.up.dom().contains(b) by {
            assert(l.up[a].contains(b));
            if l.up[b].contains(x) {
                assert(l.up[a].contains(x));
            }
        }
        assert forall|a: nat, b: nat, d: nat|
            new.up.dom().contains(a) && #[trigger] new.up[a].contains(b)
                && #[trigger] new.up[b].contains(d) implies new.up[a].contains(d) by {
            assert(l.up[a].contains(b));
            assert(new.up.dom().contains(b));
            assert(l.up[b].contains(d));
        }
        assert forall|a: nat, b: nat, d: nat|
            new.up.dom().contains(a) && #[trigger] new.up[a].contains(b)
                && #[trigger] new.up[a].contains(d) implies new.up[b].contains(d)
            || new.up[d].contains(b) by {
            assert(l.up[a].contains(b) && l.up[a].contains(d));
            assert(new.up.dom().contains(b) && new.up.dom().contains(d));
        }
    }
    assert forall|a: nat| #[trigger] new.up.dom().contains(a) implies new.used[a] == held(
        new.up,
        new.holdings,
        a,
    ) && new.used[a] <= new.limit[a] by {
        held_close(l.up, l.holdings, x, a);
        assert(l.up.dom().contains(a));
    }
    assert forall|i: int| 0 <= i < new.holdings.len() && #[trigger] new.holdings[i].alive implies
        new.up.dom().contains(new.holdings[i].account) by {
        assert(l.holdings[i].alive);
    }
    assert forall|s: nat| #[trigger] refs_of(new.refs, s) == count(new.holdings, s) by {
        if !l.refs.dom().contains(s) {
            assert(refs_of(l.refs, s) == count(l.holdings, s));
            count_dropped(l.up, l.holdings, x, s);
        }
    }
}

/// Closing an account gives a slab no buffer it did not have.
proof fn count_dropped(up: Map<nat, Set<nat>>, hs: Seq<Holding>, x: nat, s: nat)
    ensures
        count(dropped(up, hs, x), s) <= count(hs, s),
    decreases hs.len(),
{
    if hs.len() > 0 {
        count_dropped(up, hs.drop_last(), x, s);
        assert(dropped(up, hs, x).drop_last() =~= dropped(up, hs.drop_last(), x));
    }
}

/// The bytes the buffers refer to: the spans of the holdings that are on a
/// slab.
pub open spec fn in_use(hs: Seq<Holding>) -> nat
    decreases hs.len(),
{
    if hs.len() == 0 {
        0
    } else {
        in_use(hs.drop_last()) + if hs.last().alive && hs.last().slab.is_some() {
            hs.last().bytes
        } else {
            0
        }
    }
}

proof fn in_use_held(up: Map<nat, Set<nat>>, hs: Seq<Holding>, root: nat)
    requires
        forall|a: nat| #[trigger] up.dom().contains(a) ==> up[a].contains(root),
        forall|i: int| 0 <= i < hs.len() && #[trigger] hs[i].alive ==> up.dom().contains(
            hs[i].account,
        ),
    ensures
        in_use(hs) <= held(up, hs, root),
    decreases hs.len(),
{
    if hs.len() > 0 {
        let front = hs.drop_last();
        assert forall|i: int| 0 <= i < front.len() && #[trigger] front[i].alive implies
            up.dom().contains(front[i].account) by {
            assert(hs[i].alive);
        }
        in_use_held(up, front, root);
        if hs.last().alive {
            assert(hs[hs.len() - 1].alive);
        }
    }
}

/// The bytes in use are never more than the root is charged, which is
/// never more than its limit.
pub proof fn within_charges(l: Ledger, root: nat)
    requires
        kept(l),
        l.up.dom().contains(root),
        forall|a: nat| #[trigger] l.up.dom().contains(a) ==> l.up[a].contains(root),
    ensures
        in_use(l.holdings) <= l.used[root] <= l.limit[root],
{
    in_use_held(l.up, l.holdings, root);
}

fn main() {
}

} // verus!
