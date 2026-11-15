//! What each kind of side promises, and the rule that makes proofs of
//! machines compose, proved for `Over`.
//!
//! A side joins two machines. Its kind makes one promise about the two
//! ends of what the side carries: what one end is given is what the other
//! end took. The promise is a predicate over the histories of the side at
//! the two ends ([`Promise::promise`]).
//!
//! A machine is proved alone ([`Keeps::keeps`]): if the side below it
//! keeps its kind's promise, the side above it keeps its own. The rule
//! ([`over_keeps`]) is that `Over` of two such machines is such a machine
//! again, so a stack's property follows from its type
//! ([`a_stack_follows_from_its_type`]).
//!
//! The rule rests on one fact about `Over`'s step ([`Over::carried`]):
//! what the lower part gave up is exactly what the upper part took from
//! below, and what the upper part gave down is exactly what the lower
//! part took from above, in order, with nothing added, lost or repeated.
//! It is proved here on a copy of `core/src/over.rs`, statement for
//! statement, against any two parts that keep the contract of
//! [`Machine::step`]: a part gives only in answer to a pull, and never
//! raises the work left in the turn.
//!
//! Run from the repository root:
//!
//! ```sh
//! ~/tools/verus/0.2026.11.02.8bf68ee/verus-x86-linux/verus --crate-type=lib verification/verus/core/kinds.rs
//! ```

use vstd::prelude::*;

verus! {

// What crosses a side.

/// One thing that crossed a side in one direction: an item, or, on a lent
/// side, the taker's count of the bytes it used of the item before.
pub enum Ev<T> {
    Item(T),
    Used(usize),
}

/// One thing going up a plain side: data, or a fact among the data.
pub enum Rise<T, F> {
    Item(T),
    Fact(F),
}

/// One thing crossing a keyed side.
pub enum Told<K, T> {
    Ready(K),
    Item(K, T),
    Dry(K),
}

/// What a stream lends: some bytes, or one of its two ends.
pub enum Bytes {
    Lent(Seq<u8>),
    End,
    Reset,
}

/// The key of a side with no keys. Verus has no type without values, so
/// this has one, and no pull names it.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Copy)]
pub struct Unkeyed;

/// A whole message with its address.
pub struct Datagram<Addr> {
    pub addr: Addr,
    pub data: Seq<u8>,
}

/// What a side carries.
pub trait Kind: Sized {
    /// What crosses going up.
    type Up;

    /// What crosses going down.
    type Down;

    /// What a pull on the side can name.
    type Key: Copy;

    /// True when what crosses is lent.
    spec fn lent() -> bool;

    /// `Kind::LENT`.
    fn is_lent() -> (lent: bool)
        ensures
            lent == Self::lent(),
    ;
}

/// The history of a side at one end: everything that crossed it, in
/// order, in each direction.
pub ghost struct Hist<K: Kind> {
    pub up: Seq<Ev<K::Up>>,
    pub down: Seq<Ev<K::Down>>,
}

/// The promise of a kind, about a side of this kind at the near end and
/// the side of kind `Far` at the far end.
pub trait Promise<Far: Kind>: Kind {
    spec fn promise(near: Hist<Self>, far: Hist<Far>) -> bool;
}

// The promises, on plain sequences.

/// Whole or not at all, and nothing more: every element given is an
/// element that was taken. Loss, repeats and any order are allowed.
pub open spec fn within<T>(sent: Seq<T>, got: Seq<T>) -> bool {
    forall|i: int| 0 <= i < got.len() ==> sent.contains(#[trigger] got[i])
}

/// In order, each once: what was given is the start of what was taken.
/// At rest the two are equal.
pub open spec fn in_order<T>(sent: Seq<T>, got: Seq<T>) -> bool {
    got.is_prefix_of(sent)
}

/// The items that went down, in order.
pub open spec fn downs<T>(evs: Seq<Ev<T>>) -> Seq<T>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        match evs.last() {
            Ev::Item(item) => downs(evs.drop_last()).push(item),
            Ev::Used(_) => downs(evs.drop_last()),
        }
    }
}

/// What went up with the facts taken out: the data, and each count that
/// follows a piece of data.
pub open spec fn data<T, F>(evs: Seq<Ev<Rise<T, F>>>) -> Seq<Ev<T>>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        let before = evs.drop_last();
        match evs.last() {
            Ev::Item(Rise::Item(item)) => data(before).push(Ev::Item(item)),
            Ev::Item(Rise::Fact(_)) => data(before),
            Ev::Used(count) => if before.len() > 0 && before.last() is Item
                && before.last()->Item_0 is Fact {
                data(before)
            } else {
                data(before).push(Ev::Used(count))
            },
        }
    }
}

/// The facts that went up, in order.
pub open spec fn facts<T, F>(evs: Seq<Ev<Rise<T, F>>>) -> Seq<F>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        match evs.last() {
            Ev::Item(Rise::Fact(fact)) => facts(evs.drop_last()).push(fact),
            _ => facts(evs.drop_last()),
        }
    }
}

/// The data that went up, in order.
pub open spec fn ups<T, F>(evs: Seq<Ev<Rise<T, F>>>) -> Seq<T> {
    downs(data(evs))
}

/// The bytes of a stream that its taker used: of each piece lent, as
/// many as the count that follows it says.
pub open spec fn taken(evs: Seq<Ev<Bytes>>) -> Seq<u8>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        let before = evs.drop_last();
        match evs.last() {
            Ev::Used(count) => if before.len() > 0 && before.last() is Item
                && before.last()->Item_0 is Lent {
                let lent = before.last()->Item_0->Lent_0;
                taken(before) + lent.take(if count <= lent.len() {
                    count as int
                } else {
                    lent.len() as int
                })
            } else {
                taken(before)
            },
            Ev::Item(_) => taken(before),
        }
    }
}

/// True when the stream's end went by.
pub open spec fn ended(evs: Seq<Ev<Bytes>>) -> bool {
    exists|i: int| 0 <= i < evs.len() && evs[i] == Ev::Item(Bytes::End)
}

/// True when nothing was given after the stream's end or its reset.
pub open spec fn shut(evs: Seq<Ev<Bytes>>) -> bool {
    forall|i: int, j: int|
        #![trigger evs[i], evs[j]]
        0 <= i < j < evs.len() && (evs[i] == Ev::Item(Bytes::End) || evs[i] == Ev::Item(
            Bytes::Reset,
        )) ==> !(evs[j] is Item)
}

/// One direction of a stream: the bytes used by the taker are a prefix
/// of the bytes the far end's taker used of what was written, each once
/// and in order. After the end the two are equal, and after the end or a
/// reset nothing more is given.
pub open spec fn flows(sent: Seq<Ev<Bytes>>, got: Seq<Ev<Bytes>>) -> bool {
    &&& taken(got).is_prefix_of(taken(sent))
    &&& ended(got) ==> ended(sent) && taken(got) == taken(sent)
    &&& shut(got)
}

/// What crossed one direction of a keyed side for one key: its items,
/// and each count that follows one of its items.
pub open spec fn of_key<K, T>(evs: Seq<Ev<Told<K, T>>>, key: K) -> Seq<Ev<T>>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Seq::empty()
    } else {
        let before = evs.drop_last();
        match evs.last() {
            Ev::Item(Told::Item(k, item)) => if k == key {
                of_key(before, key).push(Ev::Item(item))
            } else {
                of_key(before, key)
            },
            Ev::Item(_) => of_key(before, key),
            Ev::Used(count) => if before.len() > 0 && before.last() is Item
                && before.last()->Item_0 is Item && before.last()->Item_0->Item_0 == key {
                of_key(before, key).push(Ev::Used(count))
            } else {
                of_key(before, key)
            },
        }
    }
}

// The kinds.

/// Whole link frames, with facts of type `F` among them.
pub struct Frames<F> {
    pub facts: Option<F>,
}

impl<F> Kind for Frames<F> {
    type Up = Rise<Seq<u8>, F>;

    type Down = Seq<u8>;

    type Key = Unkeyed;

    open spec fn lent() -> bool {
        false
    }

    fn is_lent() -> bool {
        false
    }
}

/// Every frame given at one end is a frame that was taken at the other,
/// whole. Frames may be lost.
impl<F, G> Promise<Frames<G>> for Frames<F> {
    open spec fn promise(near: Hist<Self>, far: Hist<Frames<G>>) -> bool {
        &&& within(downs(far.down), ups(near.up))
        &&& within(downs(near.down), ups(far.up))
    }
}

/// Whole messages with an address.
pub struct Datagrams<Addr, F> {
    pub addr: Option<Addr>,
    pub facts: Option<F>,
}

impl<Addr, F> Kind for Datagrams<Addr, F> {
    type Up = Rise<Datagram<Addr>, F>;

    type Down = Datagram<Addr>;

    type Key = Unkeyed;

    open spec fn lent() -> bool {
        false
    }

    fn is_lent() -> bool {
        false
    }
}

/// Every datagram given at one end is a datagram that was taken at the
/// other, whole and with its address. Datagrams may be lost, repeated, or
/// given in any order.
impl<Addr, F, G> Promise<Datagrams<Addr, G>> for Datagrams<Addr, F> {
    open spec fn promise(near: Hist<Self>, far: Hist<Datagrams<Addr, G>>) -> bool {
        &&& within(downs(far.down), ups(near.up))
        &&& within(downs(near.down), ups(far.up))
    }
}

/// Bytes in order. The side is lent.
pub struct Stream<F> {
    pub facts: Option<F>,
}

impl<F> Kind for Stream<F> {
    type Up = Rise<Bytes, F>;

    type Down = Bytes;

    type Key = Unkeyed;

    open spec fn lent() -> bool {
        true
    }

    fn is_lent() -> bool {
        true
    }
}

/// In each direction, the bytes used by the taker at one end are a
/// prefix of the bytes used of what the other end wrote, each byte once.
/// After the end the two are equal. After the end or a reset nothing more
/// is given.
impl<F, G> Promise<Stream<G>> for Stream<F> {
    open spec fn promise(near: Hist<Self>, far: Hist<Stream<G>>) -> bool {
        &&& flows(far.down, data(near.up))
        &&& flows(near.down, data(far.up))
    }
}

/// Whole typed requests going up and whole typed replies going down.
pub struct Messages<In, Out, F> {
    pub requests: Option<In>,
    pub replies: Option<Out>,
    pub facts: Option<F>,
}

impl<In, Out, F> Kind for Messages<In, Out, F> {
    type Up = Rise<In, F>;

    type Down = Out;

    type Key = Unkeyed;

    open spec fn lent() -> bool {
        false
    }

    fn is_lent() -> bool {
        false
    }
}

/// In each direction, what one end is given is what the other end took:
/// in order, each once. The far end's requests are the near end's
/// replies, and its replies the near end's requests.
impl<In, Out, F, G> Promise<Messages<Out, In, G>> for Messages<In, Out, F> {
    open spec fn promise(near: Hist<Self>, far: Hist<Messages<Out, In, G>>) -> bool {
        &&& in_order(downs(far.down), ups(near.up))
        &&& in_order(downs(near.down), ups(far.up))
    }
}

/// One side of kind `S` for each key.
pub struct Keyed<K, S> {
    pub key: Option<K>,
    pub side: Option<S>,
}

impl<K: Copy, S: Kind> Kind for Keyed<K, S> {
    type Up = Told<K, S::Up>;

    type Down = Told<K, S::Down>;

    type Key = K;

    open spec fn lent() -> bool {
        S::lent()
    }

    fn is_lent() -> bool {
        S::is_lent()
    }
}

/// For each key, what crossed for that key keeps the promise of `S`.
impl<K: Copy, S: Kind, T: Kind> Promise<Keyed<K, T>> for Keyed<K, S> where S: Promise<T> {
    open spec fn promise(near: Hist<Self>, far: Hist<Keyed<K, T>>) -> bool {
        forall|key: K|
            #![auto]
            S::promise(
                Hist::<S> { up: of_key(near.up, key), down: of_key(near.down, key) },
                Hist::<T> { up: of_key(far.up, key), down: of_key(far.down, key) },
            )
    }
}

// What the promises give each other.

/// A side that is in order is also whole or not at all: an engine that
/// needs frames below can be given messages.
pub proof fn in_order_is_within<T>(sent: Seq<T>, got: Seq<T>)
    requires
        in_order(sent, got),
    ensures
        within(sent, got),
{
    assert forall|i: int| 0 <= i < got.len() implies sent.contains(#[trigger] got[i]) by {
        assert(sent[i] == got[i]);
    }
}

/// Two hops that each lose, repeat and reorder give one hop that does.
pub proof fn within_twice<T>(sent: Seq<T>, between: Seq<T>, got: Seq<T>)
    requires
        within(sent, between),
        within(between, got),
    ensures
        within(sent, got),
{
    assert forall|i: int| 0 <= i < got.len() implies sent.contains(#[trigger] got[i]) by {
        let at = choose|at: int| 0 <= at < between.len() && between[at] == got[i];
        assert(sent.contains(between[at]));
    }
}

/// Two hops in order give one hop in order.
pub proof fn in_order_twice<T>(sent: Seq<T>, between: Seq<T>, got: Seq<T>)
    requires
        in_order(sent, between),
        in_order(between, got),
    ensures
        in_order(sent, got),
{
}

// The machine.

/// Whether a machine takes an input on one side.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Copy)]
pub enum Takes<K: Copy> {
    Nothing,
    Next,
    Key(K),
}

/// What a machine would give on one side if pulled without a name.
#[derive(Clone, Copy)]
pub enum Gives {
    Nothing,
    Item,
    Fact,
}

/// One side of a machine, as it stands after a step.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Copy)]
pub struct Side<K: Copy> {
    pub takes: Takes<K>,
    pub gives: Gives,
}

/// What a machine says after every step.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Copy)]
pub struct Next<L: Copy, U: Copy> {
    pub at: Option<u64>,
    pub more: bool,
    pub done: bool,
    pub below: Side<L>,
    pub above: Side<U>,
}

/// What a machine is stepped with besides its input.
pub struct Cx {
    pub now: u64,
    pub work: u32,
}

/// One input to a machine.
pub enum Input<L: Kind, U: Kind> {
    Below(L::Up),
    Above(U::Down),
    Time,
    Retry,
    PullDown(Option<L::Key>),
    PullUp(Option<U::Key>),
    UsedBelow(usize),
    UsedAbove(usize),
}

/// What a pull gave.
pub enum Gave<L: Kind, U: Kind> {
    Nothing,
    Down(L::Down),
    Up(U::Up),
}

/// What a step returns.
pub struct Output<L: Kind, U: Kind> {
    pub gave: Gave<L, U>,
    pub used: usize,
    pub next: Next<L::Key, U::Key>,
}

/// One step of a machine: what it was given and what it returned.
pub ghost struct Step<L: Kind, U: Kind> {
    pub input: Input<L, U>,
    pub out: Output<L, U>,
}

/// A machine gives only in answer to a pull, and in the pull's direction.
pub open spec fn answers<L: Kind, U: Kind>(input: Input<L, U>, out: Output<L, U>) -> bool {
    match input {
        Input::PullDown(_) => !(out.gave is Up),
        Input::PullUp(_) => !(out.gave is Down),
        _ => out.gave is Nothing,
    }
}

/// What one step took from below.
pub open spec fn below_up_of<L: Kind, U: Kind>(step: Step<L, U>) -> Seq<Ev<L::Up>> {
    match step.input {
        Input::Below(item) => if L::lent() {
            seq![Ev::Item(item), Ev::Used(step.out.used)]
        } else {
            seq![Ev::Item(item)]
        },
        _ => Seq::empty(),
    }
}

/// What one step gave down, or heard was used of what it gave down.
pub open spec fn below_down_of<L: Kind, U: Kind>(step: Step<L, U>) -> Seq<Ev<L::Down>> {
    match step.input {
        Input::UsedBelow(count) => seq![Ev::Used(count)],
        _ => match step.out.gave {
            Gave::Down(item) => seq![Ev::Item(item)],
            _ => Seq::empty(),
        },
    }
}

/// What one step gave up, or heard was used of what it gave up.
pub open spec fn above_up_of<L: Kind, U: Kind>(step: Step<L, U>) -> Seq<Ev<U::Up>> {
    match step.input {
        Input::UsedAbove(count) => seq![Ev::Used(count)],
        _ => match step.out.gave {
            Gave::Up(item) => seq![Ev::Item(item)],
            _ => Seq::empty(),
        },
    }
}

/// What one step took from above.
pub open spec fn above_down_of<L: Kind, U: Kind>(step: Step<L, U>) -> Seq<Ev<U::Down>> {
    match step.input {
        Input::Above(item) => if U::lent() {
            seq![Ev::Item(item), Ev::Used(step.out.used)]
        } else {
            seq![Ev::Item(item)]
        },
        _ => Seq::empty(),
    }
}

pub open spec fn below_up<L: Kind, U: Kind>(log: Seq<Step<L, U>>) -> Seq<Ev<L::Up>>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        below_up(log.drop_last()) + below_up_of(log.last())
    }
}

pub open spec fn below_down<L: Kind, U: Kind>(log: Seq<Step<L, U>>) -> Seq<Ev<L::Down>>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        below_down(log.drop_last()) + below_down_of(log.last())
    }
}

pub open spec fn above_up<L: Kind, U: Kind>(log: Seq<Step<L, U>>) -> Seq<Ev<U::Up>>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        above_up(log.drop_last()) + above_up_of(log.last())
    }
}

pub open spec fn above_down<L: Kind, U: Kind>(log: Seq<Step<L, U>>) -> Seq<Ev<U::Down>>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        above_down(log.drop_last()) + above_down_of(log.last())
    }
}

/// The history of a machine's lower side.
pub open spec fn below<L: Kind, U: Kind>(log: Seq<Step<L, U>>) -> Hist<L> {
    Hist { up: below_up(log), down: below_down(log) }
}

/// The history of a machine's upper side.
pub open spec fn above<L: Kind, U: Kind>(log: Seq<Step<L, U>>) -> Hist<U> {
    Hist { up: above_up(log), down: above_down(log) }
}

/// One more step adds exactly that step's crossings to each history.
pub proof fn stepped<L: Kind, U: Kind>(log: Seq<Step<L, U>>, step: Step<L, U>)
    ensures
        below_up(log.push(step)) == below_up(log) + below_up_of(step),
        below_down(log.push(step)) == below_down(log) + below_down_of(step),
        above_up(log.push(step)) == above_up(log) + above_up_of(step),
        above_down(log.push(step)) == above_down(log) + above_down_of(step),
{
    assert(log.push(step).drop_last() =~= log);
}

/// A state machine: a struct and one function.
pub trait Machine: Sized {
    type Lower: Kind;

    type Upper: Kind;

    /// What holds of the machine between steps.
    spec fn inv(&self) -> bool;

    /// Every step the machine has taken, in order.
    spec fn log(&self) -> Seq<Step<Self::Lower, Self::Upper>>;

    fn step(&mut self, cx: &mut Cx, input: Input<Self::Lower, Self::Upper>) -> (out: Output<
        Self::Lower,
        Self::Upper,
    >)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).log() == old(self).log().push(Step { input, out }),
            answers(input, out),
            final(cx).work <= old(cx).work,
            final(cx).now == old(cx).now,
    ;
}

/// A machine proved alone against the kinds on its two sides, with
/// `Far` the machine at the other end: if the side below keeps its
/// kind's promise, the side above keeps its own.
pub trait Keeps<Far: Machine>: Machine where
    Self::Lower: Promise<Far::Lower>,
    Self::Upper: Promise<Far::Upper>,
 {
    proof fn keeps(near: &Self, far: &Far)
        requires
            near.inv(),
            far.inv(),
            <Self::Lower as Promise<Far::Lower>>::promise(below(near.log()), below(far.log())),
        ensures
            <Self::Upper as Promise<Far::Upper>>::promise(above(near.log()), above(far.log())),
    ;
}

// Over.

/// The pull a container makes for one direction of one side.
pub open spec fn pulls<K: Copy>(takes: Takes<K>, gives: Gives) -> Option<Option<K>> {
    match (takes, gives) {
        (_, Gives::Fact) => Some(None),
        (Takes::Next, Gives::Item) => Some(None),
        (Takes::Key(_), Gives::Item) => Some(None),
        (Takes::Key(key), Gives::Nothing) => Some(Some(key)),
        (Takes::Nothing, Gives::Item) => None,
        (Takes::Nothing, Gives::Nothing) => None,
        (Takes::Next, Gives::Nothing) => None,
    }
}

pub fn pull<K: Copy>(takes: Takes<K>, gives: Gives) -> (pick: Option<Option<K>>)
    ensures
        pick == pulls(takes, gives),
{
    match (takes, gives) {
        (_, Gives::Fact) => Some(None),
        (Takes::Next, Gives::Item) => Some(None),
        (Takes::Key(_), Gives::Item) => Some(None),
        (Takes::Key(key), Gives::Nothing) => Some(Some(key)),
        (Takes::Nothing, Gives::Item) => None,
        (Takes::Nothing, Gives::Nothing) => None,
        (Takes::Next, Gives::Nothing) => None,
    }
}

/// Backpressure: data is never pulled for a taker that takes nothing,
/// and a fact is always pulled.
pub proof fn pull_is_backpressure<K: Copy>(takes: Takes<K>, gives: Gives)
    ensures
        takes is Nothing && !(gives is Fact) ==> pulls(takes, gives) is None,
        gives is Fact ==> pulls(takes, gives) == Some(None::<K>),
        gives is Nothing && !(takes is Key) ==> pulls(takes, gives) is None,
{
}

/// The earlier of two times a part may want.
pub open spec fn earlier_of(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(a), Some(b)) => Some(if a <= b {
            a
        } else {
            b
        }),
        (Some(a), None) => Some(a),
        (None, b) => b,
    }
}

pub fn earlier(a: Option<u64>, b: Option<u64>) -> (at: Option<u64>)
    ensures
        at == earlier_of(a, b),
{
    match (a, b) {
        (Some(a), Some(b)) => Some(if a <= b {
            a
        } else {
            b
        }),
        (Some(a), None) => Some(a),
        (None, b) => b,
    }
}

/// The time `Over` reports is a time one of its parts wants, and no part
/// wants an earlier one.
pub proof fn earlier_is_the_earliest(a: Option<u64>, b: Option<u64>)
    ensures
        earlier_of(a, b) is None <==> a is None && b is None,
        earlier_of(a, b) is Some ==> earlier_of(a, b) == a || earlier_of(a, b) == b,
        a is Some ==> earlier_of(a, b) is Some && earlier_of(a, b)->Some_0 <= a->Some_0,
        b is Some ==> earlier_of(a, b) is Some && earlier_of(a, b)->Some_0 <= b->Some_0,
{
}

pub fn due<L: Copy, U: Copy>(next: &Next<L, U>, now: u64) -> bool {
    next.more || match next.at {
        Some(at) => at <= now,
        None => false,
    }
}

pub fn start<L: Copy, U: Copy>() -> Next<L, U> {
    Next {
        at: None,
        more: true,
        done: false,
        below: Side { takes: Takes::Nothing, gives: Gives::Nothing },
        above: Side { takes: Takes::Nothing, gives: Gives::Nothing },
    }
}

/// `upper` over `lower`: `core/src/over.rs`, with the log of its own
/// steps beside it.
pub struct Over<U: Machine, L: Machine> {
    pub upper: U,
    pub lower: L,
    pub upper_next: Next<<U::Lower as Kind>::Key, <U::Upper as Kind>::Key>,
    pub lower_next: Next<<L::Lower as Kind>::Key, <L::Upper as Kind>::Key>,
    pub left: bool,
    pub log: Ghost<Seq<Step<L::Lower, U::Upper>>>,
}

impl<U, L> Over<U, L> where L: Machine, U: Machine<Lower = L::Upper> {
    /// The side between the two parts has one history: what the lower
    /// part gave up is what the upper part took from below, and what the
    /// upper part gave down is what the lower part took from above.
    pub open spec fn carried(&self) -> bool {
        &&& self.lower.inv()
        &&& self.upper.inv()
        &&& above(self.lower.log()) == below(self.upper.log())
    }

    /// The outer sides of the two parts are as they were in `before`.
    pub open spec fn outside_as(&self, before: &Self) -> bool {
        &&& below(self.lower.log()) == below(before.lower.log())
        &&& above(self.upper.log()) == above(before.upper.log())
        &&& self.log == before.log
    }

    pub fn new(upper: U, lower: L) -> (over: Self)
        requires
            upper.inv(),
            lower.inv(),
            upper.log().len() == 0,
            lower.log().len() == 0,
        ensures
            over.inv(),
            over.log().len() == 0,
    {
        Over {
            upper,
            lower,
            upper_next: start(),
            lower_next: start(),
            left: false,
            log: Ghost(Seq::empty()),
        }
    }

    /// Carries what can be carried between the two parts, one thing down
    /// and one thing up in turn, until neither direction can move or the
    /// turn's work is spent.
    fn settle(&mut self, cx: &mut Cx)
        requires
            old(self).carried(),
        ensures
            final(self).carried(),
            final(self).outside_as(old(self)),
            final(cx).work <= old(cx).work,
            final(cx).now == old(cx).now,
    {
        loop
            invariant
                self.carried(),
                self.outside_as(old(self)),
                cx.work <= old(cx).work,
                cx.now == old(cx).now,
            decreases cx.work,
        {
            let down = pull(self.lower_next.above.takes, self.upper_next.below.gives);
            if let Some(pick) = down {
                if cx.work == 0 {
                    self.left = true;
                    return ;
                }
                cx.work = cx.work - 1;
                let ghost upper_log = self.upper.log();
                let gave = self.upper.step(cx, Input::PullDown(pick));
                proof {
                    stepped(upper_log, Step { input: Input::PullDown(pick), out: gave });
                }
                self.upper_next = gave.next;
                if let Gave::Down(item) = gave.gave {
                    let ghost lower_log = self.lower.log();
                    let ghost upper_log = self.upper.log();
                    let took = self.lower.step(cx, Input::Above(item));
                    proof {
                        stepped(lower_log, Step { input: Input::Above(item), out: took });
                    }
                    self.lower_next = took.next;
                    if <L::Upper as Kind>::is_lent() {
                        let told = self.upper.step(cx, Input::UsedBelow(took.used));
                        proof {
                            stepped(
                                upper_log,
                                Step { input: Input::UsedBelow(took.used), out: told },
                            );
                        }
                        self.upper_next = told.next;
                    }
                    assert(above_down(self.lower.log()) =~= below_down(self.upper.log()));
                }
            }
            let up = pull(self.upper_next.below.takes, self.lower_next.above.gives);
            if let Some(pick) = up {
                if cx.work == 0 {
                    self.left = true;
                    return ;
                }
                cx.work = cx.work - 1;
                let ghost lower_log = self.lower.log();
                let gave = self.lower.step(cx, Input::PullUp(pick));
                proof {
                    stepped(lower_log, Step { input: Input::PullUp(pick), out: gave });
                }
                self.lower_next = gave.next;
                if let Gave::Up(item) = gave.gave {
                    let ghost upper_log = self.upper.log();
                    let ghost lower_log = self.lower.log();
                    let took = self.upper.step(cx, Input::Below(item));
                    proof {
                        stepped(upper_log, Step { input: Input::Below(item), out: took });
                    }
                    self.upper_next = took.next;
                    if <L::Upper as Kind>::is_lent() {
                        let told = self.lower.step(cx, Input::UsedAbove(took.used));
                        proof {
                            stepped(
                                lower_log,
                                Step { input: Input::UsedAbove(took.used), out: told },
                            );
                        }
                        self.lower_next = told.next;
                    }
                    assert(above_up(self.lower.log()) =~= below_up(self.upper.log()));
                }
            }
            if down.is_none() && up.is_none() {
                self.left = false;
                return ;
            }
        }
    }
}

impl<U, L> Machine for Over<U, L> where L: Machine, U: Machine<Lower = L::Upper> {
    type Lower = L::Lower;

    type Upper = U::Upper;

    /// The middle side has one history, and the outer sides of `Over`
    /// are the outer sides of its parts.
    open spec fn inv(&self) -> bool {
        &&& self.carried()
        &&& below(self.log@) == below(self.lower.log())
        &&& above(self.log@) == above(self.upper.log())
    }

    open spec fn log(&self) -> Seq<Step<Self::Lower, Self::Upper>> {
        self.log@
    }

    fn step(&mut self, cx: &mut Cx, input: Input<Self::Lower, Self::Upper>) -> (out: Output<
        Self::Lower,
        Self::Upper,
    >) {
        let ghost given = input;
        let ghost lower_log = self.lower.log();
        let ghost upper_log = self.upper.log();
        let mut gave = Gave::Nothing;
        let mut used = 0;
        match input {
            Input::Below(item) => {
                let out = self.lower.step(cx, Input::Below(item));
                proof {
                    stepped(lower_log, Step { input: Input::Below(item), out });
                }
                self.lower_next = out.next;
                used = out.used;
            },
            Input::Above(item) => {
                let out = self.upper.step(cx, Input::Above(item));
                proof {
                    stepped(upper_log, Step { input: Input::Above(item), out });
                }
                self.upper_next = out.next;
                used = out.used;
            },
            Input::Time => {
                if due(&self.lower_next, cx.now) {
                    let out = self.lower.step(cx, Input::Time);
                    proof {
                        stepped(lower_log, Step { input: Input::Time, out });
                    }
                    self.lower_next = out.next;
                }
                if due(&self.upper_next, cx.now) {
                    let out = self.upper.step(cx, Input::Time);
                    proof {
                        stepped(upper_log, Step { input: Input::Time, out });
                    }
                    self.upper_next = out.next;
                }
            },
            Input::Retry => {
                let out = self.lower.step(cx, Input::Retry);
                proof {
                    stepped(lower_log, Step { input: Input::Retry, out });
                }
                self.lower_next = out.next;
                let out = self.upper.step(cx, Input::Retry);
                proof {
                    stepped(upper_log, Step { input: Input::Retry, out });
                }
                self.upper_next = out.next;
            },
            Input::PullDown(pick) => {
                let out = self.lower.step(cx, Input::PullDown(pick));
                proof {
                    stepped(lower_log, Step { input: Input::PullDown(pick), out });
                }
                self.lower_next = out.next;
                if let Gave::Down(item) = out.gave {
                    gave = Gave::Down(item);
                }
            },
            Input::PullUp(pick) => {
                let out = self.upper.step(cx, Input::PullUp(pick));
                proof {
                    stepped(upper_log, Step { input: Input::PullUp(pick), out });
                }
                self.upper_next = out.next;
                if let Gave::Up(item) = out.gave {
                    gave = Gave::Up(item);
                }
            },
            Input::UsedBelow(count) => {
                let out = self.lower.step(cx, Input::UsedBelow(count));
                proof {
                    stepped(lower_log, Step { input: Input::UsedBelow(count), out });
                }
                self.lower_next = out.next;
            },
            Input::UsedAbove(count) => {
                let out = self.upper.step(cx, Input::UsedAbove(count));
                proof {
                    stepped(upper_log, Step { input: Input::UsedAbove(count), out });
                }
                self.upper_next = out.next;
            },
        }
        let ghost entered = *self;
        self.settle(cx);
        let (lower, upper) = (self.lower_next, self.upper_next);
        let out = Output {
            gave,
            used,
            next: Next {
                at: earlier(lower.at, upper.at),
                more: self.left || lower.more || upper.more,
                done: lower.done && upper.done,
                below: lower.below,
                above: upper.above,
            },
        };
        proof {
            stepped(self.log@, Step { input: given, out });
            self.log = Ghost(self.log@.push(Step { input: given, out }));
        }
        out
    }
}

/// The rule. If the lower machine keeps its upper kind's promise, and
/// the upper machine, given that promise below, keeps its own above,
/// then `Over` keeps the upper machine's promise. `P0`, `P1` and `P2`
/// are the promises of the bottom, the middle and the top side, about
/// the near end `near` and the far end `far`.
pub proof fn over_keeps<U, L, V, M>(
    near: &Over<U, L>,
    far: &Over<V, M>,
    p0: spec_fn(Hist<L::Lower>, Hist<M::Lower>) -> bool,
    p1: spec_fn(Hist<L::Upper>, Hist<M::Upper>) -> bool,
    p2: spec_fn(Hist<U::Upper>, Hist<V::Upper>) -> bool,
) where L: Machine, U: Machine<Lower = L::Upper>, M: Machine, V: Machine<Lower = M::Upper>
    requires
        near.inv(),
        far.inv(),
        p0(below(near.lower.log()), below(far.lower.log())) ==> p1(
            above(near.lower.log()),
            above(far.lower.log()),
        ),
        p1(below(near.upper.log()), below(far.upper.log())) ==> p2(
            above(near.upper.log()),
            above(far.upper.log()),
        ),
    ensures
        p0(below(near.log()), below(far.log())) ==> p2(above(near.log()), above(far.log())),
{
}

/// The rule, read from the types: `Over` of two machines that were each
/// proved alone is a machine proved against the kinds on its own two
/// sides.
impl<U, L, V, M> Keeps<Over<V, M>> for Over<U, L> where
    L: Machine,
    U: Machine<Lower = L::Upper>,
    M: Machine,
    V: Machine<Lower = M::Upper>,
    L: Keeps<M>,
    U: Keeps<V>,
    L::Lower: Promise<M::Lower>,
    L::Upper: Promise<M::Upper>,
    U::Upper: Promise<V::Upper>,
 {
    proof fn keeps(near: &Self, far: &Over<V, M>) {
        L::keeps(&near.lower, &far.lower);
        U::keeps(&near.upper, &far.upper);
    }
}

/// A stack's property follows from its type: three machines, each proved
/// alone, stacked at both ends. Nothing is proved here but by the rule.
pub proof fn a_stack_follows_from_its_type<A, B, C, D, E, G>(
    near: &Over<A, Over<B, C>>,
    far: &Over<D, Over<E, G>>,
) where
    C: Machine,
    B: Machine<Lower = C::Upper>,
    A: Machine<Lower = B::Upper>,
    G: Machine,
    E: Machine<Lower = G::Upper>,
    D: Machine<Lower = E::Upper>,
    C: Keeps<G>,
    B: Keeps<E>,
    A: Keeps<D>,
    C::Lower: Promise<G::Lower>,
    C::Upper: Promise<G::Upper>,
    B::Upper: Promise<E::Upper>,
    A::Upper: Promise<D::Upper>,

    requires
        near.inv(),
        far.inv(),
        <C::Lower as Promise<G::Lower>>::promise(below(near.log()), below(far.log())),
    ensures
        <A::Upper as Promise<D::Upper>>::promise(above(near.log()), above(far.log())),
{
    <Over<A, Over<B, C>> as Keeps<Over<D, Over<E, G>>>>::keeps(near, far);
}

// A machine that keeps the contract, so the contract can be kept.

/// A machine that takes what it is given and gives nothing.
pub struct Sink<L: Kind, U: Kind> {
    pub log: Ghost<Seq<Step<L, U>>>,
}

impl<L: Kind, U: Kind> Machine for Sink<L, U> {
    type Lower = L;

    type Upper = U;

    /// It has given nothing.
    open spec fn inv(&self) -> bool {
        &&& downs(above_up(self.log@)).len() == 0
        &&& downs(below_down(self.log@)).len() == 0
    }

    open spec fn log(&self) -> Seq<Step<L, U>> {
        self.log@
    }

    fn step(&mut self, cx: &mut Cx, input: Input<L, U>) -> (out: Output<L, U>) {
        let out = Output { gave: Gave::Nothing, used: 0, next: start() };
        proof {
            stepped(self.log@, Step { input, out });
            used_adds_no_item(above_up(self.log@), above_up_of(Step { input, out }));
            used_adds_no_item(below_down(self.log@), below_down_of(Step { input, out }));
            self.log = Ghost(self.log@.push(Step { input, out }));
        }
        out
    }
}

/// Counts are not items.
pub proof fn used_adds_no_item<T>(evs: Seq<Ev<T>>, more: Seq<Ev<T>>)
    requires
        more.len() == 0 || (more.len() == 1 && more[0] is Used),
    ensures
        downs(evs + more) == downs(evs),
{
    if more.len() == 0 {
        assert(evs + more =~= evs);
    } else {
        assert((evs + more).drop_last() =~= evs);
    }
}

/// Nothing went up when no data did.
pub proof fn no_data_no_ups<T, F>(evs: Seq<Ev<Rise<T, F>>>)
    requires
        downs(evs).len() == 0,
    ensures
        ups(evs).len() == 0,
    decreases evs.len(),
{
    if evs.len() > 0 {
        let before = evs.drop_last();
        no_data_no_ups(before);
        if evs.last() is Used {
            let with_count = data(before).push(Ev::<T>::Used(evs.last()->Used_0));
            assert(with_count.drop_last() =~= data(before));
        }
    }
}

/// A machine that gives nothing keeps the promise of frames above it,
/// whatever is below: nothing it gave is anything but a frame that was
/// taken.
impl<L: Kind, M: Kind, F, G> Keeps<Sink<M, Frames<G>>> for Sink<L, Frames<F>> where
    L: Promise<M>,
 {
    proof fn keeps(near: &Self, far: &Sink<M, Frames<G>>) {
        no_data_no_ups(above_up(near.log@));
        no_data_no_ups(above_up(far.log@));
    }
}

} // verus!
