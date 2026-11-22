//! Layers joined by calls: a stack the compiler fuses into one pass.
//!
//! A [`Layer`] is one protocol's machine, written alone: it never names the
//! layer above or below it. Octets that arrive are read where they lie: a
//! layer reads its header and answers the range of the same octets it hands
//! up, with what it says of them, and the layer above reads that range in
//! the same call. A layer that gathers a unit from several arrivals (IP's
//! reassembly) keeps it in its own memory and hands up a range of that
//! instead ([`Arrival::Held`]): the layer above reads it through
//! [`Layer::held`] in the same call, and the layer is told when it may let
//! the unit go ([`Layer::release`]). Octets that leave are written in
//! place, top first: the upper layer writes its unit at the offset the
//! lower layers' headers need, then each lower layer writes its header in
//! front. Nothing is held between two layers, so nothing is copied between
//! them.
//!
//! [`Chain`] joins a lower and an upper layer into one layer, and [`Pair`]
//! joins two upper layers over one lower by what the lower says of each
//! arrival. Both are generic and small, so a whole stack monomorphizes into
//! one function per entry point: one call for a frame that arrives, one
//! for the length of the next frame to send and one to write it. A layer
//! is swapped by changing a type parameter.
//!
//! Sending takes two calls, because a device asks the length of a frame
//! before it hands out the buffer to write it into: `prepare` answers the
//! next output's length and changes nothing a later `prepare` would see
//! differently, and `emit` writes exactly that output and records that it
//! went.

// The joins are the seams the compiler fuses: each is a few lines of glue,
// and the whole stack is one pass only if every one of them is inlined.
#![allow(
    clippy::inline_always,
    reason = "the joins must inline: the fused pass is the design"
)]

use crate::Routed;

/// A layer of a stack, as calls. Times are milliseconds; `u64::MAX` is
/// never.
pub trait Layer {
    /// What the layer below says of the octets it hands this layer.
    type Below;
    /// What this layer says of the octets it hands up.
    type Above;
    /// What the layer above asks of this layer with a unit it sends.
    type Request;
    /// What this layer asks of the layer below with a unit it sends.
    type Requested;
    /// Why this layer refuses octets the layer below handed it.
    type Refusal;
    /// Why the layer above refuses octets this layer handed it.
    type UpperRefusal;

    /// Takes the octets `octets` from below, with what the layer below
    /// says of them.
    fn arrive(
        &mut self,
        now: u64,
        below: &Self::Below,
        octets: &[u8],
    ) -> Arrival<Self::Above, Self::Refusal>;

    /// The layer above refused the octets this layer handed up from the
    /// unit `octets` (the whole unit as this layer took it), for `why`.
    fn refused(&mut self, now: u64, below: &Self::Below, octets: &[u8], why: Self::UpperRefusal);

    /// The unit this layer holds in its own memory, a range of which it
    /// handed up with [`Arrival::Held`]; empty when it holds none.
    fn held(&self) -> &[u8];

    /// The layer above refused the octets this layer handed up from the
    /// unit it holds ([`Layer::held`]), for `why`.
    fn refused_held(&mut self, now: u64, why: Self::UpperRefusal);

    /// The layer above is done with the unit this layer handed up with
    /// [`Arrival::Held`]: this layer may let it go.
    fn release(&mut self);

    /// The header this layer writes in front of a unit the layer above
    /// sends with `request`, its length and what it asks of the layer
    /// below; `None` while it cannot send it now (an address not yet
    /// resolved).
    fn header(&self, request: &Self::Request) -> Option<Header<Self::Requested>>;

    /// The layer above has a unit for `request` that `header` refused:
    /// this layer starts what lets it send it (a resolution).
    fn want(&mut self, now: u64, request: &Self::Request);

    /// This layer's own next output, if it owes one at `now`: its length
    /// and what it asks of the layer below. Changes nothing `emit` does not
    /// confirm.
    fn prepare(&mut self, now: u64) -> Option<Header<Self::Requested>>;

    /// Writes the output `prepare` answered into `out`, exactly as long,
    /// and records that it went.
    fn emit(&mut self, now: u64, out: &mut [u8]);

    /// Writes this layer's header for `request` into the front of `out`,
    /// whose rest holds the unit the layer above wrote; `out` is as long as
    /// `header`'s length and that unit together.
    fn wrap(&mut self, now: u64, request: &Self::Request, out: &mut [u8]);

    /// The earliest time this layer has work with no input.
    fn wake(&self) -> u64;
}

/// The request of a layer that no layer above sends a unit through.
///
/// Such a layer is the top of a stack: a transport, whose rows take the
/// calls of the layer above as calls of their own. The type has no value,
/// so no `header`, `want` or `wrap` is ever asked of such a layer.
pub enum NoUnit {}

/// What a layer did with octets from below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arrival<A, R> {
    /// Kept or dropped here: nothing goes up.
    Done,
    /// `octets[start..end]` go up, with what this layer says of them.
    Up(Range<A>),
    /// `held()[start..end]` go up, from the unit this layer holds in its
    /// own memory ([`Layer::held`]), with what it says of them. The unit
    /// stays held until [`Layer::release`].
    Held(Range<A>),
    /// Refused, for the layer below to answer.
    Refused(R),
}

/// A range of the octets a layer took, and what it says of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range<A> {
    /// The first octet.
    pub start: usize,
    /// One past the last.
    pub end: usize,
    /// What the layer says of them.
    pub said: A,
}

/// A length, and what goes with it to the layer below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header<R> {
    /// The octets: a header's, or a whole output's.
    pub len: usize,
    /// What the layer asks of the layer below.
    pub requested: R,
}

/// Which output a chain prepared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pending<R> {
    /// None.
    Nothing,
    /// The lower layer's own.
    Lower,
    /// The upper layer's, under the lower layer's header of `header`
    /// octets, sent with `request`.
    Upper {
        /// The lower layer's header length.
        header: usize,
        /// What the upper layer asks of the lower.
        request: R,
    },
}

/// Where the unit a chain last handed on up lies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holder {
    /// In the octets that arrived: the chain holds nothing.
    Arrival,
    /// In the unit the lower layer holds ([`Layer::held`]).
    Lower,
    /// In the unit the upper layer holds.
    Upper,
}

/// A lower and an upper layer, joined, as one layer.
///
/// The two must fit, and the type says so where the chain is written: the
/// upper layer takes what the lower hands up, asks of it what it takes
/// from above, and refuses with what it answers. Two layers in the wrong
/// order are no chain.
pub struct Chain<L, U>
where
    L: Layer,
    U: Layer<Below = L::Above, Requested = L::Request, Refusal = L::UpperRefusal>,
{
    /// The lower layer.
    pub lower: L,
    /// The upper layer.
    pub upper: U,
    /// What `prepare` chose.
    pub pending: Pending<U::Requested>,
    /// The range of the last arrival the upper layer handed on up, and what
    /// the lower layer said of it: where a refusal from above the chain is
    /// answered.
    pub passed: Option<Range<L::Above>>,
    /// Where the unit the chain last handed on up lies: in the arriving
    /// octets (and `passed` is a range of them), or in a unit one of the
    /// two layers holds.
    pub holder: Holder,
}

impl<L, U> Chain<L, U>
where
    L: Layer,
    U: Layer<Below = L::Above, Requested = L::Request, Refusal = L::UpperRefusal>,
{
    /// The two layers joined.
    pub const fn new(lower: L, upper: U) -> Self {
        Self {
            lower,
            upper,
            pending: Pending::Nothing,
            passed: None,
            holder: Holder::Arrival,
        }
    }
}

/// An arrival through two layers: the lower layer's, then the upper
/// layer's on the range the lower handed up, in the same call.
///
/// When the upper layer hands the unit on up, the lower layer's range is
/// kept in `passed`, so a refusal from further up reaches the upper layer
/// with the octets it read. A unit the lower layer holds is read through
/// [`Layer::held`] and released once the upper layer is done with it;
/// when the upper layer hands it on up, the answer is [`Arrival::Held`],
/// `holder` says whose memory it lies in, and the caller releases it.
#[inline(always)]
pub fn arrive_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    passed: &mut Option<Range<L::Above>>,
    holder: &mut Holder,
    now: u64,
    below: &L::Below,
    octets: &[u8],
) -> Arrival<U::Above, L::Refusal>
where
    L: Layer,
    U: Layer<Below = L::Above, Refusal = L::UpperRefusal>,
{
    match lower.arrive(now, below, octets) {
        Arrival::Up(range) => {
            let start = range.start;
            match upper.arrive(now, &range.said, &octets[start..range.end]) {
                Arrival::Up(inner) => {
                    *passed = Some(range);
                    Arrival::Up(Range {
                        start: start + inner.start,
                        end: start + inner.end,
                        said: inner.said,
                    })
                }
                Arrival::Held(inner) => {
                    *holder = Holder::Upper;
                    Arrival::Held(inner)
                }
                Arrival::Refused(why) => {
                    lower.refused(now, below, octets, why);
                    Arrival::Done
                }
                Arrival::Done => Arrival::Done,
            }
        }
        Arrival::Held(range) => arrive_held(lower, upper, passed, holder, now, range),
        Arrival::Refused(why) => Arrival::Refused(why),
        Arrival::Done => Arrival::Done,
    }
}

/// The upper layer's arrival on the range `range` of the unit the lower
/// layer holds: the lower layer lets the unit go once the upper is done
/// with it, unless the upper hands it on up from there.
#[cold]
#[inline(never)]
fn arrive_held<L, U>(
    lower: &mut L,
    upper: &mut U,
    passed: &mut Option<Range<L::Above>>,
    holder: &mut Holder,
    now: u64,
    range: Range<L::Above>,
) -> Arrival<U::Above, L::Refusal>
where
    L: Layer,
    U: Layer<Below = L::Above, Refusal = L::UpperRefusal>,
{
    let start = range.start;
    let answer = upper.arrive(now, &range.said, &lower.held()[start..range.end]);
    match answer {
        Arrival::Up(inner) => {
            *passed = Some(range);
            *holder = Holder::Lower;
            Arrival::Held(Range {
                start: start + inner.start,
                end: start + inner.end,
                said: inner.said,
            })
        }
        Arrival::Held(inner) => {
            lower.release();
            *holder = Holder::Upper;
            Arrival::Held(inner)
        }
        Arrival::Refused(why) => {
            lower.refused_held(now, why);
            lower.release();
            Arrival::Done
        }
        Arrival::Done => {
            lower.release();
            Arrival::Done
        }
    }
}

/// The header two layers write in front of a unit the upper one's upper
/// sends with `request`: the upper layer's, then the lower layer's for what
/// the upper asks of it.
#[inline(always)]
pub fn header_through<L, U>(
    lower: &L,
    upper: &U,
    request: &U::Request,
) -> Option<Header<L::Requested>>
where
    L: Layer,
    U: Layer<Requested = L::Request>,
{
    let Some(inner) = upper.header(request) else {
        return None;
    };
    let Some(outer) = lower.header(&inner.requested) else {
        return None;
    };
    Some(Header {
        len: outer.len + inner.len,
        requested: outer.requested,
    })
}

/// The next output of two layers: the lower layer's own first, else the
/// upper layer's under the lower layer's header.
///
/// When the lower layer
/// cannot send the upper's output yet, it is told (`want`), and its own
/// output, if that made one, goes instead.
#[inline(always)]
pub fn prepare_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    pending: &mut Pending<U::Requested>,
    now: u64,
) -> Option<Header<L::Requested>>
where
    L: Layer,
    U: Layer<Requested = L::Request>,
{
    if let Some(own) = lower.prepare(now) {
        *pending = Pending::Lower;
        return Some(own);
    }
    let Some(unit) = upper.prepare(now) else {
        *pending = Pending::Nothing;
        return None;
    };
    if let Some(outer) = lower.header(&unit.requested) {
        *pending = Pending::Upper {
            header: outer.len,
            request: unit.requested,
        };
        return Some(Header {
            len: outer.len + unit.len,
            requested: outer.requested,
        });
    }
    lower.want(now, &unit.requested);
    prepare_lower(lower, pending, now)
}

/// The lower layer's own output, after it was told what the upper layer
/// waits for.
#[inline(always)]
fn prepare_lower<L: Layer, R>(
    lower: &mut L,
    pending: &mut Pending<R>,
    now: u64,
) -> Option<Header<L::Requested>> {
    if let Some(own) = lower.prepare(now) {
        *pending = Pending::Lower;
        Some(own)
    } else {
        *pending = Pending::Nothing;
        None
    }
}

/// Writes the output `prepare_through` chose into `out`: the lower
/// layer's own, or the upper layer's unit behind the lower layer's header,
/// then that header.
#[inline(always)]
pub fn emit_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    pending: &mut Pending<U::Requested>,
    now: u64,
    out: &mut [u8],
) where
    L: Layer,
    U: Layer<Requested = L::Request>,
{
    match pending {
        Pending::Lower => lower.emit(now, out),
        Pending::Upper { header, request } => {
            upper.emit(now, &mut out[*header..]);
            lower.wrap(now, request, out);
        }
        Pending::Nothing => {}
    }
    *pending = Pending::Nothing;
}

/// Writes the headers of two layers for `request` into the front of `out`:
/// the upper layer's behind the lower layer's, then the lower layer's.
#[inline(always)]
pub fn wrap_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
    request: &U::Request,
    out: &mut [u8],
) where
    L: Layer,
    U: Layer<Requested = L::Request>,
{
    let Some(inner) = upper.header(request) else {
        return;
    };
    let Some(outer) = lower.header(&inner.requested) else {
        return;
    };
    upper.wrap(now, request, &mut out[outer.len..]);
    lower.wrap(now, &inner.requested, out);
}

impl<L, U> Layer for Chain<L, U>
where
    L: Layer,
    U: Layer<Below = L::Above, Requested = L::Request, Refusal = L::UpperRefusal>,
{
    type Below = L::Below;
    type Above = U::Above;
    type Request = U::Request;
    type Requested = L::Requested;
    type Refusal = L::Refusal;
    type UpperRefusal = U::UpperRefusal;

    #[inline(always)]
    fn arrive(
        &mut self,
        now: u64,
        below: &L::Below,
        octets: &[u8],
    ) -> Arrival<U::Above, L::Refusal> {
        arrive_through(
            &mut self.lower,
            &mut self.upper,
            &mut self.passed,
            &mut self.holder,
            now,
            below,
            octets,
        )
    }

    /// A refusal from above the chain: the upper layer's to answer, for
    /// the range of `octets` it read when it handed the unit on.
    #[inline(always)]
    fn refused(&mut self, now: u64, _below: &L::Below, octets: &[u8], why: U::UpperRefusal) {
        if !matches!(self.holder, Holder::Arrival) {
            return;
        }
        if let Some(range) = &self.passed {
            self.upper
                .refused(now, &range.said, &octets[range.start..range.end], why);
        }
    }

    /// The unit the chain handed on up with [`Arrival::Held`]: the lower
    /// layer's or the upper layer's.
    #[inline(always)]
    fn held(&self) -> &[u8] {
        match self.holder {
            Holder::Lower => self.lower.held(),
            Holder::Upper => self.upper.held(),
            Holder::Arrival => &[],
        }
    }

    /// A refusal from above the chain of a unit it handed on up with
    /// [`Arrival::Held`]: the upper layer's to answer, for the range of
    /// the lower layer's unit it read, or for its own unit.
    #[inline(always)]
    fn refused_held(&mut self, now: u64, why: U::UpperRefusal) {
        match self.holder {
            Holder::Lower => {
                if let Some(range) = &self.passed {
                    self.upper.refused(
                        now,
                        &range.said,
                        &self.lower.held()[range.start..range.end],
                        why,
                    );
                }
            }
            Holder::Upper => self.upper.refused_held(now, why),
            Holder::Arrival => {}
        }
    }

    #[inline(always)]
    fn release(&mut self) {
        match self.holder {
            Holder::Lower => self.lower.release(),
            Holder::Upper => self.upper.release(),
            Holder::Arrival => {}
        }
        self.holder = Holder::Arrival;
    }

    #[inline(always)]
    fn header(&self, request: &U::Request) -> Option<Header<L::Requested>> {
        header_through(&self.lower, &self.upper, request)
    }

    #[inline(always)]
    fn want(&mut self, now: u64, request: &U::Request) {
        match self.upper.header(request) {
            Some(inner) => self.lower.want(now, &inner.requested),
            None => self.upper.want(now, request),
        }
    }

    #[inline(always)]
    fn prepare(&mut self, now: u64) -> Option<Header<L::Requested>> {
        prepare_through(&mut self.lower, &mut self.upper, &mut self.pending, now)
    }

    #[inline(always)]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        emit_through(
            &mut self.lower,
            &mut self.upper,
            &mut self.pending,
            now,
            out,
        );
    }

    #[inline(always)]
    fn wrap(&mut self, now: u64, request: &U::Request, out: &mut [u8]) {
        wrap_through(&mut self.lower, &mut self.upper, now, request, out);
    }

    #[inline(always)]
    fn wake(&self) -> u64 {
        let a = self.lower.wake();
        let b = self.upper.wake();
        if a < b { a } else { b }
    }
}

/// The rows of a layer that keeps one row per endpoint (a transport's
/// sockets), wherever the caller keeps them: a place that holds no row of
/// this kind answers `None`.
pub trait Rows<T> {
    /// How many places.
    fn count(&self) -> usize;
    /// The row at `at`.
    fn row(&self, at: usize) -> Option<&T>;
    /// The row at `at`, to change.
    fn row_mut(&mut self, at: usize) -> Option<&mut T>;
}

impl<T, S: AsRef<[T]> + AsMut<[T]>> Rows<T> for S {
    fn count(&self) -> usize {
        self.as_ref().len()
    }
    fn row(&self, at: usize) -> Option<&T> {
        self.as_ref().get(at)
    }
    fn row_mut(&mut self, at: usize) -> Option<&mut T> {
        self.as_mut().get_mut(at)
    }
}

/// Why a pair of upper layers refused a unit: no layer of the two takes
/// it, or the one it is for refused it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairRefusal<R> {
    /// Neither layer takes units like it.
    Neither,
    /// The layer it is for refused it.
    Refused(R),
}

/// Which of a pair's layers prepared an output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Turn {
    /// The first.
    First,
    /// The second.
    Second,
}

/// Two upper layers over one lower layer, each named by a number; an
/// arrival goes to the layer whose number is the protocol its item names
/// ([`Routed`], core's demux rule), and their
/// outputs go down in turn.
///
/// The two must fit the same lower layer, and the type says so where the
/// pair is written: both take what it hands up, ask the same of it, and
/// refuse with the same answer.
pub struct Pair<A, B>
where
    A: Layer,
    B: Layer<Below = A::Below, Requested = A::Requested, Refusal = A::Refusal>,
    A::Below: Routed,
{
    /// The first layer.
    pub first: A,
    /// The first layer's number.
    pub first_number: u8,
    /// The second layer.
    pub second: B,
    /// The second layer's number.
    pub second_number: u8,
    /// Whose output `prepare` chose, and whose turn is first next.
    pub turn: Turn,
    /// Which layer last handed up a unit it holds ([`Arrival::Held`]).
    pub holder: Turn,
}

impl<A, B> Pair<A, B>
where
    A: Layer,
    B: Layer<Below = A::Below, Requested = A::Requested, Refusal = A::Refusal>,
    A::Below: Routed,
{
    /// The two layers side by side, named `first_number` and
    /// `second_number`.
    pub const fn new(first: A, first_number: u8, second: B, second_number: u8) -> Self {
        Self {
            first,
            first_number,
            second,
            second_number,
            turn: Turn::First,
            holder: Turn::First,
        }
    }
}

/// A pair's request: the first layer's or the second's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Either<X, Y> {
    /// The first layer's.
    First(X),
    /// The second layer's.
    Second(Y),
}

impl<A, B> Layer for Pair<A, B>
where
    A: Layer,
    B: Layer<Below = A::Below, Requested = A::Requested, Refusal = A::Refusal>,
    A::Below: Routed,
{
    type Below = A::Below;
    type Above = Either<A::Above, B::Above>;
    type Request = Either<A::Request, B::Request>;
    type Requested = A::Requested;
    type Refusal = PairRefusal<A::Refusal>;
    type UpperRefusal = Either<A::UpperRefusal, B::UpperRefusal>;

    #[inline(always)]
    fn arrive(
        &mut self,
        now: u64,
        below: &A::Below,
        octets: &[u8],
    ) -> Arrival<Either<A::Above, B::Above>, PairRefusal<A::Refusal>> {
        let number = below.protocol();
        if number == self.first_number {
            return match self.first.arrive(now, below, octets) {
                Arrival::Up(range) => Arrival::Up(Range {
                    start: range.start,
                    end: range.end,
                    said: Either::First(range.said),
                }),
                Arrival::Held(range) => {
                    self.holder = Turn::First;
                    Arrival::Held(Range {
                        start: range.start,
                        end: range.end,
                        said: Either::First(range.said),
                    })
                }
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        if number == self.second_number {
            return match self.second.arrive(now, below, octets) {
                Arrival::Up(range) => Arrival::Up(Range {
                    start: range.start,
                    end: range.end,
                    said: Either::Second(range.said),
                }),
                Arrival::Held(range) => {
                    self.holder = Turn::Second;
                    Arrival::Held(Range {
                        start: range.start,
                        end: range.end,
                        said: Either::Second(range.said),
                    })
                }
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        Arrival::Refused(PairRefusal::Neither)
    }

    /// A refusal from above the pair: the layer `arrive` routed the unit to
    /// answers it, by the same number. A refusal that names the other layer
    /// refuses nothing that layer handed up, and is dropped.
    #[inline(always)]
    fn refused(&mut self, now: u64, below: &A::Below, octets: &[u8], why: Self::UpperRefusal) {
        let number = below.protocol();
        match why {
            Either::First(w) => {
                if number == self.first_number {
                    self.first.refused(now, below, octets, w);
                }
            }
            Either::Second(w) => {
                if number == self.first_number {
                    return;
                }
                if number == self.second_number {
                    self.second.refused(now, below, octets, w);
                }
            }
        }
    }

    #[inline(always)]
    fn held(&self) -> &[u8] {
        match self.holder {
            Turn::First => self.first.held(),
            Turn::Second => self.second.held(),
        }
    }

    /// A refusal from above the pair of a unit one of its layers holds: the
    /// layer that holds it answers. A refusal that names the other layer
    /// refuses nothing that layer handed up, and is dropped.
    #[inline(always)]
    fn refused_held(&mut self, now: u64, why: Self::UpperRefusal) {
        let first_holds = matches!(self.holder, Turn::First);
        match why {
            Either::First(w) => {
                if first_holds {
                    self.first.refused_held(now, w);
                }
            }
            Either::Second(w) => {
                if !first_holds {
                    self.second.refused_held(now, w);
                }
            }
        }
    }

    #[inline(always)]
    fn release(&mut self) {
        match self.holder {
            Turn::First => self.first.release(),
            Turn::Second => self.second.release(),
        }
    }

    #[inline(always)]
    fn header(&self, request: &Self::Request) -> Option<Header<A::Requested>> {
        match request {
            Either::First(r) => self.first.header(r),
            Either::Second(r) => self.second.header(r),
        }
    }

    #[inline(always)]
    fn want(&mut self, now: u64, request: &Self::Request) {
        match request {
            Either::First(r) => self.first.want(now, r),
            Either::Second(r) => self.second.want(now, r),
        }
    }

    #[inline(always)]
    fn prepare(&mut self, now: u64) -> Option<Header<A::Requested>> {
        let first_go = matches!(self.turn, Turn::First);
        if first_go {
            if let Some(out) = self.first.prepare(now) {
                return Some(out);
            }
            if let Some(out) = self.second.prepare(now) {
                self.turn = Turn::Second;
                return Some(out);
            }
            return None;
        }
        if let Some(out) = self.second.prepare(now) {
            return Some(out);
        }
        if let Some(out) = self.first.prepare(now) {
            self.turn = Turn::First;
            return Some(out);
        }
        None
    }

    #[inline(always)]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        let first_go = matches!(self.turn, Turn::First);
        if first_go {
            self.first.emit(now, out);
            self.turn = Turn::Second;
        } else {
            self.second.emit(now, out);
            self.turn = Turn::First;
        }
    }

    #[inline(always)]
    fn wrap(&mut self, now: u64, request: &Self::Request, out: &mut [u8]) {
        match request {
            Either::First(r) => self.first.wrap(now, r, out),
            Either::Second(r) => self.second.wrap(now, r, out),
        }
    }

    #[inline(always)]
    fn wake(&self) -> u64 {
        let a = self.first.wake();
        let b = self.second.wake();
        if a < b { a } else { b }
    }
}
