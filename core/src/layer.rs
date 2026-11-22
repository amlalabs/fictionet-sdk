//! Layers joined by calls: a stack the compiler fuses into one pass.
//!
//! A layer is one protocol's machine, written alone: it never names the
//! layer above or below it. What crosses between two layers is a record
//! that carries its own octets: a shared slice of the frame, read where it
//! lies. A layer reads its header in the record it takes and hands up a
//! record whose slice is the part of the same octets it is for, with what
//! it says of them; the layer above reads that record in the same call.
//! Octets that leave are written in place, top first: the upper layer
//! writes its unit at the offset the lower layers' headers need, then each
//! lower layer writes its header in front. Nothing is held between two
//! layers, so nothing is copied between them.
//!
//! A layer is two traits: [`Layer`], what it sends and when it has work,
//! and [`Takes`], what it takes from below for as long as the frame it came
//! in lives (`'a`). [`Chain`] joins a lower and an upper layer into one
//! layer, and [`Pair`] joins two upper layers over one lower by the
//! protocol number of each arrival. Both are generic and small, so a whole
//! stack monomorphizes into one function per entry point: one call for a
//! frame that arrives, one for the length of the next frame to send and one
//! to write it. A layer is swapped by changing a type parameter.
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

/// An item that carries the number of the protocol it belongs to.
pub trait Routed {
    /// The number of the protocol this item belongs to.
    fn protocol(&self) -> u8;
}

/// A layer of a stack: what it sends, and when it has work. Times are
/// milliseconds; `u64::MAX` is never.
pub trait Layer {
    /// What the layer above asks of this layer with a unit it sends.
    type Request;
    /// What this layer asks of the layer below with a unit it sends.
    type Requested;

    /// The header this layer writes in front of a unit the layer above
    /// sends with `request`: its length, what it asks of the layer below,
    /// and the least length of the output it starts; `None` while it
    /// cannot send it now (an address not yet resolved).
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

/// What a layer takes from below, for frames that live for `'a`: records
/// that carry their octets as slices of the frame.
pub trait Takes<'a>: Layer {
    /// The record the layer below hands this layer: its octets and what the
    /// layer below says of them.
    type Below;
    /// The record this layer hands up: the part of the octets it is for,
    /// and what it says of them.
    type Above;
    /// Why this layer refuses a record the layer below handed it, with
    /// that record.
    type Refusal;
    /// Why the layer above refuses a record this layer handed it, with that
    /// record.
    type UpperRefusal;

    /// Takes the record `below` from the layer below. A refusal hands the
    /// record back down with why it was refused.
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal>;

    /// The layer above refused a record this layer handed up: `why` holds
    /// that record and why.
    fn refused(&mut self, now: u64, why: Self::UpperRefusal);
}

/// The request of a layer that no layer above sends a unit through.
///
/// Such a layer is the top of a stack: a transport, whose rows take the
/// calls of the layer above as calls of their own. The type has no value,
/// so no `header`, `want` or `wrap` is ever asked of such a layer.
pub enum NoUnit {}

/// What a layer did with a record from below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arrival<A, R> {
    /// Kept or dropped here: nothing goes up.
    Done,
    /// This record goes up.
    Up(A),
    /// Refused, for the layer below to answer.
    Refused(R),
}

/// A length, and what goes with it to the layer below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header<R> {
    /// The octets: a header's, or a whole output's.
    pub len: usize,
    /// What the layer asks of the layer below.
    pub requested: R,
    /// For a header: the least length of an output that starts with it,
    /// the header itself included; a join pads a shorter one with octets
    /// of zero after its unit (a medium's minimum frame, RFC 894: "the
    /// data field should be padded (with octets of zero) to meet the
    /// Ethernet minimum frame size"). Zero for none, and for a whole
    /// output, which `prepare` answers at its full length.
    pub least: usize,
}

/// Which output a chain prepared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pending<R> {
    /// None.
    Nothing,
    /// The lower layer's own.
    Lower,
    /// The upper layer's, under the lower layer's header of `header`
    /// octets, sent with `request`, the two ending at `end`; zero octets
    /// pad the output from there.
    Upper {
        /// The lower layer's header length.
        header: usize,
        /// What the upper layer asks of the lower.
        request: R,
        /// Where the upper layer's unit ends.
        end: usize,
    },
}

/// A lower and an upper layer, joined, as one layer.
///
/// The two must fit, and the type says so where the chain is written: the
/// upper layer takes what the lower hands up, refuses with what the lower
/// answers, and asks of it what it takes from above. Two layers in the
/// wrong order are no chain.
pub struct Chain<L, U>
where
    L: for<'a> Takes<'a>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request>,
{
    /// The lower layer.
    pub lower: L,
    /// The upper layer.
    pub upper: U,
    /// What `prepare` chose.
    pub pending: Pending<U::Requested>,
}

impl<L, U> Chain<L, U>
where
    L: for<'a> Takes<'a>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request>,
{
    /// The two layers joined.
    pub const fn new(lower: L, upper: U) -> Self {
        Self {
            lower,
            upper,
            pending: Pending::Nothing,
        }
    }
}

/// An arrival through two layers: the lower layer's, then the upper
/// layer's on the record the lower handed up, in the same call.
///
/// A refusal by the upper layer is the lower layer's to answer, on that record.
#[inline(always)]
pub fn arrive_through<'a, L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
    below: L::Below,
) -> Arrival<U::Above, L::Refusal>
where
    L: Takes<'a>,
    U: Takes<'a, Below = L::Above, Refusal = L::UpperRefusal>,
{
    match lower.arrive(now, below) {
        Arrival::Up(handed) => match upper.arrive(now, handed) {
            Arrival::Up(above) => Arrival::Up(above),
            Arrival::Refused(why) => {
                lower.refused(now, why);
                Arrival::Done
            }
            Arrival::Done => Arrival::Done,
        },
        Arrival::Refused(why) => Arrival::Refused(why),
        Arrival::Done => Arrival::Done,
    }
}

/// The header two layers write in front of a unit the upper one's upper
/// sends with `request`: the upper layer's, then the lower layer's for what
/// the upper asks of it.
///
/// The least output is the larger of the lower layer's and the upper
/// layer's behind the lower header.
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
    let inner_least = outer.len + inner.least;
    Some(Header {
        len: outer.len + inner.len,
        requested: outer.requested,
        least: if outer.least < inner_least {
            inner_least
        } else {
            outer.least
        },
    })
}

/// The next output of two layers: the lower layer's own first, else the
/// upper layer's under the lower layer's header, padded to the least
/// length that header asks.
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
        let end = outer.len + unit.len;
        *pending = Pending::Upper {
            header: outer.len,
            request: unit.requested,
            end,
        };
        return Some(Header {
            len: if end < outer.least { outer.least } else { end },
            requested: outer.requested,
            least: 0,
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
/// then that header, then zero octets to the end of `out`.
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
        Pending::Upper {
            header,
            request,
            end,
        } => {
            let end = *end;
            upper.emit(now, &mut out[*header..end]);
            lower.wrap(now, request, &mut out[..end]);
            if end < out.len() {
                out[end..].fill(0);
            }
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
    L: for<'a> Takes<'a>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request>,
{
    type Request = U::Request;
    type Requested = L::Requested;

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

impl<'a, L, U> Takes<'a> for Chain<L, U>
where
    L: for<'b> Takes<'b>,
    U: for<'b> Takes<'b, Below = <L as Takes<'b>>::Above, Refusal = <L as Takes<'b>>::UpperRefusal>
        + Layer<Requested = L::Request>,
{
    type Below = <L as Takes<'a>>::Below;
    type Above = <U as Takes<'a>>::Above;
    type Refusal = <L as Takes<'a>>::Refusal;
    type UpperRefusal = <U as Takes<'a>>::UpperRefusal;

    #[inline(always)]
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        arrive_through(&mut self.lower, &mut self.upper, now, below)
    }

    /// A refusal from above the chain: the upper layer handed the record
    /// up, and answers it.
    #[inline(always)]
    fn refused(&mut self, now: u64, why: Self::UpperRefusal) {
        self.upper.refused(now, why);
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

/// Why a pair of upper layers refused a record: no layer of the two takes
/// it, or the one it is for refused it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairRefusal<B, R> {
    /// Neither layer takes records like `B`, which goes back down.
    Neither(B),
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
/// arrival goes to the layer whose number is the protocol its record names
/// ([`Routed`]), and their outputs go down in turn.
///
/// The two must fit the same lower layer, and the type says so where the
/// pair is written: both take what it hands up, refuse with the same
/// answer, and ask the same of it.
pub struct Pair<A, B>
where
    A: for<'a> Takes<'a, Below: Routed>,
    B: for<'a> Takes<'a, Below = <A as Takes<'a>>::Below, Refusal = <A as Takes<'a>>::Refusal>
        + Layer<Requested = A::Requested>,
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
}

impl<A, B> Pair<A, B>
where
    A: for<'a> Takes<'a, Below: Routed>,
    B: for<'a> Takes<'a, Below = <A as Takes<'a>>::Below, Refusal = <A as Takes<'a>>::Refusal>
        + Layer<Requested = A::Requested>,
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
        }
    }
}

/// One of a pair's two: the first layer's or the second's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Either<X, Y> {
    /// The first layer's.
    First(X),
    /// The second layer's.
    Second(Y),
}

impl<A, B> Layer for Pair<A, B>
where
    A: for<'a> Takes<'a, Below: Routed>,
    B: for<'a> Takes<'a, Below = <A as Takes<'a>>::Below, Refusal = <A as Takes<'a>>::Refusal>
        + Layer<Requested = A::Requested>,
{
    type Request = Either<A::Request, B::Request>;
    type Requested = A::Requested;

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

impl<'a, A, B> Takes<'a> for Pair<A, B>
where
    A: for<'b> Takes<'b, Below: Routed>,
    B: for<'b> Takes<'b, Below = <A as Takes<'b>>::Below, Refusal = <A as Takes<'b>>::Refusal>
        + Layer<Requested = A::Requested>,
{
    type Below = <A as Takes<'a>>::Below;
    type Above = Either<<A as Takes<'a>>::Above, <B as Takes<'a>>::Above>;
    type Refusal = PairRefusal<<A as Takes<'a>>::Below, <A as Takes<'a>>::Refusal>;
    type UpperRefusal = Either<<A as Takes<'a>>::UpperRefusal, <B as Takes<'a>>::UpperRefusal>;

    #[inline(always)]
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        let number = below.protocol();
        if number == self.first_number {
            return match self.first.arrive(now, below) {
                Arrival::Up(above) => Arrival::Up(Either::First(above)),
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        if number == self.second_number {
            return match self.second.arrive(now, below) {
                Arrival::Up(above) => Arrival::Up(Either::Second(above)),
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        Arrival::Refused(PairRefusal::Neither(below))
    }

    /// A refusal from above the pair: the layer that handed the record up
    /// answers it.
    #[inline(always)]
    fn refused(&mut self, now: u64, why: Self::UpperRefusal) {
        match why {
            Either::First(w) => self.first.refused(now, w),
            Either::Second(w) => self.second.refused(now, w),
        }
    }
}
