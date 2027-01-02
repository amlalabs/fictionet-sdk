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

/// The time a call made at `now` runs at.
///
/// That is `now`, or `u64::MAX - 1` for a `now` of `u64::MAX`. `u64::MAX` is
/// the deadline that never comes, so no time a layer records (its clock, a
/// timer's start) may equal it.
// `callTime` in Lean reads a call's time the same way.
#[inline]
#[must_use]
pub const fn call_time(now: u64) -> u64 {
    if now < u64::MAX { now } else { u64::MAX - 1 }
}

/// An item that carries the number of the protocol it belongs to.
pub trait Routed {
    /// The number of the protocol this item belongs to.
    fn protocol(&self) -> u8;
}

/// When a deferred output can next be offered to the layer below.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Retry {
    /// The layer below has a scheduled decision at this time.
    At(u64),
    /// The decision depends on progress in the layer below.
    OnLowerProgress,
}

/// A layer of a stack: what it sends, and when it has work. Times are
/// milliseconds; `u64::MAX` is never.
pub trait Layer {
    /// What the layer above asks of this layer with a unit it sends.
    type Request;
    /// What this layer asks of the layer below with a unit it sends.
    type Requested;
    /// Why a unit can never be sent: the error indication a SEND returns
    /// (RFC 1122 3.4; RFC 791 3.3: "Error = error in arguments or local
    /// network error"). One type all through a stack: a layer passes the
    /// layer below's on as its own.
    type Unsendable;

    /// The header this layer writes in front of a unit the layer above
    /// sends with `request` ([`Sending::Now`]: its length, what it asks of
    /// the layer below, and the least length of the output it starts);
    /// [`Sending::Later`] while it cannot send it yet (an address not yet
    /// resolved); [`Sending::Never`] when it never can (no route, no
    /// source address, a unit over the MTU, a family the link cannot
    /// send). A resolved header may remember the destination it chose.
    fn header(&mut self, request: &Self::Request) -> Sending<Self::Requested, Self::Unsendable>;

    /// Translates a refusal of this layer's wrapped output for the layer
    /// that requested the original datagram.
    fn forward_refusal(&self, why: Self::Unsendable) -> Self::Unsendable {
        why
    }

    /// Translates a lower refusal using the length of the header just
    /// selected for this unit. The default uses the layer's forwarding
    /// rule for refusals without a selected header.
    fn forward_prepared_refusal(
        &self,
        why: Self::Unsendable,
        _header_len: usize,
    ) -> Self::Unsendable {
        self.forward_refusal(why)
    }

    /// The layer above has a unit for `request` that `header` answered
    /// [`Sending::Later`] for: this layer starts what lets it send it (a
    /// resolution).
    fn want(&mut self, now: u64, request: &Self::Request);

    /// Starts resolution and reports when the lower layer can decide again,
    /// if it schedules resolution explicitly.
    fn want_retry(&mut self, now: u64, request: &Self::Request) -> Option<Retry> {
        self.want(now, request);
        None
    }

    /// The IPv6 next hop whose address resolution holds this request.
    fn resolving_v6(&mut self, _request: &Self::Request) -> Option<u128> {
        None
    }

    /// This layer's own next output, if it owes one at `now`: its length
    /// and what it asks of the layer below. Changes nothing `emit` does not
    /// confirm.
    fn prepare(&mut self, now: u64) -> Option<Header<Self::Requested>>;

    /// Writes the output `prepare` answered into `out`, exactly as long,
    /// and records that it went.
    fn emit(&mut self, now: u64, out: &mut [u8]);

    /// The output `prepare` answered can never go: the layer below answered
    /// [`Sending::Never`] for it, for `why`. This layer drops it and
    /// answers `why` as its RFC says of a SEND that returned that error.
    fn unsent(&mut self, now: u64, why: Self::Unsendable);

    /// The output `prepare` answered cannot go yet: the layer below answered
    /// [`Sending::Later`] for it and started what lets it go (`want`). This
    /// layer may mark that output as waiting so `wake` stops asking for
    /// immediate polls while the layer below resolves, and offer other work
    /// instead.
    fn deferred(&mut self, _now: u64) {}

    /// Defers the offered output using the lower layer's resolution schedule.
    fn deferred_for(&mut self, now: u64, _retry: Retry) {
        self.deferred(now);
    }

    /// The output selected by `prepare` waits for the resolution of `_hop`.
    fn waiting_for_v6(&mut self, _hop: u128) {}

    /// The IPv6 next hop whose resolution failed, as just taken from below.
    fn take_failed_v6(&mut self) -> Option<u128> {
        None
    }

    /// Tells the outputs that wait for the resolution of `_hop` that it failed.
    fn failed_v6(&mut self, _now: u64, _hop: u128) {}

    /// The lower layer emitted its own output, which may have started a timer.
    fn lower_progress(&mut self) {}

    /// A lower layer handled a control arrival internally (`Arrival::Done`,
    /// such as ARP or Neighbor Discovery) that may have resolved an earlier
    /// `Sending::Later`: this layer may clear any outputs it marked deferred.
    fn unblocked(&mut self) {}

    /// Writes this layer's header for `request` into the front of `out`,
    /// whose rest holds the unit the layer above wrote; `out` is as long as
    /// `header`'s length and that unit together.
    fn wrap(&mut self, now: u64, request: &Self::Request, out: &mut [u8]);

    /// The earliest time this layer has work with no input.
    fn wake(&self) -> u64;
}

/// How a layer lets go of a unit it held in its own memory
/// ([`Arrival::Held`]).
pub trait Holds {
    /// What this layer keeps of a refusal of a unit it held
    /// ([`Takes::held_refused`]) once the record, whose octets lie in its
    /// memory, is gone.
    type Answer;

    /// The layer above is done with the unit this layer held: `refused` is
    /// what it kept of the refusal, if the layer above refused it. This
    /// layer answers the refusal and lets the unit go.
    fn release(&mut self, now: u64, refused: Option<Self::Answer>);
}

/// What a layer takes from below, for frames that live for `'a`: records
/// that carry their octets as slices of the frame.
///
/// A layer that gathers a unit from several arrivals (IP's reassembly)
/// keeps it in its own memory, so the record of that unit cannot live as
/// long as the frame: `arrive` answers [`Arrival::Held`], and the join then
/// hands the layer above the record [`Takes::held`] gives, whose octets lie
/// in this layer's memory, in the same call. A refusal of it is read while
/// that record lives ([`Takes::held_refused`]) and answered after, with the
/// unit let go ([`Holds::release`]).
pub trait Takes<'a>: Layer + Holds {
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

    /// The record of the unit this layer holds after `arrive` answered
    /// [`Arrival::Held`], its octets in this layer's memory; `None` when it
    /// holds none.
    fn held(&'a self) -> Option<Self::Above>;

    /// What this layer keeps of `why`, the layer above's refusal of the
    /// record `held` gave, to answer it once that record is gone
    /// ([`Holds::release`]).
    fn held_refused(&self, why: Self::UpperRefusal) -> <Self as Holds>::Answer;

    /// A record this layer owes the layer above with no input from below:
    /// one with no frame octets (the link's address reports, its
    /// parameters, a neighbour it found unreachable). [`Pulled::Nothing`]
    /// when it owes none. A refusal of it comes back by
    /// [`Takes::refused`].
    fn pull(&mut self, now: u64) -> Pulled<Self::Above>;
}

/// What a layer learned from a record it took that the layer below it
/// must be told.
///
/// A transport that takes an ICMP Fragmentation Needed or Packet Too Big
/// about a packet it sent has learned that the path to its destination is
/// smaller (RFC 1191 section 3, RFC 8201 section 4), once it checked that
/// the quoted packet is one of its own (RFC 5927 section 4.1); IP, which
/// holds the path MTU, must be told. A join asks after every record it
/// handed the layer, and asking clears what the layer learned.
pub trait Learns {
    /// What the layer below is told.
    type Lesson;

    /// What this layer learned from the record it took last, if anything.
    fn learned(&mut self) -> Option<Self::Lesson>;
}

/// A layer told what the layer above it learned ([`Learns`]).
pub trait Told<T> {
    /// Takes `lesson` at `now`.
    fn told(&mut self, now: u64, lesson: T);
}

/// The lesson of a layer that never has one for the layer below.
pub enum NoLesson {}

/// What the upper layer learned from the record it took, told to the
/// lower layer.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn teach<L, U>(lower: &mut L, upper: &mut U, now: u64)
where
    U: Learns,
    L: Told<U::Lesson>,
{
    if let Some(lesson) = upper.learned() {
        lower.told(now, lesson);
    }
}

/// The request of a layer that no layer above sends a unit through.
///
/// Such a layer is the top of a stack: a transport, whose rows take the
/// calls of the layer above as calls of their own. The type has no value,
/// so no `header`, `want` or `wrap` is ever asked of such a layer.
pub enum NoUnit {}

/// What a layer did with a record from below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub enum Arrival<A, R> {
    /// Kept or dropped here: nothing goes up.
    Done,
    /// This record goes up.
    Up(A),
    /// This layer took a frame that completed a unit it holds in its own
    /// memory: the join hands up the record [`Takes::held`] gives.
    Held,
    /// Refused, for the layer below to answer.
    Refused(R),
}

/// What `pull` gives: one step of handing up what is owed with no input.
///
/// The caller asks again until [`Pulled::Nothing`]: a join takes one record
/// a step, so no join loops on its lower layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pulled<A> {
    /// This record goes up.
    Up(A),
    /// A record owed up was taken on the way and went no further: kept,
    /// refused or let go by a layer above it. More may be owed.
    Taken,
    /// Nothing is owed up.
    Nothing,
}

/// What `header` answers for a unit the layer above would send.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sending<R, F> {
    /// It can go now, behind this header.
    Now(Header<R>),
    /// Not yet: `want` starts what lets it go (an address resolution).
    Later,
    /// Never, for this reason: the layer above drops it
    /// ([`Layer::unsent`]).
    Never(F),
}

/// A length, and what goes with it to the layer below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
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
#[repr(C)]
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
///
/// The struct asks only what its fields need; what the two must be to be
/// joined is asked where they are joined (the impls), so a chain of two
/// concrete layers names no bound of its own.
pub struct Chain<L, U: Layer> {
    /// The lower layer.
    pub lower: L,
    /// The upper layer.
    pub upper: U,
    /// What `prepare` chose.
    pending: Pending<U::Requested>,
}

impl<L, U> Chain<L, U>
where
    L: for<'a> Takes<'a> + Told<U::Lesson>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request, Unsendable = L::Unsendable>
        + Learns,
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
/// A refusal by the upper layer is the lower layer's to answer, on that
/// record; what the upper layer learned from it the lower layer is told
/// ([`teach`]). A unit the lower layer holds goes to the upper layer off
/// this path ([`held_through`]); one the upper layer holds is the caller's
/// to hand on. When the lower layer takes the record itself (a control
/// arrival: ARP, Neighbor Discovery, an ICMP message for IP), the upper
/// layer may now send what it was told to wait for (`unblocked`).
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn arrive_through<'a, L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
    below: <L as Takes<'a>>::Below,
) -> Arrival<<U as Takes<'a>>::Above, <L as Takes<'a>>::Refusal>
where
    L: for<'h> Takes<'h> + Told<U::Lesson>,
    U: for<'h> Takes<'h, Below = <L as Takes<'h>>::Above, Refusal = <L as Takes<'h>>::UpperRefusal>
        + Learns,
{
    match lower.arrive(now, below) {
        Arrival::Up(handed) => up_through(lower, upper, now, handed),
        Arrival::Held => {
            held_through(lower, upper, now);
            Arrival::Done
        }
        Arrival::Refused(why) => Arrival::Refused(why),
        Arrival::Done => {
            upper.unblocked();
            Arrival::Done
        }
    }
}

/// The record the lower layer handed up, taken by the upper layer: a
/// refusal goes back to the lower layer, and what the upper layer learned
/// the lower layer is told.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn up_through<'a, L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
    handed: <L as Takes<'a>>::Above,
) -> Arrival<<U as Takes<'a>>::Above, <L as Takes<'a>>::Refusal>
where
    L: for<'h> Takes<'h> + Told<U::Lesson>,
    U: for<'h> Takes<'h, Below = <L as Takes<'h>>::Above, Refusal = <L as Takes<'h>>::UpperRefusal>
        + Learns,
{
    let answer = match upper.arrive(now, handed) {
        Arrival::Up(above) => Arrival::Up(above),
        Arrival::Held => Arrival::Held,
        Arrival::Refused(why) => {
            lower.refused(now, why);
            Arrival::Done
        }
        Arrival::Done => Arrival::Done,
    };
    teach(lower, upper, now);
    answer
}

/// The unit the lower layer holds, handed up.
///
/// The upper layer takes the record [`Takes::held`] gives; what the lower
/// layer keeps of a refusal is read while that record lives, and the lower
/// layer answers it and lets the unit go once it is gone; then the lower
/// layer is told what the upper layer learned, as [`up_through`] does. A
/// unit the upper layer would hold in turn has no layer above to go to
/// here, and is let go. Out of line: a unit gathered from several arrivals
/// is rare, and the path of one frame stays one body.
#[cold]
#[inline(never)]
pub fn held_through<L, U>(lower: &mut L, upper: &mut U, now: u64)
where
    L: for<'h> Takes<'h> + Told<U::Lesson>,
    U: for<'h> Takes<'h, Below = <L as Takes<'h>>::Above, Refusal = <L as Takes<'h>>::UpperRefusal>
        + Learns,
{
    let refused = match lower.held() {
        Some(record) => match upper.arrive(now, record) {
            Arrival::Refused(why) => Some(lower.held_refused(why)),
            Arrival::Held => {
                upper.release(now, None);
                None
            }
            Arrival::Up(_) | Arrival::Done => None,
        },
        None => None,
    };
    lower.release(now, refused);
    teach(lower, upper, now);
}

/// One step of what two layers owe up with no input: a record the lower
/// layer owes, given to the upper layer; when the lower owes none, the
/// upper layer's own.
///
/// A refusal by the upper layer is the lower layer's to answer, and what
/// the upper layer learned the lower layer is told ([`teach`]). A record
/// the upper layer would hold has no layer above to go to here, and is let
/// go, as [`held_through`] lets go one held in turn. A record taken on the
/// way below (a link's unreachable neighbour, taken by IP) may let the
/// upper layer send what it was told to wait for (`unblocked`), as a
/// control arrival the lower layer takes does in [`arrive_through`].
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn pull_through<'a, L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
) -> Pulled<<U as Takes<'a>>::Above>
where
    L: for<'h> Takes<'h> + Told<U::Lesson>,
    U: for<'h> Takes<'h, Below = <L as Takes<'h>>::Above, Refusal = <L as Takes<'h>>::UpperRefusal>
        + Learns,
{
    match <L as Takes<'a>>::pull(lower, now) {
        Pulled::Up(record) => pulled_up(lower, upper, now, record),
        Pulled::Taken => {
            if let Some(hop) = lower.take_failed_v6() {
                upper.failed_v6(now, hop);
            }
            upper.unblocked();
            Pulled::Taken
        }
        Pulled::Nothing => upper.pull(now),
    }
}

/// The record the lower layer owed up, taken by the upper layer.
#[cfg_attr(not(feature = "small"), inline(always))]
fn pulled_up<'a, L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
    record: <L as Takes<'a>>::Above,
) -> Pulled<<U as Takes<'a>>::Above>
where
    L: for<'h> Takes<'h> + Told<U::Lesson>,
    U: for<'h> Takes<'h, Below = <L as Takes<'h>>::Above, Refusal = <L as Takes<'h>>::UpperRefusal>
        + Learns,
{
    let answer = match upper.arrive(now, record) {
        Arrival::Up(above) => Pulled::Up(above),
        Arrival::Refused(why) => {
            lower.refused(now, why);
            Pulled::Taken
        }
        Arrival::Held => {
            upper.release(now, None);
            Pulled::Taken
        }
        Arrival::Done => Pulled::Taken,
    };
    teach(lower, upper, now);
    answer
}

/// The header two layers write in front of a unit the upper one's upper
/// sends with `request`: the upper layer's, then the lower layer's for what
/// the upper asks of it.
///
/// The least output is the larger of the lower layer's and the upper
/// layer's behind the lower header.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn header_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    request: &U::Request,
) -> Sending<L::Requested, L::Unsendable>
where
    L: Layer,
    U: Layer<Requested = L::Request, Unsendable = L::Unsendable>,
{
    let inner = match upper.header(request) {
        Sending::Now(inner) => inner,
        Sending::Later => return Sending::Later,
        Sending::Never(why) => return Sending::Never(why),
    };
    let outer = match lower.header(&inner.requested) {
        Sending::Now(outer) => outer,
        Sending::Later => return Sending::Later,
        Sending::Never(why) => {
            return Sending::Never(upper.forward_prepared_refusal(why, inner.len));
        }
    };
    let inner_least = outer.len + inner.least;
    Sending::Now(Header {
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
/// output, if that made one, goes instead. When it never can, the upper
/// layer drops that output (`unsent`), and the lower layer's own goes
/// instead, if it has one.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn prepare_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    pending: &mut Pending<U::Requested>,
    now: u64,
) -> Option<Header<L::Requested>>
where
    L: Layer,
    U: Layer<Requested = L::Request, Unsendable = L::Unsendable>,
{
    if let Some(own) = lower.prepare(now) {
        *pending = Pending::Lower;
        return Some(own);
    }
    let Some(unit) = upper.prepare(now) else {
        *pending = Pending::Nothing;
        return None;
    };
    match lower.header(&unit.requested) {
        Sending::Now(outer) => {
            let end = outer.len + unit.len;
            *pending = Pending::Upper {
                header: outer.len,
                request: unit.requested,
                end,
            };
            Some(Header {
                len: if end < outer.least { outer.least } else { end },
                requested: outer.requested,
                least: 0,
            })
        }
        Sending::Later => {
            let retry = lower.want_retry(now, &unit.requested);
            if let Some(hop) = lower.resolving_v6(&unit.requested) {
                upper.waiting_for_v6(hop);
            }
            let next = prepare_lower(lower, pending, now);
            match retry {
                Some(Retry::OnLowerProgress) if next.is_none() => {
                    let wake = lower.wake();
                    if wake > now && wake != u64::MAX {
                        upper.deferred_for(now, Retry::At(wake));
                    } else {
                        upper.deferred_for(now, Retry::OnLowerProgress);
                    }
                }
                Some(retry) => upper.deferred_for(now, retry),
                None => upper.deferred(now),
            }
            next
        }
        Sending::Never(why) => {
            upper.unsent(now, why);
            prepare_lower(lower, pending, now)
        }
    }
}

/// The lower layer's own output, after it was told what the upper layer
/// waits for.
#[cfg_attr(not(feature = "small"), inline(always))]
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
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn emit_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    pending: &mut Pending<U::Requested>,
    now: u64,
    out: &mut [u8],
) where
    L: Layer,
    U: Layer<Requested = L::Request, Unsendable = L::Unsendable>,
{
    match pending {
        Pending::Lower => {
            lower.emit(now, out);
            upper.lower_progress();
        }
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

/// The output `prepare_through` chose can never go: the layer whose output
/// it is drops it, for `why`.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn unsent_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    pending: &mut Pending<U::Requested>,
    now: u64,
    why: L::Unsendable,
) where
    L: Layer,
    U: Layer<Requested = L::Request, Unsendable = L::Unsendable>,
{
    match pending {
        Pending::Lower => lower.unsent(now, why),
        Pending::Upper { .. } => upper.unsent(now, lower.forward_refusal(why)),
        Pending::Nothing => {}
    }
    *pending = Pending::Nothing;
}

/// The output `prepare_through` chose cannot go yet: the layer whose output
/// it is is told (`deferred`).
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn deferred_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    pending: &mut Pending<U::Requested>,
    now: u64,
) where
    L: Layer,
    U: Layer<Requested = L::Request, Unsendable = L::Unsendable>,
{
    match pending {
        Pending::Lower => lower.deferred(now),
        Pending::Upper { .. } => upper.deferred(now),
        Pending::Nothing => {}
    }
    *pending = Pending::Nothing;
}

/// Writes the headers of two layers for `request` into the front of `out`:
/// the upper layer's behind the lower layer's, then the lower layer's.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn wrap_through<L, U>(
    lower: &mut L,
    upper: &mut U,
    now: u64,
    request: &U::Request,
    out: &mut [u8],
) where
    L: Layer,
    U: Layer<Requested = L::Request, Unsendable = L::Unsendable>,
{
    let Sending::Now(inner) = upper.header(request) else {
        return;
    };
    let Sending::Now(outer) = lower.header(&inner.requested) else {
        return;
    };
    upper.wrap(now, request, &mut out[outer.len..]);
    lower.wrap(now, &inner.requested, out);
}

impl<L, U> Layer for Chain<L, U>
where
    L: for<'a> Takes<'a> + Told<U::Lesson>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request, Unsendable = L::Unsendable>
        + Learns,
{
    type Request = U::Request;
    type Requested = L::Requested;
    type Unsendable = L::Unsendable;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn forward_refusal(&self, why: Self::Unsendable) -> Self::Unsendable {
        self.upper.forward_refusal(self.lower.forward_refusal(why))
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header(&mut self, request: &U::Request) -> Sending<L::Requested, L::Unsendable> {
        header_through(&mut self.lower, &mut self.upper, request)
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn want(&mut self, now: u64, request: &U::Request) {
        match self.upper.header(request) {
            Sending::Now(inner) => self.lower.want(now, &inner.requested),
            Sending::Later => self.upper.want(now, request),
            Sending::Never(_) => {}
        }
    }

    fn resolving_v6(&mut self, request: &U::Request) -> Option<u128> {
        match self.upper.header(request) {
            Sending::Now(inner) => self.lower.resolving_v6(&inner.requested),
            Sending::Later => self.upper.resolving_v6(request),
            Sending::Never(_) => None,
        }
    }

    fn take_failed_v6(&mut self) -> Option<u128> {
        self.upper.take_failed_v6()
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn prepare(&mut self, now: u64) -> Option<Header<L::Requested>> {
        prepare_through(&mut self.lower, &mut self.upper, &mut self.pending, now)
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        emit_through(
            &mut self.lower,
            &mut self.upper,
            &mut self.pending,
            now,
            out,
        );
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn unsent(&mut self, now: u64, why: L::Unsendable) {
        unsent_through(
            &mut self.lower,
            &mut self.upper,
            &mut self.pending,
            now,
            why,
        );
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn deferred(&mut self, now: u64) {
        deferred_through(&mut self.lower, &mut self.upper, &mut self.pending, now);
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn unblocked(&mut self) {
        self.upper.unblocked();
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wrap(&mut self, now: u64, request: &U::Request, out: &mut [u8]) {
        wrap_through(&mut self.lower, &mut self.upper, now, request, out);
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wake(&self) -> u64 {
        let a = self.lower.wake();
        let b = self.upper.wake();
        if a < b { a } else { b }
    }
}

/// The chain answers [`Arrival::Held`] only when its upper layer does (a
/// unit its lower layer holds goes up inside the chain): the upper layer
/// holds the unit.
impl<L, U> Holds for Chain<L, U>
where
    L: for<'a> Takes<'a> + Told<U::Lesson>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request, Unsendable = L::Unsendable>
        + Learns,
{
    type Answer = <U as Holds>::Answer;

    fn release(&mut self, now: u64, refused: Option<<U as Holds>::Answer>) {
        self.upper.release(now, refused);
    }
}

impl<'a, L, U> Takes<'a> for Chain<L, U>
where
    L: for<'b> Takes<'b> + Told<U::Lesson>,
    U: for<'b> Takes<'b, Below = <L as Takes<'b>>::Above, Refusal = <L as Takes<'b>>::UpperRefusal>
        + Layer<Requested = L::Request, Unsendable = L::Unsendable>
        + Learns,
{
    type Below = <L as Takes<'a>>::Below;
    type Above = <U as Takes<'a>>::Above;
    type Refusal = <L as Takes<'a>>::Refusal;
    type UpperRefusal = <U as Takes<'a>>::UpperRefusal;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        arrive_through(&mut self.lower, &mut self.upper, now, below)
    }

    /// A refusal from above the chain: the upper layer handed the record
    /// up, and answers it.
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn refused(&mut self, now: u64, why: Self::UpperRefusal) {
        self.upper.refused(now, why);
    }

    fn held(&'a self) -> Option<Self::Above> {
        self.upper.held()
    }

    fn held_refused(&self, why: Self::UpperRefusal) -> <Self as Holds>::Answer {
        self.upper.held_refused(why)
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) -> Pulled<Self::Above> {
        pull_through(&mut self.lower, &mut self.upper, now)
    }
}

/// What a chain learned for the layer below it is what its lower layer
/// learned: the lower layer is the one the layer below hands records to.
impl<L, U> Learns for Chain<L, U>
where
    L: for<'a> Takes<'a> + Told<U::Lesson> + Learns,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request, Unsendable = L::Unsendable>
        + Learns,
{
    type Lesson = L::Lesson;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn learned(&mut self) -> Option<L::Lesson> {
        self.lower.learned()
    }
}

/// What the layer above a chain learned is told to the chain's upper
/// layer: the one that handed that layer its records.
impl<L, U, T> Told<T> for Chain<L, U>
where
    L: for<'a> Takes<'a> + Told<U::Lesson>,
    U: for<'a> Takes<'a, Below = <L as Takes<'a>>::Above, Refusal = <L as Takes<'a>>::UpperRefusal>
        + Layer<Requested = L::Request, Unsendable = L::Unsendable>
        + Learns
        + Told<T>,
{
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn told(&mut self, now: u64, lesson: T) {
        self.upper.told(now, lesson);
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

/// Rows whose places may be empty: a row is put into an empty place and
/// taken out of it again, so the caller keeps a row's memory only while
/// the row is in use.
pub trait Places<T>: Rows<T> {
    /// Puts `row` into the place `at`, which must hold no row.
    ///
    /// # Errors
    ///
    /// `row`, when the place at `at` holds a row or does not exist.
    fn place(&mut self, at: usize, row: T) -> Result<(), T>;
    /// Takes the row at `at` out, leaving the place empty; `None` when
    /// the place holds no row.
    fn take(&mut self, at: usize) -> Option<T>;
}

/// Every place of a slice holds a row: nothing is put in, nothing taken out.
impl<T, S: AsRef<[T]> + AsMut<[T]>> Places<T> for S {
    fn place(&mut self, _at: usize, row: T) -> Result<(), T> {
        Err(row)
    }
    fn take(&mut self, _at: usize) -> Option<T> {
        None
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
        + Layer<Requested = A::Requested, Unsendable = A::Unsendable>,
{
    /// The first layer.
    pub first: A,
    /// The first layer's number.
    pub first_number: u8,
    /// The second layer.
    pub second: B,
    /// The second layer's number.
    pub second_number: u8,
    /// Whose turn is first next. It passes when an output went or never can
    /// go. One that waits leaves it as it was: if the turn passed, the other
    /// layer could fill the device at every poll, and what stands behind that
    /// output would never go.
    pub turn: Turn,
    /// Whose output `prepare` chose.
    pub chosen: Turn,
    /// Which layer last answered [`Arrival::Held`]: the one that holds a
    /// unit the pair handed on.
    holder: Turn,
}

impl<A, B> Pair<A, B>
where
    A: for<'a> Takes<'a, Below: Routed>,
    B: for<'a> Takes<'a, Below = <A as Takes<'a>>::Below, Refusal = <A as Takes<'a>>::Refusal>
        + Layer<Requested = A::Requested, Unsendable = A::Unsendable>,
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
            chosen: Turn::First,
            holder: Turn::First,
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
        + Layer<Requested = A::Requested, Unsendable = A::Unsendable>,
{
    type Request = Either<A::Request, B::Request>;
    type Requested = A::Requested;
    type Unsendable = A::Unsendable;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn header(&mut self, request: &Self::Request) -> Sending<A::Requested, A::Unsendable> {
        match request {
            Either::First(r) => self.first.header(r),
            Either::Second(r) => self.second.header(r),
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn want(&mut self, now: u64, request: &Self::Request) {
        match request {
            Either::First(r) => self.first.want(now, r),
            Either::Second(r) => self.second.want(now, r),
        }
    }
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn prepare(&mut self, now: u64) -> Option<Header<A::Requested>> {
        if matches!(self.turn, Turn::First) {
            if let Some(out) = self.first.prepare(now) {
                self.chosen = Turn::First;
                return Some(out);
            }
            if let Some(out) = self.second.prepare(now) {
                self.chosen = Turn::Second;
                return Some(out);
            }
            return None;
        }
        if let Some(out) = self.second.prepare(now) {
            self.chosen = Turn::Second;
            return Some(out);
        }
        if let Some(out) = self.first.prepare(now) {
            self.chosen = Turn::First;
            return Some(out);
        }
        None
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        let first_go = matches!(self.chosen, Turn::First);
        if first_go {
            self.first.emit(now, out);
            self.turn = Turn::Second;
        } else {
            self.second.emit(now, out);
            self.turn = Turn::First;
        }
    }

    /// The output `prepare` answered can never go: the layer it is of drops
    /// it, and the turn passes as after `emit`.
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn unsent(&mut self, now: u64, why: A::Unsendable) {
        let first_go = matches!(self.chosen, Turn::First);
        if first_go {
            self.first.unsent(now, why);
            self.turn = Turn::Second;
        } else {
            self.second.unsent(now, why);
            self.turn = Turn::First;
        }
    }

    /// The output `prepare` answered cannot go yet: the layer it is of is
    /// told (`deferred`), and the turn stays as it was.
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn deferred(&mut self, now: u64) {
        let first_go = matches!(self.chosen, Turn::First);
        if first_go {
            self.first.deferred(now);
        } else {
            self.second.deferred(now);
        }
    }

    fn waiting_for_v6(&mut self, hop: u128) {
        match self.chosen {
            Turn::First => self.first.waiting_for_v6(hop),
            Turn::Second => self.second.waiting_for_v6(hop),
        }
    }

    fn failed_v6(&mut self, now: u64, hop: u128) {
        self.first.failed_v6(now, hop);
        self.second.failed_v6(now, hop);
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn unblocked(&mut self) {
        self.first.unblocked();
        self.second.unblocked();
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wrap(&mut self, now: u64, request: &Self::Request, out: &mut [u8]) {
        match request {
            Either::First(r) => self.first.wrap(now, r, out),
            Either::Second(r) => self.second.wrap(now, r, out),
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn wake(&self) -> u64 {
        let a = self.first.wake();
        let b = self.second.wake();
        if a < b { a } else { b }
    }
}

/// The layer of a pair that holds the unit keeps what it keeps of a
/// refusal.
impl<A, B> Holds for Pair<A, B>
where
    A: for<'a> Takes<'a, Below: Routed>,
    B: for<'a> Takes<'a, Below = <A as Takes<'a>>::Below, Refusal = <A as Takes<'a>>::Refusal>
        + Layer<Requested = A::Requested, Unsendable = A::Unsendable>,
{
    type Answer = Either<<A as Holds>::Answer, <B as Holds>::Answer>;

    /// The layer that holds the unit answers the refusal and lets it go; a
    /// refusal kept by the other layer refuses nothing it handed up.
    fn release(&mut self, now: u64, refused: Option<Self::Answer>) {
        match self.holder {
            Turn::First => {
                let kept = match refused {
                    Some(Either::First(a)) => Some(a),
                    _ => None,
                };
                self.first.release(now, kept);
            }
            Turn::Second => {
                let kept = match refused {
                    Some(Either::Second(b)) => Some(b),
                    _ => None,
                };
                self.second.release(now, kept);
            }
        }
    }
}

impl<'a, A, B> Takes<'a> for Pair<A, B>
where
    A: for<'b> Takes<'b, Below: Routed>,
    B: for<'b> Takes<'b, Below = <A as Takes<'b>>::Below, Refusal = <A as Takes<'b>>::Refusal>
        + Layer<Requested = A::Requested, Unsendable = A::Unsendable>,
{
    type Below = <A as Takes<'a>>::Below;
    type Above = Either<<A as Takes<'a>>::Above, <B as Takes<'a>>::Above>;
    type Refusal = PairRefusal<<A as Takes<'a>>::Below, <A as Takes<'a>>::Refusal>;
    type UpperRefusal = Either<<A as Takes<'a>>::UpperRefusal, <B as Takes<'a>>::UpperRefusal>;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        let number = below.protocol();
        if number == self.first_number {
            return match self.first.arrive(now, below) {
                Arrival::Up(above) => Arrival::Up(Either::First(above)),
                Arrival::Held => {
                    self.holder = Turn::First;
                    Arrival::Held
                }
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        if number == self.second_number {
            return match self.second.arrive(now, below) {
                Arrival::Up(above) => Arrival::Up(Either::Second(above)),
                Arrival::Held => {
                    self.holder = Turn::Second;
                    Arrival::Held
                }
                Arrival::Refused(why) => Arrival::Refused(PairRefusal::Refused(why)),
                Arrival::Done => Arrival::Done,
            };
        }
        Arrival::Refused(PairRefusal::Neither(below))
    }

    /// A refusal from above the pair: the layer that handed the record up
    /// answers it.
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn refused(&mut self, now: u64, why: Self::UpperRefusal) {
        match why {
            Either::First(w) => self.first.refused(now, w),
            Either::Second(w) => self.second.refused(now, w),
        }
    }

    fn held(&'a self) -> Option<Self::Above> {
        match self.holder {
            Turn::First => match self.first.held() {
                Some(a) => Some(Either::First(a)),
                None => None,
            },
            Turn::Second => match self.second.held() {
                Some(b) => Some(Either::Second(b)),
                None => None,
            },
        }
    }

    fn held_refused(&self, why: Self::UpperRefusal) -> <Self as Holds>::Answer {
        match why {
            Either::First(w) => Either::First(self.first.held_refused(w)),
            Either::Second(w) => Either::Second(self.second.held_refused(w)),
        }
    }

    /// The first layer's record owed up, else the second's.
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn pull(&mut self, now: u64) -> Pulled<Self::Above> {
        match self.first.pull(now) {
            Pulled::Up(a) => Pulled::Up(Either::First(a)),
            Pulled::Taken => Pulled::Taken,
            Pulled::Nothing => match self.second.pull(now) {
                Pulled::Up(b) => Pulled::Up(Either::Second(b)),
                Pulled::Taken => Pulled::Taken,
                Pulled::Nothing => Pulled::Nothing,
            },
        }
    }
}

/// What a pair learned is what its first layer learned, else its second's:
/// only the layer the last record went to learned anything from it.
impl<A, B> Learns for Pair<A, B>
where
    A: for<'a> Takes<'a, Below: Routed> + Learns,
    B: for<'a> Takes<'a, Below = <A as Takes<'a>>::Below, Refusal = <A as Takes<'a>>::Refusal>
        + Layer<Requested = A::Requested, Unsendable = A::Unsendable>
        + Learns<Lesson = A::Lesson>,
{
    type Lesson = A::Lesson;

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn learned(&mut self) -> Option<A::Lesson> {
        match self.first.learned() {
            Some(lesson) => Some(lesson),
            None => self.second.learned(),
        }
    }
}
