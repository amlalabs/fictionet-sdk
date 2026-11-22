module
public import FictionetCore
public import RfcRefines
@[expose] public section

/-! # A layer of calls refines its RFC spec

`RfcRefines.lean` says what it is for a translated machine to meet its RFC
spec when the machine holds items and its neighbors pull them
(`Layer.MeetsRfc`). The layers of `core/src/layer.rs` hold nothing between
two layers: an arrival goes up through every layer in one call, read where
it lies, and an output is sized (`prepare`) and then written top layer
first (`emit` of the upper into `out[header..]`, then `wrap` of the lower).
This file says the same thing for those calls (`Calls.MeetsRfc`), over the
Aeneas translation of the trait (`fictionet_core.layer.Layer`), with
nothing about any protocol. `LayerJoin.lean` joins two layers by `Chain`
and `Pair`.

**The RFC spec and the reading.** The RFC spec is core's `Rfc` and its
items are read by core's `Reading`, as in `RfcRefines.lean`; nothing is
restated. A layer's items are:
* below: what the lower layer said of the octets, and the octets;
* up: what this layer says of the range it hands up, and that range's
  octets;
* above: a unit the upper layer wrote, with what it asked (`Item.unit`), or
  the upper layer's refusal of the item this layer handed up last
  (`Item.refusal`);
* down: a unit this layer wrote, with what it asks of the lower layer
  (`Item.unit`), or this layer's refusal of the arrival it was given
  (`Item.refusal`, the `Refused` answer of `arrive`).

**What crossed, in order (`Ev`).** Calls interleave inputs and outputs, and
the reading of an input may use what was handed the other way before it
(a refusal is read with the items handed up so far, so it names the one it
refuses). So the relation carries one list of what crossed each side, in
the order it crossed (`h : List Ev`), in place of the four lists of a
`Trace`. `tookBelow` and `tookAbove` read the inputs of such a list, each
with what had been handed the other way before it.

**Allowed and given (`Kept`).** In every related state the RFC allows the
log, the log's events took exactly the inputs, read, and made exactly the
outputs handed, item by item and in order. This is `Layer.MeetsRfc`'s
`allowed` and `given` together with `Spec.AllowedBy.below` and `.above`
stated of the whole log. With calls nothing is held between two layers, so
`given` is an equality: an output an event made is handed over in the call
that made it (`Rfc.Gave` with its order fixed to the log's; `Kept.gave`).
Since each call appends to the log and to `h`, `Kept` at both ends of a
call says that the call's events took exactly that call's inputs and made
exactly that call's outputs (`Kept.step`).

**The calls (`MeetsRfc`).** Every call returns. Each call's events are
timed at the call (`Rfc.At (r.clock l now)`).
* `arrive` takes the one input from below and answers `Done` (nothing goes
  up), `Up` (a range inside the octets goes up, and that range's octets are
  what is handed up) or `Refused` (a refusal goes down). Right after an
  `Up`, `refused` with the same arguments, for any refusal of the upper
  layer, returns and takes that refusal as an input from above (this is the
  only place `arrive_through` calls it).
* `header` changes nothing. When it answers `some hd`, `wrap` on a buffer of
  at least `hd.len` octets returns a buffer as long, whose octets past
  `hd.len` (the unit the upper layer wrote) are left as they were, and its
  events take that unit with the request as one input from above and make
  one output down: the whole buffer, with `hd.requested`.
* `want` returns; its events take nothing (it starts what lets this layer
  send, a resolution).
* `prepare` returns; its events take nothing (timers). When it answers
  `some hd`, `emit` on a buffer of exactly `hd.len` octets returns one as
  long, and its events make exactly one output down: those octets, with
  `hd.requested`. An event that sends may be logged at `prepare` or at
  `emit`; both run at the same `now` in a poll.
* The lengths a layer answers (`header`, `prepare`) are at most `bound`, so
  a join of layers can add them up without overflowing a `usize`.

**Required.**
* Inputs are taken: `arrive`, `refused` and `wrap` take their input
  whatever it is, by events (`Kept`); a layer has no room to refuse.
  `header` answers `none` only while the layer has work: after `want` it
  has a wake or an output to prepare (`Busy`).
* Nothing owed is left: when `prepare` answers `none` and the wake is
  never (`u64::MAX`), the log is `Finished`, unless a deadline was already
  missed when the last event was logged. Outputs made are always handed
  over (`Kept`), so none is ever owed but unsent.
* Deadlines are met. A call at a time `c` the log could still be finished
  from leaves it finishable from `c` (`arrive`, `refused`, `want`, `wrap`,
  a `prepare` that answers `some`, `emit`): what an input requires by `c` is
  done by the `prepare` and `emit` calls of the same poll. A `prepare` that
  answers `none` at `c` leaves the log finishable from `c + 1`: whatever
  was due by `c` was done by then. And while the log can be finished by
  `t` and not later, the wake comes before `t` and is not never, as
  `Spec.RequiredBy.wakes`.

These are `Spec.RequiredBy`'s clauses with calls in place of steps and
pulls: `onTimeBelow`/`onTimeAbove` (the deadline clauses), `holdsUp` and
`holdsDown` (nothing made is ever held), `roomBelow`, `roomAbove`,
`takesBelow` and `takesAbove` (every input is taken; `header`'s `none` is
the one way to say "not now", and it needs work pending), `quiet` and
`wakes`.

**Doing nothing fails.** The layer that does nothing (`nothing`: every call
leaves the state as it is, `arrive` answers `Done`, `header` and `prepare`
answer `none`, the wake is never) meets no RFC spec with any reading,
relation and bound, as soon as a related state and a request from above
exist (`nothing_fails`): its `header` answers `none` with no work pending.
With any other wake it meets only an RFC spec under which every input can
be dropped, with nothing owed from the next moment on
(`nothing_only_drops`); an RFC spec that requires an answer to some input
by the time it arrives is met by no such layer.

**Outside the trait (`asks`).** A layer's own API (the application's calls
on a transport's rows: TCP's OPEN, SEND, RECEIVE, CLOSE and ABORT) changes
its state in calls that are not the trait's. They are what the RFC spec
takes from above and hands up, so `Kept` must count them: what crossed
from above is read in a type `Rq'` of its own, and a unit the trait takes
with the request `rq` crosses as `asks rq`. A layer with no API has
`Rq' = Rq` and `asks = id` (the joins of `LayerJoin.lean` are stated for
those). A layer whose application only calls it has a trait `Request` with
no value (`layer::NoRequest`): `header`, `want` and `wrap` are never
called, and its package states each API call as this form states a trait
call: it returns, its events are timed at the call and take exactly the
call (an `Item.unit` from above, its octets those written in place) and
hand up exactly its answers (`Ev.up`, the octets read in place), with
`Rel` kept. Without `asks`, such a layer could meet this form only with
`Rq' = NoRequest`, so no event of its log could take a call from above:
every log with an application call would break `Kept`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## A layer's items -/

/-- A unit with what is asked of the layer it goes to, or a refusal. -/
inductive Item (R F : Type) where
  /-- The octets of a unit, with what is asked. -/
  | unit (asked : R) (octets : List U8)
  /-- A refusal, and why. -/
  | refusal (why : F)

/-- One item that crossed a side of a layer `Layer S Bl Ab Rq Rd Rf Ur`. -/
inductive Ev (Bl Ab Rq Ur Rd Rf : Type) where
  /-- Taken from below: what the lower layer said, and the octets. -/
  | below (said : Bl) (octets : List U8)
  /-- Handed up: what this layer says, and the octets of the range. -/
  | up (said : Ab) (octets : List U8)
  /-- Taken from above. -/
  | above (item : Item Rq Ur)
  /-- Handed down. -/
  | down (item : Item Rd Rf)

section Items

variable {Bl Ab Rq Ur Rd Rf : Type}

/-- An item taken from below, if it is one. -/
def Ev.asBelow : Ev Bl Ab Rq Ur Rd Rf → Option (Bl × List U8)
  | .below b o => some (b, o)
  | _ => none

/-- An item handed up, if it is one. -/
def Ev.asUp : Ev Bl Ab Rq Ur Rd Rf → Option (Ab × List U8)
  | .up a o => some (a, o)
  | _ => none

/-- An item taken from above, if it is one. -/
def Ev.asAbove : Ev Bl Ab Rq Ur Rd Rf → Option (Item Rq Ur)
  | .above w => some w
  | _ => none

/-- An item handed down, if it is one. -/
def Ev.asDown : Ev Bl Ab Rq Ur Rd Rf → Option (Item Rd Rf)
  | .down d => some d
  | _ => none

/-- What was taken from below, in order. -/
def belows (h : List (Ev Bl Ab Rq Ur Rd Rf)) : List (Bl × List U8) := h.filterMap Ev.asBelow

/-- What was handed up, in order. -/
def ups (h : List (Ev Bl Ab Rq Ur Rd Rf)) : List (Ab × List U8) := h.filterMap Ev.asUp

/-- What was taken from above, in order. -/
def aboves (h : List (Ev Bl Ab Rq Ur Rd Rf)) : List (Item Rq Ur) := h.filterMap Ev.asAbove

/-- What was handed down, in order. -/
def downs (h : List (Ev Bl Ab Rq Ur Rd Rf)) : List (Item Rd Rf) := h.filterMap Ev.asDown

@[simp] theorem belows_nil : belows ([] : List (Ev Bl Ab Rq Ur Rd Rf)) = [] := rfl
@[simp] theorem ups_nil : ups ([] : List (Ev Bl Ab Rq Ur Rd Rf)) = [] := rfl
@[simp] theorem aboves_nil : aboves ([] : List (Ev Bl Ab Rq Ur Rd Rf)) = [] := rfl
@[simp] theorem downs_nil : downs ([] : List (Ev Bl Ab Rq Ur Rd Rf)) = [] := rfl

@[simp] theorem belows_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf)) :
    belows (h ++ h') = belows h ++ belows h' := List.filterMap_append
@[simp] theorem ups_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf)) :
    ups (h ++ h') = ups h ++ ups h' := List.filterMap_append
@[simp] theorem aboves_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf)) :
    aboves (h ++ h') = aboves h ++ aboves h' := List.filterMap_append
@[simp] theorem downs_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf)) :
    downs (h ++ h') = downs h ++ downs h' := List.filterMap_append

@[simp] theorem belows_cons (e : Ev Bl Ab Rq Ur Rd Rf) (h : List (Ev Bl Ab Rq Ur Rd Rf)) :
    belows (e :: h) = e.asBelow.toList ++ belows h := by
  cases e <;> rfl
@[simp] theorem ups_cons (e : Ev Bl Ab Rq Ur Rd Rf) (h : List (Ev Bl Ab Rq Ur Rd Rf)) :
    ups (e :: h) = e.asUp.toList ++ ups h := by
  cases e <;> rfl
@[simp] theorem aboves_cons (e : Ev Bl Ab Rq Ur Rd Rf) (h : List (Ev Bl Ab Rq Ur Rd Rf)) :
    aboves (e :: h) = e.asAbove.toList ++ aboves h := by
  cases e <;> rfl
@[simp] theorem downs_cons (e : Ev Bl Ab Rq Ur Rd Rf) (h : List (Ev Bl Ab Rq Ur Rd Rf)) :
    downs (e :: h) = e.asDown.toList ++ downs h := by
  cases e <;> rfl

@[simp] theorem asBelow_below (b : Bl) (o : List U8) :
    (Ev.below b o : Ev Bl Ab Rq Ur Rd Rf).asBelow = some (b, o) := rfl
@[simp] theorem asBelow_up (a : Ab) (o : List U8) :
    (Ev.up a o : Ev Bl Ab Rq Ur Rd Rf).asBelow = none := rfl
@[simp] theorem asBelow_above (w : Item Rq Ur) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf).asBelow = none := rfl
@[simp] theorem asBelow_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf).asBelow = none := rfl
@[simp] theorem asUp_below (b : Bl) (o : List U8) :
    (Ev.below b o : Ev Bl Ab Rq Ur Rd Rf).asUp = none := rfl
@[simp] theorem asUp_up (a : Ab) (o : List U8) :
    (Ev.up a o : Ev Bl Ab Rq Ur Rd Rf).asUp = some (a, o) := rfl
@[simp] theorem asUp_above (w : Item Rq Ur) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf).asUp = none := rfl
@[simp] theorem asUp_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf).asUp = none := rfl
@[simp] theorem asAbove_below (b : Bl) (o : List U8) :
    (Ev.below b o : Ev Bl Ab Rq Ur Rd Rf).asAbove = none := rfl
@[simp] theorem asAbove_up (a : Ab) (o : List U8) :
    (Ev.up a o : Ev Bl Ab Rq Ur Rd Rf).asAbove = none := rfl
@[simp] theorem asAbove_above (w : Item Rq Ur) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf).asAbove = some w := rfl
@[simp] theorem asAbove_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf).asAbove = none := rfl
@[simp] theorem asDown_below (b : Bl) (o : List U8) :
    (Ev.below b o : Ev Bl Ab Rq Ur Rd Rf).asDown = none := rfl
@[simp] theorem asDown_up (a : Ab) (o : List U8) :
    (Ev.up a o : Ev Bl Ab Rq Ur Rd Rf).asDown = none := rfl
@[simp] theorem asDown_above (w : Item Rq Ur) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf).asDown = none := rfl
@[simp] theorem asDown_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf).asDown = some d := rfl

/-- The items an arrival hands over, after the input itself: nothing for
`Done`, the range of the octets for `Up`, a refusal down for `Refused`. -/
def answer (o : List U8) : layer.Arrival Ab Rf → List (Ev Bl Ab Rq Ur Rd Rf)
  | .Done => []
  | .Up rg => [.up rg.said (o.slice rg.start.val rg.end.val)]
  | .Refused f => [.down (.refusal f)]

/-- The range an arrival hands up lies inside the octets. -/
def Fits (o : List U8) : layer.Arrival Ab Rf → Prop
  | .Up rg => rg.start.val ≤ rg.end.val ∧ rg.end.val ≤ o.length
  | _ => True

end Items

/-! ## Reading what crossed as the RFC's inputs -/

section Read

variable {B U W D Bl Ab Rq Ur Rd Rf : Type}

/-- The inputs from below of `h`, each read with what had been handed down
before it; `done` is what crossed before `h`. -/
def tookBelow (rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)) :
    List (Ev Bl Ab Rq Ur Rd Rf) → List (Ev Bl Ab Rq Ur Rd Rf) → List B
  | _, [] => []
  | done, e :: es =>
    (match e with
      | .below b o => [rd.below (downs done) (b, o)]
      | _ => []) ++ tookBelow rd (done ++ [e]) es

/-- The inputs from above of `h`, each read with what had been handed up
before it; `done` is what crossed before `h`. -/
def tookAbove (rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)) :
    List (Ev Bl Ab Rq Ur Rd Rf) → List (Ev Bl Ab Rq Ur Rd Rf) → List W
  | _, [] => []
  | done, e :: es =>
    (match e with
      | .above w => [rd.above (ups done) w]
      | _ => []) ++ tookAbove rd (done ++ [e]) es

variable {rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)}

theorem tookBelow_append (done xs ys : List (Ev Bl Ab Rq Ur Rd Rf)) :
    tookBelow rd done (xs ++ ys) = tookBelow rd done xs ++ tookBelow rd (done ++ xs) ys := by
  induction xs generalizing done with
  | nil => simp [tookBelow]
  | cons e es ih => simp [tookBelow, ih, List.append_assoc]

theorem tookAbove_append (done xs ys : List (Ev Bl Ab Rq Ur Rd Rf)) :
    tookAbove rd done (xs ++ ys) = tookAbove rd done xs ++ tookAbove rd (done ++ xs) ys := by
  induction xs generalizing done with
  | nil => simp [tookAbove]
  | cons e es ih => simp [tookAbove, ih, List.append_assoc]

end Read

/-! ## The form -/

section Form

variable {S E B U W D Bl Ab Rq Rq' Rd Rf Ur : Type}

/-- Allowed and given, of a log `l` and what crossed `h`: the RFC allows
the log, its events took exactly the inputs of `h`, read, and made exactly
its outputs, item by item and in order. -/
structure Kept (r : Rfc E B U W D)
    (rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf))
    (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf)) : Prop where
  /-- The RFC allows the log. -/
  allowed : r.Allowed l
  /-- The log's events took from below exactly what was taken, read. -/
  below : l.flatMap r.below = tookBelow rd [] h
  /-- The log's events took from above exactly what was taken, read. -/
  above : l.flatMap r.above = tookAbove rd [] h
  /-- What was handed up stands for what the log's events made up. -/
  up : List.Forall₂ rd.up (ups h) (r.madeUp l)
  /-- What was handed down stands for what the log's events made down. -/
  down : List.Forall₂ rd.down (downs h) (r.madeDown l)

/-- The log can still be finished from `t` after the events `es` if it
could from `t'` before them. -/
def OnTime (r : Rfc E B U W D) (l es : List E) (t t' : Nat) : Prop :=
  r.Recoverable l t' → r.Recoverable (l ++ es) t

/-- The layer has work: a wake, or an output `prepare` answers. -/
def Busy (m : layer.Layer S Bl Ab Rq Rd Rf Ur) (s : S) (now : U64) : Prop :=
  (∃ w : U64, m.wake s = ok w ∧ w.val ≠ U64.max) ∨ ∃ hd s', m.prepare s now = ok (some hd, s')

/-- The translated layer `m` meets the RFC spec `r`, its items read by `rd`,
on the states `Rel` relates to an RFC log and to what crossed, answering
lengths of at most `bound`. A unit the layer takes from above with the
request `rq` crosses as asked `asks rq` (`Calls`, below: the identity, but
for a layer whose application calls it outside the trait). Nothing here
names a protocol. -/
structure MeetsRfc (m : layer.Layer S Bl Ab Rq Rd Rf Ur) (r : Rfc E B U W D)
    (rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq' Ur) (Item Rd Rf))
    (bound : Nat) (asks : Rq → Rq') (Rel : S → List E → List (Ev Bl Ab Rq' Ur Rd Rf) → Prop) :
    Prop where
  /-- Allowed and given, in every related state. -/
  kept : ∀ {s l h}, Rel s l h → Kept r rd l h
  /-- An arrival is taken by events at the call; what it hands up lies in
  the octets. Right after an `Up`, the upper layer's refusal of it is taken
  as an input from above. -/
  arrive : ∀ {s l h} (now : U64) (b : Bl) (o : Slice U8), Rel s l h →
    ∃ a s' es, m.arrive s now b o = ok (a, s') ∧ Fits o.val a ∧
      Rel s' (l ++ es) (h ++ .below b o.val :: answer o.val a) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ rg, a = .Up rg → ∀ why, ∃ s'' es', m.refused s' now b o why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ .below b o.val :: answer o.val a ++ [.above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)
  /-- `header` changes nothing. With `some hd`, `wrap` writes the header in
  front of the unit, leaves the unit as it is, and its events take the unit
  from above and make the buffer an output down. With `none`, the layer has
  work after `want`. -/
  header : ∀ {s l h} (rq : Rq), Rel s l h → ∃ o, m.header s rq = ok o ∧
    (∀ hd, o = some hd → hd.len.val ≤ bound ∧
      ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
        ∃ s' out' es, m.wrap s now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Rel s' (l ++ es) (h ++ [.above (.unit (asks rq) (out.val.drop hd.len.val)),
            .down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    (o = none → ∀ (now : U64) s', m.want s now rq = ok s' → Busy m s' now)
  /-- `want` returns; its events take nothing. -/
  want : ∀ {s l h} (now : U64) (rq : Rq), Rel s l h → ∃ s' es, m.want s now rq = ok s' ∧
    Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
  /-- `prepare` returns; its events take nothing. With `some hd`, `emit`
  writes exactly `hd.len` octets, and its events make them an output down.
  With `none`, what was due by now was done, and with no wake nothing is
  owed. -/
  prepare : ∀ {s l h} (now : U64), Rel s l h → ∃ o s' es, m.prepare s now = ok (o, s') ∧
    Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
    (∀ hd, o = some hd → hd.len.val ≤ bound ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', m.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
      ∀ w : U64, m.wake s' = ok w → w.val = U64.max →
        r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))
  /-- The wake comes before every time the log can be finished only
  before, unless a deadline was already missed. -/
  wake : ∀ {s l h}, Rel s l h → ∃ w : U64, m.wake s = ok w ∧
    (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)

/-- The layer built by `new` refines the RFC spec `r cfg`: for every
configuration the constructor returns normally, the layer it builds meets
the RFC spec from the empty log with nothing crossed, and it refuses only
invalid configurations. -/
def RefinesRfc {Cfg : Type} (new : Cfg → Result (Option S)) (m : layer.Layer S Bl Ab Rq Rd Rf Ur)
    (r : Cfg → Rfc E B U W D)
    (rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq' Ur) (Item Rd Rf))
    (bound : Nat) (asks : Rq → Rq') (Valid : Cfg → Prop) : Prop :=
  ∃ Rel : Cfg → S → List E → List (Ev Bl Ab Rq' Ur Rd Rf) → Prop,
    (∀ cfg, MeetsRfc m (r cfg) rd bound asks (Rel cfg)) ∧
    ∀ cfg, ∃ result, new cfg = ok result ∧ match result with
      | some s => Rel cfg s [] []
      | none => ¬ Valid cfg

end Form

/-! ## What `Kept` says of one call -/

section Step

variable {E B U W D Bl Ab Rq Rd Rf Ur : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)}

/-- What crossed handed over what a log the RFC allows shows each side
(`Rfc.Gave`): `Kept` is `Layer.MeetsRfc`'s `given`, with the order fixed. -/
theorem Kept.gave {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf)} (k : Kept r rd l h) :
    r.Gave rd l (ups h) (downs h) :=
  ⟨r.madeUp l, r.madeDown l, k.up, k.down,
    Rfc.Shows.inOrder k.allowed (List.prefix_refl _) (List.prefix_refl _)⟩

theorem forall₂_append_cancel {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (h : List.Forall₂ R (a ++ a') (b ++ b')) (h₀ : List.Forall₂ R a b) : List.Forall₂ R a' b' := by
  induction h₀ with
  | nil => simpa using h
  | cons _ _ ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ rest => exact ih rest

/-- `Kept` before and after a call: the call's events `es` took exactly
the call's inputs `xs`, read, and made exactly its outputs. -/
theorem Kept.step {l es : List E} {h xs : List (Ev Bl Ab Rq Ur Rd Rf)} (k : Kept r rd l h)
    (k' : Kept r rd (l ++ es) (h ++ xs)) :
    es.flatMap r.below = tookBelow rd h xs ∧ es.flatMap r.above = tookAbove rd h xs ∧
      List.Forall₂ rd.up (ups xs) (es.flatMap r.up) ∧
      List.Forall₂ rd.down (downs xs) (es.flatMap r.down) := by
  have b' := k'.below
  have a' := k'.above
  rw [List.flatMap_append, k.below, tookBelow_append] at b'
  rw [List.flatMap_append, k.above, tookAbove_append] at a'
  refine ⟨by simpa using b', by simpa using a', ?_, ?_⟩
  · have u := k'.up
    simp only [ups_append, Rfc.madeUp, List.flatMap_append] at u
    exact forall₂_append_cancel u k.up
  · have d := k'.down
    simp only [downs_append, Rfc.madeDown, List.flatMap_append] at d
    exact forall₂_append_cancel d k.down

end Step

/-! ## Every state a run reaches -/

section Reach

variable {S Bl Ab Rq Rd Rf Ur : Type}

/-- The states the calls a stack makes bring a layer to, from `s₀`: an
arrival; an arrival handed up and refused above, with the same arguments,
as `arrive_through` does; `want`; `prepare`, alone or followed by `emit` on
a buffer of the length it answered; `wrap` on a buffer that holds the
header `header` answered. -/
inductive Reach (m : layer.Layer S Bl Ab Rq Rd Rf Ur) (s₀ : S) : S → Prop
  | start : Reach m s₀ s₀
  | arrive {s s' : S} {now : U64} {b : Bl} {o : Slice U8} {a : layer.Arrival Ab Rf} :
      Reach m s₀ s → m.arrive s now b o = ok (a, s') → Reach m s₀ s'
  | refused {s s' s'' : S} {now : U64} {b : Bl} {o : Slice U8} {rg : layer.Range Ab} {why : Ur} :
      Reach m s₀ s → m.arrive s now b o = ok (.Up rg, s') → m.refused s' now b o why = ok s'' →
      Reach m s₀ s''
  | want {s s' : S} {now : U64} {rq : Rq} :
      Reach m s₀ s → m.want s now rq = ok s' → Reach m s₀ s'
  | prepare {s s' : S} {now : U64} {o : Option (layer.Header Rd)} :
      Reach m s₀ s → m.prepare s now = ok (o, s') → Reach m s₀ s'
  | emit {s s' s'' : S} {now : U64} {hd : layer.Header Rd} {out out' : Slice U8} :
      Reach m s₀ s → m.prepare s now = ok (some hd, s') → out.length = hd.len.val →
      m.emit s' now out = ok (s'', out') → Reach m s₀ s''
  | wrap {s s' : S} {now : U64} {rq : Rq} {hd : layer.Header Rd} {out out' : Slice U8} :
      Reach m s₀ s → m.header s rq = ok (some hd) → hd.len.val ≤ out.length →
      m.wrap s now rq out = ok (s', out') → Reach m s₀ s'

variable {E B U W D Rq' : Type} {m : layer.Layer S Bl Ab Rq Rd Rf Ur} {r : Rfc E B U W D}
  {rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq' Ur) (Item Rd Rf)} {bound : Nat}
  {asks : Rq → Rq'} {Rel : S → List E → List (Ev Bl Ab Rq' Ur Rd Rf) → Prop}

/-- Every state the calls bring a layer to, from a state that meets the
RFC spec, meets it, with the log and what crossed grown. -/
theorem MeetsRfc.reach (hm : MeetsRfc m r rd bound asks Rel) {s₀ s : S} (run : Reach m s₀ s)
    {l : List E} {h : List (Ev Bl Ab Rq' Ur Rd Rf)} (rel : Rel s₀ l h) :
    ∃ l' h', Rel s l' h' ∧ l <+: l' ∧ h <+: h' := by
  induction run with
  | start => exact ⟨l, h, rel, List.prefix_refl _, List.prefix_refl _⟩
  | arrive _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', es, e', -, r', -, -, -⟩ := hm.arrive _ _ _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | refused _ ea er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', es, e', -, -, -, -, k⟩ := hm.arrive _ _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨s'', es', er', r'', -⟩ := k _ rfl _
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
    · rw [List.append_assoc]; exact List.prefix_append _ _
    · rw [List.append_assoc]; exact List.prefix_append _ _
  | want _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨s', es, e', r', -⟩ := hm.want _ _ r₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph⟩
  | prepare _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', r', -⟩ := hm.prepare _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph⟩
  | emit _ ep hl ee ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', -, -, k, -⟩ := hm.prepare _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, k⟩ := k _ rfl
    obtain ⟨s'', out', es', ee', -, r'', -⟩ := k _ hl
    rw [ee] at ee'
    simp only [ok.injEq, Prod.mk.injEq] at ee'
    obtain ⟨rfl, rfl⟩ := ee'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | wrap _ eh hl ew ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, eh', k, -⟩ := hm.header _ r₁
    rw [eh] at eh'
    simp only [ok.injEq] at eh'
    subst eh'
    obtain ⟨-, k⟩ := k _ rfl
    obtain ⟨s', out', es, ew', -, -, r', -⟩ := k _ _ hl
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩

/-- Every state the calls bring a layer to, from what its constructor builds
for a valid configuration, has an RFC log the RFC allows, whose events took
exactly what crossed, read, and made exactly what was handed over: a
statement in the RFC spec's own items. -/
theorem RefinesRfc.reach {Cfg : Type} {new : Cfg → Result (Option S)} {r : Cfg → Rfc E B U W D}
    {Valid : Cfg → Prop} (hr : RefinesRfc new m r rd bound asks Valid) {cfg : Cfg}
    (valid : Valid cfg) : ∃ s₀, new cfg = ok (some s₀) ∧ ∀ s, Reach m s₀ s →
      ∃ (l : List E) (h : List (Ev Bl Ab Rq' Ur Rd Rf)), Kept (r cfg) rd l h := by
  obtain ⟨Rel, meets, starts⟩ := hr
  obtain ⟨result, e, start⟩ := starts cfg
  cases result with
  | none => exact absurd valid start
  | some s₀ =>
    refine ⟨s₀, e, fun s run => ?_⟩
    obtain ⟨l, h, rel, -, -⟩ := (meets cfg).reach run start
    exact ⟨l, h, (meets cfg).kept rel⟩

end Reach

/-! ## Time -/

section Time

variable {E B U W D : Type} {r : Rfc E B U W D}

theorem latest_append (l es : List E) : r.latest (l ++ es) = max (r.latest l) (r.latest es) := by
  induction l with
  | nil => simp [Rfc.latest]
  | cons e l ih => simp only [List.cons_append, Rfc.latest, ih]; omega

theorem latest_le_of_at {t : Nat} {es : List E} (h : r.At t es) : r.latest es ≤ t ∨ es = [] := by
  induction es with
  | nil => exact Or.inr rfl
  | cons e es ih =>
    left
    have rest : r.At t es := fun e' he' t' ht' => h e' (List.mem_cons_of_mem _ he') t' ht'
    have hd : (r.time e).getD 0 ≤ t := by
      cases ht : r.time e with
      | none => simp
      | some t' => simp [h e List.mem_cons_self t' ht]
    simp only [Rfc.latest]
    rcases ih rest with le | rfl
    · omega
    · simp [Rfc.latest]; omega

/-- Events timed at a call leave the call's clock where it was. -/
theorem clock_append_at {l es : List E} {now : U64} (h : r.At (r.clock l now) es) :
    r.clock (l ++ es) now = r.clock l now := by
  simp only [Rfc.clock, latest_append]
  rcases latest_le_of_at h with le | rfl
  · simp only [Rfc.clock] at le; omega
  · simp [Rfc.latest]

end Time

/-! ## Doing nothing fails -/

section Nothing

variable {S Bl Ab Rq Rd Rf Ur : Type}

/-- The layer that does nothing: every call leaves the state as it is,
`arrive` answers `Done`, `header` and `prepare` answer `none`, `emit` and
`wrap` leave the buffer as it is, and the wake is `wake`. -/
def nothing (S Bl Ab Rq Rd Rf Ur : Type) (wake : U64) : layer.Layer S Bl Ab Rq Rd Rf Ur where
  arrive s _ _ _ := ok (.Done, s)
  refused s _ _ _ _ := ok s
  header _ _ := ok none
  want s _ _ := ok s
  prepare s _ := ok (none, s)
  emit s _ out := ok (s, out)
  wrap s _ _ out := ok (s, out)
  wake _ := ok wake

variable {E B U W D Rq' : Type}

/-- The layer that does nothing, with the wake never, meets no RFC spec,
read with any reading, on any relation that relates some state, with any
bound, when the layer above can ask it to send something: its `header`
answers `none`, and it has no work. -/
theorem nothing_fails [Nonempty Rq] (r : Rfc E B U W D)
    (rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq' Ur) (Item Rd Rf)) (bound : Nat)
    (asks : Rq → Rq') (Rel : S → List E → List (Ev Bl Ab Rq' Ur Rd Rf) → Prop) (s : S)
    (l : List E) (h : List (Ev Bl Ab Rq' Ur Rd Rf)) (rel : Rel s l h) (wake : U64)
    (never : wake.val = U64.max) :
    ¬ MeetsRfc (nothing S Bl Ab Rq Rd Rf Ur wake) r rd bound asks Rel := by
  intro hm
  obtain ⟨rq⟩ := ‹Nonempty Rq›
  obtain ⟨o, e, -, busy⟩ := hm.header rq rel
  simp only [nothing, ok.injEq] at e
  subst e
  rcases busy rfl 0#u64 s rfl with ⟨w, ew, hw⟩ | ⟨hd, s', ep⟩
  · simp only [nothing, ok.injEq] at ew
    subst ew
    exact hw never
  · simp [nothing] at ep

/-- With any wake, the layer that does nothing meets only an RFC spec under
which every input from below can be taken by allowed events that hand
nothing over, after which the log can still be finished from the next
moment: every arrival is dropped and nothing is owed for it. An RFC spec
that requires an answer to some input by the time it arrives is met by no
layer that does nothing. -/
theorem nothing_only_drops (wake : U64) {r : Rfc E B U W D}
    {rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq' Ur) (Item Rd Rf)} {bound : Nat}
    {asks : Rq → Rq'} {Rel : S → List E → List (Ev Bl Ab Rq' Ur Rd Rf) → Prop}
    (hm : MeetsRfc (nothing S Bl Ab Rq Rd Rf Ur wake) r rd bound asks Rel) {s : S} {l : List E}
    {h : List (Ev Bl Ab Rq' Ur Rd Rf)} (rel : Rel s l h) (now : U64) (b : Bl) (o : Slice U8) :
    ∃ es es', r.Allowed (l ++ es ++ es') ∧
      es.flatMap r.below = [rd.below (downs h) (b, o.val)] ∧ es.flatMap r.above = [] ∧
      es.flatMap r.up = [] ∧ es.flatMap r.down = [] ∧
      es'.flatMap r.below = [] ∧ es'.flatMap r.above = [] ∧
      es'.flatMap r.up = [] ∧ es'.flatMap r.down = [] ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es ++ es') (r.clock l now + 1)) := by
  obtain ⟨a, s', es, e, -, r', at', onA, -⟩ := hm.arrive now b o rel
  simp only [nothing, ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨o', s'', es', e', r'', -, -, none'⟩ := hm.prepare now r'
  simp only [nothing, ok.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨onP, -⟩ := none' rfl
  have k := hm.kept rel
  have k' := hm.kept r'
  have k'' := hm.kept r''
  obtain ⟨tb, ta, tu, td⟩ := Kept.step k k'
  obtain ⟨tb', ta', tu', td'⟩ := Kept.step (es := es') (xs := []) k' (by rw [List.append_nil]; exact k'')
  simp only [answer] at tb ta tu td
  simp only [tookBelow, tookAbove, List.append_nil] at tb ta
  refine ⟨es, es', k''.allowed, ?_, ta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [tookBelow] using tb
  · simpa [ups] using (List.forall₂_nil_left_iff.mp tu)
  · simpa [downs] using (List.forall₂_nil_left_iff.mp td)
  · simpa [tookBelow] using tb'
  · simpa [tookAbove] using ta'
  · simpa [ups] using (List.forall₂_nil_left_iff.mp tu')
  · simpa [downs] using (List.forall₂_nil_left_iff.mp td')
  · intro rec
    have same := clock_append_at at'
    have rec' := onA rec
    rw [← same] at rec' ⊢
    exact onP rec'

end Nothing

#print axioms Kept.gave
#print axioms Kept.step
#print axioms clock_append_at
#print axioms MeetsRfc.reach
#print axioms RefinesRfc.reach
#print axioms nothing_fails
#print axioms nothing_only_drops

end Calls
end Machines
