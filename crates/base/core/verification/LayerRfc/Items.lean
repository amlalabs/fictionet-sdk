module
public import FictionetCore
@[expose] public section

/-! # What crosses a layer's sides: items, events and their projections -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## A layer's items -/

/-- A unit with what is asked of the layer it goes to, or a refusal. -/
inductive Item (R F : Type) where
  /-- The octets of a unit, with what is asked. -/
  | unit (asked : R) (octets : List U8)
  /-- A refusal, and why (it holds the record it refuses). -/
  | refusal (why : F)
  /-- A SEND with what is asked, whose unit the layer below can never send:
  no octets were written. -/
  | request (asked : R)

/-- What the layer above gives a layer: a unit through the trait, a refusal
of the record the layer handed up, or a call of the layer's own API. -/
inductive Asked (R F Q : Type) where
  /-- The octets of a unit, with what is asked. -/
  | unit (asked : R) (octets : List U8)
  /-- A refusal of the record handed up, and why. -/
  | refusal (why : F)
  /-- A call of the layer's API. -/
  | call (q : Q)
  /-- A SEND with what is asked, which this layer can never carry out. -/
  | request (asked : R)

/-- What a layer gives the layer above: a record handed up at an arrival,
or the answer to a call of its API. -/
inductive Told (Ab A N : Type) where
  /-- A record handed up. -/
  | record (a : Ab)
  /-- The answer to a call. -/
  | answer (x : A)
  /-- The error a SEND from above returns: this layer can never send its
  unit, for this reason (RFC 1122 3.4). -/
  | never (f : N)

/-- What a layer takes from below as an input of its RFC: a record, or the
error the layer below answered a SEND of this layer's with. -/
inductive Took (Bl N : Type) where
  /-- A record. -/
  | record (b : Bl)
  /-- A SEND's error. -/
  | never (f : N)

/-- A record or a SEND's error from below, as the layer below handed it
up. -/
@[simp] def Took.told {Bl A N : Type} : Took Bl N → Told Bl A N
  | .record b => .record b
  | .never f => .never f

/-- A unit or refusal handed down, as the layer below takes it from
above. -/
def Item.asked {R F Q : Type} : Item R F → Asked R F Q
  | .unit r o => .unit r o
  | .refusal f => .refusal f
  | .request r => .request r

/-- One item that crossed a side of a layer whose records from below are
`Bl`, records up `Ab`, requests from above `Rq`, refusals from above `Ur`,
requests down `Rd`, refusals down `Rf`, API calls `Q` and answers `A`. -/
inductive Ev (Bl Ab Rq Ur Rd Rf Q A N : Type) where
  /-- Taken from below. -/
  | below (b : Bl)
  /-- Offered from below and not taken: no room while an output was owed. -/
  | offered (b : Bl)
  /-- Taken from below: the layer below can never send the unit this layer
  asked it to send, for this reason (SEND's error, RFC 1122 3.4). -/
  | unsent (f : N)
  /-- Handed up. -/
  | up (t : Told Ab A N)
  /-- Taken from above. -/
  | above (w : Asked Rq Ur Q)
  /-- Handed down. -/
  | down (d : Item Rd Rf)
  /-- An output offered down at a call at the time `time` and answered
  "later" by the layer below: the `deferred` call recorded it, with the
  deferral event it logged (`MeetsRfc.prepare`, `DeferredThen`). It carries
  only the call's time, so a join can pass up a deferral one of its parts
  made inside the join's call. -/
  | deferred (time : Nat)
  /-- Made up by the upper layer of a chain from a unit the lower layer held
  in its own memory, and let go by the join: the record lives no longer than
  that memory, so the join hands it nowhere (`held_through`). A single layer
  never logs one; a chain's own log shows each one its join let go. -/
  | lost (t : Told Ab A N)
  /-- Caller released a held reassembled unit without taking it
  (`HeldThen.drop`, `Holds::release(now, None)`). -/
  | released
  /-- Handed up: the IPv6 address resolution `t` failed (`take_failed_v6`
  answered `some t`, RFC 4861 7.2.2). Like `deferred`'s time, the native
  `u64` token is recorded as its value. -/
  | failedUp (t : Nat)
  /-- Taken from below: the IPv6 address resolution `t` failed
  (`failed_v6 now t`, RFC 4861 7.2.2). -/
  | failed (t : Nat)
  /-- Answered to the layer above: the unit it asked to send waits on the
  IPv6 address resolution `t` (`resolving_v6` answered `some t`). -/
  | resolving (t : Nat)
  /-- Taken from below: the output just deferred waits on the IPv6 address
  resolution `t` (`waiting_for_v6 t`). -/
  | waiting (t : Nat)

/-- A layer's API: calls of its own, outside the trait, each on the layer's
state at a time, with its answer, and the calls the layer admits in a state
(`admits`): those within the resources the layer was configured with, such
as a free socket for a new receive port, room in a send queue, or a receive
buffer as long as what it receives. The form asks the call clause only of
admitted calls; a caller keeps within the configured resources. Every call
is admitted unless the layer says otherwise. -/
structure Api (S Q A : Type) where
  /-- A call: the answer and the layer's state after it. -/
  call : S → U64 → Q → Result (A × S)
  /-- The calls the layer admits in a state. -/
  admits : S → Q → Prop := fun _ _ => True

/-- No API: no call exists. -/
def Api.none (S : Type) : Api S Empty Empty where
  call _ _ q := q.elim

section Items

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- An item taken from below, if it is one. -/
def Ev.asBelow : Ev Bl Ab Rq Ur Rd Rf Q A N → Option Bl
  | .below b => some b
  | _ => none

/-- An item offered from below, taken or not, if it is one. -/
def Ev.asArrival : Ev Bl Ab Rq Ur Rd Rf Q A N → Option Bl
  | .below b => some b
  | .offered b => some b
  | _ => none

/-- An item offered from below and not taken, if it is one. -/
def Ev.asOffered : Ev Bl Ab Rq Ur Rd Rf Q A N → Option Bl
  | .offered b => some b
  | _ => none

/-- An item handed up, if it is one. -/
def Ev.asUp : Ev Bl Ab Rq Ur Rd Rf Q A N → Option (Told Ab A N)
  | .up t => some t
  | _ => none

/-- An item taken from above, if it is one. -/
def Ev.asAbove : Ev Bl Ab Rq Ur Rd Rf Q A N → Option (Asked Rq Ur Q)
  | .above w => some w
  | _ => none

/-- An item handed down, if it is one. -/
def Ev.asDown : Ev Bl Ab Rq Ur Rd Rf Q A N → Option (Item Rd Rf)
  | .down d => some d
  | _ => none

/-- The resolution events are none of the items the projections read. -/
@[simp] theorem Ev.asBelow_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem Ev.asBelow_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem Ev.asBelow_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem Ev.asBelow_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem Ev.asArrival_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem Ev.asArrival_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem Ev.asArrival_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem Ev.asArrival_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem Ev.asOffered_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem Ev.asOffered_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem Ev.asOffered_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem Ev.asOffered_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem Ev.asUp_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem Ev.asUp_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem Ev.asUp_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem Ev.asUp_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem Ev.asAbove_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem Ev.asAbove_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem Ev.asAbove_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem Ev.asAbove_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem Ev.asDown_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem Ev.asDown_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem Ev.asDown_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem Ev.asDown_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl

/-- What was taken from below, in order. -/
def belows (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Bl := h.filterMap Ev.asBelow

/-- What was offered from below, taken or not, in order. -/
def arrivals (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Bl := h.filterMap Ev.asArrival

/-- What came from below, taken or not: each record, and each SEND's error,
in order. -/
def came (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Took Bl N) :=
  h.filterMap fun
    | .below b => some (.record b)
    | .offered b => some (.record b)
    | .unsent f => some (.never f)
    | _ => none

@[simp] theorem came_nil : came ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem came_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    came (h ++ h') = came h ++ came h' := List.filterMap_append
@[simp] theorem came_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    came (e :: h) = (match e with
      | .below b => [Took.record b] | .offered b => [.record b] | .unsent f => [.never f]
      | _ => []) ++ came h := by
  cases e <;> rfl
@[simp] theorem came_map_lost (ls : List (Told Ab A N)) :
    came (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by
  induction ls <;> simp_all

/-- What was offered from below and not taken, in order. -/
def offereds (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Bl := h.filterMap Ev.asOffered

/-- What was handed up, in order. -/
def ups (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Told Ab A N) := h.filterMap Ev.asUp

/-- What was taken from above, in order. -/
def aboves (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Asked Rq Ur Q) := h.filterMap Ev.asAbove

/-- What was made up, handed or let go by a join, in order. -/
def outs (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Told Ab A N) :=
  h.filterMap fun
    | .up t => some t
    | .lost t => some t
    | _ => none

/-- What a join let go, in order. -/
def losts (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Told Ab A N) :=
  h.filterMap fun
    | .lost t => some t
    | _ => none

@[simp] theorem outs_nil : outs ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem losts_nil : losts ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem outs_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    outs (h ++ h') = outs h ++ outs h' := List.filterMap_append
@[simp] theorem losts_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    losts (h ++ h') = losts h ++ losts h' := List.filterMap_append
@[simp] theorem outs_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    outs (e :: h) = (match e with | .up t => [t] | .lost t => [t] | _ => []) ++ outs h := by
  cases e <;> rfl
@[simp] theorem losts_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    losts (e :: h) = (match e with | .lost t => [t] | _ => []) ++ losts h := by
  cases e <;> rfl

/-- With nothing let go, what was made up is what was handed up. -/
theorem outs_of_losts (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (n : losts h = []) :
    outs h = ups h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp_all [ups, List.filterMap_cons, Ev.asUp]

/-- What was handed down, in order. -/
def downs (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List (Item Rd Rf) := h.filterMap Ev.asDown

section Lost

variable (ls : List (Told Ab A N))

@[simp] theorem belows_lost : belows (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by induction ls <;> simp_all [belows, Ev.asBelow]
@[simp] theorem arrivals_lost : arrivals (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by induction ls <;> simp_all [arrivals, Ev.asArrival]
@[simp] theorem offereds_lost : offereds (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by induction ls <;> simp_all [offereds, Ev.asOffered]
@[simp] theorem ups_lost : ups (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by induction ls <;> simp_all [ups, Ev.asUp]
@[simp] theorem aboves_lost : aboves (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by induction ls <;> simp_all [aboves, Ev.asAbove]
@[simp] theorem downs_lost : downs (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = [] := by induction ls <;> simp_all [downs, Ev.asDown]
@[simp] theorem outs_lost : outs (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = ls := by induction ls <;> simp_all [outs]
@[simp] theorem losts_lost : losts (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur)
    (Rd := Rd) (Rf := Rf) (Q := Q))) = ls := by induction ls <;> simp_all [losts]

end Lost

@[simp] theorem belows_nil : belows ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem arrivals_nil : arrivals ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem offereds_nil : offereds ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem ups_nil : ups ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem aboves_nil : aboves ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem downs_nil : downs ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl

@[simp] theorem belows_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    belows (h ++ h') = belows h ++ belows h' := List.filterMap_append
@[simp] theorem arrivals_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    arrivals (h ++ h') = arrivals h ++ arrivals h' := List.filterMap_append
@[simp] theorem offereds_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    offereds (h ++ h') = offereds h ++ offereds h' := List.filterMap_append
@[simp] theorem ups_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    ups (h ++ h') = ups h ++ ups h' := List.filterMap_append
@[simp] theorem aboves_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    aboves (h ++ h') = aboves h ++ aboves h' := List.filterMap_append
@[simp] theorem downs_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    downs (h ++ h') = downs h ++ downs h' := List.filterMap_append

@[simp] theorem belows_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    belows (e :: h) = e.asBelow.toList ++ belows h := by
  cases e <;> rfl
@[simp] theorem arrivals_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    arrivals (e :: h) = e.asArrival.toList ++ arrivals h := by
  cases e <;> rfl
@[simp] theorem offereds_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    offereds (e :: h) = e.asOffered.toList ++ offereds h := by
  cases e <;> rfl
@[simp] theorem ups_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    ups (e :: h) = e.asUp.toList ++ ups h := by
  cases e <;> rfl
@[simp] theorem aboves_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    aboves (e :: h) = e.asAbove.toList ++ aboves h := by
  cases e <;> rfl
@[simp] theorem downs_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    downs (e :: h) = e.asDown.toList ++ downs h := by
  cases e <;> rfl

@[simp] theorem asBelow_below (b : Bl) : (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = some b :=
  rfl
@[simp] theorem asBelow_offered (b : Bl) :
    (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asBelow_up (t : Told Ab A N) : (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none :=
  rfl
@[simp] theorem asBelow_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asBelow_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asArrival_below (b : Bl) :
    (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = some b := rfl
@[simp] theorem asArrival_offered (b : Bl) :
    (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = some b := rfl
@[simp] theorem asArrival_up (t : Told Ab A N) :
    (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asArrival_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asArrival_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asOffered_below (b : Bl) :
    (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asOffered_offered (b : Bl) :
    (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = some b := rfl
@[simp] theorem asOffered_up (t : Told Ab A N) :
    (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asOffered_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asOffered_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asUp_below (b : Bl) : (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem asUp_offered (b : Bl) : (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none :=
  rfl
@[simp] theorem asUp_up (t : Told Ab A N) : (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = some t := rfl
@[simp] theorem asUp_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem asUp_down (d : Item Rd Rf) : (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none :=
  rfl
@[simp] theorem asAbove_below (b : Bl) : (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none :=
  rfl
@[simp] theorem asAbove_offered (b : Bl) :
    (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem asAbove_up (t : Told Ab A N) : (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none :=
  rfl
@[simp] theorem asAbove_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = some w := rfl
@[simp] theorem asAbove_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem asDown_below (b : Bl) : (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none :=
  rfl
@[simp] theorem asDown_offered (b : Bl) :
    (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem asDown_up (t : Told Ab A N) : (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none :=
  rfl
@[simp] theorem asDown_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem asDown_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = some d := rfl
@[simp] theorem asBelow_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asArrival_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asOffered_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asUp_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem asAbove_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem asDown_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem asBelow_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asArrival_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asOffered_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asUp_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem asAbove_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem asDown_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem asBelow_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asArrival_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asOffered_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asUp_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem asAbove_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem asDown_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl
@[simp] theorem asBelow_deferred (time : Nat) :
    (Ev.deferred time : Ev Bl Ab Rq Ur Rd Rf Q A N).asBelow = none := rfl
@[simp] theorem asArrival_deferred (time : Nat) :
    (Ev.deferred time : Ev Bl Ab Rq Ur Rd Rf Q A N).asArrival = none := rfl
@[simp] theorem asOffered_deferred (time : Nat) :
    (Ev.deferred time : Ev Bl Ab Rq Ur Rd Rf Q A N).asOffered = none := rfl
@[simp] theorem asUp_deferred (time : Nat) :
    (Ev.deferred time : Ev Bl Ab Rq Ur Rd Rf Q A N).asUp = none := rfl
@[simp] theorem asAbove_deferred (time : Nat) :
    (Ev.deferred time : Ev Bl Ab Rq Ur Rd Rf Q A N).asAbove = none := rfl
@[simp] theorem asDown_deferred (time : Nat) :
    (Ev.deferred time : Ev Bl Ab Rq Ur Rd Rf Q A N).asDown = none := rfl

/-- The time of a deferral, if the item is one. -/
def Ev.asDeferred : Ev Bl Ab Rq Ur Rd Rf Q A N → Option Nat
  | .deferred now => some now
  | _ => none

@[simp] theorem Ev.asDeferred_failedUp (t : Nat) : (Ev.failedUp t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem Ev.asDeferred_failed (t : Nat) : (Ev.failed t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem Ev.asDeferred_resolving (t : Nat) : (Ev.resolving t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem Ev.asDeferred_waiting (t : Nat) : (Ev.waiting t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl

/-- The times of the deferrals in what crossed, in order. -/
def deferreds (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Nat := h.filterMap Ev.asDeferred

@[simp] theorem deferreds_nil : deferreds ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem deferreds_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    deferreds (h ++ h') = deferreds h ++ deferreds h' := List.filterMap_append
@[simp] theorem deferreds_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    deferreds (e :: h) = e.asDeferred.toList ++ deferreds h := by
  cases e <;> rfl

/-- The items an arrival hands over, after the record itself: nothing for
`Done`, the record for `Up`, a refusal down for `Refused`. -/
def answer : layer.Arrival Ab Rf → List (Ev Bl Ab Rq Ur Rd Rf Q A N)
  | .Done => []
  | .Up a => [.up (.record a)]
  | .Held => []
  | .Refused f => [.down (.refusal f)]

/-- The items a `pull` hands over: the record for `Up`, nothing for a
record taken on the way or for nothing owed. -/
def pulled : layer.Pulled Ab → List (Ev Bl Ab Rq Ur Rd Rf Q A N)
  | .Up a => [.up (.record a)]
  | .Taken => []
  | .Nothing => []

/-- The octets `o` padded with zero octets up to `n`, as a join pads an
output shorter than the least length its header asks (RFC 894: "the data
field should be padded (with octets of zero) to meet the Ethernet minimum
frame size"). -/
def pad (n : Nat) (o : List U8) : List U8 := o ++ List.replicate (n - o.length) 0#u8

theorem pad_of_le {n : Nat} {o : List U8} (h : n ≤ o.length) : pad n o = o := by
  simp [pad, Nat.sub_eq_zero_of_le h]

@[simp] theorem pad_length (n : Nat) (o : List U8) : (pad n o).length = max n o.length := by
  simp [pad]; omega

/-- A `Refused` answer holds the record `b` it refuses. -/
def Hands (back : Rf → Bl → Prop) (b : Bl) : layer.Arrival Ab Rf → Prop
  | .Refused f => back f b
  | _ => True

end Items

end Calls
end Machines
