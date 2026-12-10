module
public import FictionetCore
public import RfcRefines
@[expose] public section

/-! # A layer of calls refines its RFC spec

`RfcRefines.lean` says what it is for a translated machine to meet its RFC
spec when the machine holds items and its neighbors pull them
(`Layer.MeetsRfc`). The layers of `base/core/src/layer.rs` hold nothing between
two layers: an arrival goes up through every layer in one call, each layer
taking the record the one below hands it (a record that carries its own
octets, a slice of the frame) and handing up a record of its own; an output
is sized (`prepare`) and then written top layer first (`emit` of the upper
into `out[header..]`, then `wrap` of the lower). This file says the same
thing for those calls (`Calls.MeetsRfc`), over the Aeneas translation of the
two traits (`fictionet_core.layer.Takes`, whose `LayerInst` is the layer's
`layer.Layer`), with nothing about any protocol. `LayerJoin.lean` joins two
layers by `Chain` and `Pair`.

**The RFC spec and the reading.** The RFC spec is core's `Rfc` and its
items are read by core's `Reading`, as in `RfcRefines.lean`; nothing is
restated. A layer's items are:
* below: the record the layer below handed it (its octets are in it);
* up (`Told`): a record this layer handed up from an arrival, or the
  answer to a call of its own API;
* above (`Asked`): a unit the upper layer wrote, with what it asked; the
  upper layer's refusal of the record this layer handed up last; or a call
  of this layer's API;
* down (`Item`): a unit this layer wrote, with what it asks of the lower
  layer, or this layer's refusal of the record it was given (the `Refused`
  answer of `arrive`, which holds that record).

**What crossed, in order (`Ev`).** Calls interleave inputs and outputs, and
the reading of an input may use what was handed the other way before it
(a refusal is read with the items handed up so far, so it names the one it
refuses). So the relation carries one list of what crossed each side, in
the order it crossed (`h : List Ev`), in place of the four lists of a
`Trace`. `tookBelow` and `tookAbove` read the inputs of such a list, each
with what had been handed the other way before it. A record offered from
below that the layer did not take (`Ev.offered`, below) is in the list and
read by nothing.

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
* `arrive` takes the record from below and answers `Done` (nothing goes
  up), `Up` (a record goes up) or `Refused` (a refusal goes down, holding
  the record it refuses: `back`). Right after an `Up`, `refused` of any
  refusal from above that hands that record back (`backUp`) returns and
  takes the refusal as an input from above (this is where the joins call
  it: `arrive_through` right after the upper layer's refusal,
  `Chain::refused` and `Pair::refused` passing a refusal from above them to
  the layer that handed the record up).
* A layer that gathers a unit from several arrivals (IP's reassembly) holds
  it in its own memory: `arrive` answers `Held`, its events having taken the
  record from below. The join then reads the record of the unit (`held`),
  hands it to the layer above in the same call, keeps what the layer needs
  of a refusal of it (`held_refused`) and lets it go (`release`). Each of
  these keeps the form (`HeldThen`): handed up, the events hand the record
  up; refused by a refusal that holds it, the events take the refusal; let
  go without being handed up (no record held, or the layer above would hold
  it in turn), the events take nothing.
* The layer's own API (`Api`, below) is a call like the others: `call`
  returns, and its events take the call from above and hand its answer up.
* `header` changes nothing. It answers `Now hd`, `Later` or `Never f`: a
  unit the layer can never send (no route, no source address, a unit over
  the MTU) is refused for good with the error its SEND returns (RFC 1122
  3.4), the events taking the SEND and handing the error up; the layer
  above then drops the unit (`unsent`), its events handing the SEND down
  and taking the error. A layer that answers `Now` passes on, as its own
  SEND's error, the error the layer below answers for what it asks of it.
  When it answers `Now hd`, `wrap` on a buffer of
  at least `hd.len` octets returns a buffer as long, whose octets past
  `hd.len` (the unit the upper layer wrote) are left as they were, and its
  events take that unit with the request as one input from above and make
  one output down: the whole buffer, followed by the zero octets the join
  pads it with up to the least length the header asks (`hd.least`, a
  medium's minimum frame: `pad`), with `hd.requested`. The padding is the
  layer's output, written by the join on its behalf; the layer's RFC reads
  the padded frame.
* `want` returns; its events take nothing (it starts what lets this layer
  send, a resolution).
* `prepare` returns; its events take nothing (timers). When it answers
  `some hd`, `emit` on a buffer of exactly `hd.len` octets returns one as
  long, and its events make exactly one output down: those octets, with
  `hd.requested`. An event that sends may be logged at `prepare` or at
  `emit`; both run at the same `now` in a poll.
* The lengths a layer answers (`header`'s length and least length,
  `prepare`'s) are at most `bound`, so a join of layers can add them up
  without overflowing a `usize`. `prepare` answers a whole output, whose
  length is all of it.

**Required.**
* Inputs are taken: `arrive`, `refused`, `wrap` and `call` take their input
  whatever it is, by events (`Kept`). The one exception is room, as
  `Spec.RequiredBy.roomBelow` has it: a layer may leave a record from below
  untaken (answering `Done`, the record logged as `offered`, its events
  taking nothing) only while it holds an output for the layer below, that
  is, only while its `prepare` at that time answers an output (`Owes`), or
  would once it cleared what the layer below answered "later" for
  (`HeldBack`).
  With calls nothing is held between layers, so a record not taken is not
  kept by the neighbor, as it would be in the step form: it is lost, as
  one lost on the wire, and never answered by the RFC's events. `header`
  answers `Later` only while the layer has work: after `want` it has a wake
  or an output to prepare (`Busy`); a unit it can never send it refuses
  (`Never`), which needs no work.
* Records owed up with no input (`pull`: the link's address reports and
  parameters, a neighbour found unreachable) go up as records handed up,
  one step a call (`Pulled`): `Up`, `Taken` on the way, or `Nothing`.
* Nothing owed is left: when `prepare` answers `none`, the wake is never
  (`u64::MAX`) and `pull` answers `Nothing`, the log is `Finished`, unless a deadline was already
  missed when the last event was logged. Outputs made are always handed
  over (`Kept`), so none is ever owed but unsent.
* Deadlines are met. A call at a time `c` the log could still be finished
  from leaves it finishable from `c` (`arrive`, `refused`, `call`, `pull`, `want`,
  `wrap`, a `prepare` that answers `some`, `emit`): what an input requires
  by `c` is done by the `prepare` and `emit` calls of the same poll. A
  `prepare` that answers `none` at `c` leaves the log finishable from
  `c + 1`: whatever was due by `c` was done by then. And while the log can
  be finished by `t` and not later, the wake comes before `t` and is not
  never, as `Spec.RequiredBy.wakes`.
* A deferral moves a deadline inside the RFC log; nothing is excused. When
  the layer below answers "later" to an output asking `q` at a call whose
  clock is `c`, the `deferred` call may log one deferral event at `c`
  (`DeferredThen`); what crossed records every "later", and a deferral
  event takes one of those records from below (`Reading.deferred`, read by
  `Kept.below`), so no other call can log one. The protocol's RFC spec reads it as moving the deadline
  `c` of the outputs that ask `q` to `c + 1`, and nothing else
  (`Rfc.Worth`); a deferral is an input from below, not this side's own
  event, so no log is finished by deferring (`Rfc.Recoverable`). Every deadline clause above
  holds as stated, of the log with its deferrals.

These are `Spec.RequiredBy`'s clauses with calls in place of steps and
pulls: `onTimeBelow`/`onTimeAbove` (the deadline clauses), `holdsUp` and
`holdsDown` (nothing made is ever held), `roomBelow` (a record left untaken
only while an output is owed), `roomAbove`, `takesBelow` and `takesAbove`
(every input is taken; `header`'s `none` is the one way to say "not now",
and it needs work pending), `quiet` and `wakes`.

**Refusals hold their records (`back`, `backUp`).** A refusal hands the
record it refuses back down: `back f b` says that the refusal `f` holds the
record `b`, and every `Refused f` the layer answers holds the record it was
given. A refusal from above is taken when it holds the record this layer
handed up last (`backUp`); one that holds another record is not a refusal
of anything this layer handed up. The joins pass the upper layer's
relation down as the lower layer's: both are the same relation on the
shared record the two exchange, as the types the two layers take and hand
are the same.

**The layer's own API (`Api`).** A layer's API (the application's calls on
a transport's rows: TCP's OPEN, SEND, RECEIVE, CLOSE and ABORT, UDP's bind,
send and receive) changes its state in calls that are not the trait's. They
are what the RFC spec takes from above and hands up, so `Kept` counts them:
a call `q` crosses as `Asked.call q` from above and its answer `x` as
`Told.answer x` up, both read by the reading as any other item. The API is
one function over the layer's state (`Api.call`); for the acceptance test it
is a translated function, over a call record and an answer record of the
SDK's shared interfaces. A layer with no API has `Api.none` (no call
exists), and the form is then the trait's alone. A layer at the top of a
stack takes no unit from above through the trait: its request is core's
`layer.NoUnit`, which has no value, so the `header` clause asks nothing of
it.

**Doing nothing fails.** The layer that does nothing (`nothing`: every call
leaves the state as it is, `arrive` answers `Done`, `header` and `prepare`
answer `none`, the wake is never) meets no RFC spec with any API, reading,
relation and bound, as soon as a related state and a request from above
exist (`nothing_fails`): its `header` answers `Later` with no work pending.
With any other wake it meets only an RFC spec under which every input from
below can be dropped, with nothing owed from the next moment on
(`nothing_only_drops`); it owes no output, so it has no room to leave an
arrival untaken. An RFC spec that requires an answer to some input by the
time it arrives is met by no such layer. -/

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

/-! ## Reading what crossed as the RFC's inputs -/

section Read

variable {B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- The inputs from below of `h`, each read with what had been handed down
before it; `done` is what crossed before `h`. A record offered and not
taken is no input. -/
def tookBelow (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) :
    List (Ev Bl Ab Rq Ur Rd Rf Q A N) → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → List B
  | _, [] => []
  | done, e :: es =>
    (match e with
      | .below b => [rd.below (downs done) (.record b)]
      | .unsent f => [rd.below (downs done) (.never f)]
      | .deferred t => (rd.deferred t).toList
      | _ => []) ++ tookBelow rd (done ++ [e]) es

/-- The inputs from above of `h`, each read with what had been handed up
before it; `done` is what crossed before `h`. -/
def tookAbove (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) :
    List (Ev Bl Ab Rq Ur Rd Rf Q A N) → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → List W
  | _, [] => []
  | done, e :: es =>
    (match e with
      | .above w => [rd.above (ups done) w]
      | .released => rd.released.toList
      | _ => []) ++ tookAbove rd (done ++ [e]) es

variable {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}

theorem tookBelow_append (done xs ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    tookBelow rd done (xs ++ ys) = tookBelow rd done xs ++ tookBelow rd (done ++ xs) ys := by
  induction xs generalizing done with
  | nil => simp [tookBelow]
  | cons e es ih => simp [tookBelow, ih, List.append_assoc]

theorem tookAbove_append (done xs ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    tookAbove rd done (xs ++ ys) = tookAbove rd done xs ++ tookAbove rd (done ++ xs) ys := by
  induction xs generalizing done with
  | nil => simp [tookAbove]
  | cons e es ih => simp [tookAbove, ih, List.append_assoc]

end Read

/-! ## The form -/

section Form

variable {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- Allowed and given, of a log `l` and what crossed `h`: the RFC allows
the log, its events took exactly the inputs of `h`, read, and made exactly
its outputs, item by item and in order. -/
structure Kept (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop where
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

/-- The event makes an output down, and each output down it makes stands
for a unit asking `q` of the layer below. -/
def Asks (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (q : Rd)
    (e : E) : Prop :=
  r.down e ≠ [] ∧ ∀ o ∈ r.down e, ∃ out, rd.down (.unit q out) o

/-- What the `deferred` call leaves, after `prepare` at `now` answered an
output asking `q` of the layer below and the layer below answered "later":
the state `s''` is related to the log `l` grown by the call's events `es'`,
and what crossed records the "later" at the call's time. The call logs no
deferral (none of `es'` is one), or exactly one, `d`, at the call's clock,
whose waiting outputs all ask `q`. The RFC spec reads `d` as moving the
deadline of the outputs waiting on it from the clock to the next time
(`Rfc.Worth`), and nothing else. -/
def DeferredThen (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (s'' : S) (l es' : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (q : Rd) (now : U64) : Prop :=
  Rel s'' (l ++ es') (h ++ [.deferred (callTime now)]) ∧
    ((∀ e ∈ es', ¬ r.Defers e) ∨
      ∃ d, es' = [d] ∧ r.Defers d ∧ r.time d = some (r.clock l now) ∧
        ∀ e, r.Waits d e → Asks r rd q e)

/-- The `deferred` call of a spec with no deferral event: no deferral
logged. -/
theorem DeferredThen.plain {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {s'' : S} {l es' : List E}
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {q : Rd} {now : U64} (nd : ∀ e, ¬ r.Defers e)
    (rel : Rel s'' (l ++ es') (h ++ [.deferred (callTime now)])) :
    DeferredThen r rd Rel s'' l es' h q now :=
  ⟨rel, Or.inl fun e _ => nd e⟩

/-- The layer has work: a wake, or an output `prepare` answers. -/
def Busy (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (s : S) (now : U64) : Prop :=
  (∃ w : U64, m.LayerInst.wake s = ok w ∧ w.val ≠ U64.max) ∨
    ∃ hd s', m.LayerInst.prepare s now = ok (some hd, s')

/-- The layer owes the layer below an output at `now`: its `prepare`
answers one (never `pull`). Under Form 2 Decision 2, `arrive` may leave an
incoming record untaken (`.offered`) ONLY while the layer owes an output
(`OwesPrepare`, or `HeldBack`: one the layer below answered "later" for)
AND the RFC spec's `controlOnly` predicate holds for that arrival (so
upper-layer and open-connection data is never dropped, and a quiet layer
with nothing owed must take every control arrival as well). Every
`RefinesRfc` instantiation should also be audited on its `api.admits`,
`sized`, `Due`, and `controlOnly` predicates. -/
def OwesPrepare (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (s : S) (now : U64) : Prop :=
  ∃ hd s', m.LayerInst.prepare s now = ok (some hd, s')

/-- Alias for `OwesPrepare` (`prepare = some` only). -/
abbrev Owes := @OwesPrepare

/-- The layer owes the layer below an output at `now` that only the layer
below's "later" holds back: once the layer clears what it marked deferred
(`unblocked`), its `prepare` answers one. A layer marks an output deferred
only in its `deferred` call, after the layer below answered "later". -/
def HeldBack (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (s : S) (now : U64) : Prop :=
  ∃ s₁, m.LayerInst.unblocked s = ok s₁ ∧ OwesPrepare m s₁ now

/-- In the states `P` holds of, every header the layer answers asks no
least length beyond its own: the join pads nothing behind it. A layer that
is the upper layer of a chain is one of these (an IP layer, a transport);
the medium's layer, whose header asks a minimum frame, is the lowest. -/
def PadsNothing (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (P : S → Prop) : Prop :=
  ∀ s rq hd, P s → m.LayerInst.header s rq = ok (.Now hd) → hd.least.val ≤ hd.len.val

/-- After `arrive` answered `Held`, the layer holds, in its own memory, a
unit it gathered from several arrivals, and the layer is in `s`, related to
the log `l` and what crossed `h`. What the join does next keeps the form,
each call timed at `now`, the arrival's time:
* `release` with no refusal, the unit not handed up (no record is held, or
  the layer above would hold it in turn and the join lets it go): its events
  take nothing;
* `held` answers the record of the unit, if one is held: handed up, then
  `release` with no refusal, its events hand that record up; or, refused
  from above by a refusal that holds that record (`backUp`), `held_refused`
  keeps what the layer needs of the refusal and `release` with it takes the
  refusal as an input from above, its events answering it. -/
structure HeldThen {E B U W D : Type} (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Rfc E B U W D)
    (backUp : Ur → Ab → Prop) (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s : S) (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) : Prop where
  drop : ∃ s' es, m.HoldsInst.release s now none = ok s' ∧ Rel s' (l ++ es) (h ++ [.released]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
  held : ∃ o, m.held s = ok o ∧ ∀ x, o = some x →
    (∃ s' es, m.HoldsInst.release s now none = ok s' ∧
      Rel s' (l ++ es) (h ++ [.up (.record x)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    ∀ why, backUp why x → ∃ k, m.held_refused s why = ok k ∧
      ∃ s' es, m.HoldsInst.release s now (some k) = ok s' ∧
        Rel s' (l ++ es) (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- The translated layer `m`, with its API `api`, meets the RFC spec `r`,
its items read by `rd`, on the states `Rel` relates to an RFC log and to
what crossed, answering lengths of at most `bound`; its refusals hold the
records they refuse (`back`), and a refusal from above of the record it
handed up holds that record (`backUp`). Nothing here names a protocol. -/
structure MeetsRfc (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (bound : Nat) (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop := fun _ _ => True)
    (sizedDown : Rd → Nat → Prop := fun _ _ => True) : Prop where
  /-- Allowed and given, in every related state. -/
  kept : ∀ {s l h}, Rel s l h → Kept r rd l h
  /-- An arrival is taken by events at the call; a refusal holds the record
  refused. Right after an `Up`, the upper layer's refusal of the record
  handed up is taken as an input from above. Only while `prepare` owes a
  downward output (`OwesPrepare`, or `HeldBack`: owed and answered "later"
  by the layer below) AND the arrival is control-only
  (`r.controlOnly`) may the layer leave the record untaken: it answers `Done`,
  and its events take nothing. Upper-layer and open-connection data is always
  taken. -/
  arrive : ∀ {s l h} (now : U64) (b : Bl), Rel s l h →
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        r.controlOnly l (rd.below (downs h) (.record b)) ∧
        ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))
  /-- A call of the API the layer admits is taken by events at the call,
  which hand its answer up. -/
  call : ∀ {s l h} (now : U64) (q : Q), api.admits s q → Rel s l h →
    ∃ x s' es, api.call s now q = ok (x, s') ∧
      Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
  /-- `pull` hands up a record the layer owes with no input (the link's
  address reports and parameters, RFC 4862 5.4.5 and 5.5.4; a neighbour it
  found unreachable, RFC 4861 7.3.3), or takes one step of it: events at
  the call take nothing from below and hand up what `pull` gives. Right
  after an `Up`, the upper layer's refusal of the record handed up is taken
  as an input from above. -/
  pull : ∀ {s l h} (now : U64), Rel s l h →
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)
  /-- `header` changes nothing. With `Now hd`, `wrap` writes the header in
  front of the unit, leaves the unit as it is, and its events take the unit
  from above and make the buffer, padded to `hd.least`, an output down; and
  if the layer below can never send what this layer asks of it, the error it
  answers is this SEND's (its events take the SEND, hand down the request,
  take the error and hand it up). With `Later`, the layer has work after
  `want` (and a finite wake if `prepare` returns `none`). With `Never f`,
  events at any time take the SEND from above and hand up its error `f`
  (RFC 1122 3.4), the state as it is. -/
  header : ∀ {s l h} (rq : Rq), Rel s l h → ∃ o, m.LayerInst.header s rq = ok o ∧
    (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
      (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
        sized rq (out.length - hd.len.val) →
        ∃ s' out' es, m.LayerInst.wrap s now rq out = ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          sizedDown hd.requested (pad hd.least.val out'.val).length ∧
          Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
      ∀ (now : U64) (f : N), ∃ es, Rel s (l ++ es) (h ++ [.above (.request rq),
          .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    (o = .Later → ∀ (now : U64) s', m.LayerInst.want s now rq = ok s' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨ m.LayerInst.header s' rq = ok .Later) →
      Busy m s' now ∧ ∀ s'', m.LayerInst.prepare s' now = ok (none, s'') →
        ∃ w, m.LayerInst.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ now : U64, ∃ es,
      Rel s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))
  /-- `want` returns; its events take nothing. -/
  want : ∀ {s l h} (now : U64) (rq : Rq), Rel s l h → ∃ s' es,
    m.LayerInst.want s now rq = ok s' ∧
    Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
  /-- `prepare` returns; its events take nothing. With `some hd`, `emit`
  writes exactly `hd.len` octets and its events make them an output down;
  `unsent` drops it when the layer below can never send it (RFC 1122 3.4);
  and `deferred` marks it waiting when the layer below answered `Later`
  (Form 2 Decision 1): what crossed records the "later" at the call's
  time, and the call logs no deferral, or one deferral event at the clock
  for the request `hd` asked (`DeferredThen`). With `none`, what was due by now was done
  (`OnTime (clock + 1) clock`), and when nothing is owed up
  (`pull = .Nothing`), nothing is `Due` while `wake > clock` and with no
  wake (`wake = U64.max`) the log is `Finished`. -/
  prepare : ∀ {s l h} (now : U64), Rel s l h → ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
    Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
    (∀ hd, o = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
      OnTime r l es (r.clock l now) (r.clock l now) ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
      (∀ f : N, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
      (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
        DeferredThen r rd Rel s'' (l ++ es) es' h hd.requested now ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
    (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
      ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
        (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
          ¬ r.Due (l ++ es) (r.clock l now)) ∧
        ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
          r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))
  /-- A lower layer handled a control arrival internally (`Arrival::Done`)
  that may have resolved an earlier `Sending::Later`: clearing deferrals
  preserves `Rel` with no RFC log change. -/
  unblocked : ∀ {s l h}, Rel s l h → ∃ s', m.LayerInst.unblocked s = ok s' ∧ Rel s' l h
  /-- The wake comes before every time the log can be finished only
  before, unless a deadline was already missed. -/
  wake : ∀ {s l h}, Rel s l h → ∃ w : U64, m.LayerInst.wake s = ok w ∧
    (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  /-- Combined well-founded progress across `pull`, quiet `prepare`, `wake`,
  and per-instant `emit`/`unsent` burst termination:
  (1) `pull = .Taken` strictly decreases `rank`;
  (2) `pull = .Nothing` and quiet `prepare = none` never increase `rank`;
  (3) when both `prepare = none` and `pull = .Nothing` at `now` with a finite
      wake `w ≠ U64.max` (and `r.clock l now < U64.max / 2`), `w` lies strictly
      in the future (`r.clock l now < w.val`) and polling at `w` either produces
      a down output, produces an up record, reaches true quiescence (`wake = U64.max`
      AND `pull = .Nothing`), or strictly decreases `rank`;
  (4) `emit` and `unsent` strictly decrease `burst` so the layer comes to rest
      in finitely many steps at any fixed instant `now`. -/
  progress : ∃ (rank burst : S → Nat),
    (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
    (∀ {s l h} (now : U64) s' s'' (w : U64),
      Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
      m.pull s' now = ok (.Nothing, s'') →
      m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
      r.clock l now < w.val ∧
        ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
          (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
            (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
              m.pull s3 w = ok (.Nothing, s4)) ∨
            rank s3 < rank s')) ∧
    (∀ {s l h} (now : U64) hd s' out s'' out',
      Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
      out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
      burst s'' < burst s) ∧
    (∀ {s l h} (now : U64) hd s' f s'',
      Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.unsent s' now f = ok s'' →
      burst s'' < burst s)

/-- The layer built by `new` refines the RFC spec `r cfg`: for every
configuration the constructor returns normally, the layer it builds meets
the RFC spec from the empty log with nothing crossed, and it refuses only
invalid configurations. -/
def RefinesRfc {Cfg : Type} (new : Cfg → Result (Option S)) (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K)
    (api : Api S Q A) (r : Cfg → Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (bound : Nat) (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop) (Valid : Cfg → Prop)
    (sized : Rq → Nat → Prop := fun _ _ => True)
    (sizedDown : Rd → Nat → Prop := fun _ _ => True) : Prop :=
  ∃ Rel : Cfg → S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop,
    (∀ cfg, MeetsRfc m api (r cfg) rd bound back backUp (Rel cfg) sized sizedDown) ∧
    ∀ cfg, ∃ result, new cfg = ok result ∧ match result with
      | some s => Rel cfg s [] []
      | none => ¬ Valid cfg

end Form

/-! ## What `Kept` says of one call -/

section Step

variable {E B U W D Bl Ab Rq Rd Rf Ur Q A N : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}

/-- What crossed handed over what a log the RFC allows shows each side
(`Rfc.Gave`): `Kept` is `Layer.MeetsRfc`'s `given`, with the order fixed. -/
theorem Kept.gave {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (k : Kept r rd l h) :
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
theorem Kept.step {l es : List E} {h xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (k : Kept r rd l h)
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

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- The states the calls a stack makes bring a layer to, from `s₀`: an
arrival; an arrival handed up and refused above by a refusal that holds the
record handed up, as `arrive_through` does; a call of the API; `want`;
`prepare`, alone or followed by `emit` on a buffer of the length it
answered; `wrap` on a buffer that holds the header `header` answered. -/
inductive Reach (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A)
    (backUp : Ur → Ab → Prop) (s₀ : S) (sized : Rq → Nat → Prop := fun _ _ => True) : S → Prop
  | start : Reach m api backUp s₀ sized s₀
  | arrive {s s' : S} {now : U64} {b : Bl} {a : layer.Arrival Ab Rf} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (a, s') → a ≠ .Held →
      Reach m api backUp s₀ sized s'
  | refused {s s' s'' : S} {now : U64} {b : Bl} {x : Ab} {why : Ur} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (.Up x, s') → backUp why x →
      m.refused s' now why = ok s'' → Reach m api backUp s₀ sized s''
  | release {s s' s'' : S} {now : U64} {b : Bl} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (.Held, s') →
      m.HoldsInst.release s' now none = ok s'' → Reach m api backUp s₀ sized s''
  | heldRefused {s s' s'' : S} {now : U64} {b : Bl} {x : Ab} {why : Ur} {k : K} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (.Held, s') → m.held s' = ok (some x) →
      backUp why x → m.held_refused s' why = ok k →
      m.HoldsInst.release s' now (some k) = ok s'' → Reach m api backUp s₀ sized s''
  | call {s s' : S} {now : U64} {q : Q} {x : A} :
      Reach m api backUp s₀ sized s → api.admits s q → api.call s now q = ok (x, s') →
      Reach m api backUp s₀ sized s'
  | pull {s s' : S} {now : U64} {p : layer.Pulled Ab} :
      Reach m api backUp s₀ sized s → m.pull s now = ok (p, s') → Reach m api backUp s₀ sized s'
  | pulledRefused {s s' s'' : S} {now : U64} {x : Ab} {why : Ur} :
      Reach m api backUp s₀ sized s → m.pull s now = ok (.Up x, s') → backUp why x →
      m.refused s' now why = ok s'' → Reach m api backUp s₀ sized s''
  | want {s s' : S} {now : U64} {rq : Rq} :
      Reach m api backUp s₀ sized s → m.LayerInst.want s now rq = ok s' → Reach m api backUp s₀ sized s'
  | prepare {s s' : S} {now : U64} {o : Option (layer.Header Rd)} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (o, s') →
      Reach m api backUp s₀ sized s'
  | emit {s s' s'' : S} {now : U64} {hd : layer.Header Rd} {out out' : Slice U8} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (some hd, s') →
      out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
      Reach m api backUp s₀ sized s''
  | unsent {s s' s'' : S} {now : U64} {hd : layer.Header Rd} {f : N} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.unsent s' now f = ok s'' → Reach m api backUp s₀ sized s''
  | deferred {s s' s'' : S} {now : U64} {hd : layer.Header Rd} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.deferred s' now = ok s'' → Reach m api backUp s₀ sized s''
  | wrap {s s' : S} {now : U64} {rq : Rq} {hd : layer.Header Rd} {out out' : Slice U8} :
      Reach m api backUp s₀ sized s → m.LayerInst.header s rq = ok (.Now hd) →
      hd.len.val ≤ out.length → sized rq (out.length - hd.len.val) →
      m.LayerInst.wrap s now rq out = ok (s', out') →
      Reach m api backUp s₀ sized s'

/-- What a call does about deferrals: nothing (`plain`); calls `prepare`,
inside which a join may defer one of its parts' outputs (`prepares`); or is
the `deferred` call after a `prepare` (`defers`). -/
inductive CallKind where
  | plain
  | prepares
  | defers

/-- One call the stack makes on a layer at `now`, from `s` to `s'`: one of
the steps of `Reach`, alone, with its time and its kind. -/
inductive OneCall (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A)
    (backUp : Ur → Ab → Prop) (sized : Rq → Nat → Prop) (now : U64) : S → S → CallKind → Prop
  | arrive {s s' : S} {b : Bl} {a : layer.Arrival Ab Rf} :
      m.arrive s now b = ok (a, s') → a ≠ .Held → OneCall m api backUp sized now s s' .plain
  | refused {s s' s'' : S} {b : Bl} {x : Ab} {why : Ur} :
      m.arrive s now b = ok (.Up x, s') → backUp why x → m.refused s' now why = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | release {s s' s'' : S} {b : Bl} :
      m.arrive s now b = ok (.Held, s') → m.HoldsInst.release s' now none = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | heldRefused {s s' s'' : S} {b : Bl} {x : Ab} {why : Ur} {k : K} :
      m.arrive s now b = ok (.Held, s') → m.held s' = ok (some x) → backUp why x →
      m.held_refused s' why = ok k → m.HoldsInst.release s' now (some k) = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | call {s s' : S} {q : Q} {x : A} :
      api.admits s q → api.call s now q = ok (x, s') → OneCall m api backUp sized now s s' .plain
  | pull {s s' : S} {p : layer.Pulled Ab} :
      m.pull s now = ok (p, s') → OneCall m api backUp sized now s s' .plain
  | pulledRefused {s s' s'' : S} {x : Ab} {why : Ur} :
      m.pull s now = ok (.Up x, s') → backUp why x → m.refused s' now why = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | want {s s' : S} {rq : Rq} :
      m.LayerInst.want s now rq = ok s' → OneCall m api backUp sized now s s' .plain
  | prepare {s s' : S} {o : Option (layer.Header Rd)} :
      m.LayerInst.prepare s now = ok (o, s') → OneCall m api backUp sized now s s' .prepares
  | emit {s s' s'' : S} {hd : layer.Header Rd} {out out' : Slice U8} :
      m.LayerInst.prepare s now = ok (some hd, s') → out.length = hd.len.val →
      m.LayerInst.emit s' now out = ok (s'', out') → OneCall m api backUp sized now s s'' .prepares
  | unsent {s s' s'' : S} {hd : layer.Header Rd} {f : N} :
      m.LayerInst.prepare s now = ok (some hd, s') → m.LayerInst.unsent s' now f = ok s'' →
      OneCall m api backUp sized now s s'' .prepares
  | deferred {s s' s'' : S} {hd : layer.Header Rd} :
      m.LayerInst.prepare s now = ok (some hd, s') → m.LayerInst.deferred s' now = ok s'' →
      OneCall m api backUp sized now s s'' .defers
  | wrap {s s' : S} {rq : Rq} {hd : layer.Header Rd} {out out' : Slice U8} :
      m.LayerInst.header s rq = ok (.Now hd) → hd.len.val ≤ out.length →
      sized rq (out.length - hd.len.val) → m.LayerInst.wrap s now rq out = ok (s', out') →
      OneCall m api backUp sized now s s' .plain

/-- A property every call keeps holds in every state the calls reach: each
step of `Reach` is one call at its time. -/
theorem Reach.oneCall {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {sized : Rq → Nat → Prop} {s₀ s : S} {P : S → Prop}
    (run : Reach m api backUp s₀ sized s) (start : P s₀)
    (step : ∀ {t t' : S} (now : U64) (k : CallKind), P t → OneCall m api backUp sized now t t' k → P t') :
    P s := by
  induction run with
  | start => exact start
  | arrive _ e hne ih => exact step _ _ ih (.arrive e hne)
  | refused _ ea hb er ih => exact step _ _ ih (.refused ea hb er)
  | release _ ea er ih => exact step _ _ ih (.release ea er)
  | heldRefused _ ea eh hb ek er ih => exact step _ _ ih (.heldRefused ea eh hb ek er)
  | call _ ha e ih => exact step _ _ ih (.call ha e)
  | pull _ e ih => exact step _ _ ih (.pull e)
  | pulledRefused _ ep hb er ih => exact step _ _ ih (.pulledRefused ep hb er)
  | want _ e ih => exact step _ _ ih (.want e)
  | prepare _ e ih => exact step _ _ ih (.prepare e)
  | emit _ ep hl ee ih => exact step _ _ ih (.emit ep hl ee)
  | unsent _ ep eu ih => exact step _ _ ih (.unsent ep eu)
  | deferred _ ep ed ih => exact step _ _ ih (.deferred ep ed)
  | wrap _ eh hl hsz ew ih => exact step _ _ ih (.wrap eh hl hsz ew)

variable {E B U W D : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}

/-- Every state the calls bring a layer to, from a state that meets the
RFC spec, meets it, with the log and what crossed grown. -/
theorem MeetsRfc.reach (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown) {s₀ s : S}
    (run : Reach m api backUp s₀ sized s) {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (rel : Rel s₀ l h) : ∃ l' h', Rel s l' h' ∧ l <+: l' ∧ h <+: h' := by
  induction run with
  | start => exact ⟨l, h, rel, List.prefix_refl _, List.prefix_refl _⟩
  | arrive _ e hne ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, r', -⟩ | ⟨-, -, -, es, r', -⟩
    · exact ⟨_, _, r' hne, pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
    · exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | refused _ ea hb er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er', r'', -⟩ := k _ rfl _ hb
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · rw [List.append_assoc]; exact List.prefix_append _ _
    · cases c
  | release _ ea er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, -, -, -, k, -⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er', r'', -⟩ := (k rfl).drop
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · rw [List.append_assoc]; exact List.prefix_append _ _
    · cases c
  | heldRefused _ ea eh hb ek er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, -, -, -, k, -⟩ | ⟨c, -⟩
    · obtain ⟨o, eo, ko⟩ := (k rfl).held
      rw [eh] at eo
      simp only [ok.injEq] at eo
      subst eo
      obtain ⟨-, kr⟩ := ko _ rfl
      obtain ⟨k', ek', s'', es', er', r'', -⟩ := kr _ hb
      rw [ek] at ek'
      simp only [ok.injEq] at ek'
      subst ek'
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · simp only [List.append_assoc]; exact List.prefix_append _ _
    · cases c
  | call _ ha e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨x, s', es, e', r', -⟩ := hm.call _ _ ha r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | pull _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨p, s', es, e', r', -⟩ := hm.pull _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | pulledRefused _ ep hb er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨p, s', es, e', -, -, -, k⟩ := hm.pull _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨s'', es', er', r'', -⟩ := k _ rfl _ hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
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
    obtain ⟨-, -, -, k, -⟩ := k _ rfl
    obtain ⟨s'', out', es', ee', -, r'', -⟩ := k _ hl
    rw [ee] at ee'
    simp only [ok.injEq, Prod.mk.injEq] at ee'
    obtain ⟨rfl, rfl⟩ := ee'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | unsent _ ep eu ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', -, -, k, -⟩ := hm.prepare _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, -, k, -⟩ := k _ rfl
    obtain ⟨s'', es', eu', r'', -⟩ := k _
    rw [eu] at eu'
    simp only [ok.injEq] at eu'
    subst eu'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | deferred _ ep ed ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', -, -, k, -⟩ := hm.prepare _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, -, -, k⟩ := k _ rfl
    obtain ⟨s'', es', ed', ⟨r'', -⟩, -⟩ := k
    rw [ed] at ed'
    simp only [ok.injEq] at ed'
    subst ed'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | wrap _ eh hl hsz ew ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, eh', k, -⟩ := hm.header _ r₁
    rw [eh] at eh'
    simp only [ok.injEq] at eh'
    subst eh'
    obtain ⟨-, -, k, -⟩ := k _ rfl
    obtain ⟨s', out', es, ew', -, -, -, r', -⟩ := k _ _ hl hsz
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩

/-- Every state the calls bring a layer to, from what its constructor builds
for a valid configuration, has an RFC log the RFC allows, whose events took
exactly what crossed, read, and made exactly what was handed over: a
statement in the RFC spec's own items. -/
theorem RefinesRfc.reach {Cfg : Type} {new : Cfg → Result (Option S)} {r : Cfg → Rfc E B U W D}
    {Valid : Cfg → Prop} (hr : RefinesRfc new m api r rd bound back backUp Valid sized sizedDown)
    {cfg : Cfg} (valid : Valid cfg) : ∃ s₀, new cfg = ok (some s₀) ∧
      ∀ s, Reach m api backUp s₀ sized s →
      ∃ (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)), Kept (r cfg) rd l h := by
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

variable {S Bl Ab Rq Rd Rf Ur N K : Type}

/-- The layer that does nothing: every call leaves the state as it is,
`arrive` answers `Done`, `header` answers `Later`, `prepare` `none`,
`pull` `Nothing`, `emit` and
`wrap` leave the buffer as it is, and the wake is `wake`. -/
def nothing (S Bl Ab Rf Ur Rq Rd N : Type) (wake : U64) : layer.Takes S Bl Ab Rf Ur Rq Rd N Unit where
  LayerInst := {
    header := fun _ _ => ok .Later
    want := fun s _ _ => ok s
    prepare := fun s _ => ok (none, s)
    emit := fun s _ out => ok (s, out)
    unsent := fun s _ _ => ok s
    deferred := fun s _ => ok s
    unblocked := fun s => ok s
    wrap := fun s _ _ out => ok (s, out)
    wake := fun _ => ok wake }
  HoldsInst := { release := fun s _ _ => ok s }
  arrive s _ _ := ok (.Done, s)
  refused s _ _ := ok s
  held _ := ok none
  held_refused _ _ := ok ()
  pull s _ := ok (.Nothing, s)

variable {E B U W D Q A : Type}

/-- The layer that does nothing, with the wake never, meets no RFC spec,
with any API, read with any reading, on any relation that relates some
state, with any bound, when the layer above can ask it to send something:
its `header` answers `Later`, and it has no work. -/
theorem nothing_fails [Nonempty Rq] (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (wake : U64)
    (never : wake.val = U64.max) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rq⟩ := ‹Nonempty Rq›
  obtain ⟨o, e, -, busy, -⟩ := hm.header rq rel
  simp only [nothing, ok.injEq] at e
  subst e
  rcases (busy rfl 0#u64 s rfl (Or.inr rfl)).1 with ⟨w, ew, hw⟩ | ⟨hd, s', ep⟩
  · simp only [nothing, ok.injEq] at ew
    subst ew
    exact hw never
  · simp [nothing] at ep

/-- With any wake, the layer that does nothing meets only an RFC spec under
which every input from below can be taken by allowed events that hand
nothing over, after which the log can still be finished from the next
moment: every arrival is dropped and nothing is owed for it. It owes no
output, so it never has the room exception to leave an arrival untaken. An
RFC spec that requires an answer to some input by the time it arrives is
met by no layer that does nothing. -/
theorem nothing_only_drops (wake : U64) {api : Api S Q A} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    (hm : MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown)
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (rel : Rel s l h)
    (now : U64) (b : Bl) :
    ∃ es es', r.Allowed (l ++ es ++ es') ∧
      es.flatMap r.below = [rd.below (downs h) (.record b)] ∧ es.flatMap r.above = [] ∧
      es.flatMap r.up = [] ∧ es.flatMap r.down = [] ∧
      es'.flatMap r.below = [] ∧ es'.flatMap r.above = [] ∧
      es'.flatMap r.up = [] ∧ es'.flatMap r.down = [] ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es ++ es') (r.clock l now + 1)) := by
  obtain ⟨a, s', e, -, k⟩ := hm.arrive now b rel
  simp only [nothing, ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases k with ⟨es, r', at', onA, -⟩ | ⟨-, owes, -⟩
  swap
  · rcases owes with ⟨hd, s₁, ep⟩ | ⟨s₁, eu, hd, s₂, ep⟩
    · simp [nothing] at ep
    · simp only [nothing, ok.injEq] at eu
      subst eu
      simp [nothing] at ep
  have r' := r' (by intro c; cases c)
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

/-- A layer that returns `pull = .Taken` without advancing state meets no RFC
spec on any relation that relates some state: `progress` rules out infinite
`.Taken` loops. -/
def takenLoop (S Bl Ab Rf Ur Rq Rd N : Type) (wake : U64) : layer.Takes S Bl Ab Rf Ur Rq Rd N Unit :=
  { nothing S Bl Ab Rf Ur Rq Rd N wake with pull := fun s _ => ok (.Taken, s) }

theorem taken_loop_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (wake : U64) :
    ¬ MeetsRfc (takenLoop S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, hdec, -⟩ := hm.progress
  exact Nat.lt_irrefl (rank s) (hdec 0#u64 s rel rfl)

/-- The layer that does nothing with `wake = 0` meets no RFC spec from any
related state whose clock at `0` is below `U64.max / 2`. -/
theorem wake_zero_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h)
    (hclk : r.clock l 0#u64 < U64.max / 2) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N 0#u64) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, -, -, -, hprog, -⟩ := hm.progress
  have hlt := (hprog 0#u64 s s 0#u64 rel rfl rfl rfl (by simp [U64.max, U64.numBits]) hclk).1
  exact Nat.not_lt_zero _ hlt

/-- The layer that does nothing with ANY finite constant `wake ≠ U64.max`
meets no RFC spec from any related state whose clock at `0` is below
`U64.max / 2`. -/
theorem wake_const_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (wake : U64)
    (hfin : wake.val ≠ U64.max) (hclk : r.clock l 0#u64 < U64.max / 2) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, -, -, -, hprog, -⟩ := hm.progress
  obtain ⟨-, o'', s3, ep, hcase⟩ := hprog 0#u64 s s wake rel rfl rfl rfl hfin hclk
  simp only [nothing, ok.injEq, Prod.mk.injEq] at ep
  obtain ⟨rfl, rfl⟩ := ep
  rcases hcase with hs | ⟨x, s4, hp⟩ | ⟨w'', s4, ew, hmax, -⟩ | hlt
  · simp at hs
  · simp [nothing] at hp
  · simp only [nothing, ok.injEq] at ew; subst ew; exact hfin hmax
  · exact Nat.lt_irrefl _ hlt

/-- A 2-state flip-flop that alternates `prepare = none` and `pull = .Taken`. -/
def flipFlop (Bl Ab Rf Ur Rq Rd N : Type) (d : U64) : layer.Takes Bool Bl Ab Rf Ur Rq Rd N Unit where
  LayerInst :=
    { header := fun _ _ => ok .Later
      want := fun _ _ _ => ok true
      prepare := fun armed now =>
        if armed && decide (d.val ≤ now.val) then ok (none, false) else ok (none, true)
      emit := fun s _ out => ok (s, out)
      unsent := fun s _ _ => ok s
      deferred := fun s _ => ok s
      unblocked := fun s => ok s
      wrap := fun s _ _ out => ok (s, out)
      wake := fun armed => ok (if armed then d else core.num.U64.MAX) }
  HoldsInst := { release := fun s _ _ => ok s }
  arrive := fun s _ _ => ok (.Done, s)
  refused := fun s _ _ => ok s
  held := fun _ => ok none
  held_refused := fun _ _ => ok ()
  pull := fun armed _ => if armed then ok (.Nothing, true) else ok (.Taken, true)

/-- The 2-state `prepare <-> pull = .Taken` flip-flop meets no RFC spec from
an armed state with a future finite wake. -/
theorem flipFlop_fails (api : Api Bool Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : Bool → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel true l h) (d : U64)
    (hpos : 0 < d.val) (hfin : d.val ≠ U64.max) (hclk : r.clock l 0#u64 < U64.max / 2) :
    ¬ MeetsRfc (flipFlop Bl Ab Rf Ur Rq Rd N d) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, htaken, -, -, hprog, -⟩ := hm.progress
  have hprep0 : (flipFlop Bl Ab Rf Ur Rq Rd N d).LayerInst.prepare true 0#u64 = ok (none, true) := by
    simp [flipFlop]; omega
  obtain ⟨-, o'', s3, ep, hcase⟩ := hprog 0#u64 true true d rel hprep0 rfl rfl hfin hclk
  have hep_val : (flipFlop Bl Ab Rf Ur Rq Rd N d).LayerInst.prepare true d = ok (none, false) := by
    simp [flipFlop]
  rw [hep_val] at ep
  simp only [ok.injEq, Prod.mk.injEq] at ep
  obtain ⟨rfl, rfl⟩ := ep
  rcases hcase with hs | ⟨x, s4, hp⟩ | ⟨w'', s4, -, -, hp⟩ | hlt
  · simp at hs
  · simp [flipFlop] at hp
  · simp [flipFlop] at hp
  · obtain ⟨o1, s1, es1, ep1, rel1, -⟩ := hm.prepare d rel
    rw [hep_val] at ep1
    simp only [ok.injEq, Prod.mk.injEq] at ep1
    obtain ⟨-, rfl⟩ := ep1
    have hlt2 := htaken d true rel1 rfl
    omega

/-- A layer that answers `prepare = some` and leaves state unchanged on `emit`
forever at a fixed instant meets no RFC spec: `progress`'s burst rank rules
out non-terminating per-instant emit loops. -/
def emitLoop (S Bl Ab Rf Ur Rq Rd N : Type) (req : Rd) : layer.Takes S Bl Ab Rf Ur Rq Rd N Unit where
  LayerInst :=
    { (nothing S Bl Ab Rf Ur Rq Rd N core.num.U64.MAX).LayerInst with
      prepare := fun s _ => ok (some { len := 0#usize, requested := req, least := 0#usize }, s) }
  HoldsInst := { release := fun s _ _ => ok s }
  arrive := fun s _ _ => ok (.Done, s)
  refused := fun s _ _ => ok s
  held := fun _ => ok none
  held_refused := fun _ _ => ok ()
  pull := fun s _ => ok (.Nothing, s)

theorem emit_loop_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (req : Rd) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) :
    ¬ MeetsRfc (emitLoop S Bl Ab Rf Ur Rq Rd N req) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨-, burst, -, -, -, -, hemit, -⟩ := hm.progress
  let empty : Slice U8 := Slice.from [] (by simp)
  have hlt := hemit 0#u64 { len := 0#usize, requested := req, least := 0#usize } s empty s empty
    rel rfl (by simp [empty, Slice.length]) rfl
  exact Nat.lt_irrefl _ hlt

/-- A quiet layer (`prepare = none`, `pull = .Nothing`, `wake > clock`) meets
no RFC spec from a state where `r.Due` holds (and no silent event clears it):
`MeetsRfc.prepare` requires `¬ r.Due` at rest. -/
theorem due_silent_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (now wake : U64)
    (hgt : r.clock l now < wake.val)
    (hdue : ∀ es, es.flatMap r.below = [] → es.flatMap r.above = [] →
      es.flatMap r.up = [] → es.flatMap r.down = [] → r.Due (l ++ es) (r.clock l now)) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨o, s', es, ep, rel', -, -, hnone⟩ := hm.prepare now rel
  simp only [nothing, ok.injEq, Prod.mk.injEq] at ep
  obtain ⟨rfl, rfl⟩ := ep
  obtain ⟨-, hq⟩ := hnone rfl
  obtain ⟨hndue, -⟩ := hq ⟨s, rfl⟩
  have hnot := hndue wake rfl hgt
  have k := hm.kept rel
  have k' := hm.kept rel'
  obtain ⟨tb, ta, tu, td⟩ := Kept.step (es := es) (xs := []) k (by rw [List.append_nil]; exact k')
  exact hnot (hdue es (by simpa [tookBelow] using tb) (by simpa [tookAbove] using ta)
    (by simpa [ups] using List.forall₂_nil_left_iff.mp tu)
    (by simpa [downs] using List.forall₂_nil_left_iff.mp td))

end Nothing

#print axioms Kept.gave
#print axioms Kept.step
#print axioms clock_append_at
#print axioms MeetsRfc.reach
#print axioms RefinesRfc.reach
#print axioms nothing_fails
#print axioms nothing_only_drops
#print axioms taken_loop_fails
#print axioms wake_zero_fails
#print axioms wake_const_fails
#print axioms flipFlop_fails
#print axioms emit_loop_fails
#print axioms due_silent_fails

end Calls
end Machines
