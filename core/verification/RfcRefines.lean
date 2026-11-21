module
public import FictionetCore
public import Machine
public import Stack
@[expose] public section

/-! # An engine spec refines its RFC spec

Each part is proved twice. The Rust refines the engine spec (`Refines`,
`Stack.lean`). The engine spec refines the RFC spec: everything it does the
RFC allows, and everything the RFC requires it does. This file says, once
for every part, what the second proof is (`Spec.RefinesRfc`), and joins the
two into one statement about the Rust and the RFC spec (`Layer.RefinesRfc`,
`rfc_refines`).

**The RFC spec as a part is proved against it (`Rfc`).** An RFC spec in
`rfc/<p>` is relations per event, or a predicate on a log of events. Either
way it is read as a set of logs. `Rfc.Allowed log` says the RFC allows every
event of `log` after the ones before it. `Rfc.Finished log` says the log
leaves nothing undone that the RFC requires of this side. Each event says
what it takes in and gives out at the part's four sides (`below`, `above`,
`up`, `down`), in the RFC spec's own items, and when it happened, if the RFC
times it (`time`). `Rfc.ofRule` packs a rule per event, `Rfc.ofSteps` a
relation per event over the RFC's own state, and a log predicate is an `Rfc`
as it is.

**The reading.** The engine spec's state carries the RFC log of what it has
done (`log`), as ghost state or read off its own fields. A step logs the RFC
events it does, at the time of the step; a pull logs nothing and hands over
an output an earlier event made.

**Allowed (`Spec.AllowedBy`).** The log starts empty and the RFC allows it
in every state. A step's events take exactly what the step took, read, on
its own side, and are timed at the step (never backdated or postdated: the
clock is
the step's time, or the latest time already logged when the step's time is
earlier). What it hands over on each side is what a log the RFC allows,
of the same events, shows that side (`Rfc.Shows`): the same inputs in the
order they were taken, and the outputs given, in the order given, first
among the outputs made. Core fixes no order of outputs. Where the RFC
spec fixes one, as `rfc/tcp` does for the octets of a connection, no other
order is a log it allows; where it fixes none, as `rfc/udp` does among held
datagrams, an engine may hand outputs over in any order.

**Required (`Spec.RequiredBy`).**
* Every input a step takes is answered by an event of that step: this is
  the equality of `AllowedBy.below` and `AllowedBy.above` read the other
  way, and it is why taking an input and dropping it is the RFC's call, not
  the engine's.
* What the events made is offered: an output side holds an item exactly
  when fewer outputs were given on it than made.
* Inputs are taken. A side has no room for an item only while an output is
  held for a neighbor to pull, and a step can take any item it is offered
  first that it has room for.
* Nothing owed is left. With nothing held and no wake the log is
  `Finished`. A deadline the RFC sets is met: if the log can still be
  finished by this side's own events at or after the time of a step, it can
  still be after the step at the next moment, so whatever was due by the
  step's time was done in it (`Rfc.Recoverable`). And while the log can be
  finished by `t` and not later, the engine's wake comes before `t`, so a
  driver that steps the machine at its wake steps it in time. These two
  apply while no deadline was missed by the time of the last event: a
  driver that steps the machine late can leave it past a deadline, and then
  nothing the machine does can meet it.

An engine spec that does nothing fails the second half: it either never has
room, with nothing held, or has room and cannot take what it is offered
(`Spec.RefinesRfc.answers`, `Spec.nothing_fails`). It meets the first half
(`Spec.nothing_allowed`), so the second half is what rules it out. An
engine spec that answers every input but defers a duty the RFC gives no
deadline, forever, behind a wake that keeps coming, meets both halves at
every step; that is a fact about infinite courses, the liveness lane's.

**Items read as the RFC's (`Reading`).** An RFC spec is stated over its own
items (octets, its own records); an engine spec and the Rust take and give
theirs (packet handles, handles of ports, interface records). A `Reading`
says what each means: an input is read as exactly one RFC input, with what
was handed that neighbor so far (a port's handle means the port it was
handed up for); an output stands for one RFC output. The engine spec's
items are read by the engine spec's reading; the Rust's items are converted
to the engine spec's by `Spec.over`, then read (`Reading.after`). The RFC
spec is never restated: every rule is its own `Allowed`, `Finished` and
`time`. `Reading.id` reads an RFC spec's items as themselves.

**The Rust refines the RFC spec (`Layer.MeetsRfc`, `Layer.RefinesRfc`).**
Stated over the Rust's own calls and the RFC alone: from a state related to
an RFC log, every step returns, takes what its source gave, answers it with
events the RFC allows at the step's time, and meets the deadlines; every
pull, skip and read in place returns and hands over outputs an event made,
in an order the RFC allows; `room_for`, `holds` and `wake` say what the required half says.
`rfc_refines` gives it from `Starts`, `Refines` of `Spec.over` and the
spec's `Laws` and `RefinesRfc`; `Layer.MeetsRfc.reach` carries it to every
state a world brings the machine to, and `Layer.RefinesRfc.reach` states
the result in the RFC spec's own items. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-! ## The RFC spec -/

/-- An RFC spec read as a set of logs of events `E`, with what each event
takes and gives at the four sides of a part whose items are `B` from below,
`U` up, `W` from above and `D` down. -/
structure Rfc (E B U W D : Type) where
  /-- The RFC allows every event of the log after the ones before it. -/
  Allowed : List E → Prop
  /-- The log leaves nothing the RFC requires of this side undone. -/
  Finished : List E → Prop
  /-- What the event takes from below. -/
  below : E → List B
  /-- What the event takes from above. -/
  above : E → List W
  /-- What the event gives up. -/
  up : E → List U
  /-- What the event gives down. -/
  down : E → List D
  /-- When the event happened, if the RFC times it. -/
  time : E → Option Nat

namespace Rfc

variable {E B U W D : Type} (r : Rfc E B U W D)

/-- The outputs up the events of a log made, in order. -/
def madeUp (log : List E) : List U := log.flatMap r.up

/-- The outputs down the events of a log made, in order. -/
def madeDown (log : List E) : List D := log.flatMap r.down

/-- What a part has handed over, `gu` up and `gd` down, after doing the
events of `log`, is what a log the RFC allows shows its neighbors: a log
`shown` of the same events, which takes the inputs on each side in the
order they were taken, and whose outputs on each side start with what was
handed over, in that order. The RFC's `Allowed` alone says which orders of
the outputs it allows: where it fixes no order between two events (two
datagrams for different ports, say), `shown` may swap them; where it fixes
one (the octets of one connection), no allowed `shown` does. -/
def Shows (log : List E) (gu : List U) (gd : List D) : Prop :=
  ∃ shown : List E, shown.Perm log ∧ r.Allowed shown ∧
    shown.flatMap r.below = log.flatMap r.below ∧ shown.flatMap r.above = log.flatMap r.above ∧
    gu <+: r.madeUp shown ∧ gd <+: r.madeDown shown

/-- An event of this side alone: it takes nothing from a neighbor. -/
def Own (e : E) : Prop := r.below e = [] ∧ r.above e = []

/-- The latest time in a log. -/
def latest : List E → Nat
  | [] => 0
  | e :: es => max ((r.time e).getD 0) (latest es)

/-- The time a step at `now` stamps its events with: `now`, or the latest
time already logged if `now` is earlier. -/
def clock (log : List E) (now : U64) : Nat := max now.val (r.latest log)

/-- Every timed event of `es` happened at `t`. -/
def At (t : Nat) (es : List E) : Prop := ∀ e ∈ es, ∀ t', r.time e = some t' → t' = t

/-- Every timed event of `es` happened at `t` or later. -/
def From (t : Nat) (es : List E) : Prop := ∀ e ∈ es, ∀ t', r.time e = some t' → t ≤ t'

/-- The log can still be finished by this side's own events at `t` or
later: nothing the RFC required by a time before `t` was missed. -/
def Recoverable (log : List E) (t : Nat) : Prop :=
  ∃ ext, (∀ e ∈ ext, r.Own e) ∧ r.From t ext ∧ r.Finished (log ++ ext)

variable {r}

/-- A log that can be finished from `t'` can be finished from any earlier
`t`. -/
theorem Recoverable.mono {log : List E} {t t' : Nat} (h : r.Recoverable log t') (le : t ≤ t') :
    r.Recoverable log t := by
  obtain ⟨ext, own, from', fin⟩ := h
  exact ⟨ext, own, fun e he t₁ ht => Nat.le_trans le (from' e he t₁ ht), fin⟩

/-- A finished log can be finished from any time. -/
theorem Recoverable.of_finished {log : List E} (h : r.Finished log) (t : Nat) :
    r.Recoverable log t :=
  ⟨[], fun _ he => (by cases he), fun _ he => (by cases he), by simpa using h⟩

/-- An allowed log shows its outputs in the order it made them. -/
theorem Shows.inOrder {log : List E} {gu : List U} {gd : List D} (h : r.Allowed log)
    (up : gu <+: r.madeUp log) (down : gd <+: r.madeDown log) : r.Shows log gu gd :=
  ⟨log, List.Perm.refl _, h, rfl, rfl, up, down⟩

/-- What was handed over up is outputs the events made, each at most as
often as they made it. -/
theorem Shows.subpermUp {log : List E} {gu : List U} {gd : List D} (h : r.Shows log gu gd) :
    gu.Subperm (r.madeUp log) := by
  obtain ⟨shown, perm, -, -, -, up, -⟩ := h
  exact (up.sublist.subperm).trans (perm.flatMap_right r.up).subperm

/-- The same down. -/
theorem Shows.subpermDown {log : List E} {gu : List U} {gd : List D} (h : r.Shows log gu gd) :
    gd.Subperm (r.madeDown log) := by
  obtain ⟨shown, perm, -, -, -, -, down⟩ := h
  exact (down.sublist.subperm).trans (perm.flatMap_right r.down).subperm

end Rfc

/-! ## A part's items read as the RFC spec's -/

/-- How the items a part takes and gives, `B'` from below, `U'` up, `W'`
from above and `D'` down, read as an RFC spec's items `B U W D`. An input
reads as exactly one RFC input, so no input goes unanswered and none is
answered twice; its reading may use what the part has handed that neighbor
so far (a handle given up in an answer names the port it was given for,
when it comes back in a later call). An output stands for one RFC output: a
relation, so that a record which leaves out what the neighbor already has
(the octets of a datagram given to IP, say) still stands for the RFC's. -/
structure Reading (B U W D B' U' W' D' : Type) where
  /-- An input from below, read with what was handed down so far. -/
  below : List D' → B' → B
  /-- An input from above, read with what was handed up so far. -/
  above : List U' → W' → W
  /-- An output handed up stands for this RFC output. -/
  up : U' → U → Prop
  /-- An output handed down stands for this RFC output. -/
  down : D' → D → Prop

namespace Reading

variable {B U W D B' U' W' D' B'' U'' W'' D'' : Type}

/-- The RFC spec's own items, read as themselves. -/
def id (B U W D : Type) : Reading B U W D B U W D where
  below _ x := x
  above _ w := w
  up x o := x = o
  down x o := x = o

/-- A reading after a conversion of items (the conversion of `Spec.over`):
an item is converted, then read. -/
def after (rd : Reading B U W D B' U' W' D') (b : B'' → B') (u : U'' → U') (w : W'' → W')
    (d : D'' → D') : Reading B U W D B'' U'' W'' D'' where
  below gd x := rd.below (gd.map d) (b x)
  above gu x := rd.above (gu.map u) (w x)
  up x o := rd.up (u x) o
  down x o := rd.down (d x) o

end Reading

namespace Rfc

variable {E B U W D B' U' W' D' B'' U'' W'' D'' : Type} {r : Rfc E B U W D}

/-- What a part handed over, `gu` up and `gd` down, read by `rd`, is what
a log the RFC allows of the events of `log` shows each side
(`Rfc.Shows`). -/
def Gave (r : Rfc E B U W D) (rd : Reading B U W D B' U' W' D') (log : List E) (gu : List U')
    (gd : List D') : Prop :=
  ∃ ou od, List.Forall₂ rd.up gu ou ∧ List.Forall₂ rd.down gd od ∧ r.Shows log ou od

/-- Nothing handed over is what every allowed log shows. -/
theorem Gave.nil {rd : Reading B U W D B' U' W' D'} {log : List E} (h : r.Allowed log) :
    r.Gave rd log [] [] :=
  ⟨[], [], .nil, .nil, Shows.inOrder h List.nil_prefix List.nil_prefix⟩

/-- Lists related item by item by equality are equal. -/
theorem forall₂_eq_iff {α : Type} {l l' : List α} :
    List.Forall₂ (fun x y => x = y) l l' ↔ l = l' := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons e _ ih => rw [e, ih]
  · rintro rfl
    induction l with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih

/-- Items related after a conversion are related by the converted
relation. -/
theorem forall₂_of_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {l : List α}
    {l' : List γ} (h : List.Forall₂ R (l.map f) l') : List.Forall₂ (fun x y => R (f x) y) l l' := by
  induction l generalizing l' with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons e rest => exact .cons e (ih rest)

/-- Read as itself, what was handed over is what an allowed log shows. -/
theorem Gave.id_iff {log : List E} {gu : List U} {gd : List D} :
    r.Gave (Reading.id B U W D) log gu gd ↔ r.Shows log gu gd := by
  constructor
  · rintro ⟨ou, od, hu, hd, s⟩
    rw [forall₂_eq_iff.mp hu, forall₂_eq_iff.mp hd]
    exact s
  · intro s
    exact ⟨gu, gd, forall₂_eq_iff.mpr rfl, forall₂_eq_iff.mpr rfl, s⟩

/-- What was handed over, converted, is read by the reading after the
conversion as it was before. -/
theorem Gave.after {rd : Reading B U W D B' U' W' D'} {b : B'' → B'} {u : U'' → U'}
    {w : W'' → W'} {d : D'' → D'} {log : List E} {gu : List U''} {gd : List D''}
    (h : r.Gave rd log (gu.map u) (gd.map d)) : r.Gave (rd.after b u w d) log gu gd := by
  obtain ⟨ou, od, hu, hd, s⟩ := h
  exact ⟨ou, od, forall₂_of_map (f := u) hu, forall₂_of_map (f := d) hd, s⟩

end Rfc

/-! ## Three ways an RFC spec is written -/

/-- An RFC spec that is a rule per event: the RFC allows a log whose every
event meets the rule, and requires nothing beyond each event's own outcome.
`rfc/link`'s `Eth.HandsUp` and `rfc/ip`'s `Recv4` are rules of this kind. -/
def Rfc.ofRule {E B U W D : Type} (rule : E → Prop) (below : E → List B) (above : E → List W)
    (up : E → List U) (down : E → List D) (time : E → Option Nat) : Rfc E B U W D where
  Allowed log := ∀ e ∈ log, rule e
  Finished _ := True
  below := below
  above := above
  up := up
  down := down
  time := time

/-- The RFC's own states a log of events goes through, from a start the RFC
allows: `Runs init step log q` when `log` takes some start to `q` by
`step`. -/
inductive Rfc.Runs {Q E : Type} (init : Q → Prop) (step : Q → E → Q → Prop) :
    List E → Q → Prop
  | nil {q : Q} : init q → Rfc.Runs init step [] q
  | snoc {log : List E} {q q' : Q} {e : E} :
      Rfc.Runs init step log q → step q e q' → Rfc.Runs init step (log ++ [e]) q'

/-- An RFC spec that is a relation per event over the RFC's own state, such
as `rfc/udp`'s `Udp.Host.Step`: the RFC allows a log it can run, and the log
is finished when it can end in a state with nothing owed (`done`). -/
def Rfc.ofSteps {Q E B U W D : Type} (init : Q → Prop) (step : Q → E → Q → Prop)
    (done : Q → Prop) (below : E → List B) (above : E → List W) (up : E → List U)
    (down : E → List D) (time : E → Option Nat) : Rfc E B U W D where
  Allowed log := ∃ q, Rfc.Runs init step log q
  Finished log := ∃ q, Rfc.Runs init step log q ∧ done q
  below := below
  above := above
  up := up
  down := down
  time := time

/-! ## The engine spec refines the RFC spec -/

section Form

variable {A E B U W D B₁ U₁ W₁ D₁ : Type}

/-- Allowed: everything the engine spec does, the RFC allows. Read
`log a` as the RFC events the engine spec has done in state `a`, and its
items as the RFC's by `rd`. -/
structure Spec.AllowedBy (Sp : Spec A B₁ U₁ W₁ D₁) (r : Rfc E B U W D)
    (rd : Reading B U W D B₁ U₁ W₁ D₁) (log : A → List E) : Prop where
  /-- A machine starts having done nothing. -/
  init : ∀ {a}, Sp.init a → log a = []
  /-- The RFC allows what it has done, in every state. -/
  allowed : ∀ {a}, Sp.Inv a → r.Allowed (log a)
  /-- A step from below is RFC events, timed at the step, that took
  exactly what the step took from below, read, and nothing from above. -/
  below : ∀ {a now xs did a'}, Sp.Inv a → Sp.takeBelow a now xs did a' →
    ∃ es, log a' = log a ++ es ∧ es.flatMap r.below = xs.map (rd.below (Sp.trace a).down) ∧
      es.flatMap r.above = [] ∧ r.At (r.clock (log a) now) es
  /-- A step from above is RFC events, timed at the step, that took
  exactly what the step took from above, read, and nothing from below. -/
  above : ∀ {a now ws did a'}, Sp.Inv a → Sp.takeAbove a now ws did a' →
    ∃ es, log a' = log a ++ es ∧ es.flatMap r.above = ws.map (rd.above (Sp.trace a).up) ∧
      es.flatMap r.below = [] ∧ r.At (r.clock (log a) now) es
  /-- A pull up does no RFC event. -/
  giveUp : ∀ {a o a'}, Sp.Inv a → Sp.up.give a o a' → log a' = log a
  /-- A pull down does no RFC event. -/
  giveDown : ∀ {a o a'}, Sp.Inv a → Sp.down.give a o a' → log a' = log a
  /-- What it gave on each side, read, is what a log of its events the RFC
  allows shows that side. -/
  given : ∀ {a}, Sp.Inv a → r.Gave rd (log a) (Sp.trace a).up (Sp.trace a).down

/-- Required: everything the RFC requires, the engine spec does. -/
structure Spec.RequiredBy (Sp : Spec A B₁ U₁ W₁ D₁) (r : Rfc E B U W D) (log : A → List E) :
    Prop where
  /-- A step from below at a time the log could still be finished leaves
  nothing due by then undone. -/
  onTimeBelow : ∀ {a now xs did a'}, Sp.Inv a → Sp.takeBelow a now xs did a' →
    r.Recoverable (log a) (r.clock (log a) now) →
      r.Recoverable (log a') (r.clock (log a) now + 1)
  /-- The same for a step from above. -/
  onTimeAbove : ∀ {a now ws did a'}, Sp.Inv a → Sp.takeAbove a now ws did a' →
    r.Recoverable (log a) (r.clock (log a) now) →
      r.Recoverable (log a') (r.clock (log a) now + 1)
  /-- An output up is held exactly when fewer were given than made. -/
  holdsUp : ∀ {a}, Sp.Inv a →
    (Sp.up.holds a ↔ (Sp.trace a).up.length < (r.madeUp (log a)).length)
  /-- An output down is held exactly when fewer were given than made. -/
  holdsDown : ∀ {a}, Sp.Inv a →
    (Sp.down.holds a ↔ (Sp.trace a).down.length < (r.madeDown (log a)).length)
  /-- No room below for an item only while an output is held for a
  neighbor. -/
  roomBelow : ∀ {a x}, Sp.Inv a → ¬ Sp.roomBelow a x → Sp.up.holds a ∨ Sp.down.holds a
  /-- No room above for an item only while an output is held for a
  neighbor. -/
  roomAbove : ∀ {a w}, Sp.Inv a → ¬ Sp.roomAbove a w → Sp.up.holds a ∨ Sp.down.holds a
  /-- A step can take any item it is offered first below that it has room
  for. -/
  takesBelow : ∀ {a} (now : U64) (x : B₁), Sp.Inv a → Sp.roomBelow a x →
    ∃ xs did a', Sp.takeBelow a now (x :: xs) did a'
  /-- The same above. -/
  takesAbove : ∀ {a} (now : U64) (w : W₁), Sp.Inv a → Sp.roomAbove a w →
    ∃ ws did a', Sp.takeAbove a now (w :: ws) did a'
  /-- With nothing held and no wake, nothing is owed, unless a deadline
  was already missed when the last event was logged. -/
  quiet : ∀ {a}, Sp.Inv a → r.Recoverable (log a) (r.latest (log a)) →
    ¬ Sp.up.holds a → ¬ Sp.down.holds a → Sp.wake a = none → r.Finished (log a)
  /-- What can be finished only before `t` has the wake come before `t`,
  unless a deadline was already missed when the last event was logged. -/
  wakes : ∀ {a t}, Sp.Inv a → r.Recoverable (log a) (r.latest (log a)) →
    ¬ r.Recoverable (log a) t → ∃ w, Sp.wake a = some w ∧ w.val < t

/-- The engine spec refines the RFC spec, its items read by `rd`: both
halves. -/
structure Spec.RefinesRfc (Sp : Spec A B₁ U₁ W₁ D₁) (r : Rfc E B U W D)
    (rd : Reading B U W D B₁ U₁ W₁ D₁) (log : A → List E) : Prop where
  allowedBy : Sp.AllowedBy r rd log
  requiredBy : Sp.RequiredBy r log

end Form

/-! ## Doing nothing fails -/

section Nothing

variable {A E B U W D B₁ U₁ W₁ D₁ : Type} {Sp : Spec A B₁ U₁ W₁ D₁} {r : Rfc E B U W D}
  {rd : Reading B U W D B₁ U₁ W₁ D₁} {log : A → List E}

/-- An engine spec that refines an RFC spec answers the first input it is
offered: from any start, a step takes it and logs an RFC event. Whatever its
wake does, it has room at the start, since it holds nothing there. -/
theorem Spec.RefinesRfc.answers (h : Sp.RefinesRfc r rd log) (L : Sp.Laws) {a : A}
    (init : Sp.init a) (now : U64) (x : B₁) :
    ∃ xs did a', Sp.takeBelow a now (x :: xs) did a' ∧ log a' ≠ [] := by
  have inv := L.inv_init init
  have tr := L.init_trace init
  have empty := h.allowedBy.init init
  have nothingUp : ¬ Sp.up.holds a := by
    intro hu
    have := (h.requiredBy.holdsUp inv).1 hu
    rw [tr, empty] at this
    exact Nat.lt_irrefl _ this
  have nothingDown : ¬ Sp.down.holds a := by
    intro hd
    have := (h.requiredBy.holdsDown inv).1 hd
    rw [tr, empty] at this
    exact Nat.lt_irrefl _ this
  have room : Sp.roomBelow a x := by
    refine Classical.byContradiction fun no => ?_
    rcases h.requiredBy.roomBelow inv no with hu | hd
    · exact nothingUp hu
    · exact nothingDown hd
  obtain ⟨xs, did, a', step⟩ := h.requiredBy.takesBelow now x inv room
  obtain ⟨es, grown, took, -, -⟩ := h.allowedBy.below inv step
  refine ⟨xs, did, a', step, ?_⟩
  rw [grown, empty, List.nil_append]
  rintro rfl
  simp at took

/-- A machine that does nothing: one state, no step takes anything, no pull
gives anything. Its room on each side, its wake and whether it is spent are
any values. -/
def Spec.nothing (B U W D : Type) (roomBelow roomAbove : Prop) (wake : Option U64)
    (spent : Prop) : Spec Unit B U W D where
  init _ := True
  Inv _ := True
  takeBelow _ _ xs did _ := xs = [] ∧ did = false
  takeAbove _ _ ws did _ := ws = [] ∧ did = false
  roomBelow _ _ := roomBelow
  roomAbove _ _ := roomAbove
  wake _ := wake
  spent _ := spent
  up :=
    { K := Unit
      rank := ⟨fun _ _ => False, ⟨fun x => ⟨x, fun _ h => h.elim⟩⟩, fun h _ => h.elim⟩
      measure _ := ()
      give _ o _ := o = none
      holds _ := False
      some_lt h := nomatch h
      some_holds h := nomatch h
      none_same _ := ⟨id, rfl⟩ }
  down :=
    { K := Unit
      rank := ⟨fun _ _ => False, ⟨fun x => ⟨x, fun _ h => h.elim⟩⟩, fun h _ => h.elim⟩
      measure _ := ()
      give _ o _ := o = none
      holds _ := False
      some_lt h := nomatch h
      some_holds h := nomatch h
      none_same _ := ⟨id, rfl⟩ }
  trace _ := ⟨[], [], [], []⟩
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- The machine that does nothing keeps the laws. -/
theorem Spec.nothing_laws (B U W D : Type) (roomBelow roomAbove : Prop) (wake : Option U64)
    (spent : Prop) : (Spec.nothing B U W D roomBelow roomAbove wake spent).Laws where
  init_trace _ := rfl
  takeBelow h := by obtain ⟨rfl, -⟩ := h; rfl
  takeAbove h := by obtain ⟨rfl, -⟩ := h; rfl
  giveUp h := by cases h; rfl
  giveDown h := by cases h; rfl
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

/-- The machine that does nothing meets the allowed half of every RFC spec
that allows the empty log, read with the empty log and any reading. -/
theorem Spec.nothing_allowed (B₁ U₁ W₁ D₁ : Type) (roomBelow roomAbove : Prop)
    (wake : Option U64) (spent : Prop) {E B U W D : Type} (r : Rfc E B U W D)
    (rd : Reading B U W D B₁ U₁ W₁ D₁) (nil : r.Allowed []) :
    (Spec.nothing B₁ U₁ W₁ D₁ roomBelow roomAbove wake spent).AllowedBy r rd (fun _ => []) where
  init _ := rfl
  allowed _ := nil
  below _ h := by
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], rfl, rfl, rfl, fun _ he => by cases he⟩
  above _ h := by
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], rfl, rfl, rfl, fun _ he => by cases he⟩
  giveUp _ _ := rfl
  giveDown _ _ := rfl
  given _ := Rfc.Gave.nil nil

/-- The machine that does nothing refines no RFC spec, read with any log
and any reading, whatever its room, wake and spent say, when an input can
be offered from below. -/
theorem Spec.nothing_fails (B₁ U₁ W₁ D₁ : Type) [Nonempty B₁] (roomBelow roomAbove : Prop)
    (wake : Option U64) (spent : Prop) {E B U W D : Type} (r : Rfc E B U W D)
    (rd : Reading B U W D B₁ U₁ W₁ D₁) (log : Unit → List E) :
    ¬ (Spec.nothing B₁ U₁ W₁ D₁ roomBelow roomAbove wake spent).RefinesRfc r rd log := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty B₁›
  obtain ⟨xs, did, a', ⟨took, -⟩, -⟩ :=
    h.answers (Spec.nothing_laws B₁ U₁ W₁ D₁ roomBelow roomAbove wake spent) (a := ()) trivial
      0#u64 x
  cases took

end Nothing

/-! ## The Rust refines the RFC spec -/

section Rust

variable {S E B U W D B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ : Type}

/-- The translated machine `m` meets the RFC spec `r`, its items read by
`rd`, on the states `Rel` relates to an RFC log `l`, with `gu` and `gd` the
outputs it has given up and down. Every call returns. A step takes what its
source gave, answers it with RFC events timed at the step that took it,
read, and meets the deadlines. A pull, a skip and a read in place hand over
outputs, and what has been handed over, read, is what a log the RFC allows
shows each side. `holds`, `room` and `wake` say what the required half
says. Nothing here names an engine spec. -/
structure Layer.MeetsRfc (m : Layer S B₂ U₂ W₂ D₂) (r : Rfc E B U W D)
    (rd : Reading B U W D B₂ U₂ W₂ D₂) (Rel : S → List E → List U₂ → List D₂ → Prop) :
    Prop where
  allowed : ∀ {s l gu gd}, Rel s l gu gd → r.Allowed l
  given : ∀ {s l gu gd}, Rel s l gu gd → r.Gave rd l gu gd
  below : ∀ {I Bs : Type} (src : Source I (stack.Up B₂)) (O : Outlet Bs B₂) (Rs : I → Bs → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s l gu gd i b, Rel s l gu gd → Rs i b →
    ∃ w s' i' xs b' es, m.below.step src s now i = ok (w, s', i') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      es.flatMap r.below = xs.map (rd.below gd) ∧ es.flatMap r.above = [] ∧
      r.At (r.clock l now) es ∧ Rel s' (l ++ es) gu gd ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es) (r.clock l now + 1)) ∧
      (O.fits b (fun x => m.roomBelow.room_for s x = ok true) → xs ≠ [])
  above : ∀ {I Bs : Type} (src : Source I (stack.Down W₂)) (O : Outlet Bs W₂)
    (Rs : I → Bs → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s l gu gd i b, Rel s l gu gd → Rs i b →
    ∃ w s' i' ws b' es, m.above.step src s now i = ok (w, s', i') ∧
      Gives O.give b ws b' ∧ Rs i' b' ∧
      es.flatMap r.above = ws.map (rd.above gu) ∧ es.flatMap r.below = [] ∧
      r.At (r.clock l now) es ∧ Rel s' (l ++ es) gu gd ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es) (r.clock l now + 1)) ∧
      (O.fits b (fun w => m.roomAbove.room_for s w = ok true) → ws ≠ [])
  nextUp : ∀ {s l gu gd}, Rel s l gu gd →
    ∃ (o : Option U₂) (s' : S), m.up.next s = ok (o, s') ∧ Rel s' l (gu ++ o.toList) gd
  nextDown : ∀ {s l gu gd}, Rel s l gu gd →
    ∃ (o : Option D₂) (s' : S), m.down.next s = ok (o, s') ∧ Rel s' l gu (gd ++ o.toList)
  skipUp : ∀ {s l gu gd}, Rel s l gu gd → ∃ sl, m.up.ready s = ok sl ∧
    ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', m.up.skip s n = ok s' ∧
      Rel s' l (gu ++ (sl.val.take n.val : List U₂)) gd
  skipDown : ∀ {s l gu gd}, Rel s l gu gd → ∃ sl, m.down.ready s = ok sl ∧
    ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', m.down.skip s n = ok s' ∧
      Rel s' l gu (gd ++ (sl.val.take n.val : List D₂))
  discardUp : ∀ {s l gu gd}, Rel s l gu gd → ∃ (o : Option U₂) (s' : S),
    m.up.front s = ok o ∧ m.up.discard s = ok s' ∧ Rel s' l (gu ++ o.toList) gd
  discardDown : ∀ {s l gu gd}, Rel s l gu gd → ∃ (o : Option D₂) (s' : S),
    m.down.front s = ok o ∧ m.down.discard s = ok s' ∧ Rel s' l gu (gd ++ o.toList)
  holds : ∀ {s l gu gd}, Rel s l gu gd → ∃ hu hd,
    m.holdsUp.holds s = ok hu ∧ m.holdsDown.holds s = ok hd ∧
    (hu = true ↔ gu.length < (r.madeUp l).length) ∧
      (hd = true ↔ gd.length < (r.madeDown l).length)
  roomBelow : ∀ {s l gu gd}, Rel s l gu gd → ∀ x, ∃ rb,
    m.roomBelow.room_for s x = ok rb ∧
      (rb = false → gu.length < (r.madeUp l).length ∨ gd.length < (r.madeDown l).length)
  roomAbove : ∀ {s l gu gd}, Rel s l gu gd → ∀ w, ∃ ra,
    m.roomAbove.room_for s w = ok ra ∧
      (ra = false → gu.length < (r.madeUp l).length ∨ gd.length < (r.madeDown l).length)
  wake : ∀ {s l gu gd}, Rel s l gu gd → ∃ w, m.wake.wake s = ok w ∧
    (r.Recoverable l (r.latest l) → w = none → gu.length = (r.madeUp l).length →
      gd.length = (r.madeDown l).length → r.Finished l) ∧
    (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t →
      ∃ t' : U64, w = some t' ∧ t'.val < t)

/-- The Rust built by `new` refines the RFC spec `r cfg`, its items read by
`rd`: for every configuration the constructor returns normally, a machine it
builds meets the RFC spec from the empty log, and it refuses only invalid
configurations. -/
def Layer.RefinesRfc {Cfg : Type} (new : Cfg → Result (Option S)) (m : Layer S B₂ U₂ W₂ D₂)
    (r : Cfg → Rfc E B U W D) (rd : Reading B U W D B₂ U₂ W₂ D₂) (Valid : Cfg → Prop) : Prop :=
  ∃ Rel : Cfg → S → List E → List U₂ → List D₂ → Prop, (∀ cfg, m.MeetsRfc (r cfg) rd (Rel cfg)) ∧
    ∀ cfg, ∃ result, new cfg = ok result ∧ match result with
      | some s => Rel cfg s [] [] []
      | none => ¬ Valid cfg

/-- The relation the two proofs give: the Rust state is related to a state
of the engine spec carried to the Rust's items by `Spec.over`, with its
invariant, whose RFC log is `l` and whose given Rust items are `gu` and
`gd`. -/
def rfcRel {A : Type} (Sp : Spec A B₁ U₁ W₁ D₁) (b : B₂ → B₁) (u : U₂ → U₁) (w : W₂ → W₁)
    (d : D₂ → D₁) (R : S → A × Trace B₂ U₂ W₂ D₂ → Prop) (log : A → List E) (s : S)
    (l : List E) (gu : List U₂) (gd : List D₂) : Prop :=
  ∃ a, R s a ∧ (Sp.over b u w d).Inv a ∧ log a.1 = l ∧ a.2.up = gu ∧ a.2.down = gd

variable {A : Type} {m : Layer S B₂ U₂ W₂ D₂} {Sp : Spec A B₁ U₁ W₁ D₁} {r : Rfc E B U W D}
  {rd : Reading B U W D B₁ U₁ W₁ D₁} {log : A → List E}
  {b : B₂ → B₁} {u : U₂ → U₁} {w : W₂ → W₁} {d : D₂ → D₁} {R : S → A × Trace B₂ U₂ W₂ D₂ → Prop}

/-- Under the invariant of `Sp.over`, what the engine spec gave up is the
Rust items given up, converted. -/
theorem over_inv_up {a : A × Trace B₂ U₂ W₂ D₂} (inv : (Sp.over b u w d).Inv a) :
    (Sp.trace a.1).up = a.2.up.map u := by
  rw [← inv.2]

/-- The same down. -/
theorem over_inv_down {a : A × Trace B₂ U₂ W₂ D₂} (inv : (Sp.over b u w d).Inv a) :
    (Sp.trace a.1).down = a.2.down.map d := by
  rw [← inv.2]

/-- Pulls of `Sp.over` up do no RFC event. -/
theorem over_givesUp_log (f : Sp.AllowedBy r rd log) (L : Sp.Laws) {a a' : A × Trace B₂ U₂ W₂ D₂}
    {xs : List U₂} (g : Gives (Sp.over b u w d).up.give a xs a') (inv : (Sp.over b u w d).Inv a) :
    log a'.1 = log a.1 := by
  induction g with
  | nil => rfl
  | some hg _ ih => rw [ih ((Spec.over_laws L b u w d).inv_giveUp inv hg), f.giveUp inv.1 hg.1]
  | none hg _ ih => rw [ih ((Spec.over_laws L b u w d).inv_giveUp inv hg), f.giveUp inv.1 hg.1]

/-- Pulls of `Sp.over` down do no RFC event. -/
theorem over_givesDown_log (f : Sp.AllowedBy r rd log) (L : Sp.Laws)
    {a a' : A × Trace B₂ U₂ W₂ D₂} {xs : List D₂} (g : Gives (Sp.over b u w d).down.give a xs a')
    (inv : (Sp.over b u w d).Inv a) : log a'.1 = log a.1 := by
  induction g with
  | nil => rfl
  | some hg _ ih =>
    rw [ih ((Spec.over_laws L b u w d).inv_giveDown inv hg), f.giveDown inv.1 hg.1]
  | none hg _ ih =>
    rw [ih ((Spec.over_laws L b u w d).inv_giveDown inv hg), f.giveDown inv.1 hg.1]

/-- A Rust bool that says a spec fact, said false, says the fact fails. -/
theorem bool_false_iff {b : Bool} {P : Prop} (h : b = true ↔ P) (f : b = false) : ¬ P := by
  intro p
  rw [h.2 p] at f
  cases f

/-- An output up of `Sp.over` is held exactly when fewer Rust items were
given up than the RFC events made. -/
theorem over_holdsUp (f : Sp.RefinesRfc r rd log) {a : A × Trace B₂ U₂ W₂ D₂}
    (inv : (Sp.over b u w d).Inv a) :
    Sp.up.holds a.1 ↔ a.2.up.length < (r.madeUp (log a.1)).length := by
  rw [f.requiredBy.holdsUp inv.1, over_inv_up inv, List.length_map]

/-- The same down. -/
theorem over_holdsDown (f : Sp.RefinesRfc r rd log) {a : A × Trace B₂ U₂ W₂ D₂}
    (inv : (Sp.over b u w d).Inv a) :
    Sp.down.holds a.1 ↔ a.2.down.length < (r.madeDown (log a.1)).length := by
  rw [f.requiredBy.holdsDown inv.1, over_inv_down inv, List.length_map]

/-- The composition: a translation that refines an engine spec carried to
its items by `Spec.over`, where the engine spec keeps its laws and refines
the RFC spec with its items read by `rd`, meets the RFC spec with the Rust's
items converted, then read. -/
theorem Refines.meetsRfc (h : Refines m (Sp.over b u w d) R) (L : Sp.Laws)
    (f : Sp.RefinesRfc r rd log) : m.MeetsRfc r (rd.after b u w d) (rfcRel Sp b u w d R log) where
  allowed := by
    rintro s l gu gd ⟨a, -, inv, rfl, -, -⟩
    exact f.allowedBy.allowed inv.1
  given := by
    rintro s l gu gd ⟨a, -, inv, rfl, rfl, rfl⟩
    have g := f.allowedBy.given inv.1
    rw [over_inv_up inv, over_inv_down inv] at g
    exact Rfc.Gave.after g
  below := by
    intro I Bs src O Rs hs now s l gu gd i bs ⟨a, ra, inv, hl, hu, hd⟩ hi
    subst hl hu hd
    obtain ⟨wk, s', i', xs, a', bs', e, gv, ri, tk, ra', room, -⟩ :=
      h.below src O Rs hs now s a i bs ra inv hi
    obtain ⟨es, grown, took, other, at'⟩ := f.allowedBy.below inv.1 tk.1
    rw [over_inv_down inv, List.map_map] at took
    refine ⟨wk, s', i', xs, bs', es, e, gv, ri, took, other, at', ?_, ?_, ?_⟩
    · refine ⟨a', ra', (Spec.over_laws L b u w d).inv_takeBelow inv tk, grown, ?_, ?_⟩
      · rw [tk.2]
      · rw [tk.2]
    · intro rec
      have := f.requiredBy.onTimeBelow inv.1 tk.1 rec
      rw [grown] at this
      exact this
    · intro fit
      refine room ⟨fit.1, fun x b'' g => ?_⟩
      obtain ⟨rr, er, iff⟩ := h.roomBelow.room_for s a x ra
      have yes : m.roomBelow.room_for s x = ok true := fit.2 x b'' g
      rw [er] at yes
      simp only [ok.injEq] at yes
      exact iff.1 yes
  above := by
    intro I Bs src O Rs hs now s l gu gd i bs ⟨a, ra, inv, hl, hu, hd⟩ hi
    subst hl hu hd
    obtain ⟨wk, s', i', ws, a', bs', e, gv, ri, tk, ra', room, -⟩ :=
      h.above src O Rs hs now s a i bs ra inv hi
    obtain ⟨es, grown, took, other, at'⟩ := f.allowedBy.above inv.1 tk.1
    rw [over_inv_up inv, List.map_map] at took
    refine ⟨wk, s', i', ws, bs', es, e, gv, ri, took, other, at', ?_, ?_, ?_⟩
    · refine ⟨a', ra', (Spec.over_laws L b u w d).inv_takeAbove inv tk, grown, ?_, ?_⟩
      · rw [tk.2]
      · rw [tk.2]
    · intro rec
      have := f.requiredBy.onTimeAbove inv.1 tk.1 rec
      rw [grown] at this
      exact this
    · intro fit
      refine room ⟨fit.1, fun x b'' g => ?_⟩
      obtain ⟨rr, er, iff⟩ := h.roomAbove.room_for s a x ra
      have yes : m.roomAbove.room_for s x = ok true := fit.2 x b'' g
      rw [er] at yes
      simp only [ok.injEq] at yes
      exact iff.1 yes
  nextUp := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', e, gv, ra'⟩ := h.up.next s a ra
    refine ⟨o, s', e, a', ra', (Spec.over_laws L b u w d).inv_giveUp inv gv,
      f.allowedBy.giveUp inv.1 gv.1, ?_, ?_⟩
    · rw [gv.2]
    · rw [gv.2]
  nextDown := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', e, gv, ra'⟩ := h.down.next s a ra
    refine ⟨o, s', e, a', ra', (Spec.over_laws L b u w d).inv_giveDown inv gv,
      f.allowedBy.giveDown inv.1 gv.1, ?_, ?_⟩
    · rw [gv.2]
    · rw [gv.2]
  skipUp := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨sl, e, k⟩ := h.up.skips ra
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨s', a', ek, gv, ra'⟩ := k n hn
    have tr := (Spec.over_laws L b u w d).givesUp gv
    refine ⟨s', ek, a', ra', tr.2 inv, over_givesUp_log f.allowedBy L gv inv, ?_, ?_⟩
    · rw [show a'.2 = (Sp.over b u w d).trace a' from rfl, tr.1]
      rfl
    · rw [show a'.2 = (Sp.over b u w d).trace a' from rfl, tr.1]
      rfl
  skipDown := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨sl, e, k⟩ := h.down.skips ra
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨s', a', ek, gv, ra'⟩ := k n hn
    have tr := (Spec.over_laws L b u w d).givesDown gv
    refine ⟨s', ek, a', ra', tr.2 inv, over_givesDown_log f.allowedBy L gv inv, ?_, ?_⟩
    · rw [show a'.2 = (Sp.over b u w d).trace a' from rfl, tr.1]
      rfl
    · rw [show a'.2 = (Sp.over b u w d).trace a' from rfl, tr.1]
      rfl
  discardUp := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', ef, ed, gv, ra'⟩ := h.up.shows ra
    refine ⟨o, s', ef, ed, a', ra', (Spec.over_laws L b u w d).inv_giveUp inv gv,
      f.allowedBy.giveUp inv.1 gv.1, ?_, ?_⟩
    · rw [gv.2]
    · rw [gv.2]
  discardDown := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', ef, ed, gv, ra'⟩ := h.down.shows ra
    refine ⟨o, s', ef, ed, a', ra', (Spec.over_laws L b u w d).inv_giveDown inv gv,
      f.allowedBy.giveDown inv.1 gv.1, ?_, ?_⟩
    · rw [gv.2]
    · rw [gv.2]
  holds := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨hu, eu, iu⟩ := h.holdsUp s a ra
    obtain ⟨hd, ed, id⟩ := h.holdsDown s a ra
    exact ⟨hu, hd, eu, ed, iu.trans (over_holdsUp f inv), id.trans (over_holdsDown f inv)⟩
  roomBelow := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩ x
    obtain ⟨rb, eb, ib⟩ := h.roomBelow.room_for s a x ra
    refine ⟨rb, eb, fun no => ?_⟩
    rcases f.requiredBy.roomBelow inv.1 (bool_false_iff ib no) with hu | hd
    · exact Or.inl ((over_holdsUp f inv).1 hu)
    · exact Or.inr ((over_holdsDown f inv).1 hd)
  roomAbove := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩ x
    obtain ⟨rt, et, it⟩ := h.roomAbove.room_for s a x ra
    refine ⟨rt, et, fun no => ?_⟩
    rcases f.requiredBy.roomAbove inv.1 (bool_false_iff it no) with hu | hd
    · exact Or.inl ((over_holdsUp f inv).1 hu)
    · exact Or.inr ((over_holdsDown f inv).1 hd)
  wake := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    refine ⟨Sp.wake a.1, h.wake s a ra, fun rec none' up down => ?_, fun rec t late => ?_⟩
    · exact f.requiredBy.quiet inv.1 rec
        (fun hu => Nat.ne_of_lt ((over_holdsUp f inv).1 hu) up)
        (fun hd => Nat.ne_of_lt ((over_holdsDown f inv).1 hd) down) none'
    · exact f.requiredBy.wakes inv.1 rec late

/-- Each engine's top theorem: a translation that starts in its engine spec
carried to the Rust's items by `Spec.over`, and refines it, where the
engine spec keeps its laws and refines the RFC spec with its items read by
`rd`, refines the RFC spec with the Rust's items converted, then read. An
engine spec over the Rust's own items is carried by `Spec.over id id id
id`. -/
theorem rfc_refines {Cfg : Type} {new : Cfg → Result (Option S)}
    {R : S → A × Trace B₂ U₂ W₂ D₂ → Prop} {Sp : Cfg → Spec A B₁ U₁ W₁ D₁} {Valid : Cfg → Prop}
    {r : Cfg → Rfc E B U W D} (st : Starts new (fun cfg => (Sp cfg).over b u w d) R Valid)
    (h : ∀ cfg, Refines m ((Sp cfg).over b u w d) R) (L : ∀ cfg, (Sp cfg).Laws)
    (f : ∀ cfg, (Sp cfg).RefinesRfc (r cfg) rd log) :
    m.RefinesRfc new r (rd.after b u w d) Valid := by
  refine ⟨fun cfg => rfcRel (Sp cfg) b u w d R log,
    fun cfg => (h cfg).meetsRfc (L cfg) (f cfg), fun cfg => ?_⟩
  obtain ⟨result, e, k⟩ := st cfg
  refine ⟨result, e, ?_⟩
  cases result with
  | none => exact k
  | some s =>
    obtain ⟨a, ⟨init, tr⟩, ra⟩ := k
    refine ⟨a, ra, (Spec.over_laws (L cfg) b u w d).inv_init ⟨init, tr⟩,
      (f cfg).allowedBy.init init, ?_, ?_⟩
    · rw [tr]
    · rw [tr]

/-- Every state a world brings a machine to, from a state that meets the
RFC spec, meets it, with the RFC log grown. -/
theorem Layer.MeetsRfc.reach {rd : Reading B U W D B₂ U₂ W₂ D₂}
    {Rel : S → List E → List U₂ → List D₂ → Prop}
    (h : m.MeetsRfc r rd Rel) {s s' : S} (run : Reach m s s') {l : List E} {gu : List U₂}
    {gd : List D₂} (rel : Rel s l gu gd) :
    ∃ l' gu' gd', Rel s' l' gu' gd' ∧ l <+: l' ∧ gu <+: gu' ∧ gd <+: gd' := by
  induction run with
  | start => exact ⟨l, gu, gd, rel, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | fromBelow src O Rs b _ hs hi e ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨w, s₂, i₂, xs, b', es, e', -, -, -, -, -, rel₂, -, -⟩ :=
      h.below src O Rs hs _ _ l₁ gu₁ gd₁ _ b rel₁ hi
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨l₁ ++ es, gu₁, gd₁, rel₂, pl.trans (List.prefix_append _ _), pu, pd⟩
  | fromAbove src O Rs b _ hs hi e ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨w, s₂, i₂, ws, b', es, e', -, -, -, -, -, rel₂, -, -⟩ :=
      h.above src O Rs hs _ _ l₁ gu₁ gd₁ _ b rel₁ hi
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨l₁ ++ es, gu₁, gd₁, rel₂, pl.trans (List.prefix_append _ _), pu, pd⟩
  | giveUp _ e ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨o, s₂, e', rel₂⟩ := h.nextUp rel₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    exact ⟨l₁, _, gd₁, rel₂, pl, pu.trans (List.prefix_append _ _), pd⟩
  | giveDown _ e ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨o, s₂, e', rel₂⟩ := h.nextDown rel₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    exact ⟨l₁, gu₁, _, rel₂, pl, pu, pd.trans (List.prefix_append _ _)⟩
  | skipUp _ er hn ek ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨sl, er', k⟩ := h.skipUp rel₁
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    obtain ⟨s₂, ek', rel₂⟩ := k _ hn
    rw [ek] at ek'
    simp only [ok.injEq] at ek'
    subst ek'
    exact ⟨l₁, _, gd₁, rel₂, pl, pu.trans (List.prefix_append _ _), pd⟩
  | skipDown _ er hn ek ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨sl, er', k⟩ := h.skipDown rel₁
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    obtain ⟨s₂, ek', rel₂⟩ := k _ hn
    rw [ek] at ek'
    simp only [ok.injEq] at ek'
    subst ek'
    exact ⟨l₁, gu₁, _, rel₂, pl, pu, pd.trans (List.prefix_append _ _)⟩
  | discardUp _ e ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨o, s₂, -, e', rel₂⟩ := h.discardUp rel₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨l₁, _, gd₁, rel₂, pl, pu.trans (List.prefix_append _ _), pd⟩
  | discardDown _ e ih =>
    obtain ⟨l₁, gu₁, gd₁, rel₁, pl, pu, pd⟩ := ih
    obtain ⟨o, s₂, -, e', rel₂⟩ := h.discardDown rel₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨l₁, gu₁, _, rel₂, pl, pu, pd.trans (List.prefix_append _ _)⟩

/-- Every state a world brings a machine to, from what its constructor
builds for a valid configuration, has an RFC log the RFC allows, and what
it has handed over on each side, read, is what a log of the same events the
RFC allows shows that side: a statement in the RFC spec's own items. -/
theorem Layer.RefinesRfc.reach {Cfg : Type} {new : Cfg → Result (Option S)}
    {r : Cfg → Rfc E B U W D} {rd : Reading B U W D B₂ U₂ W₂ D₂} {Valid : Cfg → Prop}
    (h : m.RefinesRfc new r rd Valid) {cfg : Cfg}
    (valid : Valid cfg) : ∃ s, new cfg = ok (some s) ∧ ∀ s', Reach m s s' →
      ∃ (l : List E) (gu : List U₂) (gd : List D₂), (r cfg).Allowed l ∧
        (r cfg).Gave rd l gu gd := by
  obtain ⟨Rel, meets, starts⟩ := h
  obtain ⟨result, e, start⟩ := starts cfg
  cases result with
  | none => exact absurd valid start
  | some s =>
    refine ⟨s, e, fun s' run => ?_⟩
    obtain ⟨l, gu, gd, rel, -, -, -⟩ := (meets cfg).reach run start
    exact ⟨l, gu, gd, (meets cfg).allowed rel, (meets cfg).given rel⟩

end Rust

#print axioms Spec.RefinesRfc.answers
#print axioms Spec.nothing_fails
#print axioms Spec.nothing_allowed
#print axioms Refines.meetsRfc
#print axioms rfc_refines
#print axioms Layer.MeetsRfc.reach
#print axioms Layer.RefinesRfc.reach

end Machines
