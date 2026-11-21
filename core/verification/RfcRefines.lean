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
`up`, `down`), in the interface types, and when it happened, if the RFC
times it (`time`). `Rfc.ofRule` packs a rule per event, `Rfc.ofSteps` a
relation per event over the RFC's own state, and a log predicate is an `Rfc`
as it is.

**The reading.** The engine spec's state carries the RFC log of what it has
done (`log`), as ghost state or read off its own fields. A step logs the RFC
events it does, at the time of the step; a pull logs nothing and hands over
an output an earlier event made.

**Allowed (`Spec.AllowedBy`).** The log starts empty and the RFC allows it
in every state. A step's events take exactly what the step took, on its own
side, and are timed at the step (never backdated or postdated: the clock is
the step's time, or the latest time already logged when the step's time is
earlier). The outputs given are, in order, the outputs the logged events
made.

**Required (`Spec.RequiredBy`).**
* Every input a step takes is answered by an event of that step: this is
  the equality of `AllowedBy.below` and `AllowedBy.above` read the other
  way, and it is why taking an input and dropping it is the RFC's call, not
  the engine's.
* What the events made is offered: an output side holds an item exactly
  when an output made is not yet given.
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

**The Rust refines the RFC spec (`Layer.MeetsRfc`, `Layer.RefinesRfc`).**
Stated over the Rust's own calls and the RFC alone: from a state related to
an RFC log, every step returns, takes what its source gave, answers it with
events the RFC allows at the step's time, and meets the deadlines; every
pull, skip and read in place returns and hands over the next output an event
made; `room_for`, `holds` and `wake` say what the required half says.
`rfc_refines` gives it from `Starts`, `Refines` and the spec's `Laws` and
`RefinesRfc`; `Layer.MeetsRfc.reach` carries it to every state a world
brings the machine to. -/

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

variable {A B U W D E : Type}

/-- Allowed: everything the engine spec does, the RFC allows. Read
`log a` as the RFC events the engine spec has done in state `a`. -/
structure Spec.AllowedBy (Sp : Spec A B U W D) (r : Rfc E B U W D) (log : A → List E) :
    Prop where
  /-- A machine starts having done nothing. -/
  init : ∀ {a}, Sp.init a → log a = []
  /-- The RFC allows what it has done, in every state. -/
  allowed : ∀ {a}, Sp.Inv a → r.Allowed (log a)
  /-- A step from below is RFC events, timed at the step, that took
  exactly what the step took from below and nothing from above. -/
  below : ∀ {a now xs did a'}, Sp.Inv a → Sp.takeBelow a now xs did a' →
    ∃ es, log a' = log a ++ es ∧ es.flatMap r.below = xs ∧ es.flatMap r.above = [] ∧
      r.At (r.clock (log a) now) es
  /-- A step from above is RFC events, timed at the step, that took
  exactly what the step took from above and nothing from below. -/
  above : ∀ {a now ws did a'}, Sp.Inv a → Sp.takeAbove a now ws did a' →
    ∃ es, log a' = log a ++ es ∧ es.flatMap r.above = ws ∧ es.flatMap r.below = [] ∧
      r.At (r.clock (log a) now) es
  /-- A pull up does no RFC event. -/
  giveUp : ∀ {a o a'}, Sp.Inv a → Sp.up.give a o a' → log a' = log a
  /-- A pull down does no RFC event. -/
  giveDown : ∀ {a o a'}, Sp.Inv a → Sp.down.give a o a' → log a' = log a
  /-- What it gave on each side is, in order, what its events made. -/
  given : ∀ {a}, Sp.Inv a →
    (Sp.trace a).up <+: r.madeUp (log a) ∧ (Sp.trace a).down <+: r.madeDown (log a)

/-- Required: everything the RFC requires, the engine spec does. -/
structure Spec.RequiredBy (Sp : Spec A B U W D) (r : Rfc E B U W D) (log : A → List E) :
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
  /-- An output up is held exactly when one made is not yet given. -/
  holdsUp : ∀ {a}, Sp.Inv a → (Sp.up.holds a ↔ (Sp.trace a).up ≠ r.madeUp (log a))
  /-- An output down is held exactly when one made is not yet given. -/
  holdsDown : ∀ {a}, Sp.Inv a → (Sp.down.holds a ↔ (Sp.trace a).down ≠ r.madeDown (log a))
  /-- No room below for an item only while an output is held for a
  neighbor. -/
  roomBelow : ∀ {a x}, Sp.Inv a → ¬ Sp.roomBelow a x → Sp.up.holds a ∨ Sp.down.holds a
  /-- No room above for an item only while an output is held for a
  neighbor. -/
  roomAbove : ∀ {a w}, Sp.Inv a → ¬ Sp.roomAbove a w → Sp.up.holds a ∨ Sp.down.holds a
  /-- A step can take any item it is offered first below that it has room
  for. -/
  takesBelow : ∀ {a} (now : U64) (x : B), Sp.Inv a → Sp.roomBelow a x →
    ∃ xs did a', Sp.takeBelow a now (x :: xs) did a'
  /-- The same above. -/
  takesAbove : ∀ {a} (now : U64) (w : W), Sp.Inv a → Sp.roomAbove a w →
    ∃ ws did a', Sp.takeAbove a now (w :: ws) did a'
  /-- With nothing held and no wake, nothing is owed, unless a deadline
  was already missed when the last event was logged. -/
  quiet : ∀ {a}, Sp.Inv a → r.Recoverable (log a) (r.latest (log a)) →
    ¬ Sp.up.holds a → ¬ Sp.down.holds a → Sp.wake a = none → r.Finished (log a)
  /-- What can be finished only before `t` has the wake come before `t`,
  unless a deadline was already missed when the last event was logged. -/
  wakes : ∀ {a t}, Sp.Inv a → r.Recoverable (log a) (r.latest (log a)) →
    ¬ r.Recoverable (log a) t → ∃ w, Sp.wake a = some w ∧ w.val < t

/-- The engine spec refines the RFC spec: both halves. -/
structure Spec.RefinesRfc (Sp : Spec A B U W D) (r : Rfc E B U W D) (log : A → List E) :
    Prop where
  allowedBy : Sp.AllowedBy r log
  requiredBy : Sp.RequiredBy r log

end Form

/-! ## Doing nothing fails -/

section Nothing

variable {A B U W D E : Type} {Sp : Spec A B U W D} {r : Rfc E B U W D} {log : A → List E}

/-- An engine spec that refines an RFC spec answers the first input it is
offered: from any start, a step takes it and logs an RFC event. Whatever its
wake does, it has room at the start, since it holds nothing there. -/
theorem Spec.RefinesRfc.answers (h : Sp.RefinesRfc r log) (L : Sp.Laws) {a : A}
    (init : Sp.init a) (now : U64) (x : B) :
    ∃ xs did a', Sp.takeBelow a now (x :: xs) did a' ∧ log a' ≠ [] := by
  have inv := L.inv_init init
  have tr := L.init_trace init
  have empty := h.allowedBy.init init
  have nothingUp : ¬ Sp.up.holds a := by
    intro hu
    have := (h.requiredBy.holdsUp inv).1 hu
    rw [tr, empty] at this
    exact this rfl
  have nothingDown : ¬ Sp.down.holds a := by
    intro hd
    have := (h.requiredBy.holdsDown inv).1 hd
    rw [tr, empty] at this
    exact this rfl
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
that allows the empty log, read with the empty log. -/
theorem Spec.nothing_allowed (B U W D : Type) (roomBelow roomAbove : Prop) (wake : Option U64)
    (spent : Prop) {E : Type} (r : Rfc E B U W D) (nil : r.Allowed []) :
    (Spec.nothing B U W D roomBelow roomAbove wake spent).AllowedBy r (fun _ => []) where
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
  given _ := ⟨List.nil_prefix, List.nil_prefix⟩

/-- The machine that does nothing refines no RFC spec, read with any log,
whatever its room, wake and spent say, when an input can be offered from
below. -/
theorem Spec.nothing_fails (B U W D : Type) [Nonempty B] (roomBelow roomAbove : Prop)
    (wake : Option U64) (spent : Prop) {E : Type} (r : Rfc E B U W D) (log : Unit → List E) :
    ¬ (Spec.nothing B U W D roomBelow roomAbove wake spent).RefinesRfc r log := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty B›
  obtain ⟨xs, did, a', ⟨took, -⟩, -⟩ :=
    h.answers (Spec.nothing_laws B U W D roomBelow roomAbove wake spent) (a := ()) trivial 0#u64 x
  cases took

end Nothing

/-! ## The Rust refines the RFC spec -/

section Rust

variable {S B U W D E : Type}

/-- The translated machine `m` meets the RFC spec `r` on the states `Rel`
relates to an RFC log `l`, with `gu` and `gd` the outputs it has given up
and down. Every call returns. A step takes what its source gave, answers it
with RFC events timed at the step, and meets the deadlines. A pull, a skip
and a read in place hand over the next outputs the events made. `holds`,
`room` and `wake` say what the required half says. Nothing here names an
engine spec. -/
structure Layer.MeetsRfc (m : Layer S B U W D) (r : Rfc E B U W D)
    (Rel : S → List E → List U → List D → Prop) : Prop where
  allowed : ∀ {s l gu gd}, Rel s l gu gd → r.Allowed l
  given : ∀ {s l gu gd}, Rel s l gu gd → gu <+: r.madeUp l ∧ gd <+: r.madeDown l
  below : ∀ {I Bs : Type} (src : Source I (stack.Up B)) (O : Outlet Bs B) (Rs : I → Bs → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s l gu gd i b, Rel s l gu gd → Rs i b →
    ∃ w s' i' xs b' es, m.below.step src s now i = ok (w, s', i') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      es.flatMap r.below = xs ∧ es.flatMap r.above = [] ∧ r.At (r.clock l now) es ∧
      Rel s' (l ++ es) gu gd ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es) (r.clock l now + 1)) ∧
      (O.fits b (fun x => m.roomBelow.room_for s x = ok true) → xs ≠ [])
  above : ∀ {I Bs : Type} (src : Source I (stack.Down W)) (O : Outlet Bs W) (Rs : I → Bs → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s l gu gd i b, Rel s l gu gd → Rs i b →
    ∃ w s' i' ws b' es, m.above.step src s now i = ok (w, s', i') ∧
      Gives O.give b ws b' ∧ Rs i' b' ∧
      es.flatMap r.above = ws ∧ es.flatMap r.below = [] ∧ r.At (r.clock l now) es ∧
      Rel s' (l ++ es) gu gd ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es) (r.clock l now + 1)) ∧
      (O.fits b (fun w => m.roomAbove.room_for s w = ok true) → ws ≠ [])
  nextUp : ∀ {s l gu gd}, Rel s l gu gd →
    ∃ (o : Option U) (s' : S), m.up.next s = ok (o, s') ∧ Rel s' l (gu ++ o.toList) gd
  nextDown : ∀ {s l gu gd}, Rel s l gu gd →
    ∃ (o : Option D) (s' : S), m.down.next s = ok (o, s') ∧ Rel s' l gu (gd ++ o.toList)
  skipUp : ∀ {s l gu gd}, Rel s l gu gd → ∃ sl, m.up.ready s = ok sl ∧
    ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', m.up.skip s n = ok s' ∧
      Rel s' l (gu ++ (sl.val.take n.val : List U)) gd
  skipDown : ∀ {s l gu gd}, Rel s l gu gd → ∃ sl, m.down.ready s = ok sl ∧
    ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', m.down.skip s n = ok s' ∧
      Rel s' l gu (gd ++ (sl.val.take n.val : List D))
  discardUp : ∀ {s l gu gd}, Rel s l gu gd → ∃ (o : Option U) (s' : S),
    m.up.front s = ok o ∧ m.up.discard s = ok s' ∧ Rel s' l (gu ++ o.toList) gd
  discardDown : ∀ {s l gu gd}, Rel s l gu gd → ∃ (o : Option D) (s' : S),
    m.down.front s = ok o ∧ m.down.discard s = ok s' ∧ Rel s' l gu (gd ++ o.toList)
  holds : ∀ {s l gu gd}, Rel s l gu gd → ∃ hu hd,
    m.holdsUp.holds s = ok hu ∧ m.holdsDown.holds s = ok hd ∧
    (hu = true ↔ gu ≠ r.madeUp l) ∧ (hd = true ↔ gd ≠ r.madeDown l)
  roomBelow : ∀ {s l gu gd}, Rel s l gu gd → ∀ x, ∃ rb,
    m.roomBelow.room_for s x = ok rb ∧ (rb = false → gu ≠ r.madeUp l ∨ gd ≠ r.madeDown l)
  roomAbove : ∀ {s l gu gd}, Rel s l gu gd → ∀ w, ∃ ra,
    m.roomAbove.room_for s w = ok ra ∧ (ra = false → gu ≠ r.madeUp l ∨ gd ≠ r.madeDown l)
  wake : ∀ {s l gu gd}, Rel s l gu gd → ∃ w, m.wake.wake s = ok w ∧
    (r.Recoverable l (r.latest l) → w = none → gu = r.madeUp l → gd = r.madeDown l →
      r.Finished l) ∧
    (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t →
      ∃ t' : U64, w = some t' ∧ t'.val < t)

/-- The Rust built by `new` refines the RFC spec `r cfg`: for every
configuration the constructor returns normally, a machine it builds meets the
RFC spec from the empty log, and it refuses only invalid configurations. -/
def Layer.RefinesRfc {Cfg : Type} (new : Cfg → Result (Option S)) (m : Layer S B U W D)
    (r : Cfg → Rfc E B U W D) (Valid : Cfg → Prop) : Prop :=
  ∃ Rel : Cfg → S → List E → List U → List D → Prop, (∀ cfg, m.MeetsRfc (r cfg) (Rel cfg)) ∧
    ∀ cfg, ∃ result, new cfg = ok result ∧ match result with
      | some s => Rel cfg s [] [] []
      | none => ¬ Valid cfg

/-- The relation the two proofs give: the Rust state is related to an
engine spec state with its invariant, whose RFC log is `l` and whose given
outputs are `gu` and `gd`. -/
def rfcRel {A : Type} (Sp : Spec A B U W D) (R : S → A → Prop) (log : A → List E) (s : S)
    (l : List E) (gu : List U) (gd : List D) : Prop :=
  ∃ a, R s a ∧ Sp.Inv a ∧ log a = l ∧ (Sp.trace a).up = gu ∧ (Sp.trace a).down = gd

variable {A : Type} {m : Layer S B U W D} {Sp : Spec A B U W D} {R : S → A → Prop}
  {r : Rfc E B U W D} {log : A → List E}

/-- Pulls up do no RFC event. -/
theorem Spec.AllowedBy.givesUp (h : Sp.AllowedBy r log) (L : Sp.Laws) {a a' : A} {xs : List U}
    (g : Gives Sp.up.give a xs a') (inv : Sp.Inv a) : log a' = log a := by
  induction g with
  | nil => rfl
  | some hg _ ih => rw [ih (L.inv_giveUp inv hg), h.giveUp inv hg]
  | none hg _ ih => rw [ih (L.inv_giveUp inv hg), h.giveUp inv hg]

/-- Pulls down do no RFC event. -/
theorem Spec.AllowedBy.givesDown (h : Sp.AllowedBy r log) (L : Sp.Laws) {a a' : A}
    {xs : List D} (g : Gives Sp.down.give a xs a') (inv : Sp.Inv a) : log a' = log a := by
  induction g with
  | nil => rfl
  | some hg _ ih => rw [ih (L.inv_giveDown inv hg), h.giveDown inv hg]
  | none hg _ ih => rw [ih (L.inv_giveDown inv hg), h.giveDown inv hg]

/-- A Rust bool that says a spec fact, said false, says the fact fails. -/
theorem bool_false_iff {b : Bool} {P : Prop} (h : b = true ↔ P) (f : b = false) : ¬ P := by
  intro p
  rw [h.2 p] at f
  cases f

/-- The composition: a translation that refines an engine spec that
refines the RFC spec meets the RFC spec. -/
theorem Refines.meetsRfc (h : Refines m Sp R) (L : Sp.Laws) (f : Sp.RefinesRfc r log) :
    m.MeetsRfc r (rfcRel Sp R log) where
  allowed := by
    rintro s l gu gd ⟨a, -, inv, rfl, -, -⟩
    exact f.allowedBy.allowed inv
  given := by
    rintro s l gu gd ⟨a, -, inv, rfl, rfl, rfl⟩
    exact f.allowedBy.given inv
  below := by
    intro I Bs src O Rs hs now s l gu gd i b ⟨a, ra, inv, hl, hu, hd⟩ hi
    subst hl hu hd
    obtain ⟨w, s', i', xs, a', b', e, gv, ri, tk, ra', room, -⟩ :=
      h.below src O Rs hs now s a i b ra inv hi
    obtain ⟨es, grown, took, other, at'⟩ := f.allowedBy.below inv tk
    have tr := L.takeBelow tk
    refine ⟨w, s', i', xs, b', es, e, gv, ri, took, other, at', ?_, ?_, ?_⟩
    · refine ⟨a', ra', L.inv_takeBelow inv tk, grown, ?_, ?_⟩
      · rw [tr]
      · rw [tr]
    · intro rec
      have := f.requiredBy.onTimeBelow inv tk rec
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
    intro I Bs src O Rs hs now s l gu gd i b ⟨a, ra, inv, hl, hu, hd⟩ hi
    subst hl hu hd
    obtain ⟨w, s', i', ws, a', b', e, gv, ri, tk, ra', room, -⟩ :=
      h.above src O Rs hs now s a i b ra inv hi
    obtain ⟨es, grown, took, other, at'⟩ := f.allowedBy.above inv tk
    have tr := L.takeAbove tk
    refine ⟨w, s', i', ws, b', es, e, gv, ri, took, other, at', ?_, ?_, ?_⟩
    · refine ⟨a', ra', L.inv_takeAbove inv tk, grown, ?_, ?_⟩
      · rw [tr]
      · rw [tr]
    · intro rec
      have := f.requiredBy.onTimeAbove inv tk rec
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
    refine ⟨o, s', e, a', ra', L.inv_giveUp inv gv, f.allowedBy.giveUp inv gv, ?_, ?_⟩
    · rw [L.giveUp gv]
    · rw [L.giveUp gv]
  nextDown := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', e, gv, ra'⟩ := h.down.next s a ra
    refine ⟨o, s', e, a', ra', L.inv_giveDown inv gv, f.allowedBy.giveDown inv gv, ?_, ?_⟩
    · rw [L.giveDown gv]
    · rw [L.giveDown gv]
  skipUp := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨sl, e, k⟩ := h.up.skips ra
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨s', a', ek, gv, ra'⟩ := k n hn
    have tr := L.givesUp gv
    refine ⟨s', ek, a', ra', tr.2 inv, f.allowedBy.givesUp L gv inv, ?_, ?_⟩
    · rw [tr.1]
    · rw [tr.1]
  skipDown := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨sl, e, k⟩ := h.down.skips ra
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨s', a', ek, gv, ra'⟩ := k n hn
    have tr := L.givesDown gv
    refine ⟨s', ek, a', ra', tr.2 inv, f.allowedBy.givesDown L gv inv, ?_, ?_⟩
    · rw [tr.1]
    · rw [tr.1]
  discardUp := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', ef, ed, gv, ra'⟩ := h.up.shows ra
    refine ⟨o, s', ef, ed, a', ra', L.inv_giveUp inv gv, f.allowedBy.giveUp inv gv, ?_, ?_⟩
    · rw [L.giveUp gv]
    · rw [L.giveUp gv]
  discardDown := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨o, s', a', ef, ed, gv, ra'⟩ := h.down.shows ra
    refine ⟨o, s', ef, ed, a', ra', L.inv_giveDown inv gv, f.allowedBy.giveDown inv gv, ?_, ?_⟩
    · rw [L.giveDown gv]
    · rw [L.giveDown gv]
  holds := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    obtain ⟨hu, eu, iu⟩ := h.holdsUp s a ra
    obtain ⟨hd, ed, id⟩ := h.holdsDown s a ra
    exact ⟨hu, hd, eu, ed, iu.trans (f.requiredBy.holdsUp inv),
      id.trans (f.requiredBy.holdsDown inv)⟩
  roomBelow := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩ x
    obtain ⟨rb, eb, ib⟩ := h.roomBelow.room_for s a x ra
    refine ⟨rb, eb, fun no => ?_⟩
    rcases f.requiredBy.roomBelow inv (bool_false_iff ib no) with hu | hd
    · exact Or.inl ((f.requiredBy.holdsUp inv).1 hu)
    · exact Or.inr ((f.requiredBy.holdsDown inv).1 hd)
  roomAbove := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩ w
    obtain ⟨rt, et, it⟩ := h.roomAbove.room_for s a w ra
    refine ⟨rt, et, fun no => ?_⟩
    rcases f.requiredBy.roomAbove inv (bool_false_iff it no) with hu | hd
    · exact Or.inl ((f.requiredBy.holdsUp inv).1 hu)
    · exact Or.inr ((f.requiredBy.holdsDown inv).1 hd)
  wake := by
    rintro s l gu gd ⟨a, ra, inv, rfl, rfl, rfl⟩
    refine ⟨Sp.wake a, h.wake s a ra, fun rec none' up down => ?_, fun rec t late => ?_⟩
    · exact f.requiredBy.quiet inv rec (fun hu => (f.requiredBy.holdsUp inv).1 hu up)
        (fun hd => (f.requiredBy.holdsDown inv).1 hd down) none'
    · exact f.requiredBy.wakes inv rec late

/-- Each engine's top theorem: a translation that starts in its engine spec
and refines it, where the engine spec keeps its laws and refines the RFC
spec, refines the RFC spec. -/
theorem rfc_refines {Cfg : Type} {new : Cfg → Result (Option S)} {Sp : Cfg → Spec A B U W D}
    {Valid : Cfg → Prop} {r : Cfg → Rfc E B U W D} (st : Starts new Sp R Valid)
    (h : ∀ cfg, Refines m (Sp cfg) R) (L : ∀ cfg, (Sp cfg).Laws)
    (f : ∀ cfg, (Sp cfg).RefinesRfc (r cfg) log) : m.RefinesRfc new r Valid := by
  refine ⟨fun cfg => rfcRel (Sp cfg) R log, fun cfg => (h cfg).meetsRfc (L cfg) (f cfg),
    fun cfg => ?_⟩
  obtain ⟨result, e, start⟩ := st cfg
  refine ⟨result, e, ?_⟩
  cases result with
  | none => exact start
  | some s =>
    obtain ⟨a, init, ra⟩ := start
    have tr := (L cfg).init_trace init
    refine ⟨a, ra, (L cfg).inv_init init, (f cfg).allowedBy.init init, ?_, ?_⟩
    · rw [tr]
    · rw [tr]

/-- Every state a world brings a machine to, from a state that meets the
RFC spec, meets it, with the RFC log grown. -/
theorem Layer.MeetsRfc.reach {Rel : S → List E → List U → List D → Prop}
    (h : m.MeetsRfc r Rel) {s s' : S} (run : Reach m s s') {l : List E} {gu : List U}
    {gd : List D} (rel : Rel s l gu gd) :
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
builds for a valid configuration, has an RFC log the RFC allows, and every
output it has handed over is one that log's events made, in order. -/
theorem Layer.RefinesRfc.reach {Cfg : Type} {new : Cfg → Result (Option S)}
    {r : Cfg → Rfc E B U W D} {Valid : Cfg → Prop} (h : m.RefinesRfc new r Valid) {cfg : Cfg}
    (valid : Valid cfg) : ∃ s, new cfg = ok (some s) ∧ ∀ s', Reach m s s' →
      ∃ l gu gd, (r cfg).Allowed l ∧ gu <+: (r cfg).madeUp l ∧ gd <+: (r cfg).madeDown l := by
  obtain ⟨Rel, meets, starts⟩ := h
  obtain ⟨result, e, start⟩ := starts cfg
  cases result with
  | none => exact absurd valid start
  | some s =>
    refine ⟨s, e, fun s' run => ?_⟩
    obtain ⟨l, gu, gd, rel, -, -, -⟩ := (meets cfg).reach run start
    exact ⟨l, gu, gd, (meets cfg).allowed rel, ((meets cfg).given rel).1,
      ((meets cfg).given rel).2⟩

end Rust

#print axioms Spec.RefinesRfc.answers
#print axioms Spec.nothing_fails
#print axioms Spec.nothing_allowed
#print axioms Refines.meetsRfc
#print axioms rfc_refines
#print axioms Layer.MeetsRfc.reach
#print axioms Layer.RefinesRfc.reach

end Machines
