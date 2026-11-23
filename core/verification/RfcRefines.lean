module
public import Machine
@[expose] public section

/-! # An engine spec refines its RFC spec

An engine spec refines the RFC spec when everything it does the RFC allows,
and everything the RFC requires it does. This file says what that is, once
for every part (`Spec.RefinesRfc`). `LayerRfc.lean` states the same of the
translated layers of `core/src/layer.rs`, over their own calls.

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
an output an earlier event made. It also carries what it has handed up, in
order (`handed`): a pull's output, or an RFC output a call from above hands
up in place (an in-place RECEIVE: the octets the application read where
they sit), and what its user buffers show at a call (`view`).

**Allowed (`Spec.AllowedBy`).** The log starts empty and the RFC allows it
in every state. A step's events take exactly what the step took, read, on
its own side, and are timed at the step (never backdated or postdated: the
clock is
the step's time, or the latest time already logged when the step's time is
earlier). What it hands over on each side is what a log the RFC allows,
of the same events, shows that side (`Rfc.Shows`): the same inputs in the
order they were taken, and the outputs given, pulled or handed up in place,
in the order given, first among the outputs made. Core fixes no order of outputs. Where the RFC
spec fixes one, as `rfc/tcp` does for the octets of a connection, no other
order is a log it allows; where it fixes none, as `rfc/udp` does among held
datagrams, an engine may hand outputs over in any order.

**Required (`Spec.RequiredBy`).**
* Every input a step takes is answered by an event of that step: this is
  the equality of `AllowedBy.below` and `AllowedBy.above` read the other
  way, and it is why taking an input and dropping it is the RFC's call, not
  the engine's.
* What the events made is offered: an output side holds an item exactly
  when fewer outputs were given on it than made, counting those handed up
  in place.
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
says what each means: an input is read as exactly one RFC item, with what
was handed that neighbor so far (a port's handle means the port it was
handed up for); an output stands for one RFC output. An input from above
is also read with the octets in the user buffers at the call (the view: the
buffers the application handed over with OPEN or LISTEN, as the machine's
state shows them when the step begins) and the step's inputs before it, and
it reads as an RFC input taken (an in-place SEND: the octets the
application wrote) or as an RFC output handed up in place (an in-place
RECEIVE). A reading that needs no view reads it as `Unit`. The engine spec's
items are read by the engine spec's reading; the Rust's items are converted
to the engine spec's by `Spec.over`, then read (`Reading.after`). The RFC
spec is never restated: every rule is its own `Allowed`, `Finished` and
`time`. `Reading.id` reads an RFC spec's items as themselves. -/

open Aeneas Aeneas.Std Result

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
reads as exactly one RFC item, so no input goes unanswered and none is
answered twice; its reading may use what the part has handed that neighbor
so far (a handle given up in an answer names the port it was given for,
when it comes back in a later call). An input from above is also read with
the view `V`: the octets in the user buffers at the call, the buffers the
application handed over with OPEN or LISTEN (a reading that needs none has
`V = Unit`), and the step's inputs before it in the same step. It reads as
an RFC input taken, as an in-place SEND reads as the octets the
application wrote in the send buffer, or as an RFC output handed up in
place, as an in-place RECEIVE reads as the octets the application read
from the receive buffer. An output stands for one RFC output: a relation,
so that a record which leaves out what the neighbor already has (the
octets of a datagram given to IP, say) still stands for the RFC's. -/
structure Reading (V B U W D B' U' W' D' : Type) where
  /-- An input from below, read with what was handed down so far. -/
  below : List D' → B' → B
  /-- An input from above, read with the view at the step, what was handed
  up so far and the step's inputs before it: an RFC input taken (`inl`), or
  an RFC output handed up in place (`inr`). -/
  above : V → List U' → List W' → W' → W ⊕ U
  /-- An output handed up stands for this RFC output. -/
  up : U' → U → Prop
  /-- An output handed down stands for this RFC output. -/
  down : D' → D → Prop

namespace Reading

variable {V B U W D B' U' W' D' B'' U'' W'' D'' : Type}

/-- The RFC spec's own items, read as themselves, with no view: every input
from above is an RFC input. -/
def id (B U W D : Type) : Reading Unit B U W D B U W D where
  below _ x := x
  above _ _ _ w := .inl w
  up x o := x = o
  down x o := x = o

/-- A reading after a conversion of items (the conversion of `Spec.over`):
an item is converted, then read. The view is the same. -/
def after (rd : Reading V B U W D B' U' W' D') (b : B'' → B') (u : U'' → U') (w : W'' → W')
    (d : D'' → D') : Reading V B U W D B'' U'' W'' D'' where
  below gd x := rd.below (gd.map d) (b x)
  above v gu prev x := rd.above v (gu.map u) (prev.map w) (w x)
  up x o := rd.up (u x) o
  down x o := rd.down (d x) o

/-- The inputs `ws` of a step from above, read in order, each with the view
`v` at the step, what was handed up so far `gu`, and the step's inputs
before it (`prev`, then those of `ws` before it). -/
def readFrom (rd : Reading V B U W D B' U' W' D') (v : V) (gu : List U') :
    List W' → List W' → List (W ⊕ U)
  | _, [] => []
  | prev, x :: xs => rd.above v gu prev x :: rd.readFrom v gu (prev ++ [x]) xs

/-- The inputs of a step from above, read in order. -/
def reads (rd : Reading V B U W D B' U' W' D') (v : V) (gu : List U') (ws : List W') :
    List (W ⊕ U) :=
  rd.readFrom v gu [] ws

/-- The RFC inputs a step from above takes, in order. -/
def takes (rd : Reading V B U W D B' U' W' D') (v : V) (gu : List U') (ws : List W') : List W :=
  (rd.reads v gu ws).filterMap Sum.getLeft?

/-- The RFC outputs a step from above hands up in place, in order. -/
def handsUp (rd : Reading V B U W D B' U' W' D') (v : V) (gu : List U') (ws : List W') :
    List U :=
  (rd.reads v gu ws).filterMap Sum.getRight?

/-- Read after a conversion, a step's inputs read as the converted inputs
do. -/
theorem readFrom_after (rd : Reading V B U W D B' U' W' D') (b : B'' → B') (u : U'' → U')
    (w : W'' → W') (d : D'' → D') (v : V) (gu : List U'') (ws : List W'') :
    ∀ prev : List W'', (rd.after b u w d).readFrom v gu prev ws =
      rd.readFrom v (gu.map u) (prev.map w) (ws.map w) := by
  induction ws with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro prev
    have rest := ih (prev ++ [x])
    rw [List.map_append] at rest
    exact congrArg (rd.above v (gu.map u) (prev.map w) (w x) :: ·) rest

/-- What a step takes, read after a conversion, is what the converted step
takes. -/
theorem takes_after (rd : Reading V B U W D B' U' W' D') (b : B'' → B') (u : U'' → U')
    (w : W'' → W') (d : D'' → D') (v : V) (gu : List U'') (ws : List W'') :
    (rd.after b u w d).takes v gu ws = rd.takes v (gu.map u) (ws.map w) := by
  unfold takes reads
  rw [readFrom_after]
  rfl

/-- The same for what it hands up in place. -/
theorem handsUp_after (rd : Reading V B U W D B' U' W' D') (b : B'' → B') (u : U'' → U')
    (w : W'' → W') (d : D'' → D') (v : V) (gu : List U'') (ws : List W'') :
    (rd.after b u w d).handsUp v gu ws = rd.handsUp v (gu.map u) (ws.map w) := by
  unfold handsUp reads
  rw [readFrom_after]
  rfl

/-- Read as itself, every input from above is an RFC input. -/
theorem readFrom_id (gu : List U) (ws : List W) :
    ∀ prev : List W, (id B U W D).readFrom () gu prev ws = ws.map Sum.inl := by
  induction ws with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro prev
    exact congrArg (Sum.inl x :: ·) (ih (prev ++ [x]))

/-- Read as itself, a step takes its inputs. -/
theorem takes_id (gu : List U) (ws : List W) : (id B U W D).takes () gu ws = ws := by
  unfold takes reads
  rw [readFrom_id]
  induction ws with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Read as itself, a step hands nothing up in place. -/
theorem handsUp_id (gu : List U) (ws : List W) : (id B U W D).handsUp () gu ws = [] := by
  unfold handsUp reads
  rw [readFrom_id]
  induction ws with
  | nil => rfl
  | cons x xs ih => simp

end Reading

namespace Rfc

variable {E V B U W D B' U' W' D' B'' U'' W'' D'' : Type} {r : Rfc E B U W D}

/-- What a part handed up, in order, read: `gu` are its pulled outputs, and
`hs` says, in the order things were handed up, which was the next pulled
output (`none`) and which an RFC output a call handed up in place
(`some o`). `ou` is the RFC outputs, in the same order: each pulled output
stands for its RFC output by `R`, and each output handed up in place is
itself. -/
inductive Handed {U' U : Type} (R : U' → U → Prop) : List U' → List (Option U) → List U → Prop
  | nil : Handed R [] [] []
  | pulled {x : U'} {o : U} {gu : List U'} {hs : List (Option U)} {ou : List U} :
      R x o → Handed R gu hs ou → Handed R (x :: gu) (none :: hs) (o :: ou)
  | inPlace {o : U} {gu : List U'} {hs : List (Option U)} {ou : List U} :
      Handed R gu hs ou → Handed R gu (some o :: hs) (o :: ou)

/-- What a part handed over, read by `rd`, is what a log the RFC allows of
the events of `log` shows each side (`Rfc.Shows`): up, its pulled outputs
`gu` and the outputs calls handed up in place, in the order `hs` says they
were handed up; down, its outputs `gd`. -/
def Gave (r : Rfc E B U W D) (rd : Reading V B U W D B' U' W' D') (log : List E) (gu : List U')
    (hs : List (Option U)) (gd : List D') : Prop :=
  ∃ ou od, Handed rd.up gu hs ou ∧ List.Forall₂ rd.down gd od ∧ r.Shows log ou od

/-- Nothing handed over is what every allowed log shows. -/
theorem Gave.nil {rd : Reading V B U W D B' U' W' D'} {log : List E} (h : r.Allowed log) :
    r.Gave rd log [] [] [] :=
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

/-- Everything handed up was pulled, and each pulled output is its RFC
output: the RFC outputs are the pulled outputs. -/
theorem handed_eq_iff {α : Type} {l l' : List α} :
    Handed (fun x y => x = y) l (l.map fun _ => none) l' ↔ l = l' := by
  constructor
  · intro h
    induction l generalizing l' with
    | nil =>
      rw [List.map_nil] at h
      cases h
      rfl
    | cons x xs ih =>
      rw [List.map_cons] at h
      cases h with
      | pulled e rest => rw [e, ih rest]
  · rintro rfl
    induction l with
    | nil => exact .nil
    | cons x xs ih => exact .pulled rfl ih

/-- Pulled outputs related after a conversion are related by the converted
relation. -/
theorem handed_of_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {m : List β}
    {hs : List (Option γ)} {l' : List γ} (h : Handed R m hs l') :
    ∀ {l : List α}, m = l.map f → Handed (fun x y => R (f x) y) l hs l' := by
  induction h with
  | nil =>
    intro l e
    cases l with
    | nil => exact .nil
    | cons _ _ => simp at e
  | pulled r _ ih =>
    intro l e
    cases l with
    | nil => simp at e
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact .pulled r (ih rfl)
  | inPlace _ ih =>
    intro l e
    exact .inPlace (ih e)

/-- Read as itself, with every output pulled, what was handed over is what
an allowed log shows. -/
theorem Gave.id_iff {log : List E} {gu : List U} {gd : List D} :
    r.Gave (Reading.id B U W D) log gu (gu.map fun _ => none) gd ↔ r.Shows log gu gd := by
  constructor
  · rintro ⟨ou, od, hu, hd, s⟩
    rw [handed_eq_iff.mp hu, forall₂_eq_iff.mp hd]
    exact s
  · intro s
    exact ⟨gu, gd, handed_eq_iff.mpr rfl, forall₂_eq_iff.mpr rfl, s⟩

/-- What was handed over, converted, is read by the reading after the
conversion as it was before. -/
theorem Gave.after {rd : Reading V B U W D B' U' W' D'} {b : B'' → B'} {u : U'' → U'}
    {w : W'' → W'} {d : D'' → D'} {log : List E} {gu : List U''} {hs : List (Option U)}
    {gd : List D''} (h : r.Gave rd log (gu.map u) hs (gd.map d)) :
    r.Gave (rd.after b u w d) log gu hs gd := by
  obtain ⟨ou, od, hu, hd, s⟩ := h
  exact ⟨ou, od, handed_of_map hu rfl, forall₂_of_map (f := d) hd, s⟩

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

variable {A E V B U W D B₁ U₁ W₁ D₁ : Type}

/-- What was handed up when every output was pulled: one `none` per output
the engine spec gave up. The `handed` of an engine spec whose reading reads
no input from above as an output. -/
def Spec.pulled (Sp : Spec A B₁ U₁ W₁ D₁) (U : Type) (a : A) : List (Option U) :=
  (Sp.trace a).up.map fun _ => none

/-- Allowed: everything the engine spec does, the RFC allows. Read
`log a` as the RFC events the engine spec has done in state `a`, `view a`
as what its user buffers show in state `a`, `handed a` as what it has
handed up, in order (`Rfc.Handed`), and its items as the RFC's by `rd`. -/
structure Spec.AllowedBy (Sp : Spec A B₁ U₁ W₁ D₁) (r : Rfc E B U W D)
    (rd : Reading V B U W D B₁ U₁ W₁ D₁) (log : A → List E) (view : A → V)
    (handed : A → List (Option U)) : Prop where
  /-- A machine starts having done nothing and handed nothing up. -/
  init : ∀ {a}, Sp.init a → log a = [] ∧ handed a = []
  /-- The RFC allows what it has done, in every state. -/
  allowed : ∀ {a}, Sp.Inv a → r.Allowed (log a)
  /-- A step from below is RFC events, timed at the step, that took
  exactly what the step took from below, read, and nothing from above; it
  hands nothing up. -/
  below : ∀ {a now xs did a'}, Sp.Inv a → Sp.takeBelow a now xs did a' →
    ∃ es, log a' = log a ++ es ∧ es.flatMap r.below = xs.map (rd.below (Sp.trace a).down) ∧
      es.flatMap r.above = [] ∧ r.At (r.clock (log a) now) es ∧ handed a' = handed a
  /-- A step from above is RFC events, timed at the step, that took
  exactly the RFC inputs the step's inputs read as, with the view at the
  step, and nothing from below; it hands up in place the RFC outputs the
  rest read as, after what it handed up before. -/
  above : ∀ {a now ws did a'}, Sp.Inv a → Sp.takeAbove a now ws did a' →
    ∃ es, log a' = log a ++ es ∧ es.flatMap r.above = rd.takes (view a) (Sp.trace a).up ws ∧
      es.flatMap r.below = [] ∧ r.At (r.clock (log a) now) es ∧
      handed a' = handed a ++ (rd.handsUp (view a) (Sp.trace a).up ws).map some
  /-- A pull up does no RFC event and hands up the output it gives. -/
  giveUp : ∀ {a o a'}, Sp.Inv a → Sp.up.give a o a' →
    log a' = log a ∧ handed a' = handed a ++ o.toList.map fun _ => none
  /-- A pull down does no RFC event and hands nothing up. -/
  giveDown : ∀ {a o a'}, Sp.Inv a → Sp.down.give a o a' → log a' = log a ∧ handed a' = handed a
  /-- What it gave on each side, read, is what a log of its events the RFC
  allows shows that side. -/
  given : ∀ {a}, Sp.Inv a → r.Gave rd (log a) (Sp.trace a).up (handed a) (Sp.trace a).down

/-- Required: everything the RFC requires, the engine spec does. -/
structure Spec.RequiredBy (Sp : Spec A B₁ U₁ W₁ D₁) (r : Rfc E B U W D) (log : A → List E)
    (handed : A → List (Option U)) : Prop where
  /-- A step from below at a time the log could still be finished leaves
  nothing due by then undone. -/
  onTimeBelow : ∀ {a now xs did a'}, Sp.Inv a → Sp.takeBelow a now xs did a' →
    r.Recoverable (log a) (r.clock (log a) now) →
      r.Recoverable (log a') (r.clock (log a) now + 1)
  /-- The same for a step from above. -/
  onTimeAbove : ∀ {a now ws did a'}, Sp.Inv a → Sp.takeAbove a now ws did a' →
    r.Recoverable (log a) (r.clock (log a) now) →
      r.Recoverable (log a') (r.clock (log a) now + 1)
  /-- An output up is held exactly when fewer were handed up, pulled or in
  place, than made. -/
  holdsUp : ∀ {a}, Sp.Inv a →
    (Sp.up.holds a ↔ (handed a).length < (r.madeUp (log a)).length)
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
    (rd : Reading V B U W D B₁ U₁ W₁ D₁) (log : A → List E) (view : A → V)
    (handed : A → List (Option U)) : Prop where
  allowedBy : Sp.AllowedBy r rd log view handed
  requiredBy : Sp.RequiredBy r log handed

end Form

/-! ## Doing nothing fails -/

section Nothing

variable {A E V B U W D B₁ U₁ W₁ D₁ : Type} {Sp : Spec A B₁ U₁ W₁ D₁} {r : Rfc E B U W D}
  {rd : Reading V B U W D B₁ U₁ W₁ D₁} {log : A → List E} {view : A → V}
  {handed : A → List (Option U)}

/-- An engine spec that refines an RFC spec answers the first input it is
offered: from any start, a step takes it and logs an RFC event. Whatever its
wake does, it has room at the start, since it holds nothing there. -/
theorem Spec.RefinesRfc.answers (h : Sp.RefinesRfc r rd log view handed) (L : Sp.Laws) {a : A}
    (init : Sp.init a) (now : U64) (x : B₁) :
    ∃ xs did a', Sp.takeBelow a now (x :: xs) did a' ∧ log a' ≠ [] := by
  have inv := L.inv_init init
  have tr := L.init_trace init
  obtain ⟨empty, noneUp⟩ := h.allowedBy.init init
  have nothingUp : ¬ Sp.up.holds a := by
    intro hu
    have := (h.requiredBy.holdsUp inv).1 hu
    rw [noneUp, empty] at this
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
  obtain ⟨es, grown, took, -, -, -⟩ := h.allowedBy.below inv step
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
that allows the empty log, read with the empty log, having handed nothing
up, with any reading and any view. -/
theorem Spec.nothing_allowed (B₁ U₁ W₁ D₁ : Type) (roomBelow roomAbove : Prop)
    (wake : Option U64) (spent : Prop) {E V B U W D : Type} (r : Rfc E B U W D)
    (rd : Reading V B U W D B₁ U₁ W₁ D₁) (view : Unit → V) (nil : r.Allowed []) :
    (Spec.nothing B₁ U₁ W₁ D₁ roomBelow roomAbove wake spent).AllowedBy r rd (fun _ => []) view
      (fun _ => []) where
  init _ := ⟨rfl, rfl⟩
  allowed _ := nil
  below _ h := by
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], rfl, rfl, rfl, (fun _ he => by cases he), rfl⟩
  above _ h := by
    obtain ⟨rfl, -⟩ := h
    exact ⟨[], rfl, rfl, rfl, (fun _ he => by cases he), rfl⟩
  giveUp _ h := by
    cases h
    exact ⟨rfl, rfl⟩
  giveDown _ _ := ⟨rfl, rfl⟩
  given _ := Rfc.Gave.nil nil

/-- The machine that does nothing refines no RFC spec, read with any log,
any view, anything handed up and any reading, whatever its room, wake and
spent say, when an input can be offered from below. -/
theorem Spec.nothing_fails (B₁ U₁ W₁ D₁ : Type) [Nonempty B₁] (roomBelow roomAbove : Prop)
    (wake : Option U64) (spent : Prop) {E V B U W D : Type} (r : Rfc E B U W D)
    (rd : Reading V B U W D B₁ U₁ W₁ D₁) (log : Unit → List E) (view : Unit → V)
    (handed : Unit → List (Option U)) :
    ¬ (Spec.nothing B₁ U₁ W₁ D₁ roomBelow roomAbove wake spent).RefinesRfc r rd log view
      handed := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty B₁›
  obtain ⟨xs, did, a', ⟨took, -⟩, -⟩ :=
    h.answers (Spec.nothing_laws B₁ U₁ W₁ D₁ roomBelow roomAbove wake spent) (a := ()) trivial
      0#u64 x
  cases took

end Nothing

#print axioms Spec.RefinesRfc.answers
#print axioms Spec.nothing_fails
#print axioms Spec.nothing_allowed

end Machines
