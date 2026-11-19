import IpGood
import Machine

/-! # The IP engine as a two-way machine

`IpSpec.machine cfg now` is core's `Machines.Spec` for the IP engine: what a
stack's layer does with the link below it and a transport above it. It is
built from `Admitted`, the engine's two queues and the clock. Every change
of the engine's state in it is an `Admitted` step, so it adds no protocol
behavior.

A step from either side has one order: the clock moves to the step's moment
when it is behind (`Message.tick`); each input is offered in turn; then a
held request is offered again, and waiting ICMP messages are encoded
(`Message.emitIcmp`) until one does not go. A step with no input at a clock
that has not moved does nothing.

What the house shape needs and `Admitted` does not name:

* **A held request.** A request the engine refuses waits, as the engine spec
  says it does: the shell keeps it (`Shell.held`) and offers it again in
  every later step that does something. While one is held there is no room
  for another (`roomAbove`). A refused request that names a delivery by
  handle may be dropped instead: the engine refuses it for good once its
  delivery is gone.
* **The run limits.** `Shell.inside` says the engine's counters still have
  a next value. Outside them a refusal says nothing about the spec; inside
  them a refused link input, a held named request and a stopped ICMP drain
  are ones the spec admits no step for. No number enters the spec. A
  machine outside them, or with its clock at its last value, is `spent`.
* **Handles.** A request that names a delivery by handle reads as a spec
  message only in an engine state, so here it is a step for some delivery
  (`Ask.Reads`). Which delivery it is, is stated on the translated engine.
* **The wake.** The wake is the next value of the clock: the spec has no
  deadline to read yet, and a later clock is the one thing a step with no
  input acts on. So a stack that holds this machine asks for a step at
  every value of the clock.
-/

open Aeneas Aeneas.Std
open Machines

namespace IpSpec

/-- What the layer above asks. A request that carries its values is the
spec message it names. A request that names a delivery by handle is a
release, or a Port Unreachable with its link metadata. -/
inductive Ask where
  | named (message : Message)
  | release
  | unreachable4 (link : LinkCast)
  | unreachable6 (linkGroup : Bool)

/-- The spec messages a request can be taken as. -/
def Ask.Reads : Ask → Message → Prop
  | .named m, msg => msg = m
  | .release, msg => ∃ d, msg = .releaseDelivery d
  | .unreachable4 link, msg => ∃ p, msg = .portUnreachable4 p link
  | .unreachable6 group, msg => ∃ p, msg = .portUnreachable6 p group

/-- The machine's state: the configuration, the engine's spec machine,
whether the engine's counters still have a next value, the request that
waits, and what was taken and given so far. -/
structure Shell where
  cfg : Config
  machine : Machine
  inside : Bool
  held : Option Ask
  trace : Trace Interface.LinkInput Output Ask Frame

namespace Shell

/-- The engine took `msg`: an admitted step. The configuration, the held
request and the trace are as they were. -/
structure Took (a : Shell) (msg : Message) (a' : Shell) : Prop where
  admitted : Admitted a.cfg a.machine msg a'.machine
  cfg : a'.cfg = a.cfg
  held : a'.held = a.held
  trace : a'.trace = a.trace

/-- Inside the run limits, the spec admits no step for `msg`. -/
def Refuses (a : Shell) (msg : Message) : Prop :=
  a.inside = true → ¬ ∃ m', Admitted a.cfg a.machine msg m'

/-- The invariant: a valid configuration and the spec machine's two
invariants. -/
structure Sound (a : Shell) : Prop where
  valid : a.cfg.Valid
  good : Good a.cfg a.machine
  kept : Kept a.cfg a.machine

theorem Took.sound {a a' : Shell} {msg : Message} (t : a.Took msg a') (s : a.Sound) :
    a'.Sound := by
  refine ⟨by rw [t.cfg]; exact s.valid, ?_, ?_⟩
  · rw [t.cfg]
    exact Good.admitted s.valid s.good s.kept t.admitted
  · rw [t.cfg]
    exact Kept.admitted s.valid s.good s.kept t.admitted

end Shell

/-- A link input offered: taken, or refused with the shell as it was. -/
inductive OfferedBelow (a : Shell) (x : Interface.LinkInput) : Shell → Prop
  | taken {a' : Shell} (took : a.Took x.message a') : OfferedBelow a x a'
  | refused (none : a.Refuses x.message) : OfferedBelow a x a

/-- A request offered: taken as a message it reads as; or refused and held;
or, for a request that names a delivery by handle, refused and dropped. -/
inductive OfferedAbove (a : Shell) (x : Ask) : Shell → Prop
  | taken {msg : Message} {a' : Shell} (reads : x.Reads msg) (took : a.Took msg a') :
      OfferedAbove a x a'
  | held (waits : ∀ msg, x = .named msg → a.Refuses msg) :
      OfferedAbove a x { a with held := some x }
  | dropped (handle : ∀ msg, x ≠ .named msg) : OfferedAbove a x a

/-- The held request, offered again. -/
def Retried (a a' : Shell) : Prop :=
  match a.held with
  | none => a' = a
  | some x => OfferedAbove { a with held := none } x a'

/-- Waiting ICMP messages are encoded until one does not go. -/
inductive Drained : Shell → Shell → Prop
  | stop {a : Shell} (idle : a.Refuses .emitIcmp) : Drained a a
  | emit {a a₁ a' : Shell} (took : a.Took .emitIcmp a₁) (rest : Drained a₁ a') : Drained a a'

/-- The clock moves to `now` when it is behind. -/
def Clock (a : Shell) (now : Nat) (a' : Shell) : Prop :=
  (a.machine.now < now → a.Took (.tick now) a') ∧ (¬ a.machine.now < now → a' = a)

/-- Inputs offered one after another, each with room before it. -/
inductive Offers {X : Type} (offered : Shell → X → Shell → Prop) (room : Shell → Prop) :
    Shell → List X → Shell → Prop
  | nil (a : Shell) : Offers offered room a [] a
  | cons {a a₁ a' : Shell} {x : X} {xs : List X} (space : room a) (first : offered a x a₁)
      (rest : Offers offered room a₁ xs a') : Offers offered room a (x :: xs) a'

/-- A step at `now` on the inputs `xs`. It does something exactly when the
clock is behind `now` or an input is taken: then the clock, the inputs, the
held request and the ICMP drain, in that order. Otherwise nothing changes. -/
def Step {X : Type} (offered : Shell → X → Shell → Prop) (room : Shell → Prop)
    (a : Shell) (now : U64) (xs : List X) (did : Bool) (a' : Shell) : Prop :=
  (did = true ↔ a.machine.now < now.val ∨ xs ≠ []) ∧
  (did = true → ∃ a₁ a₂ a₃, Clock a now.val a₁ ∧ Offers offered room a₁ xs a₂ ∧
    Retried a₂ a₃ ∧ Drained a₃ a') ∧
  (did = false → a' = a)

/-! ## What every part keeps -/

theorem OfferedBelow.keeps {a a' : Shell} {x : Interface.LinkInput} (h : OfferedBelow a x a') :
    a'.cfg = a.cfg ∧ a'.held = a.held ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  cases h with
  | taken t => exact ⟨t.cfg, t.held, t.trace, t.sound⟩
  | refused _ => exact ⟨rfl, rfl, rfl, id⟩

theorem OfferedAbove.keeps {a a' : Shell} {x : Ask} (h : OfferedAbove a x a') :
    a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  cases h with
  | taken _ t => exact ⟨t.cfg, t.trace, t.sound⟩
  | held _ => exact ⟨rfl, rfl, fun s => ⟨s.valid, s.good, s.kept⟩⟩
  | dropped _ => exact ⟨rfl, rfl, id⟩

theorem Retried.keeps {a a' : Shell} (h : Retried a a') :
    a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  unfold Retried at h
  split at h
  · subst h
    exact ⟨rfl, rfl, id⟩
  · obtain ⟨c, t, s⟩ := h.keeps
    exact ⟨c, t, fun sound => s ⟨sound.valid, sound.good, sound.kept⟩⟩

theorem Drained.keeps {a a' : Shell} (h : Drained a a') :
    a'.cfg = a.cfg ∧ a'.held = a.held ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  induction h with
  | stop _ => exact ⟨rfl, rfl, rfl, id⟩
  | emit t _ ih =>
    obtain ⟨c, h, tr, s⟩ := ih
    exact ⟨c.trans t.cfg, h.trans t.held, tr.trans t.trace, fun sound => s (t.sound sound)⟩

theorem Clock.keeps {a a' : Shell} {now : Nat} (h : Clock a now a') :
    a'.cfg = a.cfg ∧ a'.held = a.held ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  by_cases later : a.machine.now < now
  · have t := h.1 later
    exact ⟨t.cfg, t.held, t.trace, t.sound⟩
  · rw [h.2 later]
    exact ⟨rfl, rfl, rfl, id⟩

theorem Offers.keeps {X : Type} {offered : Shell → X → Shell → Prop} {room : Shell → Prop}
    (each : ∀ {a a' : Shell} {x : X}, offered a x a' →
      a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound))
    {a a' : Shell} {xs : List X} (h : Offers offered room a xs a') :
    a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  induction h with
  | nil _ => exact ⟨rfl, rfl, id⟩
  | cons _ first _ ih =>
    obtain ⟨c₁, t₁, s₁⟩ := each first
    obtain ⟨c, t, s⟩ := ih
    exact ⟨c.trans c₁, t.trans t₁, fun sound => s (s₁ sound)⟩

theorem Step.keeps {X : Type} {offered : Shell → X → Shell → Prop} {room : Shell → Prop}
    (each : ∀ {a a' : Shell} {x : X}, offered a x a' →
      a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound))
    {a a' : Shell} {now : U64} {xs : List X} {did : Bool} (h : Step offered room a now xs did a') :
    a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) := by
  cases did with
  | false =>
    rw [h.2.2 rfl]
    exact ⟨rfl, rfl, id⟩
  | true =>
    obtain ⟨a₁, a₂, a₃, clock, offers, retried, drained⟩ := h.2.1 rfl
    obtain ⟨c₁, -, t₁, s₁⟩ := clock.keeps
    obtain ⟨c₂, t₂, s₂⟩ := offers.keeps each
    obtain ⟨c₃, t₃, s₃⟩ := retried.keeps
    obtain ⟨c₄, -, t₄, s₄⟩ := drained.keeps
    exact ⟨c₄.trans (c₃.trans (c₂.trans c₁)), t₄.trans (t₃.trans (t₂.trans t₁)),
      fun sound => s₄ (s₃ (s₂ (s₁ sound)))⟩

theorem offeredBelow_each {a a' : Shell} {x : Interface.LinkInput} (h : OfferedBelow a x a') :
    a'.cfg = a.cfg ∧ a'.trace = a.trace ∧ (a.Sound → a'.Sound) :=
  ⟨h.keeps.1, h.keeps.2.2.1, h.keeps.2.2.2⟩

/-! ## The wake and the outputs -/

/-- The next value of the clock, or none at its last value. -/
def wake (a : Shell) : Option U64 :=
  if a.machine.now + 1 < 2 ^ 64 then some ⟨BitVec.ofNat 64 (a.machine.now + 1)⟩ else none

theorem wake_val {a : Shell} (h : a.machine.now + 1 < 2 ^ 64) :
    ∃ t : U64, wake a = some t ∧ t.val = a.machine.now + 1 := by
  refine ⟨⟨BitVec.ofNat 64 (a.machine.now + 1)⟩, by unfold wake; simp only [h, ↓reduceIte], ?_⟩
  show (BitVec.ofNat 64 (a.machine.now + 1)).toNat = a.machine.now + 1
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The wake has come exactly when the clock is behind. -/
theorem due_wake (a : Shell) (now : U64) : Due (wake a) now ↔ a.machine.now < now.val := by
  have bound : now.val < 2 ^ 64 := by scalar_tac
  by_cases h : a.machine.now + 1 < 2 ^ 64
  · obtain ⟨t, e, v⟩ := wake_val h
    rw [e]
    show t ≤ now ↔ _
    rw [UScalar.le_equiv, v]
    omega
  · have e : wake a = none := by unfold wake; simp only [h, ↓reduceIte]
    rw [e]
    constructor
    · intro d
      cases d
    · intro lt
      omega

/-- A pull of the upper queue: its head, by `Message.takeReceived`. -/
def upOut : Outlet Shell Output where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := a.machine.received.length
  give a o a' :=
    match o with
    | none => a.machine.received = [] ∧ a' = a
    | some x => ∃ rest, a.machine.received = x :: rest ∧
        a'.machine = { a.machine with received := rest } ∧ a'.cfg = a.cfg ∧
        a'.held = a.held ∧ a'.trace = { a.trace with up := a.trace.up ++ [x] }
  holds a := a.machine.received ≠ []
  some_lt := by
    rintro a a' x ⟨rest, head, next, -⟩
    show a'.machine.received.length < a.machine.received.length
    rw [next, head]
    simp
  some_holds := by
    rintro a a' x ⟨rest, head, -⟩
    show a.machine.received ≠ []
    rw [head]
    simp
  none_same := by
    rintro a a' ⟨empty, same⟩
    exact ⟨fun h => h empty, same⟩

/-- A pull of the link queue: its head, by `Message.takeTransmitted`. -/
def downOut : Outlet Shell Frame where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := a.machine.transmitted.length
  give a o a' :=
    match o with
    | none => a.machine.transmitted = [] ∧ a' = a
    | some x => ∃ rest, a.machine.transmitted = x :: rest ∧
        a'.machine = { a.machine with transmitted := rest } ∧ a'.cfg = a.cfg ∧
        a'.held = a.held ∧ a'.trace = { a.trace with down := a.trace.down ++ [x] }
  holds a := a.machine.transmitted ≠ []
  some_lt := by
    rintro a a' x ⟨rest, head, next, -⟩
    show a'.machine.transmitted.length < a.machine.transmitted.length
    rw [next, head]
    simp
  some_holds := by
    rintro a a' x ⟨rest, head, -⟩
    show a.machine.transmitted ≠ []
    rw [head]
    simp
  none_same := by
    rintro a a' ⟨empty, same⟩
    exact ⟨fun h => h empty, same⟩

/-- A pull of the upper queue that gives an item is the admitted step
`takeReceived`. -/
theorem upOut_admitted {a a' : Shell} {x : Output} (sound : a.Sound)
    (h : upOut.give a (some x) a') : Admitted a.cfg a.machine .takeReceived a'.machine := by
  obtain ⟨rest, head, next, -⟩ := h
  rw [next]
  exact .accept (.receive _ x rest head) (Interface.fits_receive _ _ _ head sound.good.fits)

/-- A pull of the link queue that gives a frame is the admitted step
`takeTransmitted`. -/
theorem downOut_admitted {a a' : Shell} {x : Frame} (sound : a.Sound)
    (h : downOut.give a (some x) a') : Admitted a.cfg a.machine .takeTransmitted a'.machine := by
  obtain ⟨rest, head, next, -⟩ := h
  rw [next]
  exact .accept (.transmitted _ x rest head)
    (Interface.fits_transmit _ _ _ head sound.good.fits)

/-! ## The machine -/

/-- The IP machine for the configuration `cfg`, started at the clock `now`.
`Assumes` and `Guarantees` state nothing yet. -/
def machine (cfg : Config) (now : Nat) :
    Spec Shell Interface.LinkInput Output Ask Frame where
  init a := a.cfg = cfg ∧ cfg.Valid ∧ a.machine = Interface.start cfg now ∧
    now + 1 < 2 ^ 64 ∧ a.inside = true ∧ a.held = none ∧ a.trace = ⟨[], [], [], []⟩
  Inv a := a.Sound
  takeBelow a at_ xs did a' := ∃ a₁, Step OfferedBelow (fun _ => True) a at_ xs did a₁ ∧
    a' = { a₁ with trace := { a.trace with below := a.trace.below ++ xs } }
  takeAbove a at_ ws did a' :=
    ∃ a₁, Step OfferedAbove (fun s => s.held = none) a at_ ws did a₁ ∧
      a' = { a₁ with trace := { a.trace with above := a.trace.above ++ ws } }
  roomBelow _ := True
  roomAbove a := a.held = none
  wake := wake
  spent a := a.inside = false ∨ ¬ a.machine.now + 1 < 2 ^ 64
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- The laws every spec proves of itself: the trace records what was taken
and given, and every state a run reaches has a valid configuration and a
spec machine that is `Good` and `Kept`. -/
theorem machine_laws (cfg : Config) (now : Nat) : (machine cfg now).Laws where
  init_trace h := h.2.2.2.2.2.2
  takeBelow := by
    rintro a at_ xs did a' ⟨a₁, -, rfl⟩
    rfl
  takeAbove := by
    rintro a at_ ws did a' ⟨a₁, -, rfl⟩
    rfl
  giveUp := by
    rintro a o a' h
    cases o with
    | none =>
      obtain ⟨-, same⟩ := h
      rw [same]
      show a.trace = { a.trace with up := a.trace.up ++ [] }
      simp
    | some x =>
      obtain ⟨rest, -, -, -, -, tr⟩ := h
      exact tr
  giveDown := by
    rintro a o a' h
    cases o with
    | none =>
      obtain ⟨-, same⟩ := h
      rw [same]
      show a.trace = { a.trace with down := a.trace.down ++ [] }
      simp
    | some x =>
      obtain ⟨rest, -, -, -, -, tr⟩ := h
      exact tr
  inv_init := by
    rintro a ⟨c, valid, start, -⟩
    refine ⟨by rw [c]; exact valid, ?_, ?_⟩
    · rw [c, start]
      exact Good.start cfg valid now
    · rw [c, start]
      exact Kept.start cfg now
  inv_takeBelow := by
    rintro a at_ xs did a' sound ⟨a₁, step, rfl⟩
    have s := (step.keeps offeredBelow_each).2.2 sound
    exact ⟨s.valid, s.good, s.kept⟩
  inv_takeAbove := by
    rintro a at_ ws did a' sound ⟨a₁, step, rfl⟩
    have s := (step.keeps (fun h => h.keeps)).2.2 sound
    exact ⟨s.valid, s.good, s.kept⟩
  inv_giveUp := by
    rintro a o a' sound h
    cases o with
    | none =>
      obtain ⟨-, rfl⟩ := h
      exact sound
    | some x =>
      have adm := upOut_admitted sound h
      obtain ⟨rest, -, -, c, held, tr⟩ := h
      have took : Shell.Took a .takeReceived { a' with trace := a.trace } :=
        ⟨adm, c, held, rfl⟩
      have s := took.sound sound
      exact ⟨s.valid, s.good, s.kept⟩
  inv_giveDown := by
    rintro a o a' sound h
    cases o with
    | none =>
      obtain ⟨-, rfl⟩ := h
      exact sound
    | some x =>
      have adm := downOut_admitted sound h
      obtain ⟨rest, -, -, c, held, tr⟩ := h
      have took : Shell.Took a .takeTransmitted { a' with trace := a.trace } :=
        ⟨adm, c, held, rfl⟩
      have s := took.sound sound
      exact ⟨s.valid, s.good, s.kept⟩
  guarantees _ := ⟨trivial, trivial⟩

/-- A step that did nothing left the shell as it was. -/
theorem Step.quiet {X : Type} {offered : Shell → X → Shell → Prop} {room : Shell → Prop}
    {a a' : Shell} {now : U64} {xs : List X} (h : Step offered room a now xs false a') :
    xs = [] ∧ a' = a := by
  refine ⟨?_, h.2.2 rfl⟩
  have none : ¬ (a.machine.now < now.val ∨ xs ≠ []) := fun c => by
    have := h.1.mpr c
    cases this
  exact Classical.not_not.mp (fun ne => none (Or.inr ne))

/-- Room, wake and progress. A step that did nothing changed nothing. A
step did something exactly when it took an input or its clock was behind,
and the clock is behind exactly when the wake has come. Without room for a
request, the machine has a wake or is spent. A machine starts unspent. -/
theorem machine_progress (cfg : Config) (now : Nat) : (machine cfg now).Progress where
  quietBelow := by
    rintro a at_ xs a' ⟨a₁, step, rfl⟩
    obtain ⟨rfl, rfl⟩ := step.quiet
    exact ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩
  quietAbove := by
    rintro a at_ ws a' ⟨a₁, step, rfl⟩
    obtain ⟨rfl, rfl⟩ := step.quiet
    exact ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩
  worksBelow := by
    rintro a at_ xs did a' - due ⟨a₁, step, -⟩
    exact step.1.mpr (Or.inl ((due_wake a at_).mp due))
  worksAbove := by
    rintro a at_ ws did a' - due ⟨a₁, step, -⟩
    exact step.1.mpr (Or.inl ((due_wake a at_).mp due))
  idleBelow := by
    rintro a at_ a' - ⟨a₁, step, -⟩
    rcases step.1.mp rfl with later | ne
    · exact (due_wake a at_).mpr later
    · exact absurd rfl ne
  idleAbove := by
    rintro a at_ a' - ⟨a₁, step, -⟩
    rcases step.1.mp rfl with later | ne
    · exact (due_wake a at_).mpr later
    · exact absurd rfl ne
  blocked := by
    rintro a - -
    by_cases h : a.machine.now + 1 < 2 ^ 64
    · obtain ⟨t, e, -⟩ := wake_val h
      refine Or.inr (Or.inr (Or.inl ?_))
      show wake a ≠ none
      rw [e]
      simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  live := by
    rintro a ⟨-, -, start, clock, inside, -⟩
    rintro (out | last)
    · rw [inside] at out
      cases out
    · apply last
      rw [start]
      exact clock

#print axioms machine_laws
#print axioms machine_progress

end IpSpec

namespace IpSpec

theorem Admitted.icmp_shorter {cfg : Config} {s after : Machine}
    (h : Admitted cfg s .emitIcmp after) :
    after.icmpTransmitted.length < s.icmpTransmitted.length := by
  cases h with
  | accept action _ => cases action <;> simp_all [Machine.emit]
  | congested lower _ _ => cases lower

end IpSpec
