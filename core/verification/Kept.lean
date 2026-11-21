module
public import FictionetCore
public import Machine
public import Stack
public import Fork
@[expose] public section

/-! A spec whose steps carry its invariant.

A `Joint`, and so a rank law that gives one (`Calm`, `Answers`), speaks of
every state, reachable or not. A machine's rank facts often hold only where
its invariant does: UDP's count of unread deliveries does not rise on a bind
only because an unbound endpoint has no inbox.

`Spec.kept` is the same spec with the invariant as a condition of every step
and pull. Its runs from a start are the spec's own, since a run keeps the
invariant. It keeps `Laws` and `Progress` (`Spec.kept_laws`,
`Spec.kept_progress`), a translation that refines the spec refines it
(`Refines.kept`, over the relation that also holds the invariant), and a
machine that starts in the spec starts in it (`Starts.kept`). A rank law
stated of `Sp.kept` has the invariant of the state a step or pull leaves as
a hypothesis in every field, so `Joint`, `Spec.stack` and `stack_refines`
are used as they are. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-- The same outlet, pulled only where `Inv` holds. -/
def Outlet.kept {A T : Type} (O : Outlet A T) (Inv : A → Prop) : Outlet A T where
  K := O.K
  rank := O.rank
  measure := O.measure
  give a o a' := Inv a ∧ O.give a o a'
  holds := O.holds
  some_lt h := O.some_lt h.2
  some_holds h := O.some_holds h.2
  none_same h := O.none_same h.2

/-- Where `Inv` holds, the kept outlet fits a taker as the outlet does. -/
theorem Outlet.kept_fits {A T : Type} (O : Outlet A T) {Inv : A → Prop} {a : A} (i : Inv a)
    (room : T → Prop) : (O.kept Inv).fits a room ↔ O.fits a room :=
  ⟨fun ⟨hb, k⟩ => ⟨hb, fun x a' g => k x a' ⟨i, g⟩⟩, fun ⟨hb, k⟩ => ⟨hb, fun x a' g => k x a' g.2⟩⟩

section Kept

variable {A B U W D : Type}

/-- The same spec, with its invariant as a condition of every step and
pull. -/
def Spec.kept (Sp : Spec A B U W D) : Spec A B U W D where
  init := Sp.init
  Inv := Sp.Inv
  takeBelow a now xs did a' := Sp.Inv a ∧ Sp.takeBelow a now xs did a'
  takeAbove a now ws did a' := Sp.Inv a ∧ Sp.takeAbove a now ws did a'
  roomBelow := Sp.roomBelow
  roomAbove := Sp.roomAbove
  wake := Sp.wake
  spent := Sp.spent
  up := Sp.up.kept Sp.Inv
  down := Sp.down.kept Sp.Inv
  trace := Sp.trace
  AssumesBelow := Sp.AssumesBelow
  AssumesAbove := Sp.AssumesAbove
  GuaranteesUp := Sp.GuaranteesUp
  GuaranteesDown := Sp.GuaranteesDown

variable {Sp : Spec A B U W D}

theorem Spec.kept_laws (L : Sp.Laws) : Sp.kept.Laws where
  init_trace h := L.init_trace h
  takeBelow h := L.takeBelow h.2
  takeAbove h := L.takeAbove h.2
  giveUp h := L.giveUp h.2
  giveDown h := L.giveDown h.2
  inv_init h := L.inv_init h
  inv_takeBelow i h := L.inv_takeBelow i h.2
  inv_takeAbove i h := L.inv_takeAbove i h.2
  inv_giveUp i h := L.inv_giveUp i h.2
  inv_giveDown i h := L.inv_giveDown i h.2
  guarantees i := L.guarantees i

/-- States the spec's neighbor cannot tell apart, both with the invariant,
are ones the kept spec's neighbor cannot. -/
theorem Spec.Same.kept {a a' : A} (s : Sp.Same a a') (i : Sp.Inv a) (i' : Sp.Inv a') :
    Sp.kept.Same a a' where
  roomBelow := s.roomBelow
  roomAbove := s.roomAbove
  up room := (Sp.up.kept_fits i room).trans ((s.up room).trans (Sp.up.kept_fits i' room).symm)
  down room :=
    (Sp.down.kept_fits i room).trans ((s.down room).trans (Sp.down.kept_fits i' room).symm)
  wake := s.wake
  spent := s.spent

theorem Spec.kept_progress (P : Sp.Progress) (L : Sp.Laws) : Sp.kept.Progress where
  quietBelow h :=
    ⟨(P.quietBelow h.2).1, (P.quietBelow h.2).2.kept h.1 (L.inv_takeBelow h.1 h.2)⟩
  quietAbove h :=
    ⟨(P.quietAbove h.2).1, (P.quietAbove h.2).2.kept h.1 (L.inv_takeAbove h.1 h.2)⟩
  worksBelow i due h := P.worksBelow i due h.2
  worksAbove i due h := P.worksAbove i due h.2
  idleBelow i h := P.idleBelow i h.2
  idleAbove i h := P.idleAbove i h.2
  blocked i full := P.blocked i full
  live h := P.live h

/-- A run of the kept spec is a run of the spec. -/
theorem Spec.Run.of_kept {a a' : A} (run : Sp.kept.Run a a') : Sp.Run a a' := by
  induction run with
  | start => exact .start _
  | fromBelow _ h ih => exact .fromBelow ih h.2
  | fromAbove _ h ih => exact .fromAbove ih h.2
  | giveUp _ h ih => exact .giveUp ih h.2
  | giveDown _ h ih => exact .giveDown ih h.2

/-- A run of the spec from a state its invariant holds in is a run of the
kept spec: the condition takes nothing away. -/
theorem Spec.Run.kept (L : Sp.Laws) {a a' : A} (inv : Sp.Inv a) (run : Sp.Run a a') :
    Sp.kept.Run a a' := by
  induction run with
  | start => exact .start _
  | fromBelow r h ih => exact .fromBelow ih ⟨L.run_inv inv r, h⟩
  | fromAbove r h ih => exact .fromAbove ih ⟨L.run_inv inv r, h⟩
  | giveUp r h ih => exact .giveUp ih ⟨L.run_inv inv r, h⟩
  | giveDown r h ih => exact .giveDown ih ⟨L.run_inv inv r, h⟩

end Kept

/-! ## The translated side

Two steps. A translation that refines a spec refines it over the relation
that also holds the invariant (`Refines.inv`). A translation that refines a
spec over a relation that holds the invariant refines the kept spec over
the same relation (`Refines.kept`). A pull is the only move whose
refinement is asked without the invariant, which is why the relation must
hold it. -/

section Translated

variable {S A B U W D : Type} {Sp : Spec A B U W D} {R : S → A → Prop}

/-- A translated source that meets an outlet meets it over the relation
that also holds `Inv`, when a pull keeps `Inv`. -/
theorem SourceRefines.inv {T : Type} {src : Source S T} {O : Outlet A T} {Inv : A → Prop}
    (h : SourceRefines src O R) (keep : ∀ {a o a'}, Inv a → O.give a o a' → Inv a') :
    SourceRefines src O (fun s a => R s a ∧ Inv a) where
  next := by
    rintro s a ⟨r, i⟩
    obtain ⟨o, s', a', e, g, r'⟩ := h.next s a r
    exact ⟨o, s', a', e, g, r', keep i g⟩
  ready s a r := h.ready s a r.1
  front s a r := h.front s a r.1

/-- A translated source that meets an outlet meets the kept outlet, when
the relation holds `Inv`. -/
theorem SourceRefines.kept {T : Type} {src : Source S T} {O : Outlet A T} {Inv : A → Prop}
    (h : SourceRefines src O R) (inv : ∀ {s a}, R s a → Inv a) :
    SourceRefines src (O.kept Inv) R where
  next s a r := by
    obtain ⟨o, s', a', e, g, r'⟩ := h.next s a r
    exact ⟨o, s', a', e, ⟨inv r, g⟩, r'⟩
  ready := h.ready
  front := h.front

/-- A translated step that meets a spec's step meets it over the relation
that also holds the invariant, when the step keeps it. -/
theorem StepRefines.inv {In : Type} {sm : SM S In}
    {take : A → U64 → List In → Bool → A → Prop} {room : A → In → Prop} {wake : A → Option U64}
    {Inv : A → Prop} (h : StepRefines sm take room wake Inv R)
    (keep : ∀ {a now xs did a'}, Inv a → take a now xs did a' → Inv a') :
    StepRefines sm take room wake Inv (fun s a => R s a ∧ Inv a) := by
  intro I Bs src O Rs hs now s a i b r inv rs
  obtain ⟨w, s', i', xs, a', b', e, g, rs', t, r', room', wake'⟩ :=
    h src O Rs hs now s a i b r.1 inv rs
  exact ⟨w, s', i', xs, a', b', e, g, rs', t, ⟨r', keep inv t⟩, room', wake'⟩

/-- A translated step that meets a spec's step meets the kept step. -/
theorem StepRefines.kept {In : Type} {sm : SM S In}
    {take : A → U64 → List In → Bool → A → Prop} {room : A → In → Prop} {wake : A → Option U64}
    {Inv : A → Prop} (h : StepRefines sm take room wake Inv R) :
    StepRefines sm (fun a now xs did a' => Inv a ∧ take a now xs did a') room wake Inv R := by
  intro I Bs src O Rs hs now s a i b r inv rs
  obtain ⟨w, s', i', xs, a', b', e, g, rs', t, r', room', wake'⟩ :=
    h src O Rs hs now s a i b r inv rs
  exact ⟨w, s', i', xs, a', b', e, g, rs', ⟨inv, t⟩, r', room', wake'⟩

/-- A translation that refines a spec refines it over the relation that
also holds the spec's invariant. -/
theorem Refines.inv {m : Layer S B U W D} (h : Refines m Sp R) (L : Sp.Laws) :
    Refines m Sp (fun s a => R s a ∧ Sp.Inv a) where
  below := StepRefines.inv h.below L.inv_takeBelow
  above := StepRefines.inv h.above L.inv_takeAbove
  up := h.up.inv L.inv_giveUp
  down := h.down.inv L.inv_giveDown
  roomBelow :=
    ⟨fun s a x r => h.roomBelow.room_for s a x r.1, fun s a r => h.roomBelow.room s a r.1⟩
  roomAbove :=
    ⟨fun s a w r => h.roomAbove.room_for s a w r.1, fun s a r => h.roomAbove.room s a r.1⟩
  holdsUp s a r := h.holdsUp s a r.1
  holdsDown s a r := h.holdsDown s a r.1
  wake s a r := h.wake s a r.1

/-- A translation that refines a spec, over a relation that holds the
spec's invariant, refines the kept spec over the same relation. -/
theorem Refines.kept {m : Layer S B U W D} (h : Refines m Sp R)
    (inv : ∀ {s a}, R s a → Sp.Inv a) : Refines m Sp.kept R where
  below := StepRefines.kept h.below
  above := StepRefines.kept h.above
  up := h.up.kept inv
  down := h.down.kept inv
  roomBelow := h.roomBelow
  roomAbove := h.roomAbove
  holdsUp := h.holdsUp
  holdsDown := h.holdsDown
  wake := h.wake

/-- A machine that starts in a spec starts in the kept spec: the two start
alike. -/
theorem Starts.kept {Cfg : Type} {new : Cfg → Result (Option S)} {Sp : Cfg → Spec A B U W D}
    {Valid : Cfg → Prop} (h : Starts new Sp R Valid) :
    Starts new (fun cfg => (Sp cfg).kept) R Valid :=
  h

/-- A machine that starts in a spec starts in it over the relation that
also holds `I`, when `I` holds at every start. -/
theorem Starts.inv {Cfg : Type} {new : Cfg → Result (Option S)} {Sp : Cfg → Spec A B U W D}
    {Valid : Cfg → Prop} (h : Starts new Sp R Valid) (I : A → Prop)
    (start : ∀ cfg a, (Sp cfg).init a → I a) :
    Starts new Sp (fun s a => R s a ∧ I a) Valid := by
  intro cfg
  obtain ⟨result, e, begun⟩ := h cfg
  refine ⟨result, e, ?_⟩
  cases result with
  | none => exact begun
  | some s =>
    obtain ⟨a, init, r⟩ := begun
    exact ⟨a, init, r, start cfg a init⟩

/-- A translation that refines a spec refines the kept spec, over the
relation that also holds the spec's invariant. -/
theorem Refines.keeps {m : Layer S B U W D} (h : Refines m Sp R) (L : Sp.Laws) :
    Refines m Sp.kept (fun s a => R s a ∧ Sp.Inv a) :=
  (h.inv L).kept (fun r => r.2)

end Translated

/-! ## At a boundary, and on two faces

A kept spec has the room, wake, outputs held, traces, assumptions and
guarantees of the spec, so the fits of a boundary are the spec's as they
stand and its `Free` is the spec's (`Spec.Free.kept`). Two faces of one
machine, kept, are two faces (`Faces.kept`). -/

section Boundary

variable {A₁ A₂ B X X' U W Y Y' D : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}

/-- Two machines that never wait on each other do not when both are kept:
where the pair's invariant holds, a kept outlet fits a taker as it did. -/
theorem Spec.Free.kept (free : Sp₁.Free Sp₂ f g) : Sp₁.kept.Free Sp₂.kept f g := by
  intro a inv h₁ n₁ h₂ n₂
  refine free a inv h₁ (fun c => n₁ ?_) h₂ (fun c => n₂ ?_)
  · exact (Outlet.map_fits _ f _ _).mpr
      ((Sp₁.up.kept_fits inv.1 _).mpr ((Outlet.map_fits _ f _ _).mp c))
  · exact (Outlet.map_fits _ g _ _).mpr
      ((Sp₂.down.kept_fits inv.2.1 _).mpr ((Outlet.map_fits _ g _ _).mp c))

/-- The same with only the lower machine kept. -/
theorem Spec.Free.keptLower (free : Sp₁.Free Sp₂ f g) : Sp₁.kept.Free Sp₂ f g := by
  intro a inv h₁ n₁ h₂ n₂
  refine free a inv h₁ (fun c => n₁ ?_) h₂ n₂
  exact (Outlet.map_fits _ f _ _).mpr
    ((Sp₁.up.kept_fits inv.1 _).mpr ((Outlet.map_fits _ f _ _).mp c))

/-- The same with only the upper machine kept. -/
theorem Spec.Free.keptUpper (free : Sp₁.Free Sp₂ f g) : Sp₁.Free Sp₂.kept f g := by
  intro a inv h₁ n₁ h₂ n₂
  refine free a inv h₁ n₁ h₂ (fun c => n₂ ?_)
  exact (Outlet.map_fits _ g _ _).mpr
    ((Sp₂.down.kept_fits inv.2.1 _).mpr ((Outlet.map_fits _ g _ _).mp c))

end Boundary

/-- Two faces of one machine that keep their laws, each kept, are two faces. -/
theorem Faces.kept {A B X Y Xo Yo D : Type} {Sp : Spec A B X Y D} {So : Spec A B Xo Yo D}
    (h : Faces Sp So) (L : Sp.Laws) (Lo : So.Laws) : Faces Sp.kept So.kept where
  init := h.init
  inv := h.inv
  takeBelow := ⟨fun k => ⟨h.inv.mp k.1, h.takeBelow.mp k.2⟩,
    fun k => ⟨h.inv.mpr k.1, h.takeBelow.mpr k.2⟩⟩
  roomBelow := h.roomBelow
  wake := h.wake
  spent := h.spent
  giveDown := ⟨fun k => ⟨h.inv.mp k.1, h.giveDown.mp k.2⟩,
    fun k => ⟨h.inv.mpr k.1, h.giveDown.mpr k.2⟩⟩
  holdsDown := h.holdsDown
  below := h.below
  down := h.down
  assumesBelow := h.assumesBelow
  guaranteesDown := h.guaranteesDown
  aboveFirst k := h.aboveFirst k.2
  upFirst k := h.upFirst k.2
  aboveSecond k := h.aboveSecond k.2
  upSecond k := h.upSecond k.2
  quietFirst k := (h.quietFirst k.2).kept (h.inv.mp k.1) (h.inv.mp (L.inv_takeAbove k.1 k.2))
  quietSecond k :=
    (h.quietSecond k.2).kept (h.inv.mpr k.1) (h.inv.mpr (Lo.inv_takeAbove k.1 k.2))

/-! ## A step of a spec built from transitions, under an invariant

`Spec.Takes.le` (`Answers.lean`) with an invariant each input and the timer
work keep: the measure is not raised by a step from a state the invariant
holds in. -/

theorem Spec.Takes.le_of_inv {A In Out B K : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop} {now : U64}
    {r : Rank K} {μ : A → K} (I : A → Prop) (P : B → Prop)
    (keep : ∀ {a x a₁}, I a → room a x → T a (input now x) [] a₁ → I a₁)
    (step : ∀ {a x a₁}, I a → room a x → P x → T a (input now x) [] a₁ → r.le (μ a₁) (μ a))
    (rest : ∀ {a did a'}, I a → tick a now did a' → r.le (μ a') (μ a))
    {a a' : A} {xs : List B} {did : Bool} (h : Spec.Takes T input room tick now a xs did a')
    (inv : I a) (all : ∀ x ∈ xs, P x) : r.le (μ a') (μ a) := by
  induction h with
  | done t => exact rest inv t
  | @take a a₁ a' x xs did room one _ ih =>
    exact Rank.le_trans
      (ih (keep inv room one) (fun y hy => all y (List.mem_cons.mpr (Or.inr hy))))
      (step inv room (all x (List.mem_cons.mpr (Or.inl rfl))) one)

#print axioms Spec.kept_laws
#print axioms Spec.kept_progress
#print axioms Spec.Run.kept
#print axioms Refines.inv
#print axioms Refines.kept
#print axioms Refines.keeps
#print axioms Spec.Free.kept
#print axioms Faces.kept
#print axioms Starts.inv
#print axioms Spec.Takes.le_of_inv

end Machines
