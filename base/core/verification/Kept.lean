module
public import Machine
@[expose] public section

/-! A spec whose steps carry its invariant.

A machine's rank facts often hold only where its invariant does: UDP's
count of unread deliveries does not rise on a bind only because an unbound
endpoint has no inbox.

`Spec.kept` is the same spec with the invariant as a condition of every step
and pull. Its runs from a start are the spec's own, since a run keeps the
invariant. It keeps `Laws` and `Progress` (`Spec.kept_laws`,
`Spec.kept_progress`). -/

open Aeneas Aeneas.Std Result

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

/-! ## Specs built from transitions

A spec built with `Spec.ofTransitions` steps by taking its inputs one at a
time and then doing its timer work. A measure that no single input raises,
and that the timer work does not raise, is not raised by the step. -/

/-- A step on no input is the timer work alone. -/
theorem Spec.Takes.ticks {A In Out B : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop} {now : U64}
    {a a' : A} {did : Bool} (h : Spec.Takes T input room tick now a [] did a') :
    tick a now did a' := by
  cases h with
  | done t => exact t

theorem Spec.Takes.le {A In Out B K : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop} {now : U64}
    {r : Rank K} {μ : A → K} (P : B → Prop)
    (step : ∀ {a x a₁}, room a x → P x → T a (input now x) [] a₁ → r.le (μ a₁) (μ a))
    (rest : ∀ {a did a'}, tick a now did a' → r.le (μ a') (μ a))
    {a a' : A} {xs : List B} {did : Bool} (h : Spec.Takes T input room tick now a xs did a')
    (all : ∀ x ∈ xs, P x) : r.le (μ a') (μ a) := by
  induction h with
  | done t => exact rest t
  | @take a a₁ a' x xs did room one _ ih =>
    exact Rank.le_trans (ih (fun y hy => all y (List.mem_cons.mpr (Or.inr hy))))
      (step room (all x (List.mem_cons.mpr (Or.inl rfl))) one)

/-! ## A step of a spec built from transitions, under an invariant

`Spec.Takes.le` with an invariant each input and the timer work keep: the measure is not raised by a step from a state the invariant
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
#print axioms Spec.Takes.le
#print axioms Spec.Takes.le_of_inv

end Machines
