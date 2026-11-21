module
public import Machine
@[expose] public section

/-! The specs of the three small machines in `Example.lean` and of the
stack of three layers built from them: `Evens` under a `Slot`, under a
`Clear`, each joined as they are. `Evens` guarantees that every byte it
gives up is even, and `Clear` that every byte it gives either way is. A
`Slot` assumes that every byte it takes, from below or from above, is even.
Spec level only: nothing here reads a translation. -/

open Aeneas.Std

namespace Machines.Example

/-! ## Bytes -/

def even (x : U8) : Prop := (x &&& 1#u8) = 0#u8

instance : DecidablePred even := fun x => inferInstanceAs (Decidable ((x &&& 1#u8) = 0#u8))

/-- What the machine `Clear` does to each byte it takes. -/
def clear (x : U8) : U8 := x &&& 254#u8

theorem clear_even (x : U8) : even (clear x) := by
  unfold even clear
  have bits : ∀ v : BitVec 8, v &&& 254#8 &&& 1#8 = 0#8 := by
    intro v
    rw [BitVec.and_assoc]
    have low : (254#8 &&& 1#8 : BitVec 8) = 0#8 := by decide
    rw [low]
    simp
  have h : (x &&& 254#u8 &&& 1#u8).bv = (0#u8).bv := by
    simp only [UScalar.bv_and]
    exact bits x.bv
  cases hx : (x &&& 254#u8 &&& 1#u8) with
  | mk v =>
    rw [hx] at h
    simp only at h
    subst h
    rfl

/-! ## A holder of one byte each way -/

/-- The spec state of a machine that holds at most one byte going up and
one going down. -/
structure Held where
  trace : Trace U8 U8 U8 U8
  up : Option U8
  down : Option U8

def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- A step from below takes one byte when the upward place is empty, and
puts `keep` of it there. -/
def takeUpAs (keep : U8 → Option U8) (a : Held) (xs : List U8) (did : Bool) (a' : Held) :
    Prop :=
  (xs = [] ∧ did = false ∧ a' = a) ∨
  ∃ x, xs = [x] ∧ did = true ∧ a.up = none ∧
    a' = { a with trace := { a.trace with below := a.trace.below ++ [x] }, up := keep x }

/-- A step from below takes one byte when the upward place is empty, and
keeps it if `keep` says so. -/
def takeUp (keep : U8 → Bool) : Held → List U8 → Bool → Held → Prop :=
  takeUpAs fun x => if keep x then some x else none

/-- A step from above takes one byte when the downward place is empty, and
puts `keep` of it there. -/
def takeDownAs (keep : U8 → U8) (a : Held) (ws : List U8) (did : Bool) (a' : Held) : Prop :=
  (ws = [] ∧ did = false ∧ a' = a) ∨
  ∃ x, ws = [x] ∧ did = true ∧ a.down = none ∧
    a' = { a with trace := { a.trace with above := a.trace.above ++ [x] }, down := some (keep x) }

/-- A step from above takes one byte when the downward place is empty. -/
def takeDown : Held → List U8 → Bool → Held → Prop :=
  takeDownAs id

/-- A pull upward gives the byte in the upward place, if any, and empties it. -/
def upOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.up.isSome then 1 else 0
  give a o a' := o = a.up ∧
    a' = { a with trace := { a.trace with up := a.trace.up ++ a.up.toList }, up := none }
  holds a := a.up ≠ none
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    show (if (none : Option U8).isSome then 1 else 0) < (if a.up.isSome then 1 else 0)
    simp [← e]
  some_holds := by
    rintro a _ x ⟨e, -⟩
    simp [← e]
  none_same := by
    rintro ⟨tr, up, down⟩ _ ⟨e, rfl⟩
    simp only at e
    subst e
    exact ⟨by simp, by simp⟩

/-- A pull downward gives the byte in the downward place, if any, and
empties it. -/
def downOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.down.isSome then 1 else 0
  give a o a' := o = a.down ∧
    a' = { a with trace := { a.trace with down := a.trace.down ++ a.down.toList }, down := none }
  holds a := a.down ≠ none
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    show (if (none : Option U8).isSome then 1 else 0) < (if a.down.isSome then 1 else 0)
    simp [← e]
  some_holds := by
    rintro a _ x ⟨e, -⟩
    simp [← e]
  none_same := by
    rintro ⟨tr, up, down⟩ _ ⟨e, rfl⟩
    simp only at e
    subst e
    exact ⟨by simp, by simp⟩

/-- `Evens`: going up it keeps only even bytes. -/
def evensSpec : Spec Held U8 U8 U8 U8 where
  init a := a = ⟨⟨[], [], [], []⟩, none, none⟩
  Inv a := (∀ x ∈ a.trace.up, even x) ∧ ∀ x, a.up = some x → even x
  takeBelow a _ := takeUp (fun x => decide (even x)) a
  takeAbove a _ := takeDown a
  roomBelow a _ := a.up = none
  roomAbove a _ := a.down = none
  wake _ := none
  spent _ := False
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp tr := ∀ x ∈ tr, even x
  GuaranteesDown _ := True

/-- `Slot`: it keeps every byte, and assumes it only ever takes even ones. -/
def slotSpec : Spec Held U8 U8 U8 U8 where
  init a := a = ⟨⟨[], [], [], []⟩, none, none⟩
  Inv a := (∀ x, a.up = some x → x ∈ a.trace.below) ∧ ∀ x, a.down = some x → x ∈ a.trace.above
  takeBelow a _ := takeUp (fun _ => true) a
  takeAbove a _ := takeDown a
  roomBelow a _ := a.up = none
  roomAbove a _ := a.down = none
  wake _ := none
  spent _ := False
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow tr := ∀ x ∈ tr, even x
  AssumesAbove tr := ∀ x ∈ tr, even x
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- `Clear`: it clears the lowest bit of every byte it takes, from below or
from above, so every byte it gives either way is even. -/
def clearSpec : Spec Held U8 U8 U8 U8 where
  init a := a = ⟨⟨[], [], [], []⟩, none, none⟩
  Inv a := (∀ x ∈ a.trace.up, even x) ∧ (∀ x ∈ a.trace.down, even x) ∧
    (∀ x, a.up = some x → even x) ∧ ∀ x, a.down = some x → even x
  takeBelow a _ := takeUpAs (fun x => some (clear x)) a
  takeAbove a _ := takeDownAs clear a
  roomBelow a _ := a.up = none
  roomAbove a _ := a.down = none
  wake _ := none
  spent _ := False
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp tr := ∀ x ∈ tr, even x
  GuaranteesDown tr := ∀ x ∈ tr, even x

theorem evens_laws : evensSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    rintro a now xs did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [evensSpec]
  takeAbove := by
    rintro a now ws did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [evensSpec]
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init h := by
    subst h
    exact ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨hs, hh⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hs, hh⟩
    · refine ⟨hs, fun y hy => ?_⟩
      by_cases ev : even x
      · simp only [ev, decide_true, ↓reduceIte, Option.some.injEq] at hy
        exact hy ▸ ev
      · simp [ev] at hy
  inv_takeAbove := by
    rintro a now ws did a' ⟨hs, hh⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hs, hh⟩
    · exact ⟨hs, hh⟩
  inv_giveUp := by
    rintro a o a' ⟨hs, hh⟩ ⟨-, rfl⟩
    refine ⟨fun y hy => ?_, fun y hy => (by cases hy)⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hs y hy
    · cases e : a.up with
      | none => simp [e] at hy
      | some z =>
        simp only [e, Option.toList_some, List.mem_singleton] at hy
        exact hy ▸ hh _ e
  inv_giveDown := by
    rintro a o a' ⟨hs, hh⟩ ⟨-, rfl⟩
    exact ⟨hs, hh⟩
  guarantees h := ⟨h.1, trivial⟩

theorem slot_laws : slotSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    rintro a now xs did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [slotSpec]
  takeAbove := by
    rintro a now ws did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [slotSpec]
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init h := by
    subst h
    exact ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨hu, hd⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hu, hd⟩
    · refine ⟨fun y hy => ?_, hd⟩
      simp only [↓reduceIte, Option.some.injEq] at hy
      exact hy ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)
  inv_takeAbove := by
    rintro a now ws did a' ⟨hu, hd⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hu, hd⟩
    · refine ⟨hu, fun y hy => ?_⟩
      simp only [Option.some.injEq, id] at hy
      exact hy ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)
  inv_giveUp := by
    rintro a o a' ⟨hu, hd⟩ ⟨-, rfl⟩
    exact ⟨fun y hy => (by cases hy), hd⟩
  inv_giveDown := by
    rintro a o a' ⟨hu, hd⟩ ⟨-, rfl⟩
    exact ⟨hu, fun y hy => (by cases hy)⟩
  guarantees _ := ⟨trivial, trivial⟩

/-- A byte given from a place whose byte is even keeps a trace of even
bytes. -/
theorem gives_even {tr : List U8} {o : Option U8} (h : ∀ x ∈ tr, even x)
    (ho : ∀ x, o = some x → even x) : ∀ x ∈ tr ++ o.toList, even x := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · cases e : o with
    | none => simp [e] at hy
    | some z =>
      simp only [e, Option.toList_some, List.mem_singleton] at hy
      exact hy ▸ ho _ e

theorem clear_laws : clearSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    rintro a now xs did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [clearSpec]
  takeAbove := by
    rintro a now ws did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [clearSpec]
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init h := by
    subst h
    exact ⟨fun _ m => (by cases m), fun _ m => (by cases m), fun _ m => (by cases m),
      fun _ m => (by cases m)⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨tu, td, hu, hd⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨tu, td, hu, hd⟩
    · refine ⟨tu, td, fun y hy => ?_, hd⟩
      simp only [Option.some.injEq] at hy
      exact hy ▸ clear_even x
  inv_takeAbove := by
    rintro a now ws did a' ⟨tu, td, hu, hd⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨tu, td, hu, hd⟩
    · refine ⟨tu, td, hu, fun y hy => ?_⟩
      simp only [Option.some.injEq] at hy
      exact hy ▸ clear_even x
  inv_giveUp := by
    rintro a o a' ⟨tu, td, hu, hd⟩ ⟨-, rfl⟩
    exact ⟨gives_even tu hu, td, fun y hy => (by cases hy), hd⟩
  inv_giveDown := by
    rintro a o a' ⟨tu, td, hu, hd⟩ ⟨-, rfl⟩
    exact ⟨tu, gives_even td hd, hu, fun y hy => (by cases hy)⟩
  guarantees h := ⟨h.1, h.2.1⟩

/-! ## Both machines are calm

The rank is the upward place, then the downward place. A step from above
only fills the downward place. -/

def occupied (o : Option U8) : Nat := if o.isSome then 1 else 0

theorem lex_same {p : Prop} (x : Nat × Nat) (h : ¬ p) : (Rank.lex natRank natRank).Falls p x x :=
  Rank.Falls.same _ x h

/-- Emptying a place lowers its count if it held a byte. -/
theorem emptied (o : Option U8) : natRank.Falls (o.isSome = true) (occupied none) (occupied o) := by
  cases o with
  | none => exact Rank.Falls.same _ _ (by simp)
  | some x => exact Rank.Falls.of_lt (show (0 : Nat) < 1 by decide)

/-- A spec whose steps and pulls are the holder's is calm. -/
def heldCalm (Sp : Spec Held U8 U8 U8 U8) (keep : U8 → Option U8) (keepDown : U8 → U8)
    (hb : ∀ a now, Sp.takeBelow a now = takeUpAs keep a)
    (ha : ∀ a now, Sp.takeAbove a now = takeDownAs keepDown a)
    (hu : Sp.up = upOut) (hd : Sp.down = downOut) : Calm Sp where
  Kup := Nat
  Krest := Nat
  rup := natRank
  rrest := natRank
  up a := occupied a.up
  rest a := occupied a.down
  takeBelow := by
    intro a now did a' h
    rw [hb] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨x, e, -⟩
    · exact lex_same _ (by simp)
    · cases e
  takeAbove := by
    intro a now did a' h
    rw [ha] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨x, e, -⟩
    · exact lex_same _ (by simp)
    · cases e
  above_up := by
    intro a now ws did a' h
    rw [ha] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩ <;> exact Or.inr rfl
  giveUp := by
    intro a o a' h
    rw [hu] at h
    obtain ⟨rfl, rfl⟩ := h
    have fall := emptied a.up
    exact ⟨Rank.lex_le fall.1 (fun _ => Or.inr rfl), fun s => Rank.lex_lt_of_fst (fall.2 s)⟩
  giveUp_up := by
    intro a x a' h
    rw [hu] at h
    obtain ⟨e, rfl⟩ := h
    exact (emptied a.up).2 (by simp [← e])
  giveDown := by
    intro a o a' h
    rw [hd] at h
    obtain ⟨rfl, rfl⟩ := h
    have fall := emptied a.down
    exact ⟨Rank.lex_le (Or.inr rfl) (fun _ => fall.1),
      fun s => Rank.lex_lt_of_snd rfl (fall.2 s)⟩

def evensCalm : Calm evensSpec :=
  heldCalm evensSpec _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

def slotCalm : Calm slotSpec :=
  heldCalm slotSpec _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

def clearCalm : Calm clearSpec :=
  heldCalm clearSpec _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

/-! ## The machines keep the progress laws

Neither has a timer. A place that is full is an output its neighbor can
pull. -/

/-- A spec whose steps, pulls and room are the holder's keeps the progress
laws. -/
theorem heldProgress (Sp : Spec Held U8 U8 U8 U8) (keep : U8 → Option U8)
    (keepDown : U8 → U8)
    (hb : ∀ a now, Sp.takeBelow a now = takeUpAs keep a)
    (ha : ∀ a now, Sp.takeAbove a now = takeDownAs keepDown a)
    (hu : Sp.up = upOut) (hd : Sp.down = downOut)
    (rb : ∀ a x, Sp.roomBelow a x ↔ a.up = none) (ra : ∀ a x, Sp.roomAbove a x ↔ a.down = none)
    (hw : ∀ a, Sp.wake a = none) (hs : ∀ a, ¬ Sp.spent a) : Sp.Progress where
  quietBelow := by
    intro a now xs a' h
    rw [hb] at h
    rcases h with ⟨rfl, -, rfl⟩ | ⟨x, -, e, -⟩
    · exact ⟨rfl, Spec.Same.refl Sp a'⟩
    · cases e
  quietAbove := by
    intro a now ws a' h
    rw [ha] at h
    rcases h with ⟨rfl, -, rfl⟩ | ⟨x, -, e, -⟩
    · exact ⟨rfl, Spec.Same.refl Sp a'⟩
    · cases e
  worksBelow := by
    intro a now xs did a' _ due _
    rw [hw] at due
    exact False.elim due
  worksAbove := by
    intro a now ws did a' _ due _
    rw [hw] at due
    exact False.elim due
  idleBelow := by
    intro a now a' _ h
    rw [hb] at h
    rcases h with ⟨-, e, -⟩ | ⟨x, e, -⟩ <;> cases e
  idleAbove := by
    intro a now a' _ h
    rw [ha] at h
    rcases h with ⟨-, e, -⟩ | ⟨x, e, -⟩ <;> cases e
  blocked := by
    intro a _ full
    rcases full with ⟨x, full⟩ | ⟨x, full⟩
    · exact Or.inl (by rw [hu]; exact fun e => full ((rb a x).mpr e))
    · exact Or.inr (Or.inl (by rw [hd]; exact fun e => full ((ra a x).mpr e)))
  live _ := hs _

theorem evens_progress : evensSpec.Progress :=
  heldProgress evensSpec _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ h => h)

theorem slot_progress : slotSpec.Progress :=
  heldProgress slotSpec _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ h => h)

theorem clear_progress : clearSpec.Progress :=
  heldProgress clearSpec _ _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ h => h)

/-- A `Slot` on top never leaves the pair waiting on itself: when it has no
room below, its upward place is full, and that is an output of the pair. -/
theorem slot_free {A X : Type} (Sp : Spec A U8 X U8 U8) (f : X → U8) (g : U8 → U8) :
    Sp.Free slotSpec f g := by
  intro a _ hb full _ _
  obtain ⟨_, _, -, r⟩ := Outlet.not_fits (O := Sp.up.map f) hb full
  exact Or.inl r

/-- A `Clear` on top never leaves the pair waiting on itself, for the same
reason. -/
theorem clear_free {A X : Type} (Sp : Spec A U8 X U8 U8) (f : X → U8) (g : U8 → U8) :
    Sp.Free clearSpec f g := by
  intro a _ hb full _ _
  obtain ⟨_, _, -, r⟩ := Outlet.not_fits (O := Sp.up.map f) hb full
  exact Or.inl r

/-! ## The stack of three layers -/

/-- `Evens` under a `Slot`, joined as they are. -/
noncomputable def twoSpec : Spec (Held × Held) U8 U8 U8 U8 :=
  Spec.stack (evensCalm.joint id id slotCalm)

noncomputable def twoCalm : Calm twoSpec := evensCalm.stack id id slotCalm

/-- That pair under a `Clear`, joined as they are. -/
noncomputable def threeSpec : Spec ((Held × Held) × Held) U8 U8 U8 U8 :=
  Spec.stack (twoCalm.joint id id clearCalm)

/-- The lower join fits: `Evens` gives only even bytes up, which is what the
`Slot` above it assumes. -/
theorem two_laws : twoSpec.Laws :=
  Spec.stack_laws evens_laws slot_laws (fun tr h x hx => h x (by simpa using hx))
    (fun _ _ => trivial) _

/-- The upper join fits: `Clear` assumes nothing, and every byte it gives
down is even, which is what the middle `Slot` assumes. -/
theorem three_laws : threeSpec.Laws :=
  Spec.stack_laws two_laws clear_laws (fun _ _ => trivial)
    (fun tr h x hx => h x (by simpa using hx)) _

theorem two_progress : twoSpec.Progress :=
  Spec.stack_progress evens_progress slot_progress _ (slot_free evensSpec id id)

theorem three_progress : threeSpec.Progress :=
  Spec.stack_progress two_progress clear_progress _ (clear_free twoSpec id id)

/-- In every state the stack's spec reaches, each byte the middle layer
holds, going either way, and the byte the top layer holds going up, is even. -/
theorem three_holds_evens {a : (Held × Held) × Held} (h : threeSpec.Inv a) :
    (∀ x, a.1.2.up = some x → even x) ∧ (∀ x, a.1.2.down = some x → even x) ∧
    (∀ x, a.2.up = some x → even x) := by
  obtain ⟨⟨-, mid, -, -, midBelow, -⟩, top, -, -, -, midAbove⟩ := h
  exact ⟨fun x hx => midBelow x (mid.1 x hx), fun x hx => midAbove x (mid.2 x hx),
    fun x hx => top.2.2.1 x hx⟩

/-! Construction has a finite witness too. Its configuration selects
filtering; its entire stored state consists of two optional bytes. Traces
remain in the spec state and do not have to be stored by the witness. -/

def holderNew (_ : Bool) : Result (Option (Option U8 × Option U8)) :=
  .ok (some (none, none))

def holderSpec (filter : Bool) : Spec Held U8 U8 U8 U8 :=
  if filter then evensSpec else slotSpec

def holderR (s : Option U8 × Option U8) (a : Held) : Prop :=
  s.1 = a.up ∧ s.2 = a.down

theorem holder_starts : Starts holderNew holderSpec holderR (fun _ => True) := by
  intro filter
  refine ⟨some (none, none), rfl, ⟨⟨⟨[], [], [], []⟩, none, none⟩, ?_, rfl, rfl⟩⟩
  cases filter <;> rfl

/-- The finite holder accepts an actual byte and gives it upward. The
configuration is valid and its initial relation is inhabited. -/
theorem holder_delivers :
    ∃ s a a' a'', holderNew false = .ok (some s) ∧
      (holderSpec false).init a ∧ holderR s a ∧
      (holderSpec false).takeBelow a 0#u64 [2#u8] true a' ∧
      (holderSpec false).up.give a' (some 2#u8) a'' ∧
      a''.trace.up = [2#u8] := by
  let a : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let a' : Held := ⟨⟨[2#u8], [], [], []⟩, some 2#u8, none⟩
  let a'' : Held := ⟨⟨[2#u8], [2#u8], [], []⟩, none, none⟩
  exact ⟨(none, none), a, a', a'', rfl, rfl, ⟨rfl, rfl⟩,
    Or.inr ⟨2#u8, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

theorem holder_rejects_empty_relation :
    ¬ Starts holderNew holderSpec (fun _ _ => False) (fun _ => True) := by
  intro h
  obtain ⟨s, a, -, -, related⟩ := h.related (cfg := false) trivial
  exact related

#print axioms holder_starts
#print axioms holder_delivers
#print axioms holder_rejects_empty_relation

theorem holder_over_laws : (slotSpec.over clear clear clear clear).Laws :=
  Spec.over_laws slot_laws clear clear clear clear

theorem holder_over_starts :
    Starts holderNew (fun filter => (holderSpec filter).over clear clear clear clear)
      (fun s a => s.1.map clear = a.1.up ∧ s.2.map clear = a.1.down)
      (fun _ => True) := by
  intro filter
  refine ⟨some (none, none), rfl,
    (⟨⟨[], [], [], []⟩, none, none⟩, ⟨[], [], [], []⟩), ⟨?_, rfl⟩, rfl, rfl⟩
  cases filter <;> rfl

/-- Conversion can identify two bytes while keeping their actual boundary
histories distinct. The finite holder gives the same byte it took. -/
theorem holder_over_delivers :
    clear 2#u8 = clear 3#u8 ∧
    ∃ a a' a'',
      (slotSpec.over clear clear clear clear).init a ∧
      (slotSpec.over clear clear clear clear).takeBelow a 0#u64 [3#u8] true a' ∧
      (slotSpec.over clear clear clear clear).up.give a' (some 3#u8) a'' ∧
      a''.2.up = [3#u8] ∧ a''.1.trace.up = [2#u8] := by
  have converts : clear 3#u8 = 2#u8 := by decide
  refine ⟨by decide, ?_⟩
  let a : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let a' : Held := ⟨⟨[2#u8], [], [], []⟩, some 2#u8, none⟩
  let a'' : Held := ⟨⟨[2#u8], [2#u8], [], []⟩, none, none⟩
  refine ⟨(a, ⟨[], [], [], []⟩), (a', ⟨[3#u8], [], [], []⟩),
    (a'', ⟨[3#u8], [3#u8], [], []⟩), ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
  · exact ⟨Or.inr ⟨2#u8, by simp [converts], rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨by simp [converts, a'], rfl⟩, rfl⟩

#print axioms holder_over_laws
#print axioms holder_over_starts
#print axioms holder_over_delivers

/-! A finite transition witness with real timer work. At tick one a byte
held upward is returned downward, when that output place is free. -/

def echoPending (a : Held) (now : U64) : Prop :=
  a.up ≠ none ∧ a.down = none ∧ 1#u64 ≤ now

instance (a : Held) (now : U64) : Decidable (echoPending a now) :=
  inferInstanceAs (Decidable (a.up ≠ none ∧ a.down = none ∧ 1#u64 ≤ now))

def echoTick (a : Held) (now : U64) (did : Bool) (a' : Held) : Prop :=
  if echoPending a now then did = true ∧ a' = { a with up := none, down := a.up }
  else did = false ∧ a' = a

def echoTransition (a : Held) (input : Sum U8 U8) (out : List U8) (a' : Held) : Prop :=
  out = [] ∧ match input with
    | .inl x => a' = { a with trace := { a.trace with below := a.trace.below ++ [x] }, up := some x }
    | .inr x => a' = { a with trace := { a.trace with above := a.trace.above ++ [x] }, down := some x }

def echoSpec : Spec Held U8 U8 U8 U8 :=
  Spec.ofTransitions echoTransition (fun _ => Sum.inl) (fun _ => Sum.inr) echoTick
    (fun a => a = ⟨⟨[], [], [], []⟩, none, none⟩) (fun _ => True)
    (fun a _ => a.up = none) (fun a _ => a.down = none)
    (fun a => if a.up.isSome && a.down.isNone then some 1#u64 else none)
    (fun _ => False) upOut downOut Held.trace
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)

theorem echo_tick_trace {a a' : Held} {now : U64} {did : Bool} (h : echoTick a now did a') :
    a'.trace = a.trace := by
  unfold echoTick at h
  split at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

theorem echo_quiet {a a' : Held} {now : U64} (h : echoTick a now false a') : a = a' := by
  unfold echoTick at h
  split at h
  · cases h.1
  · exact h.2.symm

theorem echo_laws : echoSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    intro a now xs did a' h
    induction h with
    | done h => simpa [echoSpec, Spec.ofTransitions] using echo_tick_trace h
    | @take a a₁ a' x xs did room step rest ih =>
      obtain ⟨_, rfl⟩ := step
      simpa [echoSpec, Spec.ofTransitions, List.append_assoc] using ih
  takeAbove := by
    intro a now xs did a' h
    induction h with
    | done h => simpa [echoSpec, Spec.ofTransitions] using echo_tick_trace h
    | @take a a₁ a' x xs did room step rest ih =>
      obtain ⟨_, rfl⟩ := step
      simpa [echoSpec, Spec.ofTransitions, List.append_assoc] using ih
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

/-- The echo's wake has come exactly when its timer work is enabled. -/
theorem echo_due {a : Held} {now : U64} : Due (echoSpec.wake a) now ↔ echoPending a now := by
  show Due (if a.up.isSome && a.down.isNone then some 1#u64 else none) now ↔ _
  cases hu : a.up <;> cases hd : a.down <;> simp [Due, echoPending, hu, hd]

/-- The echo's tick does something only when its wake has come. -/
theorem echo_works {a a' : Held} {now : U64} (h : echoTick a now true a') :
    Due (echoSpec.wake a) now := by
  unfold echoTick at h
  split at h
  · exact echo_due.mpr ‹_›
  · cases h.1

theorem echo_progress : echoSpec.Progress where
  quietBelow h := by
    obtain ⟨nil, tick⟩ := Spec.Takes.quiet h
    rw [echo_quiet tick]
    exact ⟨nil, Spec.Same.refl _ _⟩
  quietAbove h := by
    obtain ⟨nil, tick⟩ := Spec.Takes.quiet h
    rw [echo_quiet tick]
    exact ⟨nil, Spec.Same.refl _ _⟩
  worksBelow := by
    intro a now xs did a' _ due h
    cases h with
    | take => rfl
    | done tick =>
      have pending := echo_due.mp due
      simp only [echoTick, pending, ↓reduceIte] at tick
      exact tick.1
  worksAbove := by
    intro a now xs did a' _ due h
    cases h with
    | take => rfl
    | done tick =>
      have pending := echo_due.mp due
      simp only [echoTick, pending, ↓reduceIte] at tick
      exact tick.1
  idleBelow _ h := echo_works (Spec.Takes.idle h)
  idleAbove _ h := echo_works (Spec.Takes.idle h)
  blocked := by
    intro a _ full
    rcases full with ⟨_, up⟩ | ⟨_, down⟩
    · exact Or.inl up
    · exact Or.inr (Or.inl down)
  live _ h := h

theorem echo_starts : Starts holderNew (fun _ => echoSpec) holderR (fun _ => True) := by
  intro cfg
  exact ⟨some (none, none), rfl, ⟨⟨⟨[], [], [], []⟩, none, none⟩, rfl, rfl, rfl⟩⟩

/-- All laws hold together, with two optional bytes of implementation state. -/
theorem echo_satisfiable : echoSpec.Laws ∧ echoSpec.Progress ∧
    Starts holderNew (fun _ => echoSpec) holderR (fun _ => True) :=
  ⟨echo_laws, echo_progress, echo_starts⟩

/-- A real input arms the wake, then an input-free step does the work and
the neighbor pulls the returned byte. -/
theorem echo_delivers :
    ∃ a b c d, echoSpec.init a ∧
      echoSpec.takeBelow a 0#u64 [4#u8] true b ∧ echoSpec.wake b = some 1#u64 ∧
      Due (echoSpec.wake b) 1#u64 ∧ echoSpec.takeBelow b 1#u64 [] true c ∧
      echoSpec.down.give c (some 4#u8) d ∧ d.down = none := by
  let a : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let b : Held := ⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩
  let c : Held := ⟨b.trace, none, some 4#u8⟩
  refine ⟨a, b, c, _, rfl, .take (did := false) rfl ⟨rfl, rfl⟩ (.done ?_), rfl, ?_, .done ?_, ⟨rfl, rfl⟩, rfl⟩
  · simp [echoTick, echoPending, a, b]
  · exact echo_due.mpr (by decide)
  · simp [echoTick, echoPending, b, c]

/-- A full output place prevents taking even an otherwise valid input. -/
theorem echo_refuses_without_room :
    ∀ a a' now xs did, a.up ≠ none →
      echoSpec.takeBelow a now xs did a' → xs = [] := by
  intro a a' now xs did full h
  cases h with
  | done => rfl
  | take room => exact False.elim (full room)

#print axioms echo_satisfiable
#print axioms echo_delivers
#print axioms echo_refuses_without_room

theorem echo_over_satisfiable :
    (echoSpec.over id id id id).Laws ∧ (echoSpec.over id id id id).Progress ∧
      Starts holderNew (fun _ => echoSpec.over id id id id)
        (fun s a => holderR s a.1) (fun _ => True) := by
  refine ⟨Spec.over_laws echo_laws id id id id,
    Spec.over_progress echo_progress id id id id, ?_⟩
  intro cfg
  exact ⟨some (none, none), rfl,
    (⟨⟨[], [], [], []⟩, none, none⟩, ⟨[], [], [], []⟩), ⟨rfl, rfl⟩, rfl, rfl⟩

theorem echo_over_delivers :
    ∃ a b c d, (echoSpec.over id id id id).init a ∧
      (echoSpec.over id id id id).takeBelow a 0#u64 [4#u8] true b ∧
      (echoSpec.over id id id id).wake b = some 1#u64 ∧
      Due ((echoSpec.over id id id id).wake b) 1#u64 ∧
      (echoSpec.over id id id id).takeBelow b 1#u64 [] true c ∧
      (echoSpec.over id id id id).down.give c (some 4#u8) d ∧ d.2.down = [4#u8] := by
  obtain ⟨a, b, c, d, init, take, wake, pending, work, give, _⟩ := echo_delivers
  exact ⟨(a, ⟨[], [], [], []⟩), (b, ⟨[4#u8], [], [], []⟩),
    (c, ⟨[4#u8], [], [], []⟩), (d, ⟨[4#u8], [], [], [4#u8]⟩),
    ⟨init, rfl⟩, ⟨by simpa using take, rfl⟩, wake, pending, ⟨work, rfl⟩,
    ⟨give, rfl⟩, rfl⟩

#print axioms echo_over_satisfiable
#print axioms echo_over_delivers

/-! The state that showed the old relation of a stack's step was wrong.
The lower machine holds a byte and the upper has room for it. The old
relation let a step from this state take no round at all, so a spec could
say the stack stood still while the byte waited. Now a step ends only at
rest, and the stack's wake says the byte is waiting. -/

/-- `Evens` holds the byte four and the `Slot` above it is empty. -/
def waiting : Held × Held :=
  (⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩, ⟨⟨[], [], [], []⟩, none, none⟩)

/-- After the byte has crossed. -/
def crossed : Held × Held :=
  (⟨⟨[4#u8], [4#u8], [], []⟩, none, none⟩, ⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩)

theorem waiting_inv : twoSpec.Inv waiting := by
  have four : even 4#u8 := by decide
  simpa [twoSpec, Spec.stack, Spec.stackInv, evensSpec, slotSpec, waiting] using four

theorem waiting_crosses : evensSpec.crossing slotSpec id id waiting :=
  Or.inl ⟨by simp [Outlet.map, evensSpec, upOut, waiting], fun _ _ _ => rfl⟩

/-- The waiting byte is work for any moment: the stack's wake is the first
moment there is. -/
theorem waiting_wake : twoSpec.wake waiting = some 0#u64 := by
  show evensSpec.stackWake slotSpec id id waiting = _
  simp [Spec.stackWake, waiting_crosses]

/-- No step from the waiting state says it did nothing, at any moment and
whatever it took. This is the law the old relation could not meet. -/
theorem waiting_rejects_idle_step (now : U64) (xs : List U8) (a' : Held × Held) :
    ¬ twoSpec.takeBelow waiting now xs false a' := by
  intro h
  have did := two_progress.worksBelow waiting_inv (by rw [waiting_wake]; exact due_zero now) h
  cases did

/-- A step from the waiting state on no input moves the byte across, says
it did something, and ends at rest. -/
theorem waiting_step_crosses : twoSpec.takeBelow waiting 0#u64 [] true crossed := by
  refine ⟨waiting.1, false, true, Or.inl ⟨rfl, rfl, rfl⟩, ?_, rfl⟩
  refine Talk.Passes.across (ts := [4#u8]) (f := crossed.1) (g := crossed.2) (e := false)
    (Or.inr ⟨by simp [Spec.talkUp, Outlet.map, evensSpec, upOut, waiting],
      fun _ _ _ => rfl⟩)
    (Gives.some ⟨some 4#u8, ⟨rfl, rfl⟩, rfl⟩ (Gives.nil _))
    (Or.inr ⟨4#u8, rfl, rfl, rfl, rfl⟩) ?_
  refine Talk.Passes.rest ?_ ?_
  · rintro (due | ⟨holds, -⟩)
    · exact due
    · exact holds rfl
  · rintro (due | ⟨holds, -⟩)
    · exact due
    · exact holds rfl

#print axioms two_progress
#print axioms three_progress
#print axioms waiting_wake
#print axioms waiting_rejects_idle_step
#print axioms waiting_step_crosses

/-! Two specs the progress laws reject. Each meets every law the progress
contract had before it named `idle` and `live`, so each shows what those two
laws add. -/

/-- An outlet that never holds an item. -/
def emptyOut (A : Type) : Outlet A Unit where
  K := Nat
  rank := natRank
  measure _ := 0
  give a o a' := o = none ∧ a' = a
  holds _ := False
  some_lt := by rintro _ _ _ ⟨e, -⟩; cases e
  some_holds := by rintro _ _ _ ⟨e, -⟩; cases e
  none_same := by rintro _ _ ⟨-, rfl⟩; exact ⟨id, rfl⟩

/-- An outlet that gives one item when its flag is set, and clears it. -/
def flagOut : Outlet (Bool × Bool) Unit where
  K := Nat
  rank := natRank
  measure a := if a.2 then 1 else 0
  give a o a' := (a.2 = true ∧ o = some () ∧ a' = (a.1, false)) ∨
    (a.2 = false ∧ o = none ∧ a' = a)
  holds a := a.2 = true
  some_lt := by
    rintro a _ x (⟨h, -, rfl⟩ | ⟨-, e, -⟩)
    · show (if false = true then 1 else 0) < (if a.2 = true then 1 else 0)
      simp [h]
    · cases e
  some_holds := by
    rintro a _ x (⟨h, -, -⟩ | ⟨-, e, -⟩)
    · exact h
    · cases e
  none_same := by
    rintro a _ (⟨-, e, -⟩ | ⟨h, -, rfl⟩)
    · cases e
    · exact ⟨by simp [h], rfl⟩

/-- A hidden wake. The state is whether a one-shot action is armed, and
whether its output is queued. It always has room and its wake is never. Its
first step, on no input, fires the action: it queues an output and says it
did something. A stack steps a machine whose wake has not come only when a
neighbor offers it an item, so through an idle neighbor the action would
never fire. -/
def oneShotStep (a : Bool × Bool) (did : Bool) (a' : Bool × Bool) : Prop :=
  (a.1 = true ∧ did = true ∧ a' = (false, true)) ∨ (a.1 = false ∧ did = false ∧ a' = a)

def oneShotSpec : Spec (Bool × Bool) Unit Unit Unit Unit where
  init a := a = (true, false)
  Inv _ := True
  takeBelow a _ xs did a' := xs = [] ∧ oneShotStep a did a'
  takeAbove a _ ws did a' := ws = [] ∧ oneShotStep a did a'
  roomBelow _ _ := True
  roomAbove _ _ := True
  wake _ := none
  spent _ := False
  up := flagOut
  down := emptyOut _
  trace _ := ⟨[], [], [], []⟩
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- It meets the laws the contract had before `idle`: a step that says it
did nothing took nothing and changed nothing, its wake never comes, it
always has room, and it starts unspent. -/
theorem oneShot_meets_the_rest :
    (∀ {a now xs a'}, oneShotSpec.takeBelow a now xs false a' →
      xs = [] ∧ oneShotSpec.Same a a') ∧
    (∀ {a now ws a'}, oneShotSpec.takeAbove a now ws false a' →
      ws = [] ∧ oneShotSpec.Same a a') ∧
    (∀ {a now}, ¬ Due (oneShotSpec.wake a) now) ∧
    (∀ a x w, oneShotSpec.roomBelow a x ∧ oneShotSpec.roomAbove a w) ∧
    (∀ {a}, oneShotSpec.init a → ¬ oneShotSpec.spent a) := by
  refine ⟨?_, ?_, fun h => h, fun _ _ _ => ⟨trivial, trivial⟩, fun _ h => h⟩ <;>
  · rintro a now xs a' ⟨rfl, ⟨-, e, -⟩ | ⟨-, -, rfl⟩⟩
    · cases e
    · exact ⟨rfl, Spec.Same.refl _ _⟩

/-- Fresh, its step on no input fires the action with its wake not come. -/
theorem oneShot_hides_work :
    oneShotSpec.takeBelow (true, false) 0#u64 [] true (false, true) ∧
      ¬ Due (oneShotSpec.wake (true, false)) 0#u64 :=
  ⟨⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩, fun h => h⟩

/-- The progress laws reject it. -/
theorem oneShot_fails : ¬ oneShotSpec.Progress := fun P =>
  oneShot_hides_work.2 (P.idleBelow trivial oneShot_hides_work.1)

/-- A machine blocked from its start. It has no room either way, holds no
output, has no wake, and only ever idles. It says it is spent from its
first state, which was the one cause of no room the old contract could not
check. -/
def stuckSpec : Spec Unit Unit Unit Unit Unit where
  init _ := True
  Inv _ := True
  takeBelow _ _ xs did _ := xs = [] ∧ did = false
  takeAbove _ _ ws did _ := ws = [] ∧ did = false
  roomBelow _ _ := False
  roomAbove _ _ := False
  wake _ := none
  spent _ := True
  up := emptyOut _
  down := emptyOut _
  trace _ := ⟨[], [], [], []⟩
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- It meets the laws the contract had before `live`: every step is idle,
takes nothing and changes nothing, its wake never comes, and having no room
is explained by being spent. -/
theorem stuck_meets_the_rest :
    (∀ {a now xs did a'}, stuckSpec.takeBelow a now xs did a' →
      xs = [] ∧ did = false ∧ stuckSpec.Same a a') ∧
    (∀ {a now ws did a'}, stuckSpec.takeAbove a now ws did a' →
      ws = [] ∧ did = false ∧ stuckSpec.Same a a') ∧
    (∀ {a now}, ¬ Due (stuckSpec.wake a) now) ∧
    (∀ {a}, stuckSpec.Inv a →
      ((∃ x, ¬ stuckSpec.roomBelow a x) ∨ (∃ w, ¬ stuckSpec.roomAbove a w)) →
      stuckSpec.up.holds a ∨ stuckSpec.down.holds a ∨ stuckSpec.wake a ≠ none ∨
        stuckSpec.spent a) ∧
    (∃ a, stuckSpec.init a) := by
  refine ⟨?_, ?_, fun h => h, fun _ _ => Or.inr (Or.inr (Or.inr trivial)), ⟨(), trivial⟩⟩ <;>
  · rintro ⟨⟩ now xs did ⟨⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, Spec.Same.refl _ _⟩

/-- The progress laws reject it: a machine starts unspent. -/
theorem stuck_fails : ¬ stuckSpec.Progress := fun P => P.live (a := ()) trivial trivial

#print axioms oneShot_meets_the_rest
#print axioms oneShot_hides_work
#print axioms oneShot_fails
#print axioms stuck_meets_the_rest
#print axioms stuck_fails

end Machines.Example
