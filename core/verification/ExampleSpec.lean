module
public import Machine
@[expose] public section

/-! The specs of the two small machines in `Example.lean` and of the stack
of three layers built from them: `Evens` under a `Slot`, joined as they are,
under another `Slot`, joined by clearing the lowest bit. `Evens` guarantees
that every byte it gives up is even. A `Slot` assumes that every byte it
takes, from below or from above, is even. Spec level only: nothing here reads
a translation. -/

open Aeneas.Std

namespace Machines.Example

/-! ## Bytes -/

def even (x : U8) : Prop := (x &&& 1#u8) = 0#u8

instance : DecidablePred even := fun x => inferInstanceAs (Decidable ((x &&& 1#u8) = 0#u8))

/-- What the adapter `Clear` does to a byte. -/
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
keeps it if `keep` says so. -/
def takeUp (keep : U8 → Bool) (a : Held) (xs : List U8) (did : Bool) (a' : Held) : Prop :=
  (xs = [] ∧ did = false ∧ a' = a) ∨
  ∃ x, xs = [x] ∧ did = true ∧ a.up = none ∧
    a' = { a with trace := { a.trace with below := a.trace.below ++ [x] }
                  up := if keep x then some x else none }

/-- A step from above takes one byte when the downward place is empty. -/
def takeDown (a : Held) (ws : List U8) (did : Bool) (a' : Held) : Prop :=
  (ws = [] ∧ did = false ∧ a' = a) ∨
  ∃ x, ws = [x] ∧ did = true ∧ a.down = none ∧
    a' = { a with trace := { a.trace with above := a.trace.above ++ [x] }, down := some x }

/-- A pull upward gives the byte in the upward place, if any, and empties it. -/
def upOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.up.isSome then 1 else 0
  give a o a' := o = a.up ∧
    a' = { a with trace := { a.trace with up := a.trace.up ++ a.up.toList }, up := none }
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    show (if (none : Option U8).isSome then 1 else 0) < (if a.up.isSome then 1 else 0)
    simp [← e]
  none_le := by
    rintro a _ ⟨e, rfl⟩
    show natRank.le (if (none : Option U8).isSome then 1 else 0) (if a.up.isSome then 1 else 0)
    rw [← e]
    exact Or.inr rfl

/-- A pull downward gives the byte in the downward place, if any, and
empties it. -/
def downOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.down.isSome then 1 else 0
  give a o a' := o = a.down ∧
    a' = { a with trace := { a.trace with down := a.trace.down ++ a.down.toList }, down := none }
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    show (if (none : Option U8).isSome then 1 else 0) < (if a.down.isSome then 1 else 0)
    simp [← e]
  none_le := by
    rintro a _ ⟨e, rfl⟩
    show natRank.le (if (none : Option U8).isSome then 1 else 0) (if a.down.isSome then 1 else 0)
    rw [← e]
    exact Or.inr rfl

/-- `Evens`: going up it keeps only even bytes. -/
def evensSpec : Spec Held U8 U8 U8 U8 where
  init a := a = ⟨⟨[], [], [], []⟩, none, none⟩
  Inv a := (∀ x ∈ a.trace.up, even x) ∧ ∀ x, a.up = some x → even x
  takeBelow a _ := takeUp (fun x => decide (even x)) a
  takeAbove a _ := takeDown a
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
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow tr := ∀ x ∈ tr, even x
  AssumesAbove tr := ∀ x ∈ tr, even x
  GuaranteesUp _ := True
  GuaranteesDown _ := True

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
      simp only [Option.some.injEq] at hy
      exact hy ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)
  inv_giveUp := by
    rintro a o a' ⟨hu, hd⟩ ⟨-, rfl⟩
    exact ⟨fun y hy => (by cases hy), hd⟩
  inv_giveDown := by
    rintro a o a' ⟨hu, hd⟩ ⟨-, rfl⟩
    exact ⟨hu, fun y hy => (by cases hy)⟩
  guarantees _ := ⟨trivial, trivial⟩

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
def heldCalm (Sp : Spec Held U8 U8 U8 U8) (keep : U8 → Bool)
    (hb : ∀ a now, Sp.takeBelow a now = takeUp keep a)
    (ha : ∀ a now, Sp.takeAbove a now = takeDown a)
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
  heldCalm evensSpec _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

def slotCalm : Calm slotSpec :=
  heldCalm slotSpec _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

/-! ## The stack of three layers -/

/-- `Evens` under a `Slot`, joined as they are. -/
def twoSpec : Spec (Held × Held) U8 U8 U8 U8 :=
  Spec.stack (evensCalm.joint id id slotCalm)

def twoCalm : Calm twoSpec := evensCalm.stack id id slotCalm

/-- That pair under another `Slot`, joined by `clear` both ways. -/
def threeSpec : Spec ((Held × Held) × Held) U8 U8 U8 U8 :=
  Spec.stack (twoCalm.joint clear clear slotCalm)

/-- The lower join fits: `Evens` gives only even bytes up, which is what the
`Slot` above it assumes. -/
theorem two_laws : twoSpec.Laws :=
  Spec.stack_laws evens_laws slot_laws (fun tr h x hx => h x (by simpa using hx))
    (fun _ _ => trivial) _

/-- The upper join fits: whatever crosses it has passed through `clear`. -/
theorem three_laws : threeSpec.Laws :=
  Spec.stack_laws two_laws slot_laws
    (fun tr _ x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact clear_even y)
    (fun tr _ x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact clear_even y) _

/-- In every state the stack's spec reaches, each byte the middle layer
holds, going either way, and the byte the top layer holds going up, is even. -/
theorem three_holds_evens {a : (Held × Held) × Held} (h : threeSpec.Inv a) :
    (∀ x, a.1.2.up = some x → even x) ∧ (∀ x, a.1.2.down = some x → even x) ∧
    (∀ x, a.2.up = some x → even x) := by
  obtain ⟨⟨-, mid, -, -, midBelow, -⟩, top, -, -, topBelow, midAbove⟩ := h
  exact ⟨fun x hx => midBelow x (mid.1 x hx), fun x hx => midAbove x (mid.2 x hx),
    fun x hx => topBelow x (top.1 x hx)⟩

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

end Machines.Example
