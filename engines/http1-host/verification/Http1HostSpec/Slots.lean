import Machine

/-! Ranks for a table of `n` slots, each empty or holding a value ranked by
`r`. An empty slot is below every full one, and two tables of one length are
ordered lexicographically, so lowering one slot (or emptying it) lowers the
table. This is what an outlet of the HTTP/1 host lowers when it pulls from
one connection's row. -/

namespace Http1HostSpec

open Machines

variable {K : Type}

/-- Counts, by `<`. -/
def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- An empty slot is below a full one; full slots compare by `r`. -/
def optLt (r : Rank K) : Option K → Option K → Prop
  | none, some _ => True
  | some x, some y => r.lt x y
  | _, _ => False

theorem optLt_acc (r : Rank K) : ∀ x : Option K, Acc (optLt r) x
  | none => ⟨_, fun y h => by cases y <;> simp [optLt] at h⟩
  | some x => by
    induction (r.wf.apply x) with
    | intro x _ ih =>
      refine ⟨_, fun y h => ?_⟩
      cases y with
      | none => exact ⟨_, fun z h' => by cases z <;> simp [optLt] at h'⟩
      | some y => exact ih y h

/-- The order on slots, as a rank. -/
def optRank (r : Rank K) : Rank (Option K) where
  lt := optLt r
  wf := ⟨optLt_acc r⟩
  trans := by
    intro x y z h₁ h₂
    cases x <;> cases y <;> cases z <;> simp [optLt] at h₁ h₂ ⊢
    exact r.trans h₁ h₂

/-- Two tables of one length, lexicographically. -/
def slotsLt (r : Rank K) : List (Option K) → List (Option K) → Prop
  | x :: xs, y :: ys => (optLt r x y ∧ xs.length = ys.length) ∨ (x = y ∧ slotsLt r xs ys)
  | _, _ => False

theorem slotsLt_length {r : Rank K} :
    ∀ {xs ys : List (Option K)}, slotsLt r xs ys → xs.length = ys.length
  | _ :: _, _ :: _, .inl ⟨_, e⟩ => by simp [e]
  | _ :: _, _ :: _, .inr ⟨_, h⟩ => by simp [slotsLt_length h]
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h

theorem slotsLt_acc (r : Rank K) : ∀ (n : Nat) (l : List (Option K)), l.length = n →
    Acc (slotsLt r) l
  | 0, [], _ => ⟨_, fun y h => by cases y <;> cases h⟩
  | n + 1, x :: xs, e => by
    have tails : ∀ l : List (Option K), l.length = n → Acc (slotsLt r) l :=
      slotsLt_acc r n
    have len : xs.length = n := by simpa using e
    clear e
    induction (optLt_acc r x) generalizing xs with
    | intro x _ outer =>
      induction (tails xs len) with
      | intro xs _ inner =>
        refine ⟨_, fun y h => ?_⟩
        cases y with
        | nil => cases h
        | cons y ys =>
          rcases h with ⟨lt, el⟩ | ⟨rfl, lt⟩
          · exact outer y lt ys (el.trans ‹xs.length = n›)
          · exact inner ys lt ((slotsLt_length lt).trans ‹xs.length = n›)

theorem slotsLt_trans {r : Rank K} :
    ∀ {xs ys zs : List (Option K)}, slotsLt r xs ys → slotsLt r ys zs → slotsLt r xs zs
  | _ :: _, _ :: _, _ :: _, .inl ⟨h₁, e₁⟩, .inl ⟨h₂, e₂⟩ =>
    .inl ⟨(optRank r).trans h₁ h₂, e₁.trans e₂⟩
  | _ :: _, _ :: _, _ :: _, .inl ⟨h₁, e₁⟩, .inr ⟨rfl, h₂⟩ =>
    .inl ⟨h₁, e₁.trans (slotsLt_length h₂)⟩
  | _ :: _, _ :: _, _ :: _, .inr ⟨rfl, h₁⟩, .inl ⟨h₂, e₂⟩ =>
    .inl ⟨h₂, (slotsLt_length h₁).trans e₂⟩
  | _ :: _, _ :: _, _ :: _, .inr ⟨rfl, h₁⟩, .inr ⟨rfl, h₂⟩ =>
    .inr ⟨rfl, slotsLt_trans h₁ h₂⟩
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h

/-- A table of slots, as a rank. -/
def slotsRank (r : Rank K) : Rank (List (Option K)) where
  lt := slotsLt r
  wf := ⟨fun l => slotsLt_acc r l.length l rfl⟩
  trans := slotsLt_trans

/-- Lowering one slot lowers the table. -/
theorem slotsLt_set {r : Rank K} :
    ∀ (l : List (Option K)) (i : Nat) (v : Option K) (hi : i < l.length),
      optLt r v (l[i]'hi) → slotsLt r (l.set i v) l
  | x :: xs, 0, v, _, h => .inl ⟨h, by simp⟩
  | x :: xs, i + 1, v, hi, h =>
    .inr ⟨rfl, slotsLt_set xs i v (by simpa using hi) (by simpa using h)⟩

end Http1HostSpec
