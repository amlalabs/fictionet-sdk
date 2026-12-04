import FictionetLintTest

/-! The shapes the lint allows: this file builds. -/

variable (a b c d : Prop)

example (h : a ∧ b ∧ c ∧ d) : c := h.2.2.1

example (ha : a) (hb : b) (hc : c) (hd : d) : a ∧ b ∧ c ∧ d := ⟨ha, hb, hc, hd⟩

example (h : a ∧ b ∧ c ∧ d) : d := by
  obtain ⟨_, _, _, x⟩ := h
  exact x

def Four : Prop := a ∧ b ∧ c ∧ d

theorem four_of (ha : a) (hb : b) (hc : c) (hd : d) : Four a b c d := ⟨ha, hb, hc, hd⟩

def moved (p : FictionetLintTest.Pair) : FictionetLintTest.Pair := { p with left := 3 }

example : FictionetLintTest.double 2 = 4 := rfl
