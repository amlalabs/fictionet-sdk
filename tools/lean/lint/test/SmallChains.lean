/-! Positional reads and builds of at most 4 slots, chained or not, and reads
of different hypotheses: this file builds. -/

variable (a b c d e : Prop)

example (h : a ∧ b ∧ c ∧ d) : d := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, x⟩ := h
  exact x

example (h : ∃ _n : Nat, a ∧ b) : b := by
  obtain ⟨_, hn⟩ := h
  exact hn.2

example (h₁ : a ∧ b ∧ c) (h₂ : c ∧ d ∧ e) : e := by
  obtain ⟨_, _, h⟩ := h₁
  have h := h₂
  obtain ⟨_, _, x⟩ := h
  exact x

example (h : a ∧ b ∧ c ∧ d ∧ e) : a ∧ b := ⟨h.1, h.2.1⟩

example (ha : a) (hb : b) (hc : c) (hd : d) : a ∧ b ∧ c ∧ d := by
  refine ⟨ha, ?_⟩
  exact ⟨hb, hc, hd⟩

example (hd : d) : a ∨ b ∨ c ∨ d := Or.inr (Or.inr (Or.inr hd))

example (hc : c) : a ∨ b ∨ c ∨ d := by
  right
  right
  left
  exact hc

example (ha : a) (hb : b) (hc : c) : ∃ _n : Nat, a ∧ b ∧ c := ⟨0, ha, hb, hc⟩

example (f : a → b ∧ c) (ha : a) (hd : d) (he : e) : (b ∧ c) ∧ d ∧ e :=
  ⟨f ha, hd, he⟩

example (h : ∃ _n : Nat, a ∧ b) : b := by
  cases h with
  | intro _ hn => exact hn.2

example : (∃ _n : Nat, a ∧ b ∧ c) → c := by
  intro ⟨_, hx⟩
  exact hx.2.2

example (h : a ∧ b ∧ c ∧ d) : d := h.right.right.right

example (h : a ∨ b ∨ c) (f : b → a) (g : c → a) : a := by
  cases h with
  | inl ha => exact ha
  | inr h =>
    cases h with
    | inl hb => exact f hb
    | inr hc => exact g hc

example (h : a ∧ b ∧ c ∧ d) : d :=
  match h with
  | ⟨_, r⟩ => r.2.2

example : ∃ _a _b _c : Nat, True := by
  exists 1, 2, 3
