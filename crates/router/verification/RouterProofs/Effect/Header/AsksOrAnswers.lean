import FictionetRouter.Groups.header_asks_or_answers

/-! # Identifying ICMPv4 query messages

`header.asks_or_answers` terminates on every byte slice. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem asks_or_answers_spec (bytes : Slice U8) :
    header.asks_or_answers bytes ⦃ _ => True ⦄ := by
  unfold header.asks_or_answers
  step as ⟨empty, hempty⟩
  cases empty with
  | true => simp [WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < bytes.length := by
      have : bytes.length ≠ 0 := by
        intro hz
        simp [hz] at hempty
      omega
    step as ⟨b0, _⟩
    split <;> try simp [WP.spec_ok]
    split
    · split <;> simp [WP.spec_ok]
    · simp [WP.spec_ok]

end RouterProofs.Effect.Header
