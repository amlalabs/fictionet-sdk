import FictionetRouter.Groups.options_TIMESTAMP

/-! # Fault offset within a malformed IPv4 option

`options.fault_in` returns an offset in `{0, 1, 2, 3}` on every byte slice. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem fault_in_spec (rest : Slice U8) :
    options.fault_in rest ⦃ off => off.val ≤ 3 ⦄ := by
  unfold options.fault_in
  dsimp only
  split
  · simp only [WP.spec_ok]; scalar_tac
  · rename_i hge
    have h2 : 2 ≤ rest.length := by scalar_tac
    step as ⟨b1, hb1⟩
    simp only [lift, bind_ok]
    split
    · simp only [WP.spec_ok]; scalar_tac
    · rename_i hok
      have hb1u : (UScalar.cast .Usize b1 : Usize).val = b1.val := by scalar_tac
      have hlen : 2 ≤ b1.val ∧ b1.val ≤ rest.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
        constructor <;> scalar_tac
      step as ⟨b0, hb0⟩
      have hleast : (if (b0 = options.TIMESTAMP) || (b0 = options.ALERT)
          then (ok 4#u8 : Result U8) else ok 3#u8) ⦃ l =>
          l.val = if b0 = options.TIMESTAMP ∨ b0 = options.ALERT then 4 else 3 ⦄ := by
        split
        · rename_i hc
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          simp [WP.spec_ok, hc]
        · rename_i hc
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
          simp [WP.spec_ok, hc.1, hc.2]
      step with hleast as ⟨least, hleastVal⟩
      split
      · simp only [WP.spec_ok]; scalar_tac
      · rename_i hgt
        split
        · step as ⟨_, _⟩
          split <;> (simp only [WP.spec_ok]; scalar_tac)
        · rename_i hts
          have hb0ts : b0 = options.TIMESTAMP := by
            simp only [bne_iff_ne, ne_eq, not_not] at hts
            exact hts
          have h4 : 4 ≤ rest.length := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgt
            have hl4 : least.val = 4 := by simp [hleastVal, hb0ts]
            scalar_tac
          step as ⟨b2, _⟩
          step as ⟨b3, _⟩
          split <;> simp only [bind_ok] <;> (split <;> (simp only [WP.spec_ok]; scalar_tac))

end RouterProofs.Effect.Options
