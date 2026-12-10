import FictionetLayerLinkCounted.ndwire_options_skip_loop
import CoreProofs.Lemmas.Loop.For

/-! # Work of scanning the remaining input -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem ndwire.options_skip_loop_rounds_le (p : Slice U8) (limit at_ : Usize) :
    Bounded (ndwire.options_skip_loop p limit at_) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [ndwire.options_skip_loop]
    bound_ite
    · rename_i h
      have positive : at_.val < limit.val := by scalar_tac
      have rest : ∀ next : Usize, at_.val < next.val →
          Bounded (ndwire.options_skip_loop p limit next) (limit.val - at_.val - 1) := by
        intro next advances
        apply (ih _ (by omega) next rfl).mono
        omega
      clear ih
      apply Bounded.bind_tick_sub
      · apply Bounded.bind_lift
        intro kind _
        bound_ite
        · apply Bounded.bind_lift
          intro next run
          apply rest
          have val := Counted.uscalar_add_ok run
          scalar_tac
        · apply Bounded.bind_lift
          intro bits _
          bound_ite
          · exact Bounded.pure_le _ _
          · apply Bounded.bind_lift
            intro remaining _
            bound_ite
            · exact Bounded.pure_le _ _
            · apply Bounded.bind_lift
              intro index _
              apply Bounded.bind_lift
              intro size _
              apply Bounded.bind_lift
              intro length _
              apply Bounded.bind_lift
              intro available _
              bound_ite
              · exact Bounded.pure_le _ _
              · apply Bounded.bind_lift
                intro stride hs
                apply Bounded.bind_lift
                intro next hn
                have sv := Counted.uscalar_add_ok hs
                have nv := Counted.uscalar_add_ok hn
                apply rest
                scalar_tac
      · omega
    · bound_done

end fictionet_layer_link.Counted
