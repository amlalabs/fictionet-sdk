import FictionetLayerLinkCounted.ndwire_options_skip_loop
import FictionetLayerLinkCounted.ndwire_HOP_BY_HOP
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

theorem ndwire.options_skip_work (p : Slice U8) (at_ limit : Usize) :
    Bounded (ndwire.options_skip p at_ limit) (1 + (limit.val - at_.val)) := by
  unfold ndwire.options_skip
  apply Bounded.bind_tick
  exact ndwire.options_skip_loop_rounds_le p limit at_

theorem ndwire.skip_work (p : Slice U8) (limit : Usize) (next : U8) (at_ : Usize) :
    Bounded (ndwire.skip p limit next at_) (1 + (1 + limit.val)) := by
  unfold ndwire.skip
  apply Bounded.bind_tick
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_lift
    intro remaining diff
    have hv := Counted.uscalar_sub_ok diff
    bound_ite
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_lift
      intro index _
      apply Bounded.bind_lift
      intro octet _
      apply Bounded.bind_lift
      intro lengthUnit _
      apply Bounded.bind_lift
      intro units _
      apply Bounded.bind_lift
      intro len _
      bound_ite
      · exact Bounded.pure_le _ _
      · rename_i fits
        bound_ite
        · bound_done
        · apply Bounded.bind_lift
          intro start _
          apply Bounded.bind_lift
          intro finish hs
          have fv := Counted.uscalar_add_ok hs
          have within : finish.val ≤ limit.val := by scalar_tac
          have scan := (ndwire.options_skip_work p start finish).mono
            (show 1 + (finish.val - start.val) ≤ 1 + limit.val by omega)
          apply (Bounded.bind (K₂ := 0) scan)
          intro accepted
          bound_done

end fictionet_layer_link.Counted
