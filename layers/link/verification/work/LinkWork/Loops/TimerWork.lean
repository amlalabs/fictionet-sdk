import FictionetLayerLinkCounted.Link_owe_up
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Work composition for scheduled table maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.timers_loop0_work
    (self : ArrayLink) (now : U64) (at_ : Usize) (N D : Nat)
    (limit : self.nd.own_len.val ≤ N)
    (dadCost : ∀ self at_, Bounded (discovery.Link.dad_timer Mem self now at_) D)
    (keeps : ∀ self at_ next c, self.nd.own_len.val ≤ N →
      (discovery.Link.dad_timer Mem self now at_).run = ok (next, c) →
      next.nd.own_len.val ≤ N) :
    Bounded (discovery.Link.timers_loop0 Mem self now at_)
      ((N - at_.val) * (2 + D)) := by
  generalize hk : N - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.timers_loop0]
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ self.nd.own_len (by scalar_tac)
      have remaining : N - at_.val = (N - next.val) + 1 := by scalar_tac
      have IH : ∀ self, self.nd.own_len.val ≤ N →
          Bounded (discovery.Link.timers_loop0 Mem self now next) ((N - next.val) * (2 + D)) :=
        fun self held => ih _ (by omega) self next held rfl
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have budget : (N - next.val) * (2 + D) + (2 + D) =
          1 + (1 + (D + (N - next.val) * (2 + D))) := by omega
      rw [budget]
      apply Bounded.bind_tick
      apply Bounded.bind_storage
      intro rows _
      apply Bounded.bind_lift
      intro own _
      cases own.state
      · simp only [Counted.c_pure_bind_value, Bool.true_and]
        apply Bounded.bind_dep (Bounded.ite_same (fun _ => dadCost self at_) (fun _ => Bounded.pure_le self D))
        intro out c run
        have held : out.nd.own_len.val ≤ N := by
          split at run
          · exact keeps self at_ out c limit run
          · have eq := (Counted.run_pure_value_ok run).1
            subst out
            exact limit
        apply Bounded.bind_lift
        intro index hi
        rw [hn] at hi
        have e := Library.ok_inj hi
        subst index
        exact IH out held
      all_goals
        simp only [Counted.c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        apply Bounded.bind_lift
        intro index hi
        rw [hn] at hi
        have e := Library.ok_inj hi
        subst index
        exact (IH self limit).mono (by omega)
    · bound_done

end fictionet_layer_link.Counted
