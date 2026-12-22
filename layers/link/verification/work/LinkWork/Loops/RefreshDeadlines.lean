import FictionetLayerLinkCounted.discovery_dad_deadline
import CoreProofs.Lemmas.Loop.For
import FictionetLayerLinkCounted.discovery_Link_refresh_deadlines_loop0

/-! # Work of refreshing stored deadlines -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {M A N O N6 R6 D6 Ow OU : Type}
variable (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem discovery.Link.refresh_deadlines_loop0_rounds_le
    (own : O) (retrans : U64) (limit at_ : Usize) :
    Bounded (discovery.Link.refresh_deadlines_loop0 mem own retrans limit at_)
      ((limit.val - at_.val) * (3 + discovery.dad_deadline.cost)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing own at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.refresh_deadlines_loop0]
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ own, Bounded (discovery.Link.refresh_deadlines_loop0 mem own retrans limit next)
          ((limit.val - next.val) * (3 + discovery.dad_deadline.cost)) :=
        fun own => ih _ (by scalar_tac) own next rfl
      have remaining : limit.val - at_.val = (limit.val - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      clear ih
      bound_done
    · bound_done

theorem discovery.Link.refresh_deadlines_loop1_rounds_le
    (cache : N6) (retrans reachable : U64) (limit at_ : Usize) :
    Bounded (discovery.Link.refresh_deadlines_loop1 mem cache retrans reachable limit at_)
      ((limit.val - at_.val) * (3 + discovery.active_at.cost)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing cache at_ with
  | _ k ih =>
    subst hk
    rw [discovery.Link.refresh_deadlines_loop1]
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ cache, Bounded (discovery.Link.refresh_deadlines_loop1 mem cache retrans reachable limit next)
          ((limit.val - next.val) * (3 + discovery.active_at.cost)) :=
        fun cache => ih _ (by scalar_tac) cache next rfl
      have remaining : limit.val - at_.val = (limit.val - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
