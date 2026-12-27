import FictionetLayerLinkCounted.Link_fail_due_arp_loop
import LinkWork.QueueUp
import LinkLayer.Lemmas.Arp.Ring
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerLinkCounted.Link_pull_owed

/-! # Work of configured address resolution maintenance -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.fail_due_arp_loop_rounds_le (self : ArrayLink) (now : U64) (at_ : Usize) :
    Bounded (Link.fail_due_arp_loop Mem self now at_)
      (Link.neighbours_len.cost + (8 - at_.val) * (Link.neighbours_len.cost + 12 + pending.cost + spaced.cost + emptied.cost)) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hk
    rw [Link.fail_due_arp_loop]
    apply Bounded.bind_dep (Link.neighbours_len.bounded Mem self)
    intro count c run
    have native := (Link.neighbours_len.erase Mem self count).mpr ⟨c, run⟩
    rw [LinkLayerArp.neighbours_len_eq] at native
    have e := Library.ok_inj native
    subst count
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at_ 8#usize (by scalar_tac)
      have IH : ∀ self, Bounded (Link.fail_due_arp_loop Mem self now next)
          (Link.neighbours_len.cost + (8 - next.val) * (Link.neighbours_len.cost + 12 + pending.cost + spaced.cost + emptied.cost)) :=
        fun self => ih _ (by scalar_tac) self next rfl
      have remaining : 8 - at_.val = (8 - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      have cap := Link.up_capacity_configured_work self
      have queue := Link.queue_up_configured_work self
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
