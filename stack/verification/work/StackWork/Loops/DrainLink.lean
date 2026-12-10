import FictionetStackCounted.Stack_drain_link_up_loop
import StackProofs.Top.Driven.Call
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound

/-! # Work composition for draining link notices

The caller supplies a rank lowered by a successful upward pull. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev pullLink :=
  fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem

theorem Stack.drain_link_up_loop_work
    (l : ArrayLink) (ip : StackDriven.IpState) (b : Bool) (now : U64) (done : Bool)
    (rank : ArrayLink → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, Bounded (pullLink l now) pullWork)
    (deliveryCost : ∀ ip record, Bounded (deliver_link_up_notice ip now record) deliveryWork)
    (decreases : ∀ l record l' c, (pullLink l now).run = ok ((.Up record, l'), c) →
      rank l' < rank l) :
    Bounded (Stack.drain_link_up_loop l ip b now done)
      ((rank l + 1) * (1 + pullWork + link_notice_is_unreachable.cost + deliveryWork)) := by
  generalize hk : rank l = k
  induction k using Nat.strong_induction_on generalizing l ip b done with
  | _ k ih =>
    subst hk
    rw [Stack.drain_link_up_loop]
    bound_ite
    · bound_done
    · let R := 1 + pullWork + link_notice_is_unreachable.cost + deliveryWork
      have eq : (rank l + 1) * R =
          1 + (pullWork + (link_notice_is_unreachable.cost + deliveryWork + rank l * R)) := by
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only [R]
        omega
      change Bounded _ ((rank l + 1) * R)
      rw [eq]
      apply Bounded.bind_tick
      apply Bounded.bind_dep (pullCost l)
      intro pair c run
      rcases pair with ⟨pulled, next⟩
      cases pulled with
      | Up record =>
        have dec := decreases l record next c run
        have IH : ∀ ip b done, Bounded (Stack.drain_link_up_loop next ip b now done)
            (rank l * R) := by
          intro ip b done
          apply (ih _ dec next ip b done rfl).mono
          exact Nat.mul_le_mul_right _ (by omega)
        clear ih
        have deliver := deliveryCost ip record
        bound_done
      | Taken =>
        change Bounded (Stack.drain_link_up_loop next ip b now true) _
        rw [Stack.drain_link_up_loop]
        exact Bounded.pure_le _ _
      | Nothing =>
        change Bounded (Stack.drain_link_up_loop next ip b now true) _
        rw [Stack.drain_link_up_loop]
        exact Bounded.pure_le _ _

end fictionet_stack.Counted
