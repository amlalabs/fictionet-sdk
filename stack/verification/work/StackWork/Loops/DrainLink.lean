import FictionetStackCounted.Stack_drain_link_up_loop
import StackProofs.Top.Driven.Call
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound

/-! # Work composition for draining link notices

The caller supplies a state predicate preserved by an upward pull and a
rank lowered by it. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev pullLink :=
  fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem

theorem Stack.drain_link_up_loop_work
    (l : ArrayLink) (ip : StackDriven.IpState) (b : Bool) (now : U64) (done : Bool)
    (valid : ArrayLink → Prop) (rank : ArrayLink → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, valid l → Bounded (pullLink l now) pullWork)
    (deliveryCost : ∀ ip record, Bounded (deliver_link_up_notice ip now record) deliveryWork)
    (decreases : ∀ l record l' c, valid l →
      (pullLink l now).run = ok ((.Up record, l'), c) →
      valid l' ∧ rank l' < rank l) (holds : valid l) :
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
      apply Bounded.bind_dep (pullCost l holds)
      intro pair c run
      rcases pair with ⟨pulled, next⟩
      cases pulled with
      | Up record =>
        obtain ⟨holdsNext, dec⟩ := decreases l record next c holds run
        have IH : ∀ ip b done, Bounded (Stack.drain_link_up_loop next ip b now done)
            (rank l * R) := by
          intro ip b done
          apply (ih _ dec next ip b done holdsNext rfl).mono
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

theorem Stack.drain_link_up_work (self : Stack)
    (valid : ArrayLink → Prop) (rank : ArrayLink → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, valid l → Bounded (pullLink l self.last_now) pullWork)
    (deliveryCost : ∀ ip record, Bounded (deliver_link_up_notice ip self.last_now record) deliveryWork)
    (decreases : ∀ l record l' c, valid l →
      (pullLink l self.last_now).run = ok ((.Up record, l'), c) →
      valid l' ∧ rank l' < rank l) (holds : valid self.link) :
    Bounded (Stack.drain_link_up self)
      (1 + ((rank self.link + 1) *
        (1 + pullWork + link_notice_is_unreachable.cost + deliveryWork) + Stack.sync_link_due.cost)) := by
  unfold Stack.drain_link_up
  have loop := Stack.drain_link_up_loop_work self.link self.ip self.link_failed self.last_now false
    valid rank pullWork deliveryWork pullCost deliveryCost decreases holds
  bound_done

end fictionet_stack.Counted
