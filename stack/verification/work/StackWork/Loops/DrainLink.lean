import FictionetStackCounted.Stack_drain_link_up_loop
import StackProofs.Top.Driven.Call
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Driven.PullsEnd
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

theorem Stack.drain_link_up_loop_work {RA MB : Usize}
    (l : ArrayLink) (ip : StackDriven.IpState RA MB) (b : Bool) (now : U64) (done : Bool)
    (valid : ArrayLink → Prop) (rank : ArrayLink → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, valid l → Bounded (pullLink l now) pullWork)
    (deliveryCost : ∀ (ip : StackDriven.IpState RA MB) record, Bounded (deliver_link_up_notice ip now record) deliveryWork)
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
        have IH : ∀ (ip : StackDriven.IpState RA MB) b done, Bounded (Stack.drain_link_up_loop next ip b now done)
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

theorem Stack.drain_link_up_work {RA MB : Usize} (self : Stack RA MB)
    (valid : ArrayLink → Prop) (rank : ArrayLink → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, valid l → Bounded (pullLink l self.last_now) pullWork)
    (deliveryCost : ∀ (ip : StackDriven.IpState RA MB) record, Bounded (deliver_link_up_notice ip self.last_now record) deliveryWork)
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

/-- A successful upward pull preserves the related Ethernet states and lowers
    their established notice rank. -/
private theorem top_pull_decreases (now : U64) (l : ArrayLink)
    (record : fictionet_interface_packets.ToIp (Slice U8)) (l' : ArrayLink) (c : Nat)
    (holds : LinkDriven.TopLinks l) (run : (pullLink l now).run = ok ((.Up record, l'), c)) :
    LinkDriven.TopLinks l' ∧ LinkDriven.pullsLeft now l' < LinkDriven.pullsLeft now l := by
  have native := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull.down Mem l now))
    ((.Up record, l'), c) run
  have ordinary : linkTakes.pull l now = ok (.Up record, l') := native
  have next := LinkDriven.topLinks_pull holds ordinary
  obtain ⟨_, _, _, rel⟩ := holds
  exact ⟨next, LinkDriven.top_pulls_end rel ordinary⟩

theorem Stack.drain_link_up_top_loop_work {RA MB : Usize} (l : ArrayLink) (ip : StackDriven.IpState RA MB)
    (b : Bool) (now : U64) (done : Bool) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, LinkDriven.TopLinks l → Bounded (pullLink l now) pullWork)
    (deliveryCost : ∀ (ip : StackDriven.IpState RA MB) record, Bounded (deliver_link_up_notice ip now record) deliveryWork)
    (holds : LinkDriven.TopLinks l) :
    Bounded (Stack.drain_link_up_loop l ip b now done)
      ((LinkDriven.pullsLeft now l + 1) *
        (1 + pullWork + link_notice_is_unreachable.cost + deliveryWork)) :=
  Stack.drain_link_up_loop_work l ip b now done LinkDriven.TopLinks (LinkDriven.pullsLeft now)
    pullWork deliveryWork pullCost deliveryCost (top_pull_decreases now) holds

theorem Stack.drain_link_up_top_work {RA MB : Usize} (self : Stack RA MB) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, LinkDriven.TopLinks l → Bounded (pullLink l self.last_now) pullWork)
    (deliveryCost : ∀ (ip : StackDriven.IpState RA MB) record, Bounded (deliver_link_up_notice ip self.last_now record) deliveryWork)
    (holds : LinkDriven.TopLinks self.link) :
    Bounded (Stack.drain_link_up self)
      (1 + ((LinkDriven.pullsLeft self.last_now self.link + 1) *
        (1 + pullWork + link_notice_is_unreachable.cost + deliveryWork) + Stack.sync_link_due.cost)) :=
  Stack.drain_link_up_work self LinkDriven.TopLinks (LinkDriven.pullsLeft self.last_now)
    pullWork deliveryWork pullCost deliveryCost (top_pull_decreases self.last_now) holds

end fictionet_stack.Counted
