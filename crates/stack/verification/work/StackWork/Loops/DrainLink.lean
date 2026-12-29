import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.DrainLinkUpLoop
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Driven.PullsEnd
import CoreProofs.Lemmas.CountedBound
import FictionetStackCounted.deliver_link_up_notice
import FictionetStackCounted.Stack_drain_link_up_loop

/-! # Work composition for draining link notices

The caller supplies a state predicate preserved by every pull that hands
something up or takes a step, and a rank such a pull lowers. Telling the
upper layer the lower one moved is a callback, which the counted twin
charges one step (`Counted.storage`). -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

-- A notice can also read the failure slot, mark the transport and unblock it.
private abbrev pullLink :=
  fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem

theorem Stack.drain_link_up_loop_work {im : IpMemory} {U : Type} (UpperInst : Upper U)
    (l : lm.State) (ip : StackEffect.DrainIp im) (upper : U) (now : U64) (done : Bool)
    (valid : lm.State → Prop) (rank : lm.State → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, valid l → Bounded (pullLink l now) pullWork)
    (deliveryCost : ∀ (ip : StackEffect.DrainIp im) record, Bounded (deliver_link_up_notice im.mem ip now record) deliveryWork)
    (decreases : ∀ l p l' c, valid l →
      (pullLink l now).run = ok ((p, l'), c) → p ≠ .Nothing →
      valid l' ∧ rank l' < rank l) (holds : valid l) :
    Bounded (Stack.drain_link_up_loop lm.mem im.mem UpperInst l ip upper now done)
      ((rank l + 1) * (1 + pullWork + deliveryWork + 3)) := by
  generalize hk : rank l = k
  induction k using Nat.strong_induction_on generalizing l ip upper done with
  | _ k ih =>
    subst hk
    rw [Stack.drain_link_up_loop]
    bound_ite
    · bound_done
    · let R := 1 + pullWork + deliveryWork + 3
      have eq : (rank l + 1) * R =
          1 + (pullWork + (deliveryWork + 3 + rank l * R)) := by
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
        obtain ⟨holdsNext, dec⟩ := decreases l _ next c holds run (by simp)
        have IH : ∀ (ip : StackEffect.DrainIp im) upper done,
            Bounded (Stack.drain_link_up_loop lm.mem im.mem UpperInst next ip upper now done) (rank l * R) := by
          intro ip upper done
          apply (ih _ dec next ip upper done holdsNext rfl).mono
          exact Nat.mul_le_mul_right _ (by omega)
        clear ih
        have deliver := deliveryCost ip record
        bound_done
      | Taken =>
        obtain ⟨holdsNext, dec⟩ := decreases l _ next c holds run (by simp)
        have IH : ∀ (ip : StackEffect.DrainIp im) upper done,
            Bounded (Stack.drain_link_up_loop lm.mem im.mem UpperInst next ip upper now done) (rank l * R) := by
          intro ip upper done
          apply (ih _ dec next ip upper done holdsNext rfl).mono
          exact Nat.mul_le_mul_right _ (by omega)
        clear ih
        bound_done
      | Nothing =>
        change Bounded (Stack.drain_link_up_loop lm.mem im.mem UpperInst next ip upper now true) _
        rw [Stack.drain_link_up_loop]
        exact Bounded.pure_le _ _

theorem Stack.drain_link_up_work {im : IpMemory} {U : Type} (UpperInst : Upper U)
    (self : stackOn! lm im) (upper : U)
    (valid : lm.State → Prop) (rank : lm.State → Nat) (pullWork deliveryWork : Nat)
    (pullCost : ∀ l, valid l → Bounded (pullLink l self.last_now) pullWork)
    (deliveryCost : ∀ (ip : StackEffect.DrainIp im) record, Bounded (deliver_link_up_notice im.mem ip self.last_now record) deliveryWork)
    (decreases : ∀ l p l' c, valid l →
      (pullLink l self.last_now).run = ok ((p, l'), c) → p ≠ .Nothing →
      valid l' ∧ rank l' < rank l) (holds : valid self.link) :
    Bounded (Stack.drain_link_up lm.mem im.mem UpperInst self upper)
      (1 + ((rank self.link + 1) *
        (1 + pullWork + deliveryWork + 3) + Stack.sync_link_due.cost)) := by
  unfold Stack.drain_link_up
  have loop := Stack.drain_link_up_loop_work UpperInst self.link self.ip upper self.last_now false
    valid rank pullWork deliveryWork pullCost deliveryCost decreases holds
  bound_done

/-- A successful pull that hands something up or takes a step preserves the
    related Ethernet states and lowers their established notice rank: the
    link's pull never answers `Taken` (`LinkLayerTop.pull_ne_taken`). -/
private theorem top_pull_decreases (now : U64) (l : lm.State)
    (p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))) (l' : lm.State) (c : Nat)
    (holds : LinkDriven.TopLinks l) (run : (pullLink l now).run = ok ((p, l'), c))
    (moved : p ≠ .Nothing) :
    LinkDriven.TopLinks l' ∧ LinkDriven.pullsLeft now l' < LinkDriven.pullsLeft now l := by
  have native := (Counted.okThen_iff _ _).mp
    ((Counted.down_iff_okThen _ _).mp
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull.down lm.mem l now))
    ((p, l'), c) run
  have ordinary : lm.takes.pull l now = ok (p, l') := native
  have next := LinkDriven.topLinks_pull holds ordinary
  obtain ⟨_, _, _, rel⟩ := holds
  cases p with
  | Up record => exact ⟨next, LinkDriven.top_pulls_end rel ordinary⟩
  | Taken => exact absurd ordinary (LinkLayerTop.pull_ne_taken l now l')
  | Nothing => exact absurd rfl moved

theorem Stack.drain_link_up_top_loop_work {im : IpMemory} {U : Type} (UpperInst : Upper U)
    (l : lm.State) (ip : StackEffect.DrainIp im)
    (upper : U) (now : U64) (done : Bool) (pullWork deliveryWork : Nat)
    (pullCost : ∀ (l : lm.State), LinkDriven.TopLinks l → Bounded (pullLink l now) pullWork)
    (deliveryCost : ∀ (ip : StackEffect.DrainIp im) record, Bounded (deliver_link_up_notice im.mem ip now record) deliveryWork)
    (holds : LinkDriven.TopLinks l) :
    Bounded (Stack.drain_link_up_loop lm.mem im.mem UpperInst l ip upper now done)
      ((LinkDriven.pullsLeft now l + 1) *
        (1 + pullWork + deliveryWork + 3)) :=
  Stack.drain_link_up_loop_work UpperInst l ip upper now done LinkDriven.TopLinks (LinkDriven.pullsLeft now)
    pullWork deliveryWork pullCost deliveryCost (top_pull_decreases now) holds

theorem Stack.drain_link_up_top_work {im : IpMemory} {U : Type} (UpperInst : Upper U)
    (self : stackOn! lm im) (upper : U) (pullWork deliveryWork : Nat)
    (pullCost : ∀ (l : lm.State), LinkDriven.TopLinks l → Bounded (pullLink l self.last_now) pullWork)
    (deliveryCost : ∀ (ip : StackEffect.DrainIp im) record, Bounded (deliver_link_up_notice im.mem ip self.last_now record) deliveryWork)
    (holds : LinkDriven.TopLinks self.link) :
    Bounded (Stack.drain_link_up lm.mem im.mem UpperInst self upper)
      (1 + ((LinkDriven.pullsLeft self.last_now self.link + 1) *
        (1 + pullWork + deliveryWork + 3) + Stack.sync_link_due.cost)) :=
  Stack.drain_link_up_work UpperInst self upper LinkDriven.TopLinks (LinkDriven.pullsLeft self.last_now)
    pullWork deliveryWork pullCost deliveryCost (top_pull_decreases self.last_now) holds

end fictionet_stack.Counted
