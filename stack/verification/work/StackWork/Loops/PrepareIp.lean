import FictionetStackCounted.tx_Stack_prepare_ip_loop
import StackProofs.Top.Driven.Call
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound

/-! # Work composition for preparing IP output -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

private abbrev prepare := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare ipMem
private abbrev unsent := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent ipMem
private abbrev header := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem
private abbrev want := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem

theorem tx.Stack.prepare_ip_loop_work
    (now : U64) (link : ArrayLink) (ip : StackDriven.IpState)
    (result : Option tx.IpStep) (done : Bool) (rank : StackDriven.IpState → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare ip now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d,
      (prepare ip now).run = ok ((some unit, ip1), c) →
      (unsent ip1 now why).run = ok (ip2, d) →
      rank ip2 < rank ip) :
    Bounded (tx.Stack.prepare_ip_loop now link ip result done)
      ((rank ip + 1) * (1 + P + H + W + U)) := by
  generalize hk : rank ip = k
  induction k using Nat.strong_induction_on generalizing link ip result done with
  | _ k ih =>
    subst hk
    rw [tx.Stack.prepare_ip_loop]
    bound_ite
    · bound_done
    · let R := 1 + P + H + W + U
      have eq : (rank ip + 1) * R = 1 + (P + (H + (W + (U + rank ip * R)))) := by
        rw [Nat.add_mul, Nat.one_mul]
        dsimp only [R]
        omega
      change Bounded _ ((rank ip + 1) * R)
      rw [eq]
      apply Bounded.bind_tick
      apply Bounded.bind_dep (prepareCost ip)
      intro pair c run
      rcases pair with ⟨o, ip1⟩
      cases o with
      | none =>
        change Bounded (tx.Stack.prepare_ip_loop now link ip1 result true) _
        rw [tx.Stack.prepare_ip_loop]
        exact Bounded.pure_le _ _
      | some unit =>
        apply Bounded.bind (headerCost link unit.requested)
        intro sending
        cases sending with
        | Now hdr =>
          apply Bounded.bind_lift
          intro total _
          bound_ite <;> rw [tx.Stack.prepare_ip_loop] <;> exact Bounded.pure_le _ _
        | Later =>
          apply Bounded.bind (wantCost link unit.requested)
          intro next
          rw [tx.Stack.prepare_ip_loop]
          exact Bounded.pure_le _ _
        | Never why =>
          apply Bounded.mono (K := U + rank ip * R)
          · apply Bounded.bind_dep (K₂ := rank ip * R) (unsentCost ip1 why)
            intro ip2 d unsentRun
            have dec := decreases ip unit ip1 ip2 why c d run unsentRun
            apply (ih _ dec link ip2 result done rfl).mono
            exact Nat.mul_le_mul_right _ (by omega)
          · omega

theorem tx.Stack.prepare_ip_work (self : Stack) (rank : StackDriven.IpState → Nat)
    (P H W U : Nat)
    (prepareCost : ∀ ip, Bounded (prepare ip self.last_now) P)
    (headerCost : ∀ link request, Bounded (header link request) H)
    (wantCost : ∀ link request, Bounded (want link self.last_now request) W)
    (unsentCost : ∀ ip why, Bounded (unsent ip self.last_now why) U)
    (decreases : ∀ ip unit ip1 ip2 why c d,
      (prepare ip self.last_now).run = ok ((some unit, ip1), c) →
      (unsent ip1 self.last_now why).run = ok (ip2, d) →
      rank ip2 < rank ip) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + ((rank self.ip + 1) * (1 + P + H + W + U) + Stack.sync_link_due.cost)) := by
  unfold tx.Stack.prepare_ip
  have loop := tx.Stack.prepare_ip_loop_work self.last_now self.link self.ip none false rank
    P H W U prepareCost headerCost wantCost unsentCost decreases
  bound_done

end fictionet_stack.Counted
