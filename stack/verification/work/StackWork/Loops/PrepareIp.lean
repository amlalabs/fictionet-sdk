import StackProofs.Lemmas.StackMemory
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import FictionetStackCounted.IpArena
import FictionetStackCounted.tx_Stack_prepare_ip

/-! # Work composition for preparing IP output

One IP prepare; when it yields a unit, one link header, then either the
link's retry request (header later) or IP's unsent report (header never);
then the link deadline sync. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev ipMem (RA MB : Usize) :=
  StackEffect.stackMem RA MB

private abbrev prepare (RA MB : Usize) := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem RA MB)
private abbrev unsent (RA MB : Usize) := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem RA MB)
private abbrev header := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem
private abbrev wantRetry := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem

theorem tx.Stack.prepare_ip_work {RA MB : Usize} (self : Stack RA MB)
    (P H W U : Nat)
    (prepareCost : Bounded (prepare RA MB self.ip self.last_now) P)
    (headerCost : ∀ request, Bounded (header self.link request) H)
    (wantCost : ∀ link request, Bounded (wantRetry link self.last_now request) W)
    (unsentCost : ∀ (ip : StackEffect.StackIp RA MB) why,
      Bounded (unsent RA MB ip self.last_now why) U) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + (P + (H + (max W U + Stack.sync_link_due.cost)))) := by
  unfold tx.Stack.prepare_ip
  apply Bounded.bind_tick
  apply Bounded.bind prepareCost
  rintro ⟨o, ip⟩
  cases o with
  | none => exact Bounded.pure_le _ _
  | some unit =>
    apply Bounded.bind (headerCost unit.requested)
    rintro ⟨sending, headed⟩
    apply Bounded.bind (K₁ := max W U) (K₂ := Stack.sync_link_due.cost)
    · cases sending with
      | Now hdr =>
        apply Bounded.bind_lift
        intro total _
        apply (Bounded.bind (K₁ := 0) (K₂ := 0)
          (Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _))
          (fun _ => Bounded.pure _)).mono
        omega
      | Later =>
        apply (Bounded.bind (K₂ := 0) (wantCost headed unit.requested)
          (fun pair => by rcases pair with ⟨_, _⟩; exact Bounded.pure _)).mono
        omega
      | Never why =>
        apply (Bounded.bind (K₂ := 0) (unsentCost ip why) (fun _ => Bounded.pure _)).mono
        omega
    · rintro ⟨link, ip1, result⟩
      apply Bounded.bind (K₂ := 0) (Stack.sync_link_due.bounded _)
      intro final
      exact Bounded.pure _

end fictionet_stack.Counted
