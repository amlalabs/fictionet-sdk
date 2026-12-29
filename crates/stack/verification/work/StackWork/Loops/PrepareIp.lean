import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.StackMemory
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import FictionetStackCounted.IpArena_Insts_Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661

/-! # Work composition for preparing IP output

One IP prepare; when it yields a unit, one link header, then either the
a check whether to put the lookup off and, if needed, a Link retry request
(header later), or IP's unsent report (header never). Then sync the Link deadline. -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev ipMem (RA MB : Usize) :=
  StackEffect.stackMem RA MB

private abbrev prepare (RA MB : Usize) := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem RA MB)
private abbrev unsent (RA MB : Usize) := fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem RA MB)
private abbrev header := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem
private abbrev wantRetry := fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry lm.mem

private theorem puts_off_work {R MB : Usize} (self : stackOn! lm R MB)
    (request : fictionet_interface_packets.Frame U32) (K : Nat)
    (knownCost : Bounded (fictionet_layer_link.Counted.Link.takes_known lm.mem self.link request.next_hop) K) :
    Bounded (tx.Stack.puts_off lm.mem self request) (1 + K) := by
  unfold tx.Stack.puts_off
  apply Bounded.bind_tick
  cases self.lookups <;> bound_walk <;> omega

theorem tx.Stack.prepare_ip_work {RA MB : Usize} (self : stackOn! lm RA MB)
    (P H K W U : Nat)
    (prepareCost : Bounded (prepare RA MB self.ip self.last_now) P)
    (headerCost : ∀ request, Bounded (header self.link request) H)
    (knownCost : ∀ (link : lm.State) hop, Bounded (fictionet_layer_link.Counted.Link.takes_known lm.mem link hop) K)
    (wantCost : ∀ (link : lm.State) request, Bounded (wantRetry link self.last_now request) W)
    (unsentCost : ∀ (ip : StackEffect.StackIp RA MB) why,
      Bounded (unsent RA MB ip self.last_now why) U) :
    Bounded (tx.Stack.prepare_ip lm.mem self)
      (1 + (P + (H + (max (1 + K + W) U + Stack.sync_link_due.cost)))) := by
  unfold tx.Stack.prepare_ip
  apply Bounded.bind_tick
  apply Bounded.bind prepareCost
  rintro ⟨o, ip⟩
  cases o with
  | none => exact Bounded.pure_le _ _
  | some unit =>
    apply Bounded.bind (headerCost unit.requested)
    rintro ⟨sending, headed⟩
    apply Bounded.bind (K₁ := max (1 + K + W) U) (K₂ := Stack.sync_link_due.cost)
    · cases sending with
      | Now hdr =>
        apply Bounded.bind_lift
        intro total _
        apply (Bounded.bind (K₁ := 0) (K₂ := 0)
          (Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _))
          (fun _ => Bounded.pure _)).mono
        omega
      | Later =>
        refine (Bounded.bind (K₂ := W)
          (puts_off_work { self with link := headed, ip := ip } unit.requested K
            (knownCost headed unit.requested.next_hop)) ?_).mono (by omega)
        rintro ⟨off, looked⟩
        apply Bounded.bind (K₁ := W) (K₂ := 0)
        · apply Bounded.ite_same
          · exact fun _ => Bounded.pure_le _ _
          · intro _
            exact Bounded.bind (K₂ := 0) (wantCost looked.link unit.requested)
              (fun ⟨_, _⟩ => Bounded.pure _)
        · exact fun ⟨_, _⟩ => Bounded.pure _
      | Never why =>
        apply (Bounded.bind (K₂ := 0) (unsentCost ip why) (fun _ => Bounded.pure _)).mono
        omega
    · rintro ⟨stack, result⟩
      apply Bounded.bind (K₂ := 0) (Stack.sync_link_due.bounded lm.mem _)
      intro final
      exact Bounded.pure _

end fictionet_stack.Counted
