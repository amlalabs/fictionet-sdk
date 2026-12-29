import StackProofs.Acceptance.OnMemory
import StackWork.Loops.PrepareIp
import IpWork.PrepareActual
import IpWork.ReassemblyRoom
import RfcFormLinkReading
import IpWork.ConstantCalls

/-! # IP preparation work with the stack's configured storage -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)
open fictionet_layer_ip.Counted
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev configuredIpMem (im : IpMemory) :=
  StackEffect.stackMem im

/-- The IP preparation bound from the reassembly octets that the stack's IP has. -/
noncomputable def configured_ip_prepare_bound {im : IpMemory} (self : StackEffect.StackIp im) : Nat :=
  let octets := (placesOf im.reassemblyRef self.reasm.memory).length
  1000 + self.host.icmp.len.val * icmp.Icmp.dropRound +
    (1 + fictionet_core.Counted.layer.call_time.cost +
      self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
        (40 + octets + self.reasm.count.val + maintenanceHostBound octets self.host.icmp.size.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val
          self.host.v6_len.val self.host.routes6_len.val + roomForErrorBound self.host.icmp.count.val)))

theorem configured_ip_prepare_work {im : IpMemory} (self : StackEffect.StackIp im) (now : U64)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (configuredIpMem im) self now) (configured_ip_prepare_bound self) := by
  obtain ⟨held, _, octets, _⟩ := im.reassemblyLaw self.reasm.memory
  have many : (placesOf im.reassemblyRef self.reasm.memory).length = held.length := by
    rw [placesOf, octets]; rfl
  unfold configured_ip_prepare_bound
  rw [many]
  refine fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare_actual_work
    (configuredIpMem im) self now held.length
    (fun a => ∃ s, im.reassemblyRef.as_ref a = ok s ∧ s.length = held.length) ?_ ?_ ?_ ⟨held, octets, rfl⟩ fits
  · rintro a ⟨s, read, length⟩ bytes run
    rw [← Library.ok_inj (read.symm.trans run), length]
  · rintro a ⟨s, read, length⟩ bytes back run
    obtain ⟨_, _, again, lent, _⟩ := im.reassemblyLaw a
    rw [← (Library.ok_pair_inj (lent.symm.trans run)).1, ← Library.ok_inj (read.symm.trans again), length]
  · rintro ip i t out cost ⟨s, read, length⟩ run
    obtain ⟨left, leaves, same⟩ := Ip.end_slot_octets im.reassemblyLaw read run
    exact ⟨left, leaves, same.trans length⟩

theorem configured_ip_unsent_work {im : IpMemory} (self : StackEffect.StackIp im) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (StackEffect.stackMem im) self now why)
      fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost :=
  fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.work
    (StackEffect.stackMem im) self now why

/-- IP output preparation with the stack's actual storage: the IP prepare
    and unsent bounds are the storage certificates; the Link call bounds remain premises. -/
theorem tx.Stack.prepare_ip_configured_work {im : IpMemory} (self : stackOn! lm im) (H K W : Nat)
    (fits : self.ip.host.icmp.len.val ≤ self.ip.host.icmp.count.val)
    (headerCost : ∀ request, Bounded
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem self.link request) H)
    (knownCost : ∀ (link : lm.State) hop, Bounded
      (fictionet_layer_link.Counted.Link.takes_known lm.mem link hop) K)
    (wantCost : ∀ (link : lm.State) request, Bounded
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
        lm.mem link self.last_now request) W) :
    Bounded (tx.Stack.prepare_ip lm.mem im.mem self)
      (1 + (configured_ip_prepare_bound self.ip + (H + (max (1 + K + W)
        fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost +
        Stack.sync_link_due.cost)))) :=
  tx.Stack.prepare_ip_work self _ H K W _ (configured_ip_prepare_work self.ip self.last_now fits)
    headerCost knownCost wantCost (fun ip why => configured_ip_unsent_work ip self.last_now why)

end fictionet_stack.Counted
