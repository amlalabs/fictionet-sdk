import StackProofs.Acceptance.OnMemory
import StackWork.Loops.PrepareIp
import IpWork.PrepareActual
import IpWork.ConstantCalls

/-! # IP preparation work with the stack's configured storage -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_ip.Counted
set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace fictionet_stack.Counted

private abbrev configuredIpMem (R MB : Usize) :=
  StackEffect.stackMem R MB

/-- The existing IP preparation bound with the stack's configured byte arena. -/
noncomputable def configured_ip_prepare_bound {R MB : Usize} (self : StackEffect.StackIp R MB) : Nat :=
  1000 + self.host.icmp.len.val * icmp.Icmp.dropRound +
    (1 + fictionet_core.Counted.layer.call_time.cost +
      self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
        (40 + R.val + self.reasm.count.val + maintenanceHostBound R.val self.host.icmp.size.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val
          self.host.v6_len.val self.host.routes6_len.val + roomForErrorBound self.host.icmp.count.val)))

theorem configured_ip_prepare_work {R MB : Usize} (self : StackEffect.StackIp R MB) (now : U64)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (configuredIpMem R MB) self now) (configured_ip_prepare_bound self) := by
  unfold configured_ip_prepare_bound
  apply fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare_actual_work
    (configuredIpMem R MB) self now R.val
  · intro a bytes run
    have he : ok a.to_slice = ok bytes := run
    rw [ok.injEq] at he
    rw [← he]
    exact (Array.length_to_slice a).le
  · intro a bytes back run
    have he : ok (Array.to_slice_mut a) = ok (bytes, back) := run
    rw [ok.injEq] at he
    have hs := congrArg Prod.fst he
    change Array.to_slice a = bytes at hs
    rw [← hs]
    exact (Array.length_to_slice a).le
  · exact fits

theorem configured_ip_unsent_work {R MB : Usize} (self : StackEffect.StackIp R MB) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (StackEffect.stackMem R MB) self now why)
      fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost :=
  fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.work
    (StackEffect.stackMem R MB) self now why

/-- IP output preparation with the stack's actual storage: the IP prepare
    and unsent bounds are the storage certificates; the Link call bounds remain premises. -/
theorem tx.Stack.prepare_ip_configured_work {R MB : Usize} (self : stackOn! lm R MB) (H K W : Nat)
    (fits : self.ip.host.icmp.len.val ≤ self.ip.host.icmp.count.val)
    (headerCost : ∀ request, Bounded
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem self.link request) H)
    (knownCost : ∀ (link : lm.State) hop, Bounded
      (fictionet_layer_link.Counted.Link.takes_known lm.mem link hop) K)
    (wantCost : ∀ (link : lm.State) request, Bounded
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
        lm.mem link self.last_now request) W) :
    Bounded (tx.Stack.prepare_ip lm.mem self)
      (1 + (configured_ip_prepare_bound self.ip + (H + (max (1 + K + W)
        fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost +
        Stack.sync_link_due.cost)))) :=
  tx.Stack.prepare_ip_work self _ H K W _ (configured_ip_prepare_work self.ip self.last_now fits)
    headerCost knownCost wantCost (fun ip why => configured_ip_unsent_work ip self.last_now why)

end fictionet_stack.Counted
