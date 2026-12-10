import StackWork.Loops.PrepareIp
import IpWork.PrepareActual
import IpWork.ConstantCalls

/-! # IP preparation work with the stack's configured storage -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_ip.Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev configuredIpMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

/-- The existing IP preparation bound with the stack's fixed byte arena. -/
noncomputable def configured_ip_prepare_bound (self : StackDriven.IpState) : Nat :=
  1000 + self.host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 +
    path_payload6.cost + icmp.Icmp.front.cost + icmp.Icmp.pop.cost) +
    (1 + fictionet_core.Counted.layer.call_time.cost +
      self.reasm.count.val * (1 + reasm.Reassembly.expired.cost +
        (40 + 7280 + self.reasm.count.val + maintenanceHostBound 7280 self.host.icmp.size.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val
          self.host.v6_len.val self.host.routes6_len.val)))

theorem configured_ip_prepare_work (self : StackDriven.IpState) (now : U64) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      configuredIpMem self now) (configured_ip_prepare_bound self) := by
  unfold configured_ip_prepare_bound
  apply fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare_actual_work
    configuredIpMem self now 7280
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

theorem configured_ip_unsent_work (self : StackDriven.IpState) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      configuredIpMem self now why)
      fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost :=
  fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.work
    configuredIpMem self now why

end fictionet_stack.Counted
