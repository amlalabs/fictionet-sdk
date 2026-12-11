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

theorem configured_ip_unsent_work {R MB : Usize} (self : StackDriven.IpState R MB) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (StackEffect.stackMem R MB) self now why)
      fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost :=
  fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.work
    (StackEffect.stackMem R MB) self now why

/-- The related-state preparation composition uses the actual stack storage
    certificate and its constant unsent certificate. Only the uniform
    state-dimension budget and the two Link call bounds remain premises. -/
theorem tx.Stack.prepare_ip_configured_related_work (self : Stack)
    (config : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (e6 : List fictionet_layer_ip.Cidr6)
    (g4 : List U32) (g6 : List U128) (ct : FictionetSpec.Ip.Host.Whole.State → Prop)
    (half : config.reassembly_timeout_ms.val ≤ U64.max / 2) (P H W : Nat)
    (prepareBudget : ∀ ip, RelatedIp config e4 e6 g4 g6 ct ip →
      configured_ip_prepare_bound ip ≤ P)
    (headerCost : ∀ link request, Bounded
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        LinkLayerState.Mem link request) H)
    (wantCost : ∀ link request, Bounded
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        LinkLayerState.Mem link self.last_now request) W)
    (holds : RelatedIp config e4 e6 g4 g6 ct self.ip) :
    Bounded (tx.Stack.prepare_ip self)
      (1 + ((IpLayerExpire.ipBurst configuredIpMem self.ip + 1) *
        (1 + P + H + W +
          fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent.cost) +
        Stack.sync_link_due.cost)) := by
  unfold tx.Stack.prepare_ip
  have prepareCost : ∀ ip, RelatedIp config e4 e6 g4 g6 ct ip → Bounded
      (fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        configuredIpMem ip self.last_now) P :=
    fun ip rel => (configured_ip_prepare_work ip self.last_now).mono (prepareBudget ip rel)
  have loop := tx.Stack.prepare_ip_loop_valid_work self.last_now self.link self.ip none false
    (RelatedIp config e4 e6 g4 g6 ct) (IpLayerExpire.ipBurst configuredIpMem)
    P H W _ prepareCost headerCost wantCost
    (fun ip why => configured_ip_unsent_work ip self.last_now why)
    (related_ip_decreases config e4 e6 g4 g6 ct half self.last_now) holds
  bound_done

end fictionet_stack.Counted
