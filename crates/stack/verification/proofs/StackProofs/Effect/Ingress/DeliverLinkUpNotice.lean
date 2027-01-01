import FictionetStack.Groups.deliver_link_up_notice
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Stack.DrainNotice
import CallTime
import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Step.DropTo
import IpLayer.Step.Send

/-! # Link notice delivery readback -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory}

private def afterLowerProgress (ip : StackIp im) : StackIp im :=
  match ip.retry with
  | some (_, .OnLowerProgress) => { ip with deferred_at := core.num.U64.MAX, retry := none }
  | _ => ip

private theorem lower_progress_eq (ip : StackIp im) :
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
      (StackEffect.stackMem im) ip = ok (afterLowerProgress ip) := by
  rcases ip with ⟨host, reasm, deferred, retry⟩
  rcases retry with _ | ⟨hop, kind⟩
  · simp [fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress,
      afterLowerProgress]
  · cases kind
    · simp [fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress,
        afterLowerProgress]
    · simp [fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked, afterLowerProgress]

theorem deliver_link_up_notice_address
    (ip : StackIp im) (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice im.mem ip now (.Address r) = (do
      let next ← fictionet_layer_ip.Ip.address6 (StackEffect.stackMem im) ip
        (Machines.callNow now) r
      ok (true, afterLowerProgress next)) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, lower_progress_eq, StackEffect.stackMem]

/-- The parameter notice updates both the link MTU and the selected IPv6
router before releasing retry work waiting on the lower layer. -/
theorem deliver_link_up_notice_parameters_eq
    (ip : StackIp im) (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    deliver_link_up_notice im.mem ip now (.Parameters p) = (do
      let host ← fictionet_layer_ip.Host.link_parameters (StackEffect.stackMem im) ip.host p
      let next ← fictionet_layer_ip.Ip.router6 (StackEffect.stackMem im)
        { ip with host } (Machines.callNow now) p.router
      ok (true, afterLowerProgress next)) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, lower_progress_eq, StackEffect.stackMem]

private theorem payload_limits_exists (mtu : Usize) :
    ∃ sizes, fictionet_layer_ip.payload_limits mtu = ok sizes := by
  have length (n : Usize) : ∃ bytes, fictionet_interface_datagrams.length n = ok bytes := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  have select (a b : Usize) : (if a < b then ok a else ok b) = ok (if a < b then a else b) := by
    split <;> rfl
  have max4 : (65535#usize - 20#usize : Result Usize) = ok 65515#usize := by
    obtain ⟨below, run, value⟩ := ok_of_spec
      (Usize.sub_spec (x := 65535#usize) (y := 20#usize) (by scalar_tac))
    have : below = 65515#usize := by scalar_tac
    rwa [this] at run
  unfold fictionet_layer_ip.payload_limits fictionet_layer_ip.LENGTH_MAX
    fictionet_layer_ip.v4.HEADER fictionet_layer_ip.v6.HEADER
    fictionet_proto_ip.ipv4.HEADER_MIN fictionet_proto_ip.ipv6.HEADER
  simp only [lift, Std.bind_ok, max4]
  rw [select, Std.bind_ok]
  obtain ⟨four, hfour⟩ := length _
  rw [hfour, Std.bind_ok, select, Std.bind_ok]
  obtain ⟨six, hsix⟩ := length _
  rw [hsix, Std.bind_ok]
  exact ⟨(four, six), rfl⟩

theorem deliver_link_up_notice_parameters
    (ip : StackIp im) (now : U64) (p : fictionet_interface_packets.LinkParameters)
    (sameRouter : p.router = ip.host.six.router) :
    ∃ ip', deliver_link_up_notice im.mem ip now (.Parameters p) = ok (true, ip') ∧
      ip'.reasm = ip.reasm ∧ ip'.host.icmp = ip.host.icmp ∧
      ip'.host.want_wake = ip.host.want_wake := by
  let mem := (StackEffect.stackMem im)
  have readback : ∃ host, fictionet_layer_ip.Host.link_parameters mem ip.host p = ok host ∧
      host.icmp = ip.host.icmp ∧ host.want_wake = ip.host.want_wake ∧
      host.six = ip.host.six := by
    unfold fictionet_layer_ip.Host.link_parameters
    simp only [lift, Std.bind_ok]
    by_cases valid : (UScalar.cast .Usize p.link_mtu : Usize) ≥ fictionet_layer_ip.v6.MTU_MIN
    · rw [ite_eq_left valid]
      let cap : U32 := if p.link_mtu > (UScalar.cast .U32 ip.host.config.mtu : U32)
        then UScalar.cast .U32 ip.host.config.mtu else p.link_mtu
      have capRead : (if p.link_mtu > (UScalar.cast .U32 ip.host.config.mtu : U32)
          then ok (UScalar.cast .U32 ip.host.config.mtu) else ok p.link_mtu) = ok cap := by
        unfold cap
        split <;> rfl
      rw [capRead, Std.bind_ok]
      let mtu : Usize := if cap = 0#u32 then ip.host.config.mtu else UScalar.cast .Usize cap
      have mtuRead : fictionet_layer_ip.Host.mtu6 mem { ip.host with link_mtu6 := cap } = ok mtu := by
        unfold fictionet_layer_ip.Host.mtu6 mtu
        split <;> rfl
      rw [mtuRead, Std.bind_ok]
      obtain ⟨⟨_, six⟩, hsize⟩ := payload_limits_exists mtu
      rw [hsize, Std.bind_ok]
      exact ⟨{ ip.host with payload_max := (ip.host.payload_max.1, six), link_mtu6 := cap }, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right valid]
      exact ⟨ip.host, rfl, rfl, rfl, rfl⟩
  obtain ⟨host, run, queue, wake, six⟩ := readback
  refine ⟨afterLowerProgress { ip with host := host }, ?_, ?_, ?_, ?_⟩
  · rw [deliver_link_up_notice_parameters_eq, run, bind_ok]
    simp [fictionet_layer_ip.Ip.router6, six, sameRouter]
  · unfold afterLowerProgress; split <;> rfl
  · unfold afterLowerProgress; split <;> exact queue
  · unfold afterLowerProgress; split <;> exact wake

end StackDifftest
