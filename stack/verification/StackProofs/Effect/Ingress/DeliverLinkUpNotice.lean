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
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

private def afterLowerProgress (ip : StackIp R MB) : StackIp R MB :=
  match ip.retry with
  | some (_, .OnLowerProgress) => { ip with deferred_at := core.num.U64.MAX, retry := none }
  | _ => ip

private theorem lower_progress_eq (ip : StackIp R MB) :
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (StackEffect.stackMem R MB) ip = ok (afterLowerProgress ip) := by
  rcases ip with ⟨host, reasm, deferred, retry⟩
  rcases retry with _ | ⟨hop, kind⟩
  · simp [fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress,
      afterLowerProgress]
  · cases kind
    · simp [fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress,
        afterLowerProgress]
    · simp [fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked, afterLowerProgress]

theorem deliver_link_up_notice_address
    (ip : StackIp R MB) (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice ip now (.Address r) = (do
      let next ← fictionet_layer_ip.Ip.address6 (StackEffect.stackMem R MB) ip
        (Machines.callNow now) r
      ok (true, afterLowerProgress next)) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
    Machines.call_time_eq, lower_progress_eq, StackEffect.stackMem]

/-- The parameter notice updates both the link MTU and the selected IPv6
router before releasing retry work waiting on the lower layer. -/
theorem deliver_link_up_notice_parameters_eq
    (ip : StackIp R MB) (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    deliver_link_up_notice ip now (.Parameters p) = (do
      let host ← fictionet_layer_ip.Host.link_parameters (StackEffect.stackMem R MB) ip.host p
      let next ← fictionet_layer_ip.Ip.router6 (StackEffect.stackMem R MB)
        { ip with host } (Machines.callNow now) p.router
      ok (true, afterLowerProgress next)) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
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
    (ip : StackIp R MB) (now : U64) (p : fictionet_interface_packets.LinkParameters)
    (sameRouter : p.router = ip.host.six.router) :
    ∃ ip', deliver_link_up_notice ip now (.Parameters p) = ok (true, ip') ∧
      ip'.reasm = ip.reasm ∧ ip'.host.icmp = ip.host.icmp ∧
      ip'.host.want_wake = ip.host.want_wake ∧ ip'.host.ident4_wake = ip.host.ident4_wake := by
  let mem := (StackEffect.stackMem R MB)
  have readback : ∃ host, fictionet_layer_ip.Host.link_parameters mem ip.host p = ok host ∧
      host.icmp = ip.host.icmp ∧ host.want_wake = ip.host.want_wake ∧
      host.ident4_wake = ip.host.ident4_wake ∧ host.six = ip.host.six := by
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
      exact ⟨{ ip.host with payload_max := (ip.host.payload_max.1, six), link_mtu6 := cap }, rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right valid]
      exact ⟨ip.host, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨host, run, queue, wake, ident, six⟩ := readback
  refine ⟨afterLowerProgress { ip with host := host }, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deliver_link_up_notice_parameters_eq, run, bind_ok]
    simp [fictionet_layer_ip.Ip.router6, six, sameRouter]
  · unfold afterLowerProgress; split <;> rfl
  · unfold afterLowerProgress; split <;> exact queue
  · unfold afterLowerProgress; split <;> exact wake
  · unfold afterLowerProgress; split <;> exact ident

theorem deliver_link_up_notice_unreachable
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (hicmp : ip.host.icmp.len = 0#usize) :
    deliver_link_up_notice ip now (.Unreachable u) = ok (true, afterLowerProgress
      { ip with
        host := { ip.host with redirect4_set := IpLayerDropTo.holdsPast ip.host u.next_hop }
        failed_v6 := match (generalizing := false) u.next_hop with
          | .V4 _ => ip.failed_v6
          | .V6 _ => u.resolution }) := by
  rw [deliver_unreachable_eq, unreachable_empty ip u.next_hop u.resolution hicmp, Std.bind_ok,
    lower_progress_eq, Std.bind_ok]
  rfl

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- Delivering the actual unreachable notice filters just this next hop
from the IP FIFO and from what the host routes through. A surviving head stays at the front. -/
theorem deliver_link_up_notice_unreachable_filter
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hinv : IpLayerSend.IpInv
      (StackEffect.stackMem R MB)
      c e4 e6 g4 g6 ip q) :
    let keep := IpLayerDropTo.Keep u.next_hop
    ∃ ip', deliver_link_up_notice ip now (.Unreachable u) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧
      IpLayerSend.IpInv
        (StackEffect.stackMem R MB)
        c e4 e6 g4 g6 ip' (IpLayerDropTo.hopLost u.next_hop q) ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  dsimp only
  obtain ⟨ip', hrun, hclock, hinv'⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv u.next_hop u.resolution
  refine ⟨afterLowerProgress ip', ?_, ?_, ?_, ?_⟩
  · simp [deliver_link_up_notice,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, Machines.call_time_eq,
      hrun, lower_progress_eq]
  · unfold afterLowerProgress; split <;> exact hclock
  · unfold afterLowerProgress
    split
    · refine ⟨?_, hinv'.holdNone⟩
      exact { hinv'.toIpInv0 with pmax := hinv'.pmax.frame rfl rfl rfl }
    · exact hinv'
  · intro entry rest hhead hkeep
    rw [hhead]
    simp [hkeep]

end StackDifftest

namespace StackEffect

variable {R MB : Usize}

/-- `deliver_link_up_notice`: IP's `arrive` of the notice, and whether IP
answered `Done`. -/
theorem deliver_link_up_notice_eq
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 MB)
      (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (record : fictionet_interface_packets.ToIp (Slice U8)) :
    deliver_link_up_notice ip now record = (do
      let (a, ip1) ←
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          (StackEffect.stackMem R MB)
          ip now record
      match a with
      | .Done => ok (true, ip1)
      | .Up _ => ok (false, ip1)
      | .Held => ok (false, ip1)
      | .Refused _ => ok (false, ip1)) := by
  rfl

end StackEffect

namespace StackDifftest

variable {R MB : Usize}

/-- A queued notice IP answers `Done` is taken by the stack's delivery. -/
theorem deliver_of_done {ip ip' : StackIp R MB} {now : U64}
    {b : fictionet_interface_packets.ToIp (Slice U8)}
    (arr : (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      (StackEffect.stackMem R MB)).arrive ip now b = ok (.Done, ip')) :
    deliver_link_up_notice ip now b = ok (true, ip') := by
  have arr' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.stackMem R MB) ip now b = ok (.Done, ip') := arr
  rw [StackEffect.deliver_link_up_notice_eq, arr', bind_ok]
  rfl

end StackDifftest
