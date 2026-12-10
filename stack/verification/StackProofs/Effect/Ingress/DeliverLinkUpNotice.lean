import FictionetStack.Groups.deliver_link_up_notice
import StackProofs.Lemmas.EffectSupport
import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Step.DropTo
import IpLayer.Step.Send

/-! # Link notice delivery readback -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

theorem deliver_link_up_notice_address
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (r : fictionet_interface_packets.AddressReport) :
    deliver_link_up_notice ip now (.Address r) = ok (true, ip) := by
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq]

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
    (ip : StackIp) (now : U64) (p : fictionet_interface_packets.LinkParameters) :
    ∃ ip', deliver_link_up_notice ip now (.Parameters p) = ok (true, ip') ∧
      ip'.reasm = ip.reasm ∧ ip'.host.icmp = ip.host.icmp ∧
      ip'.host.want_wake = ip.host.want_wake := by
  let mem := IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
  have readback : ∃ host, fictionet_layer_ip.Host.link_parameters mem ip.host p = ok host ∧
      host.icmp = ip.host.icmp ∧ host.want_wake = ip.host.want_wake := by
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
      exact ⟨{ ip.host with payload_max := (ip.host.payload_max.1, six), link_mtu6 := cap }, rfl, rfl, rfl⟩
    · rw [ite_eq_right valid]
      exact ⟨ip.host, rfl, rfl, rfl⟩
  obtain ⟨host, run, queue, wake⟩ := readback
  refine ⟨{ ip with host := host }, ?_, rfl, queue, wake⟩
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq,
    run, mem]

theorem deliver_link_up_notice_unreachable
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (hicmp : ip.host.icmp.len = 0#usize) :
    deliver_link_up_notice ip now (.Unreachable u) = ok (true, ip) := by
  -- With no ICMP message owed, dropping those owed to the unresolved hop changes nothing.
  have hloop : fictionet_layer_ip.icmp.Icmp.drop_to_loop
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      ip.host.icmp u.next_hop 0#usize 0#usize =
      ok (ip.host.icmp.queue, ip.host.icmp.bytes, ip.host.icmp.count, ip.host.icmp.size,
        ip.host.icmp.start, ip.host.icmp.len) := by
    rw [fictionet_layer_ip.icmp.Icmp.drop_to_loop]
    simp [hicmp]
  have hu : fictionet_layer_ip.Ip.unreachable
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      ip u.next_hop = ok ip := by
    unfold fictionet_layer_ip.Ip.unreachable fictionet_layer_ip.icmp.Icmp.drop_to
    rw [hloop]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  simp [deliver_link_up_notice,
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq,
    hu]

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire in
/-- Delivering the actual unreachable notice filters just this next hop
from the IP FIFO. A surviving head stays at the front. -/
theorem deliver_link_up_notice_unreachable_filter
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hinv : IpLayerSend.IpInv
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      c e4 e6 g4 g6 ip q) :
    let keep := IpLayerDropTo.Keep u.next_hop
    ∃ ip', deliver_link_up_notice ip now (.Unreachable u) = ok (true, ip') ∧
      ip'.host.now = ip.host.now ∧
      IpLayerSend.IpInv
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        c e4 e6 g4 g6 ip' { q with owed := q.owed.filter keep } ∧
      (∀ entry rest, q.owed = entry :: rest → keep entry = true →
        q.owed.filter keep = entry :: rest.filter keep) := by
  dsimp only
  obtain ⟨ip', hrun, hclock, hinv'⟩ := IpLayerDropTo.unreachable_spec _ c e4 e6 g4 g6 ip q hinv u.next_hop
  refine ⟨ip', ?_, hclock, hinv', ?_⟩
  · simp [deliver_link_up_notice,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive, IpLayerHost.call_time_eq,
      hrun]
  · intro entry rest hhead hkeep
    rw [hhead]
    simp [hkeep]

end StackDifftest

namespace StackEffect

/-- `deliver_link_up_notice`: IP's `arrive` of the notice, and whether IP
answered `Done`. -/
theorem deliver_link_up_notice_eq
    (ip : fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize)
      (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) (record : fictionet_interface_packets.ToIp (Slice U8)) :
    deliver_link_up_notice ip now record = (do
      let (a, ip1) ←
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          ip now record
      match a with
      | .Done => ok (true, ip1)
      | .Up _ => ok (false, ip1)
      | .Held => ok (false, ip1)
      | .Refused _ => ok (false, ip1)) := by
  rfl

end StackEffect
