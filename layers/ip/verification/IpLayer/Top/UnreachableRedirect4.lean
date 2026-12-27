import IpLayer.Top.HostView
import IpLayer.Step.DropTo
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.SendKeepsRouting

/-! # What an unreachable-next-hop notice leaves of the Redirect in force

Delivering `ToIp::Unreachable` drops any IPv4 Redirect through that hop and keeps any other,
stated on `IpReads` (`IpHostView.redirect4`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

/-- All that the notice changes of the host. -/
private theorem arrive_unreachable_host {mem : Mem} {ip next : IpState} {now : U64}
    {notice : fictionet_interface_packets.AddressUnreachable (Slice U8)} {taken}
    (run : (Takes mem).arrive ip now (.Unreachable notice) = ok (taken, next)) :
    ∃ left, next.host = { ip.host with icmp := left, redirect4_set := IpLayerDropTo.holdsPast ip.host notice.next_hop } := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Unreachable notice) = ok (taken, next) at run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  obtain ⟨mid, unr, run⟩ := Library.bind_ok_inv run
  obtain ⟨reached, prog, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  obtain ⟨left, _, rfl⟩ := IpLayerDropTo.unreachable_ran unr
  refine ⟨left, ?_⟩
  rcases IpEffect.ip_lower_progress_effect mem _ with kept | clear
  · rw [Library.ok_inj (prog.symm.trans kept)]; rfl
  · rw [Library.ok_inj (prog.symm.trans clear)]; rfl

/-- An unreachable-next-hop notice drops any IPv4 Redirect through that hop and keeps any other. -/
theorem arrive_unreachable_redirect4 {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {notice : fictionet_interface_packets.AddressUnreachable (Slice U8)} {taken}
    (run : (Takes mem).arrive ip now (.Unreachable notice) = ok (taken, next)) :
    Keeps (fun view after => after.redirect4 = IpLayerDropTo.redirectPast (addrOf notice.next_hop) view.redirect4)
      mem ip next := by
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  obtain ⟨left, hostEq⟩ := arrive_unreachable_host run
  refine ⟨after, read, ?_⟩
  dsimp only
  rw [read.redirect4, reads.redirect4, hostEq]
  exact IpLayerDropTo.redirOf_past ip.host notice.next_hop left

/-- That an IPv6 hop is unreachable leaves the host's routing. -/
theorem arrive_unreachable6_routing {mem : Mem} {ip next : IpState} {now : U64} {hop : Std.Array U8 16#usize} {packet : Slice U8}
    {taken} (run : (Takes mem).arrive ip now (.Unreachable { next_hop := .V6 hop, packet }) = ok (taken, next)) :
    routing next.host = routing ip.host := by
  obtain ⟨_, host⟩ := arrive_unreachable_host run
  rw [host, IpLayerDropTo.holdsPast_v6]
  rfl

#print axioms arrive_unreachable6_routing

end IpLayerTop
