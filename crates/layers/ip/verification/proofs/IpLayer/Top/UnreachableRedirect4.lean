import IpLayer.Top.HostView
import IpLayer.Step.DropTo
import IpLayer.Lemmas.Arrive.ReportMoves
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

/-- An unreachable-next-hop notice drops any IPv4 Redirect through that hop and keeps any other. -/
theorem arrive_unreachable_redirect4 {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {notice : fictionet_interface_packets.AddressUnreachable (Slice U8)} {taken}
    (run : (Takes mem).arrive ip now (.Unreachable notice) = ok (taken, next)) :
    Keeps (fun view after => after.redirect4 = IpLayerDropTo.redirectPast (addrOf notice.next_hop) view.redirect4)
      mem ip next := by
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  obtain ⟨_, _, given, silence, last, -⟩ := IpEffect.arrive_unreachable_ran run
  obtain ⟨left, -, rfl⟩ := IpLayerDropTo.unreachable_ran given
  refine ⟨after, read, ?_⟩
  dsimp only
  rw [read.redirect4, reads.redirect4, lower_progress_host last, (IpLayerMoves.ip_silence_moves silence).moves.host.keeps]
  exact IpLayerDropTo.redirOf_past ip.host notice.next_hop left

/-- That the lookup of an IPv6 hop was given up leaves the host's routing: no router was silent. -/
theorem arrive_unreachable6_routing {mem : Mem} {ip next : IpState} {now : U64} {hop : Std.Array U8 16#usize} {packet : Slice U8}
    {taken} (run : (Takes mem).arrive ip now (.Unreachable { next_hop := .V6 hop, reason := .PlaceNeeded, packet }) = ok (taken, next)) :
    routing next.host = routing ip.host := by
  obtain ⟨_, _, given, silence, last, -⟩ := IpEffect.arrive_unreachable_ran run
  obtain ⟨_, -, rfl⟩ := IpLayerDropTo.unreachable_ran given
  simp only [IpEffect.afterSilence, IpEffect.isNoAnswer, Bool.false_eq_true, ↓reduceIte] at silence
  cases Library.ok_inj silence
  rw [lower_progress_host last]
  unfold IpLayerDropTo.gaveUp
  dsimp only
  rw [IpLayerDropTo.holdsPast_v6]
  rfl

#print axioms arrive_unreachable6_routing

end IpLayerTop
