import IpLayer.Effect.Constants
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Runs.OwedHops4

/-! # The message of a group call goes to the group it names

IP sends an IGMP message to its own destination: the group it joins, or all routers when it leaves one
(RFC 2236 section 3). So a group call keeps `OwedHops4` (`OwedHops4.group`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerWire IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

private theorem igmpPacket_dst (kind : igmp.Kind) (notQuery : kind ≠ .Query) (src dst group : U32) :
    v4Dst (igmpPacket (igmpKindOf kind) src dst group) = dst.val := by
  obtain ⟨d, read⟩ := igmpPacket_read kind notQuery src dst group
  have long : 20 ≤ (igmpPacket (igmpKindOf kind) src dst group).length := by rw [igmpPacket_length]; decide
  have octets := (meaning4_reads read.encodes.2.2.2.2).2.2.1
  rw [read.destination, destination4, slice4_word (by omega) (wireDestination4_val _)] at octets
  rw [← wireDestination4_val]
  exact natBytes4_inj _ _ (UScalar.hBounds _) dst.hBounds octets

/-- An IPv4 message of a group call goes to the group it names. -/
theorem MulticastCall.frameFrom_hop4 {call : MulticastCall} {mtu : Usize} {old4 new4 : List U32} {old6 new6 : List U128}
    {addrs4 : List Cidr4} {addrs6 : List Cidr6} (yes : call.Tables mtu old4 old6 true new4 new6)
    (version : byteAt (call.frameFrom addrs4 addrs6).bytes 0 / 16 = 4) :
    let f := call.frameFrom addrs4 addrs6
    v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes) := by
  cases call with
  | join4 group =>
    have dst := igmpPacket_dst .V2Report nofun ((addrs4.head?.map (·.address)).getD 0#u32) group group
    have reportable : igmpReportableGroup group.bv := by cases yes.1 <;> assumption
    exact ⟨(congrArg (· / 2 ^ 28) dst).trans reportable.1, (addrOf_v4 group).2.trans (congrArg (natBytes 4) dst.symm)⟩
  | leave4 group =>
    have dst := igmpPacket_dst .Leave nofun ((addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
    exact ⟨(congrArg (· / 2 ^ 28) dst).trans (by rw [IpEffect.igmp_ALL_ROUTERS_eq]; rfl),
      (addrOf_v4 _).2.trans (congrArg (natBytes 4) dst.symm)⟩
  | join6 | leave6 =>
    simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt] at version

/-- An IPv4 message that a group call makes goes to a group, and to that station. -/
theorem IpSettingStep.group_hop4 {c₀ : Config} {st st' : IpEvolvedState} {change : IpGroupCall} {f : StackBoundary.Frame}
    (step : IpSettingStep c₀ st (.group change) st') (made : f ∈ change.born.toList)
    (version : byteAt f.bytes 0 / 16 = 4) :
    v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes) := by
  obtain ⟨tables, -, born, -⟩ := step
  replace made : change.born = some f := Option.mem_toList.mp made
  rw [born, IpGroupCall.bornIn] at made
  split at made
  · rename_i yes
    cases made
    exact MulticastCall.frameFrom_hop4 (yes.1 ▸ tables) version
  · cases made

/-- A group call keeps the hops. -/
theorem OwedHops4.group {c₀ : Config} {log : List IpNativeRoutedEv} {st st' : IpEvolvedState} {change : IpGroupCall}
    (hops : OwedHops4 c₀ log st) (step : IpSettingStep c₀ st (.group change) st') :
    OwedHops4 c₀ (log ++ [.evolved (.setting (.group change))]) st' := by
  have goes := fun f inside (four : Owed4 f) => step.group_hop4 (f := f) inside four.version
  obtain ⟨-, -, born, rfl⟩ := step
  exact hops.made ⟨rfl, rfl, rfl⟩ ((change.state_owed st).trans (by rw [← born]; rfl)) fun f inside four =>
    .inl (goes f inside four)

end IpLayerTop
