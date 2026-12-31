import IpLayer.Effect.Constants
import IpLayer.Inv.Reports
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Runs.LeftHops4

/-! # The report of a group goes to the group it names

IP sends an IGMP message to its own destination: the group it joins, or all routers when it leaves one
(RFC 2236 section 3). -/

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

/-- `f` is the report of `call`, from some addresses of the host. -/
def ReportOf (call : MulticastCall) (f : StackBoundary.Frame) : Prop :=
  call.Reportable ∧ ∃ (addrs4 : List Cidr4) (addrs6 : List Cidr6), f = call.frameFrom addrs4 addrs6

/-- An IPv4 report is an IGMP message in one piece. -/
theorem MulticastCall.frameFrom_igmp {call : MulticastCall} {addrs4 : List Cidr4} {addrs6 : List Cidr6}
    (version : byteAt (call.frameFrom addrs4 addrs6).bytes 0 / 16 = 4) :
    let f := call.frameFrom addrs4 addrs6
    v4Protocol f.bytes = 2 ∧ v4FragmentOffset f.bytes = 0 := by
  cases call with
  | join4 | leave4 =>
    simp only [MulticastCall.frameFrom, MulticastCall.octetsFrom]
    exact ⟨igmpPacket_protocol .., by
      rw [igmpPacket_eq, v4FragmentOffset, Witness.be16_eq, show byteAt _ 6 = 64 from rfl, show byteAt _ (6 + 1) = 0 from rfl]⟩
  | join6 | leave6 =>
    simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt] at version

/-- An IPv4 report goes to the group it names. -/
theorem MulticastCall.frameFrom_hop4 {call : MulticastCall} (reportable : call.Reportable) {addrs4 : List Cidr4} {addrs6 : List Cidr6}
    (version : byteAt (call.frameFrom addrs4 addrs6).bytes 0 / 16 = 4) :
    let f := call.frameFrom addrs4 addrs6
    v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes) := by
  cases call with
  | join4 group =>
    have dst := igmpPacket_dst .V2Report nofun ((addrs4.head?.map (·.address)).getD 0#u32) group group
    exact ⟨(congrArg (· / 2 ^ 28) dst).trans reportable.1, (addrOf_v4 group).2.trans (congrArg (natBytes 4) dst.symm)⟩
  | leave4 group =>
    have dst := igmpPacket_dst .Leave nofun ((addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
    exact ⟨(congrArg (· / 2 ^ 28) dst).trans (by rw [IpEffect.igmp_ALL_ROUTERS_eq]; rfl),
      (addrOf_v4 _).2.trans (congrArg (natBytes 4) dst.symm)⟩
  | join6 | leave6 =>
    simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt] at version

end IpLayerTop
