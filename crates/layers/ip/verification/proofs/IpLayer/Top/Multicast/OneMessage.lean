import IpLayer.Top.HostMessage
import IpLayer.Lemmas.SpecFields.Meaning4
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.WriteMldPacket

/-! An IGMP or MLD message leaves in one frame, so it counts as one message owed. It goes to a group. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open IpLayerTop IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerMulticast

theorem igmpPacket_ends (kind : Igmp2Kind) (src dst group : U32) (hop : List UInt8) :
    endsMessage ⟨hop, igmpPacket kind src dst group, 0⟩ = true := by
  simp [endsMessage, igmpPacket, withChecksum, overwrite, byteAt, v4MF]

theorem mldPacket_ends (kind : Mld2RecordType) (src group : U128) (hop : List UInt8) :
    endsMessage ⟨hop, mldPacket kind src group, 0⟩ = true := by
  simp [endsMessage, mldPacket, byteAt, v6NextHeader]

theorem igmpPacket_dst (kind : igmp.Kind) (notQuery : kind ≠ .Query) (src dst group : U32) :
    v4Dst (igmpPacket (igmpKindOf kind) src dst group) = dst.val := by
  obtain ⟨d, read⟩ := igmpPacket_read kind notQuery src dst group
  have long : 20 ≤ (igmpPacket (igmpKindOf kind) src dst group).length := by rw [igmpPacket_length]; decide
  have octets := (meaning4_reads read.encodes.2.2.2.2).2.2.1
  rw [read.destination, destination4, slice4_word (by omega) (wireDestination4_val _)] at octets
  rw [← wireDestination4_val]
  exact natBytes4_inj _ _ (UScalar.hBounds _) dst.hBounds octets

theorem igmpPacket_own (kind : igmp.Kind) (notQuery : kind ≠ .Query) (src : U32) {dst : U32} (group : U32)
    (multicast : dst.val / 2 ^ 28 = 14) : HostMessage (igmpPacket (igmpKindOf kind) src dst group) :=
  .igmp (igmpPacket_version ..) (by rw [igmpPacket_length]; decide)
    (by rw [igmpPacket_eq, v4FragmentOffset, Ipv4Decode.be16_eq, show byteAt _ 6 = 64 from rfl,
      show byteAt _ (6 + 1) = 0 from rfl]) (by rwa [igmpPacket_dst kind notQuery]) (igmpPacket_protocol ..)

theorem mldPacket_own (kind : Mld2RecordType) (src group : U128) : HostMessage (mldPacket kind src group) :=
  .mld (by simp [mldPacket, byteAt]) (by rw [mldPacket_length]; decide) (by simp [mldPacket, byteAt, v6NextHeader])
    (by simp [mldPacket, byteAt, natBytes, mldAllMldv2Routers])

end IpLayerMulticast
