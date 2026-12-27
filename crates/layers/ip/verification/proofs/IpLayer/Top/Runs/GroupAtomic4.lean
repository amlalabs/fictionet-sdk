import IpLayer.Lemmas.Id4.IdsStep
import IpLayer.Top.Form.Settings
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.WriteMldPacket
import IpLayer.Top.Runs.Answers4

/-! # The message of a group call draws no Identification

An IGMP message goes with Don't Fragment set and whole, so it is atomic (RFC 6864 section 4), and an MLD message is
no IPv4 datagram (`IpGroupCall.bornIn_atomic`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerHost IpLayerWire IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

private theorem igmpPacket_atomic (kind : igmp.Kind) (notQuery : kind ≠ .Query) (src dst group : U32) {stamps : Bool}
    {d : Ipv4Datagram} (read : ipv4Meaning (igmpPacket (igmpKindOf kind) src dst group) false stamps = some d) :
    Ipv4Atomic d := by
  obtain ⟨sent, made⟩ := igmpPacket_read kind notQuery src dst group
  have made4 := made.encodes.2.2.2.2
  obtain ⟨-, -, -, mf, offset, -⟩ := meaning4_reads read
  obtain ⟨-, -, -, mf', offset', -⟩ := meaning4_reads made4
  exact ⟨(meaning4_kind read).2.2.trans ((meaning4_kind made4).2.2.symm.trans made.atomic.1),
    mf.trans (mf'.symm.trans made.atomic.2.1), offset.trans (offset'.symm.trans made.atomic.2.2)⟩

private theorem frameFrom_atomic (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) {d : Ipv4Datagram}
    (read : Whole.owedDatagram4 ipChoices (call.frameFrom addrs4 addrs6) = some d) : Ipv4Atomic d := by
  unfold Whole.owedDatagram4 at read
  split at read
  · cases read
  · rename_i four
    split at read
    · rename_i got
      split at read <;> cases read
      cases call with
      | join4 => exact igmpPacket_atomic .V2Report nofun _ _ _ got
      | leave4 => exact igmpPacket_atomic .Leave nofun _ _ _ got
      | join6 | leave6 =>
        exact absurd (decide_eq_true ⟨by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket_length],
          by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt]⟩) four
    · cases read

/-- What a group call leaves owed draws no Identification. -/
theorem IpGroupCall.bornIn_atomic (change : IpGroupCall) (st : IpEvolvedState) :
    ∀ f ∈ (change.bornIn st).toList, ∀ d, Whole.owedDatagram4 ipChoices f = some d → Ipv4Atomic d := by
  intro f born d read
  unfold IpGroupCall.bornIn at born
  split at born <;> cases born
  · exact frameFrom_atomic _ _ _ read
  · contradiction

end IpLayerTop
