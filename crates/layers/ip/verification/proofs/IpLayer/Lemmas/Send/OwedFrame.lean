import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.SpecFields.Meaning4

/-! # The header of an owed frame

An IPv4 datagram with no options starts with the octet 0x45, which `OwedFrameOk` asks of an owed ICMPv4 message, and
an IPv6 packet is none. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

/-- A read IPv4 datagram with no options starts with the octet 0x45. -/
theorem first_octet {b : List UInt8} {sending ts : Bool} {d : Ipv4Datagram}
    (meaning : ipv4Meaning b sending ts = some d) (version : byteAt b 0 / 16 = 4)
    (ihl : d.header.ihl.toNat = 5) : byteAt b 0 = 69 := by
  unfold ipv4Meaning at meaning; dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning
      simp only [BitVec.toNat_ofNat] at ihl
      unfold v4Ihl at ihl
      omega
    · cases meaning
  · cases meaning

theorem owedHeader_of {b : List UInt8} {sending ts : Bool} {d : Ipv4Datagram}
    (meaning : ipv4Meaning b sending ts = some d) (version : byteAt b 0 / 16 = 4)
    (ihl : d.header.ihl.toNat = 5) (last : d.header.mf = false) : OwedHeader b :=
  ⟨fun _ _ => ⟨first_octet meaning version ihl, fun more => by
    rw [← (IpLayerTop.meaning4_reads meaning).2.2.2.1, last] at more; cases more⟩, fun six => by omega⟩

theorem encoded6_shape {cfg : Ipv6Config} {packet : Ipv6Packet} {b : List UInt8} (encodes : Ipv6Encodes cfg packet b) :
    b.length ≥ 40 ∧ v6Version b = 6 := by
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  by_cases whole : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6
  · exact ⟨whole.1, whole.2.2⟩
  · simp [whole] at meaning

end IpLayerSend
