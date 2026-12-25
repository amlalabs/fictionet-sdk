import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # The IPv4 datagram an owed frame carries, by name

`OwedFrameOk` says an owed frame that is not IPv6 carries an atomic IPv4
datagram; `OwedIpv4` names those facts, in the definition's order and with its
text. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

/-- The facts of the IPv4 datagram `d` an owed frame `f` carries, by name. -/
structure OwedIpv4 (f : StackBoundary.Frame) (d : Ipv4Datagram) : Prop where
  meaning : ipv4Meaning f.bytes false true = some d
  df : d.header.df = true
  mf : d.header.mf = false
  offset_zero : d.header.fragmentOffset.toNat = 0

/-- The datagram of an owed IPv4 frame, read by name. -/
theorem owed_ipv4 {f : StackBoundary.Frame}
    (h : ∃ d, ipv4Meaning f.bytes false true = some d ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0) :
    ∃ d, OwedIpv4 f d := by
  obtain ⟨d, meaning, df, mf, offset_zero⟩ := h
  exact ⟨d, { meaning := meaning, df := df, mf := mf, offset_zero := offset_zero }⟩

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

theorem owedHeader4_of {b : List UInt8} {sending ts : Bool} {d : Ipv4Datagram}
    (meaning : ipv4Meaning b sending ts = some d) (version : byteAt b 0 / 16 = 4)
    (ihl : d.header.ihl.toNat = 5) (df : d.header.df = true) : OwedHeader4 b := by
  refine fun _ => ⟨first_octet meaning version ihl, ?_⟩
  unfold ipv4Meaning at meaning; dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning; exact df
    · cases meaning
  · cases meaning

theorem encoded6_shape {cfg : Ipv6Config} {packet : Ipv6Packet} {b : List UInt8} (encodes : Ipv6Encodes cfg packet b) :
    b.length ≥ 40 ∧ v6Version b = 6 := by
  have meaning := encodes.2.2.1
  unfold ipv6Meaning at meaning
  by_cases whole : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6
  · exact ⟨whole.1, whole.2.2⟩
  · simp [whole] at meaning

/-- An IPv6 packet is no IPv4 message. -/
theorem owedHeader4_of_ipv6 {cfg : Ipv6Config} {packet : Ipv6Packet} {b : List UInt8} (encodes : Ipv6Encodes cfg packet b)
    (version : byteAt b 0 / 16 = 4) : OwedHeader4 b := by
  have six := (encoded6_shape encodes).2
  unfold v6Version at six
  omega

/-- A datagram with no options has none that is wrong. -/
theorem clean4_of_first {b : List UInt8} (first : byteAt b 0 = 69) : FictionetSpec.Ip.Host.Clean4 b := by
  have none_ : (header4 b).drop 20 = [] := by
    apply List.drop_eq_nil_of_le
    unfold header4 v4Ihl
    rw [first]
    simp
  unfold Clean4 optionsFault4 routeOpen4
  rw [none_]
  constructor
  · simp [optionFault, FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]
  · simp [FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]

end IpLayerSend
