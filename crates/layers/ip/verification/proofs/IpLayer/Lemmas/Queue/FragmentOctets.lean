import IcmpWrite.Helpers
import IpLayer.Lemmas.Addresses6
import IpLayer.Lemmas.Queue.Frames
import IpLayer.Lemmas.SpecFields.HostRules

/-! # What the octets of a fragment say

A fragment is a datagram of its own (RFC 791 section 3.2, RFC 8200 section 4.5) with the addresses, the Type of
Service and, over IPv4, the protocol of the message it is cut from. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

theorem fragmentHeader4_length (b : List UInt8) (offset length checksum : Nat) :
    (fragmentHeader4 b offset length checksum).length = 20 := by
  simp only [fragmentHeader4, List.length_append, length_natBytes]

/-- The fields of a fragment of the IPv4 datagram `b`. -/
structure Fields4 (b f : List UInt8) (length : Nat) : Prop where
  first : byteAt f 0 = 69
  total : v4TotalLength f = 20 + length
  tos : v4Tos f = v4Tos b
  protocol : v4Protocol f = v4Protocol b
  source : v4Src f = v4Src b
  destination : v4Dst f = v4Dst b

theorem fragment4_fields (b : List UInt8) (offset length : Nat) (small : 20 + length < 65536) :
    Fields4 b (fragment4 b offset length) length := by
  have tos : v4Tos b < 256 := Witness.byteAt_lt b 1
  have protocol : v4Protocol b < 256 := Witness.byteAt_lt b 9
  have source : v4Src b < 2 ^ 32 := beNat_lt b 12 4
  have destination : v4Dst b < 2 ^ 32 := beNat_lt b 16 4
  constructor
  · exact (fragment4_octets b offset length).1
  all_goals
    simp [fragment4, fragmentHeader4, v4TotalLength, v4Tos, v4Protocol, v4Src, v4Dst, be32, be16, beNat, byteAt,
        natBytes,
      List.range_succ] at *
    try omega

/-- Its header holds the checksum that is due. -/
theorem fragment4_checksummed (b : List UInt8) (offset length : Nat) :
    (fragment4 b offset length).take 20 = withChecksum ((fragment4 b offset length).take 20) 10 := by
  rw [fragment4, List.take_left' (fragmentHeader4_length _ _ _ _)]
  have zeroed : ∀ checksum with_, overwrite (fragmentHeader4 b offset length checksum) 10 (natBytes 2 with_) =
      fragmentHeader4 b offset length with_ := fun checksum with_ => by
    simp [overwrite, fragmentHeader4, List.take_append, List.drop_append, List.take_of_length_le]
  have zero : natBytes 2 0 = [0, 0] := by decide
  rw [withChecksum, ← zero, zeroed, zeroed]

theorem fragment4_length {b : List UInt8} {offset length : Nat} (inside : 20 + offset + length ≤ b.length) :
    (fragment4 b offset length).length = 20 + length := by
  simp only [fragment4, slice, List.length_append, fragmentHeader4_length, List.length_take, List.length_drop]
  omega

/-- It is well formed, and has no options. -/
theorem fragment4_formed (b : List UInt8) (offset length : Nat) (small : 20 + length < 65536)
    (inside : 20 + offset + length ≤ b.length) :
    WellFormed4 (fragment4 b offset length) ∧ Clean4 (fragment4 b offset length) := by
  have fields := fragment4_fields b offset length small
  have ihl : v4Ihl (fragment4 b offset length) = 5 := by unfold v4Ihl; rw [fields.first]
  have long := fragment4_length inside
  refine ⟨⟨by omega, by rw [fields.first], ihl.ge, by rw [ihl, fields.total]; omega, by rw [fields.total, long], ?_⟩,
    clean4_of_first fields.first⟩
  rw [header4, ihl]
  exact IcmpWrite.checksum_verifies_of_withChecksum _ 10 rfl (by rw [List.length_take]; omega)
    (fragment4_checksummed b offset length)

theorem fragment6_source (b : List UInt8) (identification offset length : Nat) :
    source6 (fragment6 b identification offset length) = natBytes 16 (v6Src b) := by
  simp only [source6, slice, fragment6, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le, length_natBytes,
    List.nil_append, Nat.reduceLeDiff, Nat.reduceSub, List.drop_zero]
  rw [List.take_append_of_le_length (length_natBytes _ _).ge, List.take_of_length_le (length_natBytes _ _).le]

theorem fragment6_destination (b : List UInt8) (identification offset length : Nat) :
    destination6 (fragment6 b identification offset length) = natBytes 16 (v6Dst b) := by
  simp only [destination6, slice, fragment6, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le,
      length_natBytes,
    List.nil_append, Nat.reduceLeDiff, Nat.reduceSub, List.drop_zero]
  rw [List.take_append_of_le_length (length_natBytes _ _).ge, List.take_of_length_le (length_natBytes _ _).le]

/-- The version, the traffic class, the next header and the addresses of a fragment of the IPv6 packet `b`. -/
structure Fields6 (b f : List UInt8) : Prop where
  long : 40 ≤ f.length
  version : v6Version f = 6
  traffic : trafficClass6 f = 0
  next : v6NextHeader f = nhFragment
  source : v6Src f = v6Src b
  destination : v6Dst f = v6Dst b

theorem fragment6_fields (b : List UInt8) (identification offset length : Nat) :
    Fields6 b (fragment6 b identification offset length) := by
  have long : 40 ≤ (fragment6 b identification offset length).length := by
    simp only [fragment6, List.length_append, length_natBytes]
    omega
  refine ⟨long, by rw [v6Version, (fragment6_octets b identification offset length).1],
    by simp [fragment6, trafficClass6, byteAt, natBytes, List.range_succ],
    by simp [fragment6, v6NextHeader, nhFragment, byteAt, natBytes, List.range_succ],
    natBytes16_inj _ _ (beNat_lt _ 8 16) (beNat_lt _ 8 16) ?_, natBytes16_inj _ _ (beNat_lt _ 24 16)
        (beNat_lt _ 24 16) ?_⟩
  · rw [← IpLayerV6.source6_eq _ long, fragment6_source]
  · rw [← IpLayerV6.destination6_eq _ long, fragment6_destination]

end IpLayerQueue.OwedMessage
