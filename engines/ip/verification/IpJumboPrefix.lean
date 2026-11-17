import IpPacketPrefix

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- A successful Hop-by-Hop option walk has validated the Jumbo Payload
field located by the preliminary packet-bound lookup (RFC 2675 section 3). -/
theorem validated_jumbo_large (cfg : Ipv6Config) (headerStart pos : Nat)
    (area : Bytes) (field value : Nat)
    (stop : (walkOptions cfg true headerStart 0 pos area).stop = none)
    (found : findJumboPayload pos area = some (field, value)) :
    65535 < value := by
  induction pos, area using findJumboPayload.induct with
  | case1 pos => simp [findJumboPayload] at found
  | case2 pos t rest zero ih =>
    cases rest with
    | nil => simp [findJumboPayload, zero] at found
    | cons u tail =>
      apply ih
      · simpa [walkOptions, zero] using stop
      · simpa [findJumboPayload, zero] using found
  | case3 pos t zero => simp [findJumboPayload, zero] at found
  | case4 pos t zero len data over => simp [findJumboPayload, zero, over] at found
  | case5 pos t zero len data over jumbo =>
    have pair : (pos, be32 data 0) = (field, value) := by
      simpa [findJumboPayload, zero, over, jumbo] using found
    have four : len.toNat = 4 := by
      by_contra bad
      simp [walkOptions, over, jumbo, bad] at stop
    have bytes : be32 (data.take 4) 0 = be32 data 0 := by
      simp only [be32_eq, byteAt_take data 4 0 (by omega),
        byteAt_take data 4 1 (by omega), byteAt_take data 4 2 (by omega),
        byteAt_take data 4 3 (by omega)]
    have large : ¬ be32 data 0 ≤ 65535 := by
      intro small
      have fit : ¬ 4 > data.length := by omega
      simp [walkOptions, jumbo, four, fit, bytes, small] at stop
    have valueEq : be32 data 0 = value := congrArg Prod.snd pair
    omega
  | case6 pos t zero len data over jumbo ih =>
    apply ih
    · simp only [walkOptions, zero, over, reduceIte] at stop
      split at stop
      · exact stop
      · split at stop
        · split at stop
          · simp at stop
          · exact stop
        · split at stop
          · exact stop
          · simp at stop
    · simpa [findJumboPayload, zero, over, jumbo] using found

#print axioms validated_jumbo_large

end IpSpec.Interface
