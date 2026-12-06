import Link.Spec.NdHost

/-! # Advertised times as the host takes them

`Link.Nd.Host.advertisedTime x most` (zero stays zero, otherwise at least
100 ms and at most `most`): it is zero exactly when `x` is, and it is at most
`most`. -/

set_option autoImplicit false

namespace LinkLayerNdRecv

open _root_.Link.Nd.Host

/-- An advertised time is zero exactly when the advertisement leaves it
unspecified. -/
theorem advertisedTime_eq_zero {x most : Nat} (positive : 0 < most) :
    advertisedTime x most = 0 ↔ x = 0 := by
  unfold advertisedTime
  by_cases unspecified : x = 0
  · simp [unspecified]
  · simp only [unspecified, ↓reduceIte, iff_false]
    split
    · decide
    · split
      · omega
      · omega

/-- An advertised time is at most `most`. -/
theorem advertisedTime_le (x : Nat) {most : Nat} (floor : 100 ≤ most) :
    advertisedTime x most ≤ most := by
  unfold advertisedTime minAdvertisedTime
  split_ifs <;> omega

end LinkLayerNdRecv
