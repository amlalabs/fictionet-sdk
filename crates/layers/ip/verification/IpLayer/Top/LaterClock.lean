import Aeneas

/-! The later of two clocks, as IP's code picks it (`if at > now { at } else { now }`). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace IpLayerHost

/-- The pick of the later clock is the call's time when the clock is not ahead of it. -/
theorem later_clock_of_le {now at_ : U64} (h : now.val ≤ at_.val) :
    (if at_ > now then (ok at_ : Result U64) else ok now) = ok at_ := by
  split_ifs with later
  · rfl
  · have : ¬ now.val < at_.val := later
    rw [UScalar.eq_of_val_eq (show now.val = at_.val by omega)]

/-- The pick of the later clock is the clock when it is ahead of the call's time or equal to it. -/
theorem later_clock_of_ge {now at_ : U64} (h : at_.val ≤ now.val) :
    (if at_ > now then (ok at_ : Result U64) else ok now) = ok now := by
  split_ifs with later
  · have : now.val < at_.val := later
    omega
  · rfl

/-- The later clock, by value. -/
theorem later_clock_val {now at_ clock : U64}
    (h : (if at_ > now then (ok at_ : Result U64) else ok now) = ok clock) :
    clock.val = max now.val at_.val := by
  split_ifs at h with later
  · rw [← Result.ok_injective h]
    have : now.val < at_.val := later
    omega
  · rw [← Result.ok_injective h]
    have : ¬ now.val < at_.val := later
    omega

end IpLayerHost

#print axioms IpLayerHost.later_clock_of_le
#print axioms IpLayerHost.later_clock_of_ge
#print axioms IpLayerHost.later_clock_val
