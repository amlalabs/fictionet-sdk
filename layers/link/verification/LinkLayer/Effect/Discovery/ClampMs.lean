import FictionetLayerLink.Groups.nd_MIN_ADVERTISED_MS
import Link.Spec.NdHost

/-! # `discovery::clamp_ms`, the one place proofs read it

`clamp_ms value most` is an advertised time of `value` milliseconds kept
within `nd::MIN_ADVERTISED_MS` (100) and `most`; zero (unspecified) stays
zero. A Router Advertisement's Reachable Time and Retrans Timer go through
it.

`clamp_ms_eq` states a call as `clampMs`. It is the only proof that unfolds
`discovery.clamp_ms`. `clampMs_val` reads the value as the spec's
`Link.Nd.Host.advertisedTime`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- What `clamp_ms value most` answers. -/
def clampMs (value : U32) (most : U64) : U64 :=
  if UScalar.cast .U64 value = 0#u64 then 0#u64
  else if UScalar.cast .U64 value < nd.MIN_ADVERTISED_MS then nd.MIN_ADVERTISED_MS
  else if UScalar.cast .U64 value > most then most
  else UScalar.cast .U64 value

/-- The effect lemma of `discovery::clamp_ms`, the only proof that unfolds it. -/
theorem clamp_ms_eq (value : U32) (most : U64) :
    discovery.clamp_ms value most = ok (clampMs value most) := by
  unfold discovery.clamp_ms clampMs
  simp only [lift, Std.bind_ok]
  split_ifs <;> rfl

/-- `clampMs` is the spec's `advertisedTime`. -/
theorem clampMs_val (value : U32) (most : U64) :
    (clampMs value most).val = _root_.Link.Nd.Host.advertisedTime value.val most.val := by
  have hcast : (UScalar.cast .U64 value).val = value.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have hmin : nd.MIN_ADVERTISED_MS.val = 100 := by simp [nd.MIN_ADVERTISED_MS]
  have hzero : UScalar.cast .U64 value = 0#u64 ↔ value.val = 0 := by
    constructor
    · intro h; rw [← hcast, h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [hcast, h]; rfl)
  unfold clampMs _root_.Link.Nd.Host.advertisedTime _root_.Link.Nd.Host.minAdvertisedTime
  by_cases h0 : value.val = 0
  · rw [ite_eq_left (hzero.mpr h0), ite_eq_left h0]; rfl
  · rw [ite_eq_right (fun h => h0 (hzero.mp h)), ite_eq_right h0]
    by_cases hlo : value.val < 100
    · rw [ite_eq_left (show UScalar.cast .U64 value < nd.MIN_ADVERTISED_MS by
        show (UScalar.cast .U64 value).val < nd.MIN_ADVERTISED_MS.val; omega), ite_eq_left hlo, hmin]
    · rw [ite_eq_right (show ¬ UScalar.cast .U64 value < nd.MIN_ADVERTISED_MS by
        show ¬ (UScalar.cast .U64 value).val < nd.MIN_ADVERTISED_MS.val; omega), ite_eq_right hlo]
      by_cases hhi : most.val < value.val
      · rw [ite_eq_left (show UScalar.cast .U64 value > most by
          show most.val < (UScalar.cast .U64 value).val; omega), ite_eq_left hhi]
      · rw [ite_eq_right (show ¬ UScalar.cast .U64 value > most by
          show ¬ most.val < (UScalar.cast .U64 value).val; omega), ite_eq_right hhi, hcast]

end LinkEffect
