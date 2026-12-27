import FictionetEngineDhcp.Groups.Client_schedule_retry
import DhcpEngine.Record.Client.Pol
import DhcpEngine.Effect.Result

/-! # `retry_center`, the one place proofs read it

Form: iff (`retry_center_effect`), with `retry_center_spec` read from it.

`retry_center attempt` is the center of the backoff before retransmission
`attempt`: 4 s doubled per attempt, at most 64 s (`retryCenter`, RFC 2131
§4.1). `retry_center_effect` is the only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

private theorem pow2_ge_16_of_ge_4 {k : Nat} (hk : 4 ≤ k) : 16 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- `retry_center` returns `min (4000 * 2 ^ attempt.val) 64000` milliseconds
(RFC 2131 §4.1: 4 s, 8 s, 16 s, 32 s, 64 s cap). -/
theorem retry_center_spec (attempt : U64) :
    ∃ c, retry_center attempt = ok c ∧
      c.val = min (4000 * 2 ^ attempt.val) 64000 ∧
      4000 ≤ c.val ∧ c.val ≤ 64000 := by
  unfold retry_center
  by_cases h0 : attempt = 0#u64
  · subst h0
    exact ⟨4000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
  · by_cases h1 : attempt = 1#u64
    · subst h1
      exact ⟨8000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
    · by_cases h2 : attempt = 2#u64
      · subst h2
        exact ⟨16000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
      · by_cases h3 : attempt = 3#u64
        · subst h3
          exact ⟨32000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
        · have hv0 : attempt.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
          have hv1 : attempt.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
          have hv2 : attempt.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
          have hv3 : attempt.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
          have hge4 : 4 ≤ attempt.val := by omega
          have hpow : 16 ≤ 2 ^ attempt.val := pow2_ge_16_of_ge_4 hge4
          have hmin : min (4000 * 2 ^ attempt.val) 64000 = 64000 := Nat.min_eq_right (by omega)
          refine ⟨64000#u64, ?_, by simpa using hmin.symm, ⟨by decide, by decide⟩⟩
          split <;> first | rfl | contradiction

end DhcpEngineSend

namespace DhcpEffect

/-- The effect lemma of `retry_center`: it answers the center `retryCenter`. -/
theorem retry_center_effect (attempt c : U64) :
    retry_center attempt = ok c ↔ c.val = DhcpClientView.retryCenter attempt.val := by
  obtain ⟨c0, h0, v0, -⟩ := DhcpEngineSend.retry_center_spec attempt
  unfold DhcpClientView.retryCenter
  rw [h0]
  constructor
  · intro h; rw [← ok_inj h]; exact v0
  · intro v; rw [UScalar.eq_of_val_eq (show c0.val = c.val by omega)]

/-- The center is between 4 s and 64 s. -/
theorem retryCenter_bounds (k : Nat) :
    4000 ≤ DhcpClientView.retryCenter k ∧ DhcpClientView.retryCenter k ≤ 64000 := by
  unfold DhcpClientView.retryCenter
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

end DhcpEffect
