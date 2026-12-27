import FictionetEngineDhcp.Groups.LIMIT
import DhcpEngine.Effect.Result

/-! # `LIMIT`, the one place proofs read it

Form: one outcome, `limit_eq`: the bound on the clock, the entropy index and
the tries is `2 ^ 62` (`limit_val`). `limit_eq` is the only proof that
unfolds `LIMIT`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

theorem limit_eq : LIMIT = ok 4611686018427387904#u64 := by
  unfold LIMIT
  obtain ⟨z, hz, hzv, -⟩ := DhcpEffect.ok_of_spec
    (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by decide) (by decide))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [U64.size, U64.numBits, IScalar.toNat] at hzv
  simpa using hzv

theorem limit_val : (4611686018427387904#u64).val = 2 ^ 62 := by decide

end DhcpEngineClient
