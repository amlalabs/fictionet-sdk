import FictionetEngineDhcp

/-! # `config::lease_sound`, the one place proofs read it

`lease_sound d`: a lease of at least a second and below the 32-bit
infinity, or infinite.

Form: straight-line (one outcome). `lease_sound_eq` is its equation lemma
(`leaseOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `lease_sound` accepts. -/
def leaseOk : Duration → Bool
  | .Seconds n => decide (1 ≤ n.val) && decide (n.val < 4294967295)
  | .Infinity => true

/-- The effect lemma of `config::lease_sound`. -/
theorem lease_sound_eq (d : Duration) : server.config.lease_sound d = ok (leaseOk d) := by
  cases d with
  | Infinity => rfl
  | Seconds n =>
    have e1 : (1#u32).val = 1 := rfl
    have e2 : (4294967295#u32).val = 4294967295 := rfl
    simp only [server.config.lease_sound, leaseOk, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv,
      e1, e2]

/-- A lease `lease_sound` accepts is not zero seconds. -/
theorem leaseOk_ne_zero {d : Duration} (h : leaseOk d = true) : d ≠ .Seconds 0#u32 := by
  rintro rfl
  have e0 : (0#u32).val = 0 := rfl
  simp [leaseOk, e0] at h

end DhcpServerEffect
