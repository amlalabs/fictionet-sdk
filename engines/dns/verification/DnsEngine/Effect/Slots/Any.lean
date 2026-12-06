import FictionetEngineDns
import DnsEngine.Effect.Slots.Find
import DnsEngine.Effect.Lib.Scalar

/-! # `Slots::any`, the one place proofs read it

Whether an entry passes the row test: the search finds one below the count.

`any_eq` states what it does; this file is the only one that unfolds
`slots.Slots.any`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- An entry below the count is one `p` picks. -/
def anyPicked (s : slots.Slots T N) (p : T → Bool) : Bool := decide (findFrom s p 0 < s.count.val)

/-- The effect of `Slots::any`. -/
theorem any_eq (copy : core.marker.Copy T) (inst : table.Test K T) (s : slots.Slots T N)
    (test : K) (p : T → Bool) (htest : ∀ x ∈ s.rows.val, inst.test test x = ok (p x)) :
    slots.Slots.any copy inst s test = ok (anyPicked s p) := by
  unfold slots.Slots.any anyPicked
  obtain ⟨r, hv⟩ := usize_of_le (findFrom_le s p 0)
  rw [(find_effect copy inst s test p htest r).mpr hv, bind_ok, ← hv]
  rfl

theorem anyPicked_iff (s : slots.Slots T N) (p : T → Bool) :
    anyPicked s p = true ↔ ∃ i < s.count.val, picks s p i = true := by
  unfold anyPicked
  rw [decide_eq_true_iff]
  constructor
  · intro h; exact ⟨_, h, picks_findFrom s p 0 h⟩
  · rintro ⟨i, hi, hp⟩
    by_contra hn
    have hle := findFrom_le s p 0
    have heq : findFrom s p 0 = s.count.val := by omega
    have := not_picks_before s p 0 i (Nat.zero_le _) (by omega)
    rw [hp] at this; cases this

end DnsEffect.Slots
