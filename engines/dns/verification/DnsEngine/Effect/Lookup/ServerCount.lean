import FictionetEngineDns

/-! # `lookup::server_count`, the one place proofs read it

The servers a request gives: its `server_count`, at most `S`.

`server_count_eq` states what it does; this file is the only one that unfolds
`lookup.server_count`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- The servers a request gives: its count, at most `S`. -/
def serverCount (r : Lookup S) : Usize := if r.server_count < S then r.server_count else S

/-- The effect of `lookup::server_count`. -/
theorem server_count_eq (r : Lookup S) : lookup.server_count r = ok (serverCount r) := by
  unfold lookup.server_count serverCount; split <;> rfl

theorem serverCount_val (r : Lookup S) : (serverCount r).val = min r.server_count.val S.val := by
  unfold serverCount
  split
  · rename_i h; have hv : r.server_count.val < S.val := h; omega
  · rename_i h; have hv : ¬ r.server_count.val < S.val := h; omega

theorem serverCount_le (r : Lookup S) : (serverCount r).val ≤ S.val := by
  rw [serverCount_val]; omega

end DnsEffect.Lookup
