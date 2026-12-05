import FictionetEngineDns

/-! # `lookup::reduce_allowed`, the one place proofs read it

`ReduceAllowed` for a lookup at `now` (RFC 6891 section 6.2.5): EDNS is on,
a transmission is in flight, the lookup is due, and `size` is at least 512
and below the current offer; an offer below 1280 comes only after the middle
size was tried, or when this endpoint receives less than 1280. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- The lookup may lower its EDNS offer to `size` at `now`. -/
def reduceAllowed (p : Pending S A) (now : U64) (size receive : U16) : Bool :=
  (p.edns && decide (0 < p.attempt_count.val) && decide (p.next.val ≤ now.val)) &&
    (decide (512 ≤ size.val) && decide (size.val < p.udp_size.val)) &&
    (decide (1280 ≤ size.val) || decide (receive.val < 1280) || p.middle_size_tried)

/-- The effect of `lookup::reduce_allowed`. -/
theorem reduce_allowed_eq (p : Pending S A) (now : U64) (size receive : U16) :
    lookup.reduce_allowed p now size receive = ok (reduceAllowed p now size receive) := by
  unfold lookup.reduce_allowed reduceAllowed
  congr 1

end DnsEffect.Lookup
