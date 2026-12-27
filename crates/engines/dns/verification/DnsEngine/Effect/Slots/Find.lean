import FictionetEngineDns
import DnsEngine.Effect.Slots.FindFrom

/-! # `Slots::find`, the one place proofs read it

The position of the first entry the row test picks, or the count: the
search from position `0`.

`find_effect` states what it does; this file is the only one that unfolds
`slots.Slots.find`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The effect of `Slots::find`. -/
theorem find_effect (copy : core.marker.Copy T) (inst : table.Test K T) (s : slots.Slots T N)
    (test : K) (p : T → Bool) (htest : ∀ x ∈ s.rows.val, inst.test test x = ok (p x))
    (r : Usize) : slots.Slots.find copy inst s test = ok r ↔ r.val = findFrom s p 0 := by
  unfold slots.Slots.find
  exact find_from_effect copy inst s test p htest 0#usize r

end DnsEffect.Slots
