import FictionetEngineDns

/-! # `lookup::ready`, the one place proofs read it

RFC 1035 section 7.2: a UDP query may go to server `j` at `now` when its
own retry wait (`server_next`) has passed; never to a server past the table. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `j` is in the table and its retry wait has passed at `now`. -/
def readyAt (p : Pending S A) (j : Nat) (now : U64) : Bool :=
  decide (j < S.val) && decide (p.server_next.val.getD j 0#u64 ≤ now)

/-- The effect of `lookup::ready`. -/
theorem ready_eq (p : Pending S A) (j : Usize) (now : U64) :
    lookup.ready p j now = ok (readyAt p j.val now) := by
  unfold lookup.ready readyAt
  have h1 : p.server_next.val.length = S.val := p.server_next.property
  by_cases hj : j >= S
  · have hn : ¬ j.val < S.val := by scalar_tac
    simp [hj, hn]
  · have hlt : j.val < S.val := by scalar_tac
    simp [hj, hlt, Array.index_usize, List.getD, List.getElem?_eq_getElem (show j.val < p.server_next.val.length by omega)]

end DnsEffect.Lookup
