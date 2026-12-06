import FictionetEngineDns

/-! # `lookup::sends`, the one place proofs read it

The sends a lookup counted to server `j` over TCP or UDP: `0` for a server
past the table.

`sends_eq` states what it does; this file is the only one that unfolds
`lookup.sends`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- The count of sends to server `j` on transport `tcp`; `0` past the table. -/
def sendsAt (p : Pending S A) (j : Nat) (tcp : Bool) : U32 :=
  (if tcp then p.tcp_sends else p.udp_sends).val.getD j 0#u32

/-- The effect of `lookup::sends`. -/
theorem sends_eq (p : Pending S A) (j : Usize) (tcp : Bool) :
    lookup.sends p j tcp = ok (sendsAt p j.val tcp) := by
  unfold lookup.sends sendsAt
  have h1 : p.tcp_sends.val.length = S.val := p.tcp_sends.property
  have h2 : p.udp_sends.val.length = S.val := p.udp_sends.property
  by_cases hj : j >= S
  · have hn : S.val ≤ j.val := by scalar_tac
    cases tcp <;> simp [hj, List.getD, List.getElem?_eq_none_iff.mpr (by omega : p.tcp_sends.val.length ≤ j.val),
      List.getElem?_eq_none_iff.mpr (by omega : p.udp_sends.val.length ≤ j.val)]
  · have hlt : j.val < S.val := by scalar_tac
    cases tcp
    · simp [hj, Array.index_usize, List.getD, List.getElem?_eq_getElem (show j.val < p.udp_sends.val.length by omega)]
    · simp [hj, Array.index_usize, List.getD, List.getElem?_eq_getElem (show j.val < p.tcp_sends.val.length by omega)]

end DnsEffect.Lookup
