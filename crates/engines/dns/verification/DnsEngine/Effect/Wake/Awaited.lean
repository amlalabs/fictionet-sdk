import FictionetEngineDns

/-! # `Dns::awaited`, the one place proofs read it

`awaited` says whether a TCP lookup may send its next query on a connection.
`awaited_served`: none does on a connection the other end opened.

This file is the only one that unfolds `wake.Dns.awaited`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Wake

variable {L S A C Q P X : Usize}

/-- No lookup waits to send on a connection the other end opened. -/
theorem awaited_served (s : Dns L S A C Q P X) (conn : Connection) (served : conn.client = false) :
    wake.Dns.awaited s conn = ok false := by
  unfold wake.Dns.awaited
  simp only [served, Bool.false_eq_true, ↓reduceIte]

end DnsEffect.Wake
