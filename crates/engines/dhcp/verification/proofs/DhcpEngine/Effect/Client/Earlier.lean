import FictionetEngineDhcp.Groups.earlier
import DhcpEngine.Effect.Result
import Wakes

/-! # `earlier`, the one place proofs read it

Form: one equation lemma (`earlier_eq`), since the call always answers. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

theorem earlier_eq (a b : Option U64) : earlier a b = ok (Machines.earliest a b) := by
  cases a <;> cases b <;> try rfl
  rename_i x y
  by_cases h : x ≤ y <;> simp [earlier, Machines.earliest, h]

end DhcpClientTimers
