import ModbusEngineSpec

/-!
# Modbus connection handles before they used the shared mark

The `opened` rule of `Spec.Transition` now states that a new handle is fresh
with core's `Admission.Unused` (`admission-spec`, `Admission/Ids.lean`)
instead of writing `s.nextConnection ≤ conn`. Nothing else in the rule
changed. `opened_iff` states the rule with the premise as it was written
before, so the relation is the same relation on `opened` inputs, and
`opened_next` shows that the mark the rule sets, `conn + 1`, is the shared
`Admission.advance`. Closing a connection leaves the mark
(`Spec.close_nextConnection`). Nothing else imports this file.

What stays Modbus's own: handles are assigned by TCP management, not the
peer, and live in a bounded connection table ([TCP 4.2.1.1-2]); transaction
identifiers are a separate, per-connection uniqueness rule among pending
requests (`Spec.FreeTid`, [TCP 4.4.1.2]), which the Rust engine meets by
using table rows (`ModbusFreshTid`).
-/

namespace Spec.IdsEquivalence

open Spec

/-- The `opened` rule, with its freshness premise as it was written before. -/
theorem opened_iff (c : Config) (s : State) (conn remote : Nat) (lp rp : Fin 65536) (role : Role)
    (o : Observation) (t : State) :
    Transition c s (.opened conn remote lp rp role) o t ↔
      s.nextConnection ≤ conn ∧
      (match role with
        | .client => 1024 < lp.val ∧ rp.val = c.transport.servicePort ∧
            ∀ x ∈ s.connections, x.role = .client → x.isOpen = true → x.localPort ≠ lp
        | .server => lp.val ∈ c.transport.listeningPorts) ∧
      ConnectionRoom c s ∧ o = .none ∧
      t = { s with
          nextConnection := conn + 1
          connections := s.connections ++ [⟨conn, remote, lp, rp, role, true⟩] } := by
  constructor
  · intro step
    cases step with
    | opened _ _ _ _ _ fresh ports reserved => exact ⟨fresh, ports, reserved, rfl, rfl⟩
  · rintro ⟨fresh, ports, reserved, rfl, rfl⟩
    exact Transition.opened s conn remote lp rp role fresh ports reserved

/-- The mark the `opened` rule sets is the shared advance past the new handle. -/
theorem opened_next {s : State} {conn : Nat} (fresh : Admission.Unused s.nextConnection conn) :
    conn + 1 = Admission.advance s.nextConnection conn :=
  (Admission.advance_of_unused fresh).symm

#print axioms opened_iff
#print axioms opened_next

end Spec.IdsEquivalence
