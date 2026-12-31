import DhcpEngine.Record.Server.View

/-! # `receive::lease_of` and `receive::seconds_of`, the one place proofs read them

A held offer keeps its lease as seconds, none for one without end (`seconds_of`), and
`lease_of` reads it back.

Form: straight-line (one outcome). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `receive::lease_of`. -/
theorem lease_of_eq (s : Option U32) : server.receive.lease_of s = ok (leaseOf s) := by
  cases s <;> rfl

/-- The effect lemma of `receive::seconds_of`. -/
theorem seconds_of_eq (d : Duration) :
    ∃ s, server.receive.seconds_of d = ok s ∧ leaseOf s = d := by
  cases d
  exacts [⟨some _, rfl, rfl⟩, ⟨none, rfl, rfl⟩]

end DhcpServerEffect
