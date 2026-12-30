import BlockProofs.Effect.RepeatReturns
import DnsEngine.Effect.Responder.Build
import DnsEngine.Top.Responder.Allocation

/-! # The first refused DNS server table stops allocation -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Responder

set_option autoImplicit false

namespace DnsServerAllocation

variable {A : Type}

theorem tables {cl : core.clone.Clone A} (n : responder.Layout)
    {a copy : A} (clone : cl.clone a = ok copy) :
    ∃ out, responder.owned.tables cl n a = ok out ∧ (out = .Err () ↔ denied n copy = true) := by
  rw [← Bool.or_false (denied n copy)]
  simp only [responder.owned.tables, clone, bind_ok, denied, Bool.or_assoc]
  iterate 6
    refine BlockProofs.request ⟨_, rfl⟩ ?_
    intro table
    simp only [Library.result_branch_ok, bind_ok]
  exact ⟨_, rfl, by simp⟩

end DnsServerAllocation
