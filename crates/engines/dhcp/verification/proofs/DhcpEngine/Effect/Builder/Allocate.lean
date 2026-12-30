import BlockProofs.Effect.RepeatReturns
import DhcpEngine.Effect.Builder.Build
import DhcpEngine.Top.Client.Allocation

/-! # The first refused DHCP table stops allocation -/

open Aeneas Aeneas.Std Result fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpAllocation

variable {A B : Type}

theorem arenas {cl : core.clone.Clone A} (packets : core.clone.Clone B)
    (n : builder.Layout) {a copy : A} (clone : cl.clone a = ok copy) :
    ∃ out, owned.arenas packets cl n a = ok out ∧ (out = .Err () ↔ denied B n copy = true) := by
  rw [← Bool.or_false (denied B n copy)]
  simp only [owned.arenas, clone, bind_ok, denied, Bool.or_assoc]
  iterate 5
    refine BlockProofs.request ⟨_, rfl⟩ ?_
    intro table
    simp only [Library.result_branch_ok, bind_ok]
  exact ⟨_, rfl, by simp⟩

end DhcpAllocation
