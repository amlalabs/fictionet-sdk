import BlockProofs.Storage
import DhcpEngine.Effect.Builder.Allocate
import DhcpEngine.Effect.Builder.CheckErrors
import DhcpEngine.Effect.Returns.BuildIn

/-! # The DHCP client builder returns and identifies allocation failures -/

open Aeneas Aeneas.Std Result fictionet_engine_dhcp
open DhcpReturns

set_option autoImplicit false

namespace DhcpAllocation

variable {A B : Type}

private theorem write (T A : Type) : Total
    (fictionet_block.block.Block.Insts.CoreConvertAsMutSlice T A).as_mut := by
  rw [BlockProofs.block_as_mut]
  exact fun _ => ⟨_, rfl⟩

theorem build_answers (packets : core.clone.Clone B) (cl : core.clone.Clone A) :
    BuildAnswers cl (builder.Builder.build packets cl) := by
  intro b now copy clone
  obtain ⟨n, layout, -⟩ := layout_returns b
  obtain ⟨out, made, iff⟩ := arenas packets n clone
  cases out with
  | Err e =>
    cases e
    refine ⟨.Err .Allocation, ?_, ?_⟩
    · simp [builder.Builder.build, layout, made]
    · simp [layout, iff.mp rfl]
  | Ok storage =>
    let mem := owned.Owned.Insts.Fictionet_engine_dhcpMemoryBBlockOptionOfferABlockOptionOutputABlockU8ABlockSpanABlockU8A B A
    have calls : BuilderCalls mem := by
      constructor <;> first | exact write _ _ | exact fun x => ⟨_, rfl⟩
    obtain ⟨answer, built⟩ := build_in_returns calls b now storage
    have other : answer ≠ .Err .Allocation := by
      rintro rfl
      exact build_in_error mem b now storage built
    refine ⟨answer, ?_, ?_⟩
    · simpa only [builder.Builder.build, layout, bind_ok, made] using built
    · simp [other, layout, ← iff]

#print axioms build_answers

end DhcpAllocation
