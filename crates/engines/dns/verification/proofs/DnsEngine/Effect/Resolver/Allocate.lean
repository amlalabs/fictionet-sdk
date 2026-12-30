import BlockProofs.Effect.RepeatReturns
import DnsEngine.Top.Resolver.Allocation

/-! # `Builder::build` is `Builder::build_in` on tables from an allocator -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResolver (Lengths)

set_option autoImplicit false

namespace DnsResolverAllocation

variable {A : Type} {cl : core.clone.Clone A}

/-- The memory of a resolver that `Builder::build` makes. -/
abbrev ownedMemory (A : Type) :=
  owned.Owned.Insts.Fictionet_engine_dnsResolverMemoryBlockLookupRowABlockServerRowABlockAttemptABlockConnectionRowABlockRoundTripABlockAddressABlockU16A A

/-- `owned::arenas` is refused, or gives tables of the lengths asked for. -/
private theorem arenas (n : builder.Layout) {a copy : A} (clone : cl.clone a = ok copy) :
    ∃ out, owned.arenas cl n a = ok out ∧ (out = .Err () ↔ denied n copy = true) ∧
      ∀ tables, out = .Ok tables → Lengths (ownedMemory A) tables n := by
  rw [← Bool.or_false (denied n copy)]
  simp only [owned.arenas, clone, bind_ok, denied, Bool.or_assoc]
  iterate 7
    refine BlockProofs.request_length ⟨_, rfl⟩ ?_
    intro table _
    simp only [Library.result_branch_ok, bind_ok]
  refine ⟨_, rfl, by simp, ?_⟩
  rintro _ ⟨⟩
  constructor <;> intro _ is_ <;> cases Library.ok_inj is_ <;> assumption

/-- Limits without a layout: `build` says why. -/
theorem build_refused {b : builder.Builder A} {now : fictionet_core.Time} {why}
    (layout : b.layout = ok (.Err why)) : b.build cl now = ok (.Err why) := by
  simp [builder.Builder.build, layout, Library.result_branch_err, Library.result_residual_same]

/-- When a table is refused `build` answers `Allocation`, and else what `build_in` answers on
tables of the lengths of `layout`. -/
theorem build_runs {b : builder.Builder A} (now : fictionet_core.Time) {n : builder.Layout}
    {copy : A} (layout : b.layout = ok (.Ok n)) (clone : cl.clone b.allocator = ok copy) :
    denied n copy = true ∧ b.build cl now = ok (.Err .Allocation) ∨
      ¬ denied n copy = true ∧ ∃ tables, Lengths (ownedMemory A) tables n ∧
        b.build cl now = b.build_in (ownedMemory A) now tables := by
  obtain ⟨out, made, refused, lengths⟩ := arenas n clone
  simp only [builder.Builder.build, layout, Library.result_branch_ok, made, bind_ok, ← refused]
  cases out with
  | Err => exact .inl ⟨rfl, rfl⟩
  | Ok tables => exact .inr ⟨nofun, tables, lengths _ rfl, rfl⟩

/-- A `build` that returned had its clone of the allocator, when the limits have a layout. -/
theorem build_cloned {b : builder.Builder A} {now : fictionet_core.Time} {n : builder.Layout} {r}
    (layout : b.layout = ok (.Ok n)) (run : b.build cl now = ok r) :
    ∃ copy, cl.clone b.allocator = ok copy := by
  simp only [builder.Builder.build, layout, Library.result_branch_ok, bind_ok] at run
  obtain ⟨_, made, -⟩ := Library.bind_eq_ok.mp run
  obtain ⟨copy, clone, -⟩ := Library.bind_eq_ok.mp made
  exact ⟨copy, clone⟩

end DnsResolverAllocation
