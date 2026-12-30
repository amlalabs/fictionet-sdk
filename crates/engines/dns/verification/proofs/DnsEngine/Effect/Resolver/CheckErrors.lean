import DnsEngine.Effect.Lib.Bind
import FictionetEngineDns
import Library

/-! # The DNS resolver's checks blame neither the limits nor the allocator -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolverAllocation

/-- The answer names neither the limits nor the allocator. -/
private abbrev Other {T : Type} (x : Result (core.result.Result T builder.BuildError)) : Prop :=
  ∀ why, x = ok (.Err why) → why ≠ .Limits ∧ why ≠ .Allocation

/-- `?`: an error comes from the check, or from what follows it. -/
private theorem check {T U : Type} {x : Result (core.result.Result T builder.BuildError)}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never builder.BuildError) T →
      Result (core.result.Result U builder.BuildError)} {why}
    (run : (do let r ← x; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; next cf) =
      ok (.Err why))
    (stop : ∀ e, next (.Break (.Err e)) = ok (.Err e) := by
      intro e; simp [Library.result_residual_same]) :
    x = ok (.Err why) ∨ ∃ t, next (.Continue t) = ok (.Err why) := by
  obtain ⟨r, read, run⟩ := bind_ok_inv run
  cases r with
  | Ok t => exact .inr ⟨t, by simpa only [Library.result_branch_ok, bind_ok] using run⟩
  | Err e =>
    rw [Library.result_branch_err, bind_ok, stop] at run
    cases ok_inj run
    exact .inl read

private theorem table_other (which : builder.Table) (n m : Usize) :
    Other (builder.table which n m) := by
  intro why run
  unfold builder.table at run
  split at run <;> cases ok_inj run
  simp

private theorem span_other (which : builder.Span) (n : U64) (bounds : U64 × U64) :
    Other (builder.span which n bounds) := by
  intro why run
  cases bounds
  simp only [builder.span, uncurry_apply_pair] at run
  split at run <;> cases ok_inj run
  simp

variable {A M L S T C R D P : Type}

private theorem checked_other (b : builder.Builder A) : Other b.checked := by
  intro why run
  unfold builder.Builder.checked at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  split at run
  · split at run
    · cases ok_inj run; simp
    split at run
    · cases ok_inj run; simp
    obtain least | ⟨_, run⟩ := check run
    · exact span_other _ _ _ _ least
    obtain first | ⟨_, run⟩ := check run
    · exact span_other _ _ _ _ first
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    exact span_other _ _ _ _ run
  · cases ok_inj run; simp

/-- With limits that have a layout, `build_in` blames neither them nor the allocator. -/
theorem build_in_other {mem : resolver.Memory M L S T C R D P} {b : builder.Builder A}
    {now : fictionet_core.Time} {arenas : resolver.Arenas M L S T C R D P} {n : builder.Layout}
    (layout : b.layout = ok (.Ok n)) : Other (b.build_in mem now arenas) := by
  intro why run
  simp only [builder.Builder.build_in, layout, Library.result_branch_ok, bind_ok] at run
  obtain settings | ⟨_, run⟩ := check run
  · exact checked_other _ _ settings
  iterate 7
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain length | ⟨_, run⟩ := check run
    · exact table_other _ _ _ _ length
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  cases ok_inj run

end DnsResolverAllocation
