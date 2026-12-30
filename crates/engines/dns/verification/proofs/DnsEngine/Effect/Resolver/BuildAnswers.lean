import DnsEngine.Effect.Resolver.Allocate
import DnsEngine.Effect.Resolver.CheckErrors
import DnsEngine.Record.Resolver.OwnMemory
import DnsEngine.Top.Resolver.BuildReturns

/-! # The DNS resolver builder returns and identifies allocation failures -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolverAllocation

theorem build_answers {A : Type} (cl : core.clone.Clone A) :
    BuildAnswers cl (builder.Builder.build cl) := by
  intro b now copies
  obtain ⟨unfit, layout⟩ | ⟨fits, -, _, _, layout⟩ | ⟨fits, n, layout, -⟩ :=
    DnsResolver.layout_answers b
  · exact ⟨_, build_refused layout, by simp [layout], by simp [unfit], by simp [layout]⟩
  · exact ⟨_, build_refused layout, by simp [layout], by simp [fits], by simp [layout]⟩
  obtain ⟨copy, clone⟩ := copies n layout
  obtain ⟨refused, run⟩ | ⟨granted, tables, -, run⟩ := build_runs now layout clone
  · exact ⟨_, run, by simp [layout], by simp [fits], by simp [layout, clone, refused]⟩
  · obtain ⟨answer, made, -⟩ :=
      DnsResolver.build_in_returns (DnsResolver.owned_lawful A) b now tables
    have other : ∀ why, answer = .Err why → why ≠ .Limits ∧ why ≠ .Allocation :=
      fun why is_ => build_in_other layout why (made.trans (congrArg ok is_))
    exact ⟨answer, run.trans made, by simp [layout], iff_of_false (fun is_ => (other _ is_).1 rfl) (· fits),
      iff_of_false (fun is_ => (other _ is_).2 rfl) (by simp [layout, clone, granted])⟩

end DnsResolverAllocation
