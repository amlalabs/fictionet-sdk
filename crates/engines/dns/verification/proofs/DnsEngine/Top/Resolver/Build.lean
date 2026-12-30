import DnsEngine.Effect.Resolver.Allocate
import DnsEngine.Top.Resolver.Program

/-! # A resolver that `Builder::build` makes starts a run of the top theorem

`resolver_rfc` speaks of every run that starts with a resolver of `Builder::build_in`, on lawful
memory and with settings that are sound. `build_starts` says that one of `build` starts such a run
on memory from an allocator, which is lawful (`owned_lawful`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResolverAllocation (ownedMemory)

set_option autoImplicit false

namespace DnsResolver

variable {A : Type} {cl : core.clone.Clone A} {b : builder.Builder A} {now : fictionet_core.Time}

/-- `Builder::build` answers why the limits have no layout, or `Allocation`, or what
`Builder::build_in` answers on tables of the lengths of `layout`. -/
theorem build_cases {r} (run : b.build cl now = ok r) :
    (∃ why, b.layout = ok (.Err why) ∧ r = .Err why) ∨
    ∃ need, b.layout = ok (.Ok need) ∧ (r = .Err .Allocation ∨
      ∃ arenas, Lengths (ownedMemory A) arenas need ∧
        b.build_in (ownedMemory A) now arenas = ok r) := by
  obtain ⟨-, layout⟩ | ⟨-, -, _, _, layout⟩ | ⟨-, need, layout, -⟩ := layout_answers b
  · exact .inl ⟨_, layout, Library.ok_inj
      (run.symm.trans (DnsResolverAllocation.build_refused layout))⟩
  · exact .inl ⟨_, layout, Library.ok_inj
      (run.symm.trans (DnsResolverAllocation.build_refused layout))⟩
  obtain ⟨copy, clone⟩ := DnsResolverAllocation.build_cloned layout run
  refine .inr ⟨need, layout, ?_⟩
  obtain ⟨-, refused⟩ | ⟨-, arenas, fits, made⟩ :=
    DnsResolverAllocation.build_runs now layout clone
  · exact .inl (Library.ok_inj (run.symm.trans refused))
  · exact .inr ⟨arenas, fits, made.symm.trans run⟩

/-- The resolver that `Builder::build` made starts a run, and its settings are sound. -/
theorem build_starts {r} (run : b.build cl now = ok (.Ok r)) :
    SettingsOk b ∧ Ran (ownedMemory A) b [.built now] r := by
  obtain ⟨_, -, refused⟩ | ⟨_, -, refused | ⟨arenas, -, made⟩⟩ := build_cases run
  · cases refused
  · cases refused
  · exact ⟨(built_rfc _ b now arenas r made).1, .built now arenas r made⟩

end DnsResolver
