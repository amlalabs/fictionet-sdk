import DnsEngine.Effect.Responder.Allocate
import DnsEngine.Effect.Responder.BuildIn
import DnsEngine.Effect.Responder.CheckErrors

/-! # The DNS server builder returns and identifies allocation failures -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Responder

set_option autoImplicit false

namespace DnsServerAllocation

variable {A : Type}

private theorem granted (cl : core.clone.Clone A) (b : responder.builder.Builder A)
    {n : responder.Layout} (layout : b.layout = ok (.Ok n)) {arenas}
    (made : responder.owned.tables cl n b.allocator = ok (.Ok arenas)) :
    ∃ server, responder.builder.Builder.build cl b = ok (.Ok server) := by
  obtain refused | ⟨_, eq, fits⟩ := tables_cases made
  · cases refused
  cases eq
  let mem := responder.owned.Owned.Insts.Fictionet_engine_dnsResponderMemoryBlockZoneRowABlockRecordRowABlockBlockedRowABlockU8ABlockU8ABlockRecordA A
  obtain ⟨server, success⟩ := build_in_takes mem b arenas layout
    (zones := arenas.zones.slice) (records := arenas.records.slice) (blocked := arenas.blocked.slice)
    (octets := arenas.octets.slice) (stage := arenas.stage.slice) (sections := arenas.sections.slice)
    rfl rfl rfl rfl rfl rfl (by
      exact Prod.ext fits.zones (Prod.ext fits.records (Prod.ext fits.blocked
        (Prod.ext fits.octets (Prod.ext fits.stage fits.sections)))))
  exact ⟨server, by simpa only [responder.builder.Builder.build, layout, bind_ok,
    Library.result_branch_ok, made] using success⟩

theorem build_answers (cl : core.clone.Clone A) :
    BuildAnswers cl (responder.builder.Builder.build cl) := by
  intro b copies
  obtain ⟨result, layout, -⟩ := Library.ok_of_spec (builder_layout_spec b)
  cases result with
  | Err why =>
    refine ⟨.Err why, ?_, ?_, ?_⟩
    · simp [responder.builder.Builder.build, layout, Library.result_branch_err, Library.result_residual_same]
    · simp [layout]
    · simp [layout, layout_error layout]
  | Ok n =>
    obtain ⟨copy, clone⟩ := copies n layout
    obtain ⟨out, made, iff⟩ := tables n clone
    cases out with
    | Err e =>
      cases e
      refine ⟨.Err .Allocation, ?_, ?_, ?_⟩
      · simp [responder.builder.Builder.build, layout, Library.result_branch_ok, made]
      · simp [layout]
      · simp [layout, clone, iff.mp rfl]
    | Ok arenas =>
      obtain ⟨server, success⟩ := granted cl b layout made
      exact ⟨_, success, by simp [layout], by simp [layout, clone, ← iff]⟩

#print axioms build_answers

end DnsServerAllocation
