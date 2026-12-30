import FictionetEngineDns.Groups.responder_builder_Builder_build
import BlockProofs.Repeat
import Library

/-! # `Builder::build` is `Builder::build_in` on tables from an allocator -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_block.block (Block)
open BlockProofs (after_repeat)
open Library (result_branch_ok result_branch_err result_residual_same)

set_option autoImplicit false

namespace DnsEffect.Responder

variable {A : Type}

/-- The tables of a server that `Builder::build` makes. -/
abbrev OwnedArenas (A : Type) : Type :=
  responder.Arenas (responder.owned.Owned A) (Block responder.ZoneRow A) (Block responder.RecordRow A)
    (Block responder.BlockedRow A) (Block U8 A) (Block U8 A)
    (Block fictionet_proto_dns.dns_message.Record A)

/-- Each table is as long as `need` says. -/
structure ArenasFit (need : responder.Layout) (arenas : OwnedArenas A) : Prop where
  zones : arenas.zones.len = need.zones
  records : arenas.records.len = need.records
  blocked : arenas.blocked.len = need.blocked
  octets : arenas.octets.len = need.octets
  stage : arenas.stage.len = need.stage
  sections : arenas.sections.len = need.sections

/-- `owned::tables` is refused, or gives tables of the lengths asked for. -/
theorem tables_cases {clA : core.clone.Clone A} {need : responder.Layout} {allocator : A}
    {r : core.result.Result (OwnedArenas A) core.alloc.AllocError}
    (run : responder.owned.tables clA need allocator = ok r) :
    r = .Err () ∨ ∃ arenas, r = .Ok arenas ∧ ArenasFit need arenas := by
  unfold responder.owned.tables at run
  obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
  obtain run | ⟨_, zones, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, records, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, blocked, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, octets, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, stage, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, sections, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  exact .inr ⟨_, (Library.ok_inj run).symm, { zones, records, blocked, octets, stage, sections }⟩

/-- `Builder::build` answers why `layout` refuses the settings, or
`Allocation`, or what `Builder::build_in` answers on tables of the lengths of
`layout`. -/
theorem build_cases {clA : core.clone.Clone A} {b : responder.builder.Builder A} {r}
    (run : responder.builder.Builder.build clA b = ok r) :
    (∃ why, responder.builder.Builder.layout b = ok (.Err why) ∧ r = .Err why) ∨
    ∃ need, responder.builder.Builder.layout b = ok (.Ok need) ∧
      (r = .Err .Allocation ∨ ∃ arenas, ArenasFit need arenas ∧
        responder.builder.Builder.build_in
          (responder.owned.Owned.Insts.Fictionet_engine_dnsResponderMemoryBlockZoneRowABlockRecordRowABlockBlockedRowABlockU8ABlockU8ABlockRecordA
            A) b arenas = ok r) := by
  unfold responder.builder.Builder.build at run
  obtain ⟨laid, layout, run⟩ := Library.bind_eq_ok.mp run
  cases laid with
  | Err why =>
    simp only [Std.bind_ok, result_branch_err, result_residual_same] at run
    exact .inl ⟨why, layout, (Library.ok_inj run).symm⟩
  | Ok need =>
    simp only [Std.bind_ok, result_branch_ok] at run
    refine .inr ⟨need, layout, ?_⟩
    obtain ⟨_, memory, run⟩ := Library.bind_eq_ok.mp run
    obtain rfl | ⟨arenas, rfl, fits⟩ := tables_cases memory
    · exact .inl (Library.ok_inj run).symm
    · exact .inr ⟨arenas, fits, run⟩

end DnsEffect.Responder
