import FictionetEngineDhcp.Groups.builder_Builder_build
import BlockProofs.Repeat
import Library

/-! # `Builder::build` is `Builder::build_in` on memory from an allocator -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open fictionet_block.block (Block)
open BlockProofs (after_repeat)
open Library (result_branch_ok result_branch_err result_residual_same)

set_option autoImplicit false

namespace DhcpEffect

variable {A B : Type}

/-- The memory of a client that `Builder::build` makes. -/
abbrev OwnedArenas (A B : Type) : Type :=
  Arenas B (owned.Owned A) (Block (Option (Offer B)) A) (Block (Option (Output B)) A) (Block U8 A)
    (Block server.config.Span A) (Block U8 A)

/-- Each part is as long as `need` says. -/
structure FitsLayout (need : builder.Layout) (arenas : OwnedArenas A B) : Prop where
  offers : arenas.offers.len = need.offers
  outputs : arenas.outputs.len = need.outputs
  values : arenas.values.len = need.values
  vendors : arenas.vendors.len = need.vendors
  scratch : arenas.scratch.len = need.scratch

/-- `owned::arenas` is refused, or gives memory of the lengths asked for. -/
theorem arenas_cases {clB : core.clone.Clone B} {clA : core.clone.Clone A} {need : builder.Layout}
    {allocator : A} {r : core.result.Result (OwnedArenas A B) core.alloc.AllocError}
    (run : owned.arenas clB clA need allocator = ok r) :
    r = .Err () ∨ ∃ arenas, r = .Ok arenas ∧ FitsLayout need arenas := by
  unfold owned.arenas at run
  obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
  obtain run | ⟨_, offers, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, outputs, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, values, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, vendors, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  obtain run | ⟨_, scratch, run⟩ := after_repeat run <;>
    simp only [Std.bind_ok, result_branch_ok, result_branch_err, result_residual_same] at run
  · exact .inl (Library.ok_inj run).symm
  exact .inr ⟨_, (Library.ok_inj run).symm, { offers, outputs, values, vendors, scratch }⟩

/-- `Builder::build` answers `Allocation`, or what `Builder::build_in` answers
on memory of the lengths of `Builder::layout`. -/
theorem build_cases {clB : core.clone.Clone B} {clA : core.clone.Clone A} {b : builder.Builder A}
    {now : fictionet_core.Time} {r} (run : builder.Builder.build clB clA b now = ok r) :
    r = .Err .Allocation ∨ ∃ need arenas,
      builder.Builder.layout b = ok need ∧ FitsLayout need arenas ∧
      builder.Builder.build_in
        (owned.Owned.Insts.Fictionet_engine_dhcpMemoryBBlockOptionOfferABlockOptionOutputABlockU8ABlockSpanABlockU8A
          B A) b now arenas = ok r := by
  unfold builder.Builder.build at run
  obtain ⟨need, layout, run⟩ := Library.bind_eq_ok.mp run
  obtain ⟨_, memory, run⟩ := Library.bind_eq_ok.mp run
  obtain rfl | ⟨arenas, rfl, fits⟩ := arenas_cases memory
  · exact .inl (Library.ok_inj run).symm
  · exact .inr ⟨need, arenas, layout, fits, run⟩

end DhcpEffect
