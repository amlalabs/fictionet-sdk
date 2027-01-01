import FictionetEngineDhcp.Groups.builder_Builder_build
import DhcpEngine.Effect.Returns.Layout
import DhcpEngine.Top.Client.Built

/-! # Building a DHCP client on allocated storage

The hand-written Room.new model always returns. It either refuses the
requested type and number of places on this allocator, or gives an empty
room with exactly those places. The translation shares the result of
cloning the allocator. Equal requests on that clone have equal answers
in this model. A real allocator may answer them differently.
The hand-written Option.clone model copies None without calling the
clone operation on a packet buffer. -/

open Aeneas Aeneas.Std Result fictionet_engine_dhcp
open fictionet_block.block (Block)
open fictionet_block.room (refused)

set_option autoImplicit false

namespace DhcpAllocation

variable {A B : Type}

abbrev Answer (A B : Type) := core.result.Result
  (Client B (owned.Owned A) (Block (Option (Offer B)) A) (Block (Option (Output B)) A)
    (Block U8 A) (Block server.config.Span A) (Block U8 A)) builder.BuildError

/-- The first refused request stops the builder. Later answers cannot
change whether there is a refusal. -/
def denied (B : Type) (n : builder.Layout) (a : A) : Bool :=
  refused (Option (Offer B)) a n.offers || refused (Option (Output B)) a n.outputs ||
  refused U8 a n.values || refused server.config.Span a n.vendors || refused U8 a n.scratch

/-- For every setting and opening time, if the allocator clone returns,
the builder returns. It gives the allocation error exactly for a refusal,
even if validation in build_in would also have rejected the settings. -/
def BuildAnswers (cl : core.clone.Clone A)
    (build : builder.Builder A → fictionet_core.Time → Result (Answer A B)) : Prop :=
  ∀ (b : builder.Builder A) now copy, cl.clone b.allocator = ok copy →
    ∃ out, build b now = ok out ∧
      (out = .Err .Allocation ↔ ∃ n, b.layout = ok n ∧ denied B n copy = true)

private def copyUnit : core.clone.Clone Unit := { clone := fun x => ok x }

private def reversed (b : builder.Builder Unit) (_ : fictionet_core.Time) : Result (Answer Unit Unit) := do
  let n ← b.layout
  if denied Unit n () then ok (.Err .RequestAttempts) else ok (.Err .Allocation)

/-- A builder that always returns but reverses the allocation diagnosis. -/
theorem reversed_refuted : ¬ BuildAnswers copyUnit reversed := by
  intro accepts
  let b := DhcpClientCheck.sampleBuilder 1#u8
  obtain ⟨n, layout, -⟩ := DhcpReturns.layout_returns b
  obtain ⟨out, run, iff⟩ := accepts b ⟨0#u64⟩ () rfl
  cases refusal : denied Unit n () <;> simp [reversed, layout, refusal] at run iff <;> grind

end DhcpAllocation
