import DnsEngine.Top.Resolver.Witness
import FictionetEngineDns.Groups.builder_Builder_build
import Millis

/-! # Building a DNS resolver on allocated storage

The hand-written `Room.new` model always returns. It either refuses the requested type and number
of places on this allocator, or gives an empty room with exactly those places. The translation
shares the result of cloning the allocator. Equal requests on that clone have equal answers in this
model. A real allocator may answer them differently. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_block.block (Block)
open fictionet_block.room (refused)

set_option autoImplicit false

namespace DnsResolverAllocation

variable {A : Type}

abbrev Answer (A : Type) := core.result.Result
  (resolver.Resolver (owned.Owned A) (Block lookup.LookupRow A) (Block lookup.ServerRow A)
    (Block lookup.Attempt A) (Block connections.ConnectionRow A) (Block round_trips.RoundTrip A)
    (Block fictionet_core.addresses.Address A) (Block U16 A)) builder.BuildError

/-- A refusal in the sequence of table requests. The builder stops at the first. -/
def denied (n : builder.Layout) (a : A) : Bool :=
  refused lookup.LookupRow a n.lookups || refused lookup.ServerRow a n.servers ||
  refused lookup.Attempt a n.attempts || refused connections.ConnectionRow a n.connections ||
  refused round_trips.RoundTrip a n.round_trips ||
  refused fictionet_core.addresses.Address a n.addresses || refused U16 a n.ports

/-- For every setting and opening time, the builder returns if the allocator clone returns when
called. Limits that have no layout call no allocator and give their own error, which is `Limits`
exactly when one is zero or a `usize` can't count what they need together. The allocation error
means exactly a refusal, even if validation in `build_in` would also have rejected the settings. -/
def BuildAnswers (cl : core.clone.Clone A)
    (build : builder.Builder A → fictionet_core.Time → Result (Answer A)) : Prop :=
  ∀ (b : builder.Builder A) now,
    (∀ n, b.layout = ok (.Ok n) → ∃ copy, cl.clone b.allocator = ok copy) →
    ∃ out, build b now = ok out ∧
      (∀ why, b.layout = ok (.Err why) → out = .Err why) ∧
      (out = .Err .Limits ↔ ¬ DnsResolver.LimitsFit b) ∧
      (out = .Err .Allocation ↔ ∃ n copy, b.layout = ok (.Ok n) ∧
        cl.clone b.allocator = ok copy ∧ denied n copy = true)

private def copyUnit : core.clone.Clone Unit := { clone := fun x => ok x }

private def blameAllocator (_ : builder.Builder Unit) (_ : fictionet_core.Time) :
    Result (Answer Unit) := ok (.Err .Allocation)

/-- A builder that blames the allocator for limits that no memory has room for. -/
theorem blame_refuted : ¬ BuildAnswers copyUnit blameAllocator := by
  intro accepts
  let b := { DnsResolver.Witness.builder with limits :=
    { DnsResolver.Witness.builder.limits with lookups := 2#usize, servers := core.num.Usize.MAX } }
  obtain ⟨out, run, -, limits, -⟩ := accepts b (Machines.moment 0#u64) fun _ _ => ⟨(), rfl⟩
  have fits : DnsResolver.LimitsFit b := by
    by_contra unfit
    cases (Result.ok_injective run).trans (limits.2 unfit)
  have := fits.2.2.2.2.1
  simp [b] at this
  scalar_tac

private def reversed (b : builder.Builder Unit) (_ : fictionet_core.Time) :
    Result (Answer Unit) := do
  let laid ← b.layout
  match laid with
  | .Err why => ok (.Err why)
  | .Ok n => if denied n () then ok (.Err .Limits) else ok (.Err .Allocation)

/-- A builder that blames the limits for a refusal, and the allocator for none. -/
theorem reversed_refuted : ¬ BuildAnswers copyUnit reversed := by
  intro accepts
  obtain ⟨n, layout, -⟩ := DnsResolver.Witness.laid
  obtain ⟨out, run, -, -, refused⟩ :=
    accepts DnsResolver.Witness.builder (Machines.moment 0#u64) fun _ _ => ⟨(), rfl⟩
  cases refusal : denied n () <;>
    simp [reversed, layout, refusal, copyUnit] at run refused <;> grind

end DnsResolverAllocation
