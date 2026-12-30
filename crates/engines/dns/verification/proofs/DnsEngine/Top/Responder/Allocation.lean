import DnsEngine.Effect.Responder.Layout
import DnsEngine.Top.Loaded.Witness
import FictionetEngineDns.Groups.responder_builder_Builder_build

/-! # Building a DNS server on allocated storage

The hand-written Room.new model always returns. It either refuses the
requested type and number of places on this allocator, or gives an empty
room with exactly those places. The translation shares the result of
cloning the allocator. Equal requests on that clone have equal answers
in this model. A real allocator may answer them differently. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_block.block (Block)
open fictionet_block.room (refused)
open fictionet_proto_dns.dns_message (Record)

set_option autoImplicit false

namespace DnsServerAllocation

variable {A : Type}

abbrev Answer (A : Type) := core.result.Result
  (responder.Server (responder.owned.Owned A) (Block responder.ZoneRow A) (Block responder.RecordRow A)
    (Block responder.BlockedRow A) (Block U8 A) (Block U8 A) (Block Record A)) responder.builder.BuildError

/-- A refusal in the sequence of table requests. The builder stops at the first. -/
def denied (n : responder.Layout) (a : A) : Bool :=
  refused responder.ZoneRow a n.zones || refused responder.RecordRow a n.records ||
  refused responder.BlockedRow a n.blocked || refused U8 a n.octets ||
  refused U8 a n.stage || refused Record a n.sections

/-- For every setting, the builder returns if the allocator clone returns
when called. An invalid layout calls no allocator and gives its own error.
Only a refusal for a valid layout gives the allocation error. -/
def BuildAnswers (cl : core.clone.Clone A)
    (build : responder.builder.Builder A → Result (Answer A)) : Prop :=
  ∀ (b : responder.builder.Builder A), (∀ n, b.layout = ok (.Ok n) → ∃ copy, cl.clone b.allocator = ok copy) →
    ∃ out, build b = ok out ∧
      (∀ why, b.layout = ok (.Err why) → out = .Err why) ∧
      (out = .Err .Allocation ↔ ∃ n copy, b.layout = ok (.Ok n) ∧
        cl.clone b.allocator = ok copy ∧ denied n copy = true)

private def copyUnit : core.clone.Clone Unit := { clone := fun x => ok x }

private def blameAllocator (_ : responder.builder.Builder Unit) : Result (Answer Unit) :=
  ok (.Err .Allocation)

/-- A server builder that blames the allocator even for an invalid UDP limit. -/
theorem blame_refuted : ¬ BuildAnswers copyUnit blameAllocator := by
  intro accepts
  let sample := DnsLoaded.Witness.builder
  let b := {sample with config := {sample.config with udp_payload := 0#u16}}
  obtain ⟨out, run, _, refused⟩ := accepts b (fun _ _ => ⟨(), rfl⟩)
  obtain ⟨n, _, layout, -⟩ := refused.mp (Result.ok_injective run).symm
  obtain ⟨_, eq, good⟩ := Library.ok_of_spec (DnsEffect.Responder.builder_layout_spec b)
  have impossible := (good n (Result.ok_injective (eq.symm.trans layout))).1
  simp [b] at impossible

end DnsServerAllocation
