import BlockProofs.Effect.RepeatReturns
import DhcpEngine.Effect.Server.Returns.BuildIn
import DhcpEngine.Top.Server.Build
import DhcpEngine.Top.Server.Sample

/-! # The builder of a DHCP server returns

`build_in_returns`: `Builder::build_in` returns a server or an error, on lawful memory, and the
error is never `Allocation`. `BuildAnswers` adds the allocator for `Builder::build`: the answer is
`Allocation` exactly when a table is refused.

The hand-written `Room.new` model always returns. It either refuses the requested type and number of
places on this allocator, or gives an empty room with exactly those places. The translation shares
the result of cloning the allocator. Equal requests on that clone have equal answers in this model.
A real allocator may answer them differently. -/

open Aeneas Aeneas.Std Result fictionet_engine_dhcp
open fictionet_block.block (Block)
open fictionet_block.room (refused)
open DhcpEngineRfc (owned)

set_option autoImplicit false

namespace DhcpServerAllocation

variable {A M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- Each IPv4 network has a prefix of at most 32 bits. The public ways to a `Cidr` make no other
(`CidrFacts.new_ok`, `any_v4_ok`, `any_v6_ok`); that these are all the ways rests on the private
fields of the Rust type. -/
def Prefixes (pools : Slice server.setup.Pool) : Prop :=
  ∀ p ∈ pools.val, ∀ octets, p.network.address = .V4 octets → p.network.length.val ≤ 32

open DhcpEngineRfc in
/-- On lawful memory, and with the prefixes that a `Cidr` can have, `Builder::build_in` returns,
whatever the other settings, the time and the lengths of the tables are. It never answers
`Allocation`. -/
theorem build_in_returns {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    (lawful : srvLawful inst) (b : server.builder.Builder A)
    (prefixes : Prefixes b.settings.pools) (now : fictionet_core.Time)
    (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su) :
    ∃ out, server.builder.Builder.build_in inst b now arenas = ok out ∧ out ≠ .Err .Allocation := by
  exact DhcpServerBuild.build_in_answers (laws_of lawful) b prefixes now arenas

abbrev Answer (A : Type) := core.result.Result
  (server.Server (server.owned.Owned A) (Block server.Binding A) (Block server.Offer A)
    (Block server.Declined A) (Block server.places.Place A) (Block U8 A)
    (Block server.config.PoolRow A) (Block U8 A) (Block server.config.ParamRow A)
    (Block server.config.ClientParamRow A) (Block server.config.ClassParamRow A)
    (Block server.config.SubnetParamRow A)) server.builder.BuildError

/-- The first refused request stops the builder. Later answers cannot change whether there is a
refusal. -/
def denied (n : server.builder.Layout) (a : A) : Bool :=
  refused server.Binding a n.bindings || refused server.Offer a n.offers ||
  refused server.Declined a n.declined || refused server.places.Place a n.places ||
  refused U8 a n.joined || refused server.config.PoolRow a n.pools || refused U8 a n.values ||
  refused server.config.ParamRow a n.parameters ||
  refused server.config.ClientParamRow a n.client_parameters ||
  refused server.config.ClassParamRow a n.class_parameters ||
  refused server.config.SubnetParamRow a n.subnet_parameters

/-- For every setting and time, if the allocator clone returns, the builder returns. It gives the
allocation error exactly for a refusal, even if `build_in` would also have rejected the settings.
A server too large for `Builder::layout` asks for nothing. The refusals are those of the model
`Room.new`, which gives equal requests on one clone equal answers; a real allocator may answer them
differently, and this says nothing of one that does. -/
def BuildAnswers (cl : core.clone.Clone A)
    (build : server.builder.Builder A → fictionet_core.Time → Result (Answer A)) : Prop :=
  ∀ (b : server.builder.Builder A) now copy, Prefixes b.settings.pools →
    cl.clone b.allocator = ok copy →
    ∃ out, build b now = ok out ∧
      (out = .Err .Allocation ↔ ∃ n, b.layout = ok (.Ok n) ∧ denied n copy = true)

private theorem arenas {cl : core.clone.Clone A} (n : server.builder.Layout) {a copy : A}
    (clone : cl.clone a = ok copy) :
    ∃ out, server.owned.arenas cl n a = ok out ∧ (out = .Err () ↔ denied n copy = true) := by
  rw [← Bool.or_false (denied n copy)]
  simp only [server.owned.arenas, clone, server.Binding.EMPTY, server.Offer.EMPTY,
    server.Declined.EMPTY, DhcpAddress.unspecified_eq, bind_ok, denied, Bool.or_assoc]
  iterate 11
    refine BlockProofs.request ⟨_, rfl⟩ ?_
    intro table
    simp only [Library.result_branch_ok, bind_ok]
  exact ⟨_, rfl, by simp⟩

theorem build_answers (cl : core.clone.Clone A) :
    BuildAnswers cl (server.builder.Builder.build cl) := by
  intro b now copy prefixes clone
  obtain ⟨layout, -⟩ | ⟨n, layout, -⟩ := DhcpServerSetup.layout_cases b
  · refine ⟨.Err .TooLarge, ?_, ?_⟩
    · simp [server.builder.Builder.build, layout, Library.result_branch_err,
        Library.result_residual_same]
    · simp [layout]
  obtain ⟨out, made, iff⟩ := arenas n clone
  cases out with
  | Err e =>
    cases e
    refine ⟨.Err .Allocation, ?_, ?_⟩
    · simp [server.builder.Builder.build, layout, Library.result_branch_ok, made]
    · simp [layout, iff.1 rfl]
  | Ok storage =>
    obtain ⟨answer, built, other⟩ :=
      build_in_returns (DhcpEngineRfc.owned_lawful A) b prefixes now storage
    refine ⟨answer, ?_, ?_⟩
    · simpa only [server.builder.Builder.build, layout, Library.result_branch_ok, made, bind_ok]
        using built
    · simp [other, layout, ← iff]

private def copyUnit : core.clone.Clone Unit := { clone := fun x => ok x }

private def reversed (b : server.builder.Builder Unit) (_ : fictionet_core.Time) :
    Result (Answer Unit) := do
  let answer ← b.layout
  match answer with
  | .Ok n => if denied n () then ok (.Err .DefaultPastMaximum) else ok (.Err .Allocation)
  | .Err e => ok (.Err e)

/-- A builder that always returns but reverses the allocation diagnosis. -/
theorem reversed_refuted : ¬ BuildAnswers copyUnit reversed := by
  intro accepts
  obtain ⟨n, layout, -⟩ := DhcpServerCheck.layout_run
  obtain ⟨out, run, iff⟩ := accepts DhcpServerCheck.sample ⟨0#u64⟩ () DhcpServerCheck.prefixes rfl
  cases refusal : denied n () <;> simp [reversed, layout, refusal] at run iff <;> grind

end DhcpServerAllocation
