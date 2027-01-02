import RfcAcceptance
import CoreExamples.Top.DiscardExample
import CoreExamples.Top.QuietStackExample
import StorageLaws

/-! # `#stack_shape` on the Discard example

`DiscardExample.discard_meets_rfc` has the shape a top theorem takes: the
start state is what the translated constructor built, with the translated
trait-impl dictionary of RFC 6335's ports, on any port it accepts, and the
conclusion is `Machines.Calls.MeetsRfc` with an API that admits every call.
It passes, and so does the same statement with binders of Aeneas's
library data types (arrays, slices, vectors, scalars) and translated
structures built from them. Each variant below breaks one rule of checks B and C and is
refused with its reason: a hypothesis on the start state in a local
definition, in a scoped notation or in a statement written as a
definition; one on an input; a start state assumed, not built; a proof in a
binder's type (a subtype, an array of a subtype, a structure with a proof
field); a storage law on storage the code does not take; a fixed
configuration; a trait dictionary written in place; an antecedent inside
the conclusion; an API that admits only some calls; a refusal from above
ruled out; a reading written by hand.

`QuietStackExample.quiet_stack_meets_rfc` has the shape a stack's top
theorem takes: the start state is what the translated constructor of the
four-layer stack built, and the conclusion is the stack form
`Machines.Calls.StackMeetsRfc`, its four layers translated and each API
admitting every call. It passes. Two variants are refused: one with a
refusal from above one of the upper layers ruled out (C4), and one for a
single port (B3).
`#guard_msgs` fails this file if any message changes.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_core_examples
open Machines Machines.Calls
open DiscardExample

namespace DiscardAcceptance

/--
info: #stack_shape DiscardExample.discard_meets_rfc: accepted
constructor: start, fictionet_core_examples.discard.Discard.new on [port] builds s₀
form: Machines.Calls.MeetsRfc
starts: DiscardExample.discard_starts_port9
-/
#guard_msgs in
#stack_shape DiscardExample.discard_meets_rfc (starts := DiscardExample.discard_starts_port9)

/-- The conclusion, through a local abbreviation: unfolded before the
checks, so the statement passes as written out. -/
abbrev Meets (s₀ : discard.Discard) : Prop :=
  ∃ Rel, Rel s₀ [] [] ∧
    MeetsRfc layerOf discardApi discardRfc (Reading.id B U W D) 0
      (fun _ _ => True) (fun _ _ => True) Rel

theorem via_abbrev (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
info: #stack_shape DiscardAcceptance.via_abbrev: accepted
constructor: start, fictionet_core_examples.discard.Discard.new on [port] builds s₀
form: Machines.Calls.MeetsRfc
starts: DiscardExample.discard_starts_port9
-/
#guard_msgs in
#stack_shape via_abbrev (starts := DiscardExample.discard_starts_port9)

/-- B1: a hypothesis on the start state, in a local definition. -/
def Fresh (s : discard.Discard) : Prop := s.discarded = 0#u64

set_option linter.unusedVariables false in
theorem hidden_in_def (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) (fresh : Fresh s₀) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.hidden_in_def refused:
B1 (hypotheses): fresh names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
-/
#guard_msgs in
#stack_shape hidden_in_def (starts := DiscardExample.discard_starts_port9)

set_option quotPrecheck false in
/-- B1: the same hypothesis, in a scoped notation, which leaves no constant. -/
scoped notation:max "freshN " s:max => (s : discard.Discard).discarded = 0#u64

set_option linter.unusedVariables false in
theorem hidden_in_notation (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) (fresh : freshN s₀) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.hidden_in_notation refused:
B1 (hypotheses): fresh names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
-/
#guard_msgs in
#stack_shape hidden_in_notation (starts := DiscardExample.discard_starts_port9)

/-- B1: the whole statement as a definition, the hypothesis inside it. -/
def Hidden : Prop :=
  ∀ (port : U16) (s₀ : discard.Discard), discard.Discard.new ports port = ok (some s₀) →
    s₀.discarded = 0#u64 → Meets s₀

theorem statement_in_def : Hidden := fun port s₀ start _ => discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.statement_in_def refused:
B1 (hypotheses): a names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
-/
#guard_msgs in
#stack_shape statement_in_def (starts := DiscardExample.discard_starts_port9)

set_option linter.unusedVariables false in
/-- B1: a hypothesis on an input, a record from below. -/
theorem on_input (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) (b : Slice U8) (short : b.length ≤ 1500) :
    Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.on_input refused:
B1 (hypotheses): short names [b] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: b.length ≤ 1500
-/
#guard_msgs in
#stack_shape on_input (starts := DiscardExample.discard_starts_port9)

/-- B1: the start state assumed, not built by the constructor. -/
theorem assumed_start (s₀ : discard.Discard) (fresh : s₀.discarded = 0#u64) : Meets s₀ := by
  obtain ⟨d⟩ := s₀
  cases fresh
  exact discard_meets_rfc 9#u16 _ new_port9

/--
error: #stack_shape DiscardAcceptance.assumed_start refused:
B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built
B1 (hypotheses): fresh names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
B2 (a configuration the constructor accepts): DiscardExample.discard_starts_port9 cannot be checked: the statement has no constructor answer
-/
#guard_msgs in
#stack_shape assumed_start (starts := DiscardExample.discard_starts_port9)

/-- A translated initialization may follow a constructor. -/
theorem initialized_start (port : U16) (s₀ s₁ : discard.Discard) (choice : Option Unit)
    (start : discard.Discard.new ports port = ok (some s₀))
    (installed : Option.casesOn choice (s₁ = s₀)
      (fun _ => discard.Discard.Insts.CoreCloneClone.clone s₀ = ok s₁)) : Meets s₁ := by
  cases choice with
  | none =>
    change s₁ = s₀ at installed
    subst s₁
    exact discard_meets_rfc port s₀ start
  | some value =>
    change ok s₀ = ok s₁ at installed
    simp only [Result.ok.injEq] at installed
    subst s₁
    exact discard_meets_rfc port s₀ start

/--
info: #stack_shape DiscardAcceptance.initialized_start: accepted
constructor: start, fictionet_core_examples.discard.Discard.new on [port] builds s₀
initialization: installed
form: Machines.Calls.MeetsRfc
starts: DiscardExample.discard_starts_port9
-/
#guard_msgs in
#stack_shape initialized_start (starts := DiscardExample.discard_starts_port9)

/-- A direct translated initialization is also part of the constructor path. -/
theorem directly_initialized_start (port : U16) (s₀ s₁ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀))
    (installed : discard.Discard.Insts.CoreCloneClone.clone s₀ = ok s₁) : Meets s₁ := by
  change ok s₀ = ok s₁ at installed
  simp only [Result.ok.injEq] at installed
  subst s₁
  exact discard_meets_rfc port s₀ start

/--
info: #stack_shape DiscardAcceptance.directly_initialized_start: accepted
constructor: start, fictionet_core_examples.discard.Discard.new on [port] builds s₀
initialization: installed
form: Machines.Calls.MeetsRfc
starts: DiscardExample.discard_starts_port9
-/
#guard_msgs in
#stack_shape directly_initialized_start (starts := DiscardExample.discard_starts_port9)

/-- Having constructed a different state cannot justify an assumed one. -/
theorem assumed_initialized_start (port : U16) (s₀ s₁ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀))
    (fresh : s₁.discarded = 0#u64) : Meets s₁ := by
  have _built := start
  exact assumed_start s₁ fresh

/--
error: #stack_shape DiscardAcceptance.assumed_initialized_start refused:
B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built
B1 (hypotheses): start names [port, s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: discard.Discard.new discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts port = ok (some s₀)
B1 (hypotheses): fresh names [s₁] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₁.discarded = 0#u64
B2 (a configuration the constructor accepts): DiscardExample.discard_starts_port9 cannot be checked: the statement has no constructor answer
-/
#guard_msgs in
#stack_shape assumed_initialized_start (starts := DiscardExample.discard_starts_port9)

/-- B1: a hypothesis carried in a binder's type. -/
theorem proof_in_type (port : U16) (s₀ : { s : discard.Discard // s.discarded = 0#u64 })
    (start : discard.Discard.new ports port = ok (some s₀.1)) : Meets s₀.1 :=
  discard_meets_rfc port s₀.1 start

/--
error: #stack_shape DiscardAcceptance.proof_in_type refused:
B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built
B1 (hypotheses): s₀ is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful]: { s // s.discarded = 0#u64 }
B1 (hypotheses): start names [port, s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: discard.Discard.new discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts port = ok (some ↑s₀)
B2 (a configuration the constructor accepts): DiscardExample.discard_starts_port9 cannot be checked: the statement has no constructor answer
C1 (form): the first conjunct is not `Rel s₀ [] []` for the start state: Rel ↑s₀ [] []
-/
#guard_msgs in
#stack_shape proof_in_type (starts := DiscardExample.discard_starts_port9)

set_option linter.unusedVariables false in
/-- B1: binders of Aeneas's library data types are data, not hypotheses: a
fixed-size array (its length `6#usize` carries the library's bound proof),
a slice (its bound on its own length), a vector, a signed scalar, a
translated structure with an array field, and a translated generic
structure applied to an array type and a `#usize` length. B1 is silent for
them. -/
theorem library_data (port : U16) (address : Std.Array U8 6#usize) (bytes : Slice U8)
    (grown : alloc.vec.Vec U8) (offset : I32) (short : fictionet_core.byte_stream.octets.Short)
    (rows : fictionet_core.queue.Queue (Std.Array U32 4#usize) 8#usize) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
info: #stack_shape DiscardAcceptance.library_data: accepted
constructor: start, fictionet_core_examples.discard.Discard.new on [port] builds s₀
form: Machines.Calls.MeetsRfc
starts: DiscardExample.discard_starts_port9
-/
#guard_msgs in
#stack_shape library_data (starts := DiscardExample.discard_starts_port9)

set_option linter.unusedVariables false in
/-- B1: a user subtype carries an assumption, whatever it is about. -/
theorem subtype_binder (port : U16) (n : { n : Nat // n > 3 }) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.subtype_binder refused:
B1 (hypotheses): n is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful]: { n // n > 3 }
-/
#guard_msgs in
#stack_shape subtype_binder (starts := DiscardExample.discard_starts_port9)

set_option linter.unusedVariables false in
/-- B1: an array whose elements are a user subtype: the array's own
invariant does not cover the proofs its elements carry. -/
theorem array_of_subtype (port : U16) (low : Std.Array { p : U16 // p.val < 1024 } 4#usize)
    (s₀ : discard.Discard) (start : discard.Discard.new ports port = ok (some s₀)) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.array_of_subtype refused:
B1 (hypotheses): low is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful]: Std.Array { p // ↑p < 1024 } 4#usize
-/
#guard_msgs in
#stack_shape array_of_subtype (starts := DiscardExample.discard_starts_port9)

/-- A structure with a field of data from Aeneas's library and a proof
field that is an assumption on it. -/
structure LowPort where
  port : U16
  low : port.val < 1024

set_option linter.unusedVariables false in
/-- B1: a binder of a structure with a proof field that is not a library
type's representation invariant. -/
theorem structure_with_proof (port : U16) (p : LowPort) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.structure_with_proof refused:
B1 (hypotheses): p is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful]: LowPort
-/
#guard_msgs in
#stack_shape structure_with_proof (starts := DiscardExample.discard_starts_port9)

set_option linter.unusedVariables false in
/-- B1: a storage law on storage neither the constructor nor the layer
takes, which could carry any assumption into the theorem. -/
theorem storage_not_taken (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀))
    (r : core.convert.AsRef (Slice U8) (Slice U8)) (m : core.convert.AsMut (Slice U8) (Slice U8))
    (lawful : Machines.Storage.SliceLawful r m) : Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.storage_not_taken refused:
B1 (hypotheses): lawful is a storage form on [r, m], which is not storage the constructor or the layer takes: Storage.SliceLawful r m
-/
#guard_msgs in
#stack_shape storage_not_taken (starts := DiscardExample.discard_starts_port9)

/-- B3: the configuration fixed to one port, a number. The ports, the
trait-impl dictionary `ports`, are fixed by Rust's monomorphisation and are
not refused. -/
theorem fixed_config (s₀ : discard.Discard) (start : discard.Discard.new ports 9#u16 = ok (some s₀)) :
    Meets s₀ :=
  discard_meets_rfc 9#u16 s₀ start

/--
error: #stack_shape DiscardAcceptance.fixed_config refused:
B3 (every configuration): the constructor's argument 9#u16 is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts
-/
#guard_msgs in
#stack_shape fixed_config (starts := DiscardExample.discard_starts_port9)

/-- B3: a dictionary written in place, not an impl constant Aeneas wrote:
a structure written at the theorem could carry any `reserved`. -/
theorem dictionary_in_place (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new
      ({ reserved := discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts.reserved } :
        discard.Ports discard.Rfc6335) port = ok (some s₀)) :
    Meets s₀ :=
  discard_meets_rfc port s₀ start

/--
error: #stack_shape DiscardAcceptance.dictionary_in_place refused:
B3 (every configuration): the constructor's argument { reserved := discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts.reserved … is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts
-/
#guard_msgs in
#stack_shape dictionary_in_place (starts := DiscardExample.discard_starts_port9)

/-- C1: an antecedent inside the conclusion. -/
theorem antecedent_in_conclusion (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧ (s₀.discarded = 0#u64 →
      MeetsRfc layerOf discardApi discardRfc (Reading.id B U W D) 0
        (fun _ _ => True) (fun _ _ => True) Rel) := by
  obtain ⟨Rel, h0, hm⟩ := discard_meets_rfc port s₀ start
  exact ⟨Rel, h0, fun _ => hm⟩

/--
error: #stack_shape DiscardAcceptance.antecedent_in_conclusion refused:
C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of [Machines.Calls.MeetsRfc, Machines.Calls.StackMeetsRfc]: it is written by hand, with 1 antecedent of its own
   antecedent: s₀.discarded = 0#u64
-/
#guard_msgs in
#stack_shape antecedent_in_conclusion (starts := DiscardExample.discard_starts_port9)

/-- The service meets the spec with an API that admits fewer calls. -/
theorem meets_admits (P : discard.Discard → discard.Call → Prop)
    (back : layer.NoUnit → Slice U8 → Prop) (backUp : layer.NoUnit → layer.NoUnit → Prop) :
    MeetsRfc layerOf { discardApi with admits := P } discardRfc (Reading.id B U W D) 0 back backUp
      Related :=
  let h := meets back backUp
  { kept := h.kept, arrive := h.arrive, call := fun now q _ rel => h.call now q trivial rel,
    pull := h.pull, header := h.header, want := h.want, prepare := h.prepare,
    unblocked := h.unblocked, wake := h.wake, progress := h.progress }

/-- C2: an API that admits only the calls made before the count is full. -/
theorem some_calls (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      MeetsRfc layerOf { discardApi with admits := fun s _ => s.discarded.val < U64.max }
        discardRfc (Reading.id B U W D) 0 (fun _ _ => True) (fun _ _ => True) Rel :=
  ⟨Related, rel_start start, meets_admits _ _ _⟩

/--
error: #stack_shape DiscardAcceptance.some_calls refused:
C2 (API): the API admits only some calls: fun s x => ↑s.discarded < U64.max
-/
#guard_msgs in
#stack_shape some_calls (starts := DiscardExample.discard_starts_port9)

/-- C2: the API discards the native answer and excludes the call so its
incorrect answer is never subject to the refinement law. -/
theorem swallowed (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      MeetsRfc layerOf
        { admits := fun _ _ => False
          call := fun s now q => do
            let _ ← discard.Discard.call s now q
            ok (now, s) }
        discardRfc (Reading.id B U W D) 0 (fun _ _ => True) (fun _ _ => True) Rel :=
  ⟨Related, rel_start start,
    { meets _ _ with call := fun _ _ impossible _ => impossible.elim }⟩

/--
error: #stack_shape DiscardAcceptance.swallowed refused:
C2 (API): the API admits only some calls: fun x x_1 => False
-/
#guard_msgs in
#stack_shape swallowed (starts := DiscardExample.discard_starts_port9)

/-- C4: a refusal from above ruled out. -/
theorem backup_ruled_out (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      MeetsRfc layerOf discardApi discardRfc (Reading.id B U W D) 0
        (fun _ _ => True) (fun _ _ => False) Rel :=
  ⟨Related, rel_start start, meets _ _⟩

/--
error: #stack_shape DiscardAcceptance.backup_ruled_out refused:
C4 (nothing ruled out): the form's relation backUp holds of nothing: fun x x_1 => False
-/
#guard_msgs in
#stack_shape backup_ruled_out (starts := DiscardExample.discard_starts_port9)

/-- C3: a reading written by hand at the theorem. -/
theorem reading_by_hand (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      MeetsRfc layerOf discardApi discardRfc
        ({ below := fun _ x => x, above := fun _ w => w, up := fun x o => x = o,
           down := fun x o => x = o } : Reading B U W D B U W D) 0
        (fun _ _ => True) (fun _ _ => True) Rel :=
  ⟨Related, rel_start start, meets _ _⟩

/--
error: #stack_shape DiscardAcceptance.reading_by_hand refused:
C3 (reading): the reading rd is not a constant of an RFC spec or of core/verification applied to binders: it is written at the theorem: { below := fun x x_1 => x_1, above := fun x w => w, up := fun x o => x = o, down := fun x o => x = o }
-/
#guard_msgs in
#stack_shape reading_by_hand (starts := DiscardExample.discard_starts_port9)

end DiscardAcceptance

/-! ## The stack form -/

namespace QuietStackAcceptance

open QuietStackExample

/--
info: #stack_shape QuietStackExample.quiet_stack_meets_rfc: accepted
constructor: start, fictionet_core_examples.quiet_stack.new on [port] builds s₀
form: Machines.Calls.StackMeetsRfc
starts: QuietStackExample.quiet_starts_port9
-/
#guard_msgs in
#stack_shape QuietStackExample.quiet_stack_meets_rfc (starts := QuietStackExample.quiet_starts_port9)

/-- C2: the stack still answers its transport calls, but leaves out the
middle layer's native count call even though it returns a count. -/
theorem omitted_middle_answer (port : U16) (s₀ : QuietState)
    (start : quiet_stack.new DiscardExample.ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf middleTell pairRead discardTell middleRead
        DiscardExample.discardApi { middleApi with admits := fun _ _ => False } topApi topApi
        DiscardExample.discardRfc
        (Reading.id DiscardExample.B DiscardExample.U DiscardExample.W DiscardExample.D) middleRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) topRfc (Reading.id (B _) (U _) (W _) (D _ _)) topRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) 0 0 0 0 (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Rel := by
  obtain ⟨Rel, initial, complete⟩ := quiet_stack_meets_rfc port s₀ start
  obtain ⟨r₁, r₂, r₃, r₄, m₁, m₂, m₃, m₄, related⟩ := complete.parts
  refine ⟨Rel, initial, ⟨?_, complete.step, complete.answers⟩⟩
  exact ⟨r₁, r₂, r₃, r₄, m₁, { m₂ with call := fun _ _ impossible _ => impossible.elim },
    m₃, m₄, related⟩

/--
error: #stack_shape QuietStackAcceptance.omitted_middle_answer refused:
C2 (API): the API admits only some calls: fun x x_1 => False
-/
#guard_msgs in
#stack_shape omitted_middle_answer (starts := QuietStackExample.quiet_starts_port9)

/-- C4: a refusal from above the first upper layer ruled out. -/
theorem upper_ruled_out (port : U16)
    (s₀ : QuietState)
    (start : quiet_stack.new DiscardExample.ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf middleTell pairRead discardTell middleRead
        DiscardExample.discardApi
        middleApi topApi topApi DiscardExample.discardRfc
        (Reading.id DiscardExample.B DiscardExample.U DiscardExample.W DiscardExample.D) middleRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) topRfc (Reading.id (B _) (U _) (W _) (D _ _)) topRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) 0 0 0 0 (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) Rel :=
  quiet_stack_with_upper_refusal port s₀ start (fun _ _ => False)

/--
error: #stack_shape QuietStackAcceptance.upper_ruled_out refused:
C4 (nothing ruled out): the form's relation u₃ holds of nothing: fun x x_1 => False
-/
#guard_msgs in
#stack_shape upper_ruled_out (starts := QuietStackExample.quiet_starts_port9)

/-- B3: the stack on one port, a number. -/
theorem one_port
    (s₀ : QuietState)
    (start : quiet_stack.new DiscardExample.ports 9#u16 = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf middleTell pairRead discardTell middleRead
        DiscardExample.discardApi
        middleApi topApi topApi DiscardExample.discardRfc
        (Reading.id DiscardExample.B DiscardExample.U DiscardExample.W DiscardExample.D) middleRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) topRfc (Reading.id (B _) (U _) (W _) (D _ _)) topRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) 0 0 0 0 (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Rel :=
  quiet_stack_meets_rfc 9#u16 s₀ start

/--
error: #stack_shape QuietStackAcceptance.one_port refused:
B3 (every configuration): the constructor's argument 9#u16 is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts
-/
#guard_msgs in
#stack_shape one_port (starts := QuietStackExample.quiet_starts_port9)

end QuietStackAcceptance

/-! # `#stack_shape_report` on the Discard example and on a fixture reading

The report (checks C5, C6, C7, the readings' B3 and E; `RfcAcceptance.lean`,
"The shape report") prints and fails no build. Here `#guard_msgs` pins what
it prints, so each check is shown to flag what it must and to accept a
correct tag.

The Discard example's reading takes a record from below and gives nothing
(C5: RFC 863's service discards, and nothing tags it), has no `Due`, and its
theorem `DiscardExample.recoverable` makes every log recoverable at every
time (C6).

The fixture `fxRfc` has one event of each kind the report reads:
* `data … none` takes a datagram and drops it with no tag (C5 untagged);
* `junk` is a discard tagged with a quoted permission its step reaches and a
  negative witness (C5 tagged);
* `quiet` is tagged with a predicate that has no quote, which its step
  does not reach (C5 tag fails);
* `flush` is a drain, tagged on its negative witness (C7 tagged);
* `expire` takes nothing from either neighbour, has no tag, and
  `fx_expire_finishes` finishes a log with it (C7: finishes logs, no
  trigger);
* `pick` takes a function the log picks (C7 free choice);
* `fxReading` fixes two fields of the configuration: `strict`, tagged
  `rfc_must true` and given `false` (B3 breaks its tag), and `echo`, tagged
  `rfc_must true` and given `true`; `limit` is tagged `rfc_from_config` and
  is a binder.
`fxTimed` states a deadline (`Due`), and `fx_timed_can_miss` is the
witness that it binds (C6). `fxUnhurried` has no deadline by a tagged,
quoted definition (C6 accepts it). -/

namespace ShapeReportFixture

open Machines

/-- The fixture's events. -/
inductive Fx where
  /-- A datagram from below, handed up as `out`, or dropped. -/
  | data (b : Nat) (out : Option Nat)
  /-- A datagram of the wrong version, discarded. -/
  | junk (b : Nat)
  /-- A datagram dropped. -/
  | quiet (b : Nat)
  /-- One unit of the backlog drained. -/
  | flush (t : Nat)
  /-- The backlog cleared. -/
  | expire (t : Nat)
  /-- The backlog set by a function the event carries. -/
  | pick (f : Nat → Nat)

/-- The fixture's configuration. -/
structure FxCfg where
  limit : Nat
  echo : Bool
  strict : Bool
  /-- Whether to delay the acknowledgement of a datagram.

  RFC text (verbatim):
  RFC 1122 4.2.3.2:
    A TCP SHOULD implement a delayed ACK, but an ACK should not
    be excessively delayed
  -/
  delayAck : Bool
  /-- A field no tag names. -/
  ttl : Nat

/-- A datagram whose version is not 4 may be dropped.

RFC text (verbatim):
RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.
-/
def FxWrongVersion (b : Nat) : Prop := b ≠ 4

/-- A permission with no RFC text. -/
def FxQuiet (b : Nat) : Prop := b = 0

/-- The fixture's steps, over the backlog. -/
def fxStep (c : FxCfg) : Nat → Fx → Nat → Prop
  | q, .data b out, q' => (out = some b ∨ (out = none ∧ c.limit < b)) ∧ q' = q + 1
  | q, .junk b, q' => FxWrongVersion b ∧ q' = q
  | q, .quiet _, q' => q' = q
  | q, .flush _, q' => 0 < q ∧ q' = q - 1
  | _, .expire _, q' => q' = 0
  | q, .pick f, q' => q' = f q

/-- The fixture read as an `Rfc`: datagrams from below, handed up. -/
def fxRfc (c : FxCfg) : Rfc Fx Nat Nat Unit Unit :=
  Rfc.ofSteps (· = 0) (fxStep c) (· = 0)
    (fun
      | .data b _ | .junk b | .quiet b => [b]
      | _ => [])
    (fun _ => [])
    (fun
      | .data _ out => out.toList
      | _ => [])
    (fun _ => [])
    (fun
      | .flush t | .expire t => some t
      | _ => none)

/-- The fixture for any limit, `echo` and `strict` fixed. -/
def fxReading (limit : Nat) : Rfc Fx Nat Nat Unit Unit := fxRfc ⟨limit, true, false, true, 64⟩

attribute [rfc_from_config] FxCfg.limit
attribute [rfc_must true] FxCfg.echo
attribute [rfc_must true] FxCfg.strict

/-- The reading delays acknowledgements, as the code does. -/
@[rfc_optional FxCfg.delayAck]
theorem fx_delays_acks (limit : Nat) : (⟨limit, true, false, true, 64⟩ : FxCfg).delayAck = true :=
  rfl

/-- The step never discards a version-4 datagram. -/
@[rfc_discard FxWrongVersion Fx.junk]
theorem fx_junk_keeps_v4 (c : FxCfg) (q q' : Nat) : ¬ fxStep c q (.junk 4) q' := by
  simp [fxStep, FxWrongVersion]

/-- A negative witness about a predicate the step never uses. -/
@[rfc_discard FxQuiet Fx.quiet]
theorem fx_quiet_one : ¬ FxQuiet 1 := by
  simp [FxQuiet]

/-- Nothing drains an empty backlog. -/
@[rfc_trigger drain Fx.flush]
theorem fx_flush_needs_backlog (c : FxCfg) (q' : Nat) : ¬ fxStep c 0 (.flush 0) q' := by
  simp [fxStep]

/-- `expire` finishes a log. -/
theorem fx_expire_finishes (c : FxCfg) : (fxRfc c).Recoverable [.data 1 (some 1)] 0 :=
  ⟨[.expire 0], fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩,
    fun _ _ _ _ => Nat.zero_le _,
    ⟨0, Rfc.Runs.snoc (log := [Fx.data 1 (some 1)])
      (Rfc.Runs.snoc (log := []) (Rfc.Runs.nil rfl) ⟨Or.inl rfl, rfl⟩) rfl, rfl⟩⟩

/-- The empty log is recoverable at every time. -/
theorem fx_empty_recoverable (c : FxCfg) (t : Nat) : (fxRfc c).Recoverable [] t :=
  Rfc.Recoverable.of_finished (r := fxRfc c) ⟨0, Rfc.Runs.nil rfl, rfl⟩ t

/-- The fixture with a deadline: a log is finished only when it is empty,
and anything logged is due by time 10. -/
def fxTimed (c : FxCfg) : Rfc Fx Nat Nat Unit Unit :=
  { fxRfc c with
    Finished := fun l => l = []
    Due := fun l t => l ≠ [] ∧ 10 ≤ t }

/-- The deadline binds: a datagram handed up cannot be finished. -/
theorem fx_timed_can_miss :
    ∃ l t, (fxTimed ⟨0, true, true, true, 64⟩).Allowed l ∧ ¬ (fxTimed ⟨0, true, true, true, 64⟩).Recoverable l t := by
  refine ⟨[.data 1 (some 1)], 0, ?_, ?_⟩
  · show ∃ q, Rfc.Runs (· = 0) (fxStep ⟨0, true, true, true, 64⟩) [Fx.data 1 (some 1)] q
    exact ⟨1, Rfc.Runs.snoc (log := []) (Rfc.Runs.nil rfl) ⟨Or.inl rfl, rfl⟩⟩
  · rintro ⟨_, _, _, h⟩
    simp [fxTimed] at h

/-- No deadline: UDP sets none.

RFC text (verbatim):
RFC 1122 4.1.1:
  The User Datagram Protocol UDP [UDP:1] offers only a minimal
  transport service -- non-guaranteed datagram delivery -- and
  gives applications direct access to the datagram service of the
  IP layer.
-/
@[rfc_no_deadline]
def fxNoDeadline (_ : List Fx) (_ : Nat) : Prop := False

/-- The fixture with no deadline, by the tagged definition. -/
def fxUnhurried (c : FxCfg) : Rfc Fx Nat Nat Unit Unit :=
  { fxRfc c with Due := fxNoDeadline }

end ShapeReportFixture

/--
info: #stack_shape_report DiscardExample.discard_meets_rfc (report only: nothing here fails a build)
Rfc discardRfc:
reading: DiscardExample.discardRfc; events Machines.Calls.Ev (13 constructors, 13 paths, 0 more the step rules out); no step relation (the step labels are left out)
C5 (tagged discards): 3 untagged, 0 tagged, 0 failing tags
C5 untagged discard: below takes an input from below and gives nothing up or down
C5 untagged discard: unsent takes an input from below and gives nothing up or down
C5 untagged discard: above takes an input from above and gives nothing up or down
C6 (nonvacuous Due):
C6 no deadline: Due is the default `fun _ _ => False`, so `MeetsRfc.prepare`'s `¬ Due` asks nothing
C6 no witness: no theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t` for this reading, so no deadline is shown to bind
C6 recoverable at every time: DiscardExample.recoverable states `Recoverable l t` with no hypothesis on t
C7 (logs finished only by timer or drain events): 0 untagged events built by proofs of `Recoverable`, 10 other untagged, 0 tagged, 0 failing tags, 0 free-choice arguments
C7 untagged: offered takes nothing from either neighbour
C7 untagged: up takes nothing from either neighbour
C7 untagged: down takes nothing from either neighbour
C7 untagged: deferred takes nothing from either neighbour
C7 untagged: lost takes nothing from either neighbour
C7 untagged: released takes nothing from either neighbour
C7 untagged: failedUp takes nothing from either neighbour
C7 untagged: failed takes nothing from either neighbour
C7 untagged: resolving takes nothing from either neighbour
C7 untagged: waiting takes nothing from either neighbour
B3 (configuration in the readings): 0 fixed values of 0 fields and arguments, 0 breaking their tags
E (configuration fields): 0 untagged, 0 tagged of 0 fields
Reading Reading.id (Took (Slice U8) layer.NoUnit) (Told layer.NoUnit U64 layer.NoUnit) (Asked layer.NoUnit layer.NoUnit discard. …: B3 (structures the reading writes): 0 fixed fields
-/
#guard_msgs in
#stack_shape_report DiscardExample.discard_meets_rfc

/--
info: #stack_shape_report ShapeReportFixture.fxReading (report only: nothing here fails a build)
Rfc ShapeReportFixture.fxReading:
reading: ShapeReportFixture.fxReading, ShapeReportFixture.fxRfc; events ShapeReportFixture.Fx (6 constructors, 7 paths, 0 more the step rules out); steps by Rfc.ofSteps
C5 (tagged discards): 1 untagged, 1 tagged, 1 failing tags
C5 untagged discard: data [out := none] takes an input from below and gives nothing up or down; the step changes the state
C5 tagged: junk by ShapeReportFixture.fx_junk_keeps_v4 (ShapeReportFixture.FxWrongVersion)
C5 tag fails: quiet by ShapeReportFixture.fx_quiet_one: ShapeReportFixture.FxQuiet's docstring has no `RFC text (verbatim):` quote; the step at quiet does not reach ShapeReportFixture.FxQuiet
C6 (nonvacuous Due):
C6 no deadline: Due is the default `fun _ _ => False`, so `MeetsRfc.prepare`'s `¬ Due` asks nothing
C6 no witness: no theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t` for this reading, so no deadline is shown to bind
C6 recoverable at every time: ShapeReportFixture.fx_empty_recoverable states `Recoverable l t` with no hypothesis on t
C7 (logs finished only by timer or drain events): 1 untagged events built by proofs of `Recoverable`, 1 other untagged, 1 tagged, 0 failing tags, 1 free-choice arguments
C7 finishes logs, no trigger: expire takes nothing from either neighbour; built in 1 proof of `Recoverable`: ShapeReportFixture.fx_expire_finishes
C7 untagged: pick takes nothing from either neighbour
C7 tagged drain: flush by ShapeReportFixture.fx_flush_needs_backlog
C7 free choice: pick has the argument f : ℕ → ℕ, a function the log picks per event
B3 (configuration in the readings): 4 fixed values of 5 fields and arguments, 1 breaking their tags
B3 fixed: fxRfc c.echo := true [rfc_must]
B3 fixed: fxRfc c.strict := false [rfc_must true, given another value]
B3 fixed: fxRfc c.delayAck := true [rfc_optional (ShapeReportFixture.fx_delays_acks)]
B3 fixed: fxRfc c.ttl := 64
E (configuration fields): 1 untagged, 4 tagged of 5 fields
E untagged: fxRfc c.ttl (fixed)
-/
#guard_msgs in
#stack_shape_report ShapeReportFixture.fxReading

/--
info: #stack_shape_report ShapeReportFixture.fxTimed (report only: nothing here fails a build)
Rfc ShapeReportFixture.fxTimed:
reading: ShapeReportFixture.fxTimed; events ShapeReportFixture.Fx (6 constructors, 7 paths, 0 more the step rules out); steps by Rfc.ofSteps
C5 (tagged discards): 1 untagged, 1 tagged, 1 failing tags
C5 untagged discard: data [out := none] takes an input from below and gives nothing up or down; the step changes the state
C5 tagged: junk by ShapeReportFixture.fx_junk_keeps_v4 (ShapeReportFixture.FxWrongVersion)
C5 tag fails: quiet by ShapeReportFixture.fx_quiet_one: ShapeReportFixture.FxQuiet's docstring has no `RFC text (verbatim):` quote; the step at quiet does not reach ShapeReportFixture.FxQuiet
C6 (nonvacuous Due):
C6: Due is fun l t => l ≠ [] ∧ 10 ≤ t
C6 witness: ShapeReportFixture.fx_timed_can_miss
C7 (logs finished only by timer or drain events): 0 untagged events built by proofs of `Recoverable`, 2 other untagged, 1 tagged, 0 failing tags, 1 free-choice arguments
C7 untagged: expire takes nothing from either neighbour
C7 untagged: pick takes nothing from either neighbour
C7 tagged drain: flush by ShapeReportFixture.fx_flush_needs_backlog
C7 free choice: pick has the argument f : ℕ → ℕ, a function the log picks per event
B3 (configuration in the readings): 0 fixed values of 0 fields and arguments, 0 breaking their tags
E (configuration fields): 0 untagged, 0 tagged of 0 fields
-/
#guard_msgs in
#stack_shape_report ShapeReportFixture.fxTimed

/--
info: #stack_shape_report ShapeReportFixture.fxUnhurried (report only: nothing here fails a build)
Rfc ShapeReportFixture.fxUnhurried:
reading: ShapeReportFixture.fxUnhurried; events ShapeReportFixture.Fx (6 constructors, 7 paths, 0 more the step rules out); steps by Rfc.ofSteps
C5 (tagged discards): 1 untagged, 1 tagged, 1 failing tags
C5 untagged discard: data [out := none] takes an input from below and gives nothing up or down; the step changes the state
C5 tagged: junk by ShapeReportFixture.fx_junk_keeps_v4 (ShapeReportFixture.FxWrongVersion)
C5 tag fails: quiet by ShapeReportFixture.fx_quiet_one: ShapeReportFixture.FxQuiet's docstring has no `RFC text (verbatim):` quote; the step at quiet does not reach ShapeReportFixture.FxQuiet
C6 (nonvacuous Due):
C6: Due is ShapeReportFixture.fxNoDeadline, no deadline by the RFC (tagged rfc_no_deadline, quoted)
C6 no witness: no theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t` for this reading, so no deadline is shown to bind
C7 (logs finished only by timer or drain events): 0 untagged events built by proofs of `Recoverable`, 2 other untagged, 1 tagged, 0 failing tags, 1 free-choice arguments
C7 untagged: expire takes nothing from either neighbour
C7 untagged: pick takes nothing from either neighbour
C7 tagged drain: flush by ShapeReportFixture.fx_flush_needs_backlog
C7 free choice: pick has the argument f : ℕ → ℕ, a function the log picks per event
B3 (configuration in the readings): 0 fixed values of 0 fields and arguments, 0 breaking their tags
E (configuration fields): 0 untagged, 0 tagged of 0 fields
-/
#guard_msgs in
#stack_shape_report ShapeReportFixture.fxUnhurried

/-! # Both kinds of `rfc_trigger` tag

`TriggerFixture.trRfc` has two events that take nothing from either
neighbour: `fire`, a timer's (it may happen only once the deadline in the
state has passed), and `drain`, a drain's (it takes one unit of a backlog a
triggered event left). Each is tagged with its kind on its negative
witness, and the report names each with its own kind. -/

namespace TriggerFixture

open Machines

/-- The fixture's state: a deadline and a backlog. -/
structure TrState where
  deadline : Nat
  backlog : Nat

/-- The fixture's events. -/
inductive Tr where
  /-- The timer runs out at `t`. -/
  | fire (t : Nat)
  /-- One unit of the backlog goes at `t`. -/
  | drain (t : Nat)

/-- The fixture's steps. -/
def trStep : TrState → Tr → TrState → Prop
  | q, .fire t, q' => q.deadline ≤ t ∧ q' = { q with backlog := q.backlog + 1 }
  | q, .drain _, q' => 0 < q.backlog ∧ q' = { q with backlog := q.backlog - 1 }

/-- The fixture read as an `Rfc`. -/
def trRfc : Rfc Tr Unit Unit Unit Unit :=
  Rfc.ofSteps (· = ⟨10, 0⟩) trStep (·.backlog = 0)
    (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun
      | .fire t | .drain t => some t)

/-- The timer does not run out before its deadline. -/
@[rfc_trigger timer Tr.fire]
theorem tr_fire_not_early (q' : TrState) : ¬ trStep ⟨10, 0⟩ (.fire 9) q' := by
  simp [trStep]

/-- Nothing drains an empty backlog. -/
@[rfc_trigger drain Tr.drain]
theorem tr_drain_needs_backlog (q' : TrState) : ¬ trStep ⟨10, 0⟩ (.drain 0) q' := by
  simp [trStep]

end TriggerFixture

/--
info: #stack_shape_report TriggerFixture.trRfc (report only: nothing here fails a build)
Rfc TriggerFixture.trRfc:
reading: TriggerFixture.trRfc; events TriggerFixture.Tr (2 constructors, 2 paths, 0 more the step rules out); steps by Rfc.ofSteps
C5 (tagged discards): 0 untagged, 0 tagged, 0 failing tags
C6 (nonvacuous Due):
C6 no deadline: Due is the default `fun _ _ => False`, so `MeetsRfc.prepare`'s `¬ Due` asks nothing
C6 no witness: no theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t` for this reading, so no deadline is shown to bind
C7 (logs finished only by timer or drain events): 0 untagged events built by proofs of `Recoverable`, 0 other untagged, 2 tagged, 0 failing tags, 0 free-choice arguments
C7 tagged timer: fire by TriggerFixture.tr_fire_not_early
C7 tagged drain: drain by TriggerFixture.tr_drain_needs_backlog
B3 (configuration in the readings): 0 fixed values of 0 fields and arguments, 0 breaking their tags
E (configuration fields): 0 untagged, 0 tagged of 0 fields
-/
#guard_msgs in
#stack_shape_report TriggerFixture.trRfc
