import RfcAcceptance
import DiscardExample
import QuietStackExample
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
B1 (hypotheses): fresh names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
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
B1 (hypotheses): fresh names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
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
B1 (hypotheses): a names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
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
B1 (hypotheses): short names [b] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: b.length ≤ 1500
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
B1 (hypotheses): fresh names [s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.discarded = 0#u64
B2 (a configuration the constructor accepts): DiscardExample.discard_starts_port9 cannot be checked: the statement has no constructor answer
-/
#guard_msgs in
#stack_shape assumed_start (starts := DiscardExample.discard_starts_port9)

/-- B1: a hypothesis carried in a binder's type. -/
theorem proof_in_type (port : U16) (s₀ : { s : discard.Discard // s.discarded = 0#u64 })
    (start : discard.Discard.new ports port = ok (some s₀.1)) : Meets s₀.1 :=
  discard_meets_rfc port s₀.1 start

/--
error: #stack_shape DiscardAcceptance.proof_in_type refused:
B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built
B1 (hypotheses): s₀ is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful]: { s // s.discarded = 0#u64 }
B1 (hypotheses): start names [port, s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: discard.Discard.new discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts port = ok (some ↑s₀)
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
B1 (hypotheses): n is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful]: { n // n > 3 }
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
B1 (hypotheses): low is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful]: Std.Array { p // ↑p < 1024 } 4#usize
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
B1 (hypotheses): p is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful]: LowPort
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

/-- C4: a refusal from above the first upper layer ruled out. -/
theorem upper_ruled_out (port : U16)
    (s₀ : StackState discard.Discard quiet_stack.Middle quiet_stack.Top quiet_stack.Top (Slice U8)
      layer.NoUnit quiet_stack.Packet layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit
      layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit
      layer.NoUnit Unit Unit Unit Unit)
    (start : quiet_stack.new DiscardExample.ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf DiscardExample.discardApi
        middleApi topApi topApi DiscardExample.discardRfc
        (Reading.id DiscardExample.B DiscardExample.U DiscardExample.W DiscardExample.D) middleRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) topRfc (Reading.id (B _) (U _) (W _) (D _ _)) topRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) 0 0 0 0 (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => False) (fun _ _ => True) Rel := by
  obtain ⟨d, m, t₁, t₂⟩ := new_parts start
  exact stack_meets_rfc (DiscardExample.meets _ _) (middle_meets _ _) (top_meets _ _) (top_meets _ _)
    (fun _ rq _ _ _ => by cases rq) (fun _ rq _ _ _ => by cases rq) (fun _ rq _ _ _ => by cases rq)
    (fun x => ⟨x.protocol, rfl⟩) (by simp) (DiscardExample.rel_start d)
    ⟨rfl, allowed_nil, by simp [m]⟩ ⟨rfl, allowed_nil, by simp [t₁]⟩ ⟨rfl, allowed_nil, by simp [t₂]⟩

/--
error: #stack_shape QuietStackAcceptance.upper_ruled_out refused:
C4 (nothing ruled out): the form's relation u₃ holds of nothing: fun x x_1 => False
-/
#guard_msgs in
#stack_shape upper_ruled_out (starts := QuietStackExample.quiet_starts_port9)

/-- B3: the stack on one port, a number. -/
theorem one_port
    (s₀ : StackState discard.Discard quiet_stack.Middle quiet_stack.Top quiet_stack.Top (Slice U8)
      layer.NoUnit quiet_stack.Packet layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit
      layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit
      layer.NoUnit Unit Unit Unit Unit)
    (start : quiet_stack.new DiscardExample.ports 9#u16 = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf DiscardExample.discardApi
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
