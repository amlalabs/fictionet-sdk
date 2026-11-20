import Http2EngineSpec.Hpack
import Http2EngineSpec.HpackEncoding

namespace Hpack.Sender

open Http2Spec.Interface.Satisfiable (intEnc)

/-- A sender uses the RFC 7541 section 5.1 integer algorithm for string
    lengths. Raw and Huffman string data remain choices. -/
def StringWire (decoded encoded : Bytes) : Prop :=
  ∃ huffman : Bool, ∃ data : Bytes,
    (if huffman then HuffDecodes data decoded else data = decoded) ∧
      encoded = intEnc 7 (if huffman then 1 else 0) data.length ++ data

/-- Sender encodings use the RFC integer algorithm for every integer field.
    All indexed and literal forms, dynamic insertion, and Huffman choices
    remain available. This policy does not reject peer encodings. -/
def RepWire : Rep → Bytes → Prop
  | .indexed index, bytes => index ≠ 0 ∧ bytes = intEnc 7 1 index
  | .literal kind (.index index) value, bytes =>
    index ≠ 0 ∧ ∃ encoded, StringWire value encoded ∧
      bytes = intEnc kind.prefixBits kind.pattern index ++ encoded
  | .literal kind (.literal nm) value, bytes =>
    ∃ encodedName encodedValue, StringWire nm encodedName ∧
      StringWire value encodedValue ∧
      bytes = intEnc kind.prefixBits kind.pattern 0 ++ encodedName ++ encodedValue
  | .sizeUpdate size, bytes => bytes = intEnc 5 1 size

def BlockWire : List Rep → Bytes → Prop
  | [], bytes => bytes = []
  | rep :: reps, bytes =>
    ∃ first rest, bytes = first ++ rest ∧ RepWire rep first ∧ BlockWire reps rest

/-- Engine sender policy: at most the smallest intervening table maximum
    and the final table maximum are signaled (RFC 7541 section 4.2, as
    `Hpack.EncoderAllowed` requires of every encoder), and integer fields use
    its section 5.1 algorithm. The generic RFC relation still permits
    nonminimal integers. -/
def Writes (ctx : Ctx) (fields : List Input) (bytes : Bytes) (next : Ctx) : Prop :=
  ∃ reps, BlockWire reps bytes ∧ (reps.filter Rep.isSizeUpdate).length ≤ 2 ∧
    UpdatesFirst reps ∧ PendingMet ctx reps ∧
    ∃ out mid, run ctx reps = some (out, mid) ∧ next = mid.endBlock ∧
      out.length = fields.length ∧
      ∀ pair ∈ out.zip fields,
        pair.1.field = pair.2.field ∧
          (pair.2.neverIndexed = true → pair.1.neverIndexed = true)

theorem string_allowed {decoded encoded : Bytes} (wire : StringWire decoded encoded) :
    Hpack.StrWire anyInt decoded encoded := by
  obtain ⟨huffman, data, payload, rfl⟩ := wire
  refine ⟨huffman, data.length, _, data, rfl, ⟨?_, trivial⟩, rfl, payload⟩
  cases huffman <;>
    exact Http2Spec.Interface.Satisfiable.intEnc_wire 7 _ _ (by decide) (by decide)

theorem rep_allowed {rep : Rep} {bytes : Bytes} (wire : RepWire rep bytes) :
    Hpack.RepWire anyInt rep bytes := by
  cases rep with
  | indexed index =>
    obtain ⟨positive, rfl⟩ := wire
    exact ⟨positive, Http2Spec.Interface.Satisfiable.intEnc_wire 7 1 _ (by decide) (by decide),
      trivial⟩
  | sizeUpdate size =>
    subst bytes
    exact ⟨Http2Spec.Interface.Satisfiable.intEnc_wire 5 1 _ (by decide) (by decide), trivial⟩
  | literal kind source value =>
    have bits : 1 ≤ kind.prefixBits := by cases kind <;> decide
    have flags : (kind.pattern + 1) * 2 ^ kind.prefixBits ≤ 256 := by cases kind <;> decide
    cases source with
    | index index =>
      obtain ⟨positive, encoded, str, rfl⟩ := wire
      exact ⟨positive, _, encoded, rfl,
        ⟨Http2Spec.Interface.Satisfiable.intEnc_wire _ _ _ bits flags, trivial⟩,
        string_allowed str⟩
    | literal nm =>
      obtain ⟨encodedName, encodedValue, names, values, rfl⟩ := wire
      exact ⟨_, encodedName, encodedValue, rfl,
        Http2Spec.Interface.Satisfiable.intEnc_wire _ _ _ bits flags,
        string_allowed names, string_allowed values⟩

theorem block_allowed {reps : List Rep} {bytes : Bytes} (wire : BlockWire reps bytes) :
    Hpack.BlockWire anyInt reps bytes := by
  induction reps generalizing bytes with
  | nil => exact wire
  | cons rep reps ih =>
    obtain ⟨first, rest, rfl, head, tail⟩ := wire
    exact ⟨first, rest, rfl, rep_allowed head, ih tail⟩

/-- The sender policy is a subset of the existing RFC engine relation. -/
theorem Writes.allowed {ctx next : Ctx} {fields : List Input} {bytes : Bytes}
    (written : Writes ctx fields bytes next) : EncoderAllowed ctx fields bytes next := by
  obtain ⟨reps, wire, updates, ordered, pending, out, mid, ran, ended, count, same⟩ := written
  exact ⟨reps, block_allowed wire, ordered, pending, updates, out, mid, ran, ended, count, same⟩

#print axioms Writes.allowed

end Hpack.Sender
