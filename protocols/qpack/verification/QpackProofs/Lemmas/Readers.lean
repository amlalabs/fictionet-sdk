module

public import QpackProofs.Effect.Read

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The three readers, stated against the RFC spec alone

`read_representation_rfc`, `read_instruction_rfc` and `read_feedback_rfc`
restate `read_representation_spec`, `read_instruction_spec` and
`read_feedback_spec` with nothing but translated functions and the
definitions of the QPACK RFC spec (RFC 9204 Sections 4.1, 4.3, 4.4 and
4.5): the spec's limits for the decoder's, the octets, the failures, and
what each translated string stands for are written in the statement. A
string's octets are read through `Qpack.HuffmanDecodes` when its Huffman
flag is set (RFC 7541 Section 5.2). When the element ends the block, the
block's octets from its start are a permitted encoding of it
(`RepOctets`, `EncoderInstrOctets`, `DecoderInstrOctets`). -/

open Aeneas Aeneas.Std Result
open Library PrefixIntRefines
open fictionet_proto_qpack

namespace QpackRefines

/-- The spec's limits for a decoder's limits (`limitsOf`). -/
local macro "LIM(" L:term ")" : term => `(({ maxValue := fun _ => 2 ^ 62 - 1, maxOctets := fun _ => max 9 (decoder.Limits.octets_max $L).val, maxStringLength := (decoder.Limits.string_max $L).val, value_floor := fun _ => Nat.le_refl _, octets_floor := fun _ => Nat.le_max_left _ _ } : Qpack.Limits))

/-- The octets a translated byte list holds (`octs`). -/
local macro "OCTS(" l:term ")" : term => `(List.map (fun b : U8 => UInt8.ofNat b.val) $l)

/-- The decoder's failure as the spec's (`failOf`). -/
local macro "FAIL(" f:term ")" : term => `((match $f:term with | decoder.Fail.Truncated => Qpack.Fail.truncated | decoder.Fail.OverLimit => Qpack.Fail.overLimit | decoder.Fail.BadHuffman => Qpack.Fail.badHuffman))

/-- The string a translated text stands for in the block (`TextHolds`). -/
local macro "TEXT(" block:term "," t:term "," s:term ")" : term => `(((decoder.Text.start $t).val ≤ (decoder.Text.end $t).val ∧ (decoder.Text.end $t).val ≤ List.length $block ∧ (decoder.Text.length $t).val = List.length $s ∧ (if decoder.Text.huffman $t then Qpack.HuffmanDecodes (OCTS((($block).drop (decoder.Text.start $t).val).take ((decoder.Text.end $t).val - (decoder.Text.start $t).val))) $s else OCTS((($block).drop (decoder.Text.start $t).val).take ((decoder.Text.end $t).val - (decoder.Text.start $t).val)) = $s)))

/-- A field reference as the spec's (`refOf`). -/
local macro "REF(" r:term ")" : term => `((match $r:term with | decoder.Reference.Static i => Qpack.FieldRef.static i.val | decoder.Reference.Relative i => Qpack.FieldRef.relative i.val | decoder.Reference.PostBase i => Qpack.FieldRef.postBase i.val))

/-- An insert's name reference as the spec's (`insRefOf`). -/
local macro "INSREF(" r:term ")" : term => `((match $r:term with | decoder.Name.Static i => Qpack.InsRef.static i.val | decoder.Name.Dynamic i => Qpack.InsRef.dynamic i.val))

theorem textHolds_iff (block : List U8) (t : decoder.Text) (s : List UInt8) :
    TextHolds block t s ↔ TEXT(block, t, s) := by
  unfold TextHolds dataOf octs
  cases h : t.huffman <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte, Qpack.huffmanDecode_iff] <;> rfl

theorem failOf_eq (f : decoder.Fail) : failOf f = FAIL(f) := by
  cases f <;> rfl

/-- Sections 4.1 and 4.5.2 to 4.5.6: `read_representation` reads one field
line representation as `Qpack.parseRep` does, under the spec's limits for
the decoder's, and fails exactly when it does, with its failure. -/
theorem read_representation_rfc (L : decoder.Limits)
    (hL : 9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize) (hat : here.val < block.val.length) :
    ∃ r, decoder.read_representation block here L = ok r ∧
      match r with
      | .Ok (rep, next) => ∃ spec : Qpack.Rep,
          Qpack.parseRep LIM(L) OCTS(block.val.drop here.val) =
            .ok (spec, OCTS(block.val.drop next.val)) ∧
          (match rep with
            | .Indexed r => spec = .indexed REF(r)
            | .NameReference never «name» value => ∃ v, TEXT(block.val, value, v) ∧
                spec = .literalRef never REF(«name») v
            | .Literal never «name» value => ∃ n v, TEXT(block.val, «name», n) ∧
                TEXT(block.val, value, v) ∧ spec = .literal never n v) ∧
          here.val < next.val ∧ next.val ≤ block.val.length ∧
          (next.val = block.val.length → Qpack.RepOctets spec OCTS(block.val.drop here.val))
      | .Err f => Qpack.parseRep LIM(L) OCTS(block.val.drop here.val) = .error FAIL(f) := by
  obtain ⟨r, hr, hres⟩ := read_representation_spec L hL block hb here hat
  refine ⟨r, hr, ?_⟩
  rcases r with ⟨rep, next⟩ | f
  · obtain ⟨rok⟩ := hres
    exists rok.spec
    refine ⟨rok.parses, ?_, rok.lt, ?_⟩
    · have hh := rok.holds
      cases rep with
      | Indexed r => exact hh
      | NameReference never nm value =>
        obtain ⟨v, hv, he⟩ := hh
        exact ⟨v, (textHolds_iff _ _ _).mp hv, he⟩
      | Literal never nm value =>
        obtain ⟨lp⟩ := hh
        exists lp.nameBytes, lp.value
        exact ⟨(textHolds_iff _ _ _).mp lp.nameHolds, (textHolds_iff _ _ _).mp lp.valueHolds, lp.specEq⟩
    · refine ⟨rok.le, fun hend => ⟨limitsOf L, ?_⟩⟩
      have hnil : block.val.drop next.val = [] := List.drop_eq_nil_of_le (by omega)
      have := rok.parses
      rw [hnil] at this
      exact this
  · cases f <;> exact hres

/-- Section 4.3: `read_instruction` reads one encoder instruction as
`Qpack.parseEncoderInstr` does, and fails exactly when it does. -/
theorem read_instruction_rfc (L : decoder.Limits)
    (hL : 9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max) (block : Slice U8)
    (hb : 2 * block.val.length ≤ Usize.max) (here : Usize) (hat : here.val < block.val.length) :
    ∃ r, decoder.read_instruction block here L = ok r ∧
      match r with
      | .Ok (i, next) => ∃ spec : Qpack.EncoderInstr,
          Qpack.parseEncoderInstr LIM(L) OCTS(block.val.drop here.val) =
            .ok (spec, OCTS(block.val.drop next.val)) ∧
          (match i with
            | .SetCapacity c => spec = .setCapacity c.val
            | .InsertNameRef «name» value => ∃ v, TEXT(block.val, value, v) ∧
                spec = .insertNameRef INSREF(«name») v
            | .InsertLiteral «name» value => ∃ n v, TEXT(block.val, «name», n) ∧
                TEXT(block.val, value, v) ∧ spec = .insertLiteral n v
            | .Duplicate r => spec = .duplicate r.val) ∧
          here.val < next.val ∧ next.val ≤ block.val.length ∧
          (next.val = block.val.length →
            Qpack.EncoderInstrOctets spec OCTS(block.val.drop here.val))
      | .Err f => Qpack.parseEncoderInstr LIM(L) OCTS(block.val.drop here.val) =
          .error FAIL(f) := by
  obtain ⟨r, hr, hres⟩ := read_instruction_spec L hL block hb here hat
  refine ⟨r, hr, ?_⟩
  rcases r with ⟨i, next⟩ | f
  · obtain ⟨iok⟩ := hres
    exists iok.spec
    refine ⟨iok.parses, ?_, iok.lt, ?_⟩
    · have hh := iok.holds
      cases i with
      | SetCapacity c => exact hh
      | InsertNameRef nm value =>
        obtain ⟨v, hv, he⟩ := hh
        exact ⟨v, (textHolds_iff _ _ _).mp hv, he⟩
      | InsertLiteral nm value =>
        obtain ⟨lp⟩ := hh
        exists lp.nameBytes, lp.value
        exact ⟨(textHolds_iff _ _ _).mp lp.nameHolds, (textHolds_iff _ _ _).mp lp.valueHolds, lp.specEq⟩
      | Duplicate r => exact hh
    · refine ⟨iok.le, fun hend => ⟨limitsOf L, ?_⟩⟩
      have hnil : block.val.drop next.val = [] := List.drop_eq_nil_of_le (by omega)
      have := iok.parses
      rw [hnil] at this
      exact this
  · cases f <;> exact hres

/-- Section 4.4: `read_feedback` reads one decoder instruction as
`Qpack.parseDecoderInstr` does, and fails exactly when it does. -/
theorem read_feedback_rfc (L : decoder.Limits)
    (hL : 9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max) (block : Slice U8)
    (here : Usize) (hat : here.val < block.val.length) :
    ∃ r, decoder.read_feedback block here L = ok r ∧
      match r with
      | .Ok (i, next) =>
          Qpack.parseDecoderInstr LIM(L) OCTS(block.val.drop here.val) =
            .ok ((match i with
              | .SectionAck s => Qpack.DecoderInstr.sectionAck s.val
              | .StreamCancel s => Qpack.DecoderInstr.streamCancel s.val
              | .Increment k => Qpack.DecoderInstr.insertCountIncrement k.val),
              OCTS(block.val.drop next.val)) ∧
          here.val < next.val ∧ next.val ≤ block.val.length ∧
          (next.val = block.val.length →
            Qpack.DecoderInstrOctets (match i with
              | .SectionAck s => Qpack.DecoderInstr.sectionAck s.val
              | .StreamCancel s => Qpack.DecoderInstr.streamCancel s.val
              | .Increment k => Qpack.DecoderInstr.insertCountIncrement k.val)
              OCTS(block.val.drop here.val))
      | .Err f => Qpack.parseDecoderInstr LIM(L) OCTS(block.val.drop here.val) =
          .error FAIL(f) := by
  obtain ⟨r, hr, hres⟩ := read_feedback_spec L hL block here hat
  refine ⟨r, hr, ?_⟩
  rcases r with ⟨i, next⟩ | f
  · obtain ⟨hp, hlt, hle⟩ := hres
    cases i <;> exact ⟨hp, hlt, hle, fun hend => ⟨limitsOf L, by
      have hnil : block.val.drop next.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hp; exact hp⟩⟩
  · cases f <;> exact hres

#print axioms read_representation_rfc
#print axioms read_instruction_rfc
#print axioms read_feedback_rfc

end QpackRefines
