import QpackProofs.Effect.Emitters

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The writers, stated against the RFC spec alone

The emitters of `protocols/qpack/src/qpack.rs` against the QPACK RFC spec
(RFC 9204 Sections 4.1, 4.3, 4.4 and 4.5). -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_codec fictionet_proto_qpack fictionet_proto_huffman fictionet_proto_prefix_int
open QpackRefines

namespace QpackEmitters

/-- One call to `emit` with room for all of `W` writes `W` and reports done. -/
local macro "WRITES(" put:term "," W:term ")" : term => `(∀ out : Slice U8, List.length $W ≤ out.val.length → ∃ (n : Usize) (put' : qpack.Put) (out' : Slice U8), (qpack.Put.Insts.Fictionet_codecEmitEmit).emit $put out = ok ((n, true), put', out') ∧ n.val = List.length $W ∧ out'.val.length = out.val.length ∧ (out'.val.take n.val).map (fun b : U8 => UInt8.ofNat b.val) = $W)

/-- A text's span lies in the bytes. -/
local macro "SPAN(" bytes:term "," lit:term ")" : term => `((fictionet_proto_hpack.hpack.Literal.value $lit).start.val ≤ (fictionet_proto_hpack.hpack.Literal.value $lit).end.val ∧ (fictionet_proto_hpack.hpack.Literal.value $lit).end.val ≤ (Slice.val $bytes).length)

/-- The string `s` a text stands for. -/
local macro "STR(" bytes:term "," lit:term "," s:term ")" : term => `(if fictionet_proto_hpack.hpack.Literal.huffman $lit then Qpack.HuffmanDecodes ((((Slice.val $bytes).drop (fictionet_proto_hpack.hpack.Literal.value $lit).start.val).take ((fictionet_proto_hpack.hpack.Literal.value $lit).end.val - (fictionet_proto_hpack.hpack.Literal.value $lit).start.val)).map fun b : U8 => UInt8.ofNat b.val) $s else ((((Slice.val $bytes).drop (fictionet_proto_hpack.hpack.Literal.value $lit).start.val).take ((fictionet_proto_hpack.hpack.Literal.value $lit).end.val - (fictionet_proto_hpack.hpack.Literal.value $lit).start.val)).map fun b : U8 => UInt8.ofNat b.val) = $s)

/-- The spans a section part's texts need in `bytes`. -/
local macro "PARTSPAN(" bytes:term "," part:term ")" : term => `((match (generalizing := false) $part:term with | qpack.Section.LiteralWithNameRef _ _ _ v => SPAN($bytes, v) | qpack.Section.LiteralWithPostBaseName _ _ v => SPAN($bytes, v) | qpack.Section.LiteralWithLiteralName _ n v => SPAN($bytes, n) ∧ SPAN($bytes, v) | _ => True))

/-- The representation a section part stands for, with the Huffman choices
`h1` and `h2` of its strings. -/
local macro "PARTREP(" bytes:term "," coded:term "," part:term "," rep:term "," h1:term "," h2:term ")" : term => `((match (generalizing := false) $part:term with | qpack.Section.Indexed st idx => $rep = Qpack.Rep.indexed (if st then .static idx.val else .relative idx.val) | qpack.Section.IndexedPostBase idx => $rep = Qpack.Rep.indexed (.postBase idx.val) | qpack.Section.LiteralWithNameRef never st idx v => ∃ s, STR($bytes, v, s) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literalRef never (if st then .static idx.val else .relative idx.val) s | qpack.Section.LiteralWithPostBaseName never idx v => ∃ s, STR($bytes, v, s) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literalRef never (.postBase idx.val) s | qpack.Section.LiteralWithLiteralName never n v => ∃ sn sv, STR($bytes, n, sn) ∧ STR($bytes, v, sv) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman n || $coded) ∧ $h2 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literal never sn sv | _ => False))

/-! ## Decoder instructions (Section 4.4) -/

/-- Sections 4.1 and 4.4: `DecoderInstruction::emitter` refuses an Insert
Count Increment of zero (Section 4.4.3); for every other instruction it
writes the spec's encoding of it, which the RFC permits. -/
theorem decoder_instruction_emit_rfc (i : qpack.DecoderInstruction) :
    (∀ k : U64, i = .InsertCountIncrement k → k.val = 0 →
      qpack.DecoderInstruction.emitter i = ok (.Err .ZeroIncrement)) ∧
    ((∀ k : U64, i = .InsertCountIncrement k → k.val ≠ 0) →
      ∃ put, qpack.DecoderInstruction.emitter i = ok (.Ok put) ∧
        Qpack.DecoderInstrOctets (match i with
            | .SectionAck s => Qpack.DecoderInstr.sectionAck s.val
            | .StreamCancel s => Qpack.DecoderInstr.streamCancel s.val
            | .InsertCountIncrement k => Qpack.DecoderInstr.insertCountIncrement k.val)
          (match i with
            | .SectionAck s => Qpack.DecoderInstr.sectionAck s.val
            | .StreamCancel s => Qpack.DecoderInstr.streamCancel s.val
            | .InsertCountIncrement k => Qpack.DecoderInstr.insertCountIncrement k.val).encode ∧
        WRITES(put, (match i with
            | .SectionAck s => Qpack.DecoderInstr.sectionAck s.val
            | .StreamCancel s => Qpack.DecoderInstr.streamCancel s.val
            | .InsertCountIncrement k => Qpack.DecoderInstr.insertCountIncrement k.val).encode)) := by
  obtain ⟨hz, hok⟩ := decoder_instruction_emitter_effect i
  refine ⟨hz, fun hnz => ?_⟩
  obtain ⟨put, hput, hw⟩ := hok hnz
  exact ⟨put, hput, Qpack.Properties.decoderInstrOctets_encode _, hw⟩

#print axioms decoder_instruction_emit_rfc

/-! ## Encoder instructions (Section 4.3) -/

/-- Sections 4.1 and 4.3: `EncoderInstruction::emitter` writes the spec's
encoding of the instruction its fields stand for, with the Huffman choice
of each string as the writer makes it, and that encoding is one the RFC
permits. -/
theorem encoder_instruction_emit_rfc (i : qpack.EncoderInstruction) (bytes : Slice U8)
    (coded : Bool) (hb : 4 * bytes.val.length ≤ Usize.max)
    (hspan : match (generalizing := false) i with
      | .InsertWithNameRef _ _ v => SPAN(bytes, v)
      | .InsertWithLiteralName n v => SPAN(bytes, n) ∧ SPAN(bytes, v)
      | _ => True) :
    ∃ put, qpack.EncoderInstruction.emitter i bytes coded = ok (.Ok put) ∧
      ∀ (spec : Qpack.EncoderInstr) (h1 h2 : Bool),
        (match (generalizing := false) i with
          | .SetCapacity c => spec = .setCapacity c.val
          | .Duplicate r => spec = .duplicate r.val
          | .InsertWithNameRef st idx v => ∃ s, STR(bytes, v, s) ∧
              h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || coded) ∧
              spec = .insertNameRef (if st then .static idx.val else .dynamic idx.val) s
          | .InsertWithLiteralName n v => ∃ sn sv, STR(bytes, n, sn) ∧ STR(bytes, v, sv) ∧
              h1 = (fictionet_proto_hpack.hpack.Literal.huffman n || coded) ∧
              h2 = (fictionet_proto_hpack.hpack.Literal.huffman v || coded) ∧
              spec = .insertLiteral sn sv) →
        Qpack.EncoderInstrOctets spec (spec.encode h1 h2) ∧ WRITES(put, spec.encode h1 h2) := by
  obtain ⟨put, hput, hw⟩ := encoder_instruction_emitter_effect i bytes coded hb hspan
  exact ⟨put, hput, fun spec h1 h2 hrel =>
    ⟨Qpack.Properties.encoderInstrOctets_encode _ _ _, hw spec h1 h2 hrel⟩⟩

#print axioms encoder_instruction_emit_rfc

/-! ## Field line representations (Section 4.5.2 to 4.5.6) -/

/-- Sections 4.1 and 4.5.2 to 4.5.6: `Section::emitter` writes, for each
field line representation, the spec's encoding of the representation its
fields stand for, with the Huffman choice of each string as the writer makes
it, and that encoding is one the RFC permits. -/
theorem section_emit_rfc (part : qpack.Section) (bytes : Slice U8) (coded : Bool)
    (hb : 4 * bytes.val.length ≤ Usize.max) (hspan : PARTSPAN(bytes, part)) :
    ∃ put, qpack.Section.emitter part bytes coded = ok (.Ok put) ∧
      ∀ (rep : Qpack.Rep) (h1 h2 : Bool), PARTREP(bytes, coded, part, rep, h1, h2) →
        Qpack.RepOctets rep (rep.encode h1 h2) ∧ WRITES(put, rep.encode h1 h2) := by
  obtain ⟨put, hput, hw⟩ := section_emitter_effect part bytes coded hb hspan
  exact ⟨put, hput, fun rep h1 h2 hrel =>
    ⟨Qpack.Properties.repOctets_encode _ _ _, hw rep h1 h2 hrel⟩⟩

#print axioms section_emit_rfc

/-! ## The field section prefix (Section 4.5.1) -/

/-- Section 4.5.1: for a Required Insert Count and a Base, at a decoder
whose maximum table capacity is `maxCap` (MaxEntries `maxCap / 32`),
`Prefix::of` gives a prefix, and `Section::emitter` writes the spec's
`encodePrefix` for them, which the RFC permits (`PrefixOctets`). A nonzero
count needs a table that can hold an entry. -/
theorem prefix_emit_rfc (maxCap : Nat) (me : U64) (hme : me.val = maxCap / 32)
    (at' : qpack.Base) (hok : at'.required.val = 0 ∨ (0 < me.val ∧ 2 * me.val ≤ U64.max))
    (bytes : Slice U8) (coded : Bool) :
    ∃ p, qpack.Prefix.of at' me = ok (.Ok p) ∧
    ∃ put, qpack.Section.emitter (.Prefix p) bytes coded = ok (.Ok put) ∧
      Qpack.PrefixOctets maxCap at'.required.val at'.base.val
        (Qpack.encodePrefix maxCap at'.required.val at'.base.val) ∧
      WRITES(put, Qpack.encodePrefix maxCap at'.required.val at'.base.val) := by
  obtain ⟨r⟩ := prefix_of_effect me at' hok
  obtain ⟨put, hput, hw⟩ := section_prefix_emitter_effect r.p bytes coded
  have henc : Qpack.encodeRequiredInsertCount maxCap at'.required.val = r.p.insert_count.val := by
    rw [r.insertCount, Qpack.encodeRequiredInsertCount, Qpack.maxEntries, ← hme]
  exists r.p
  refine ⟨r.eq, ?_⟩
  exists put
  refine ⟨hput, Qpack.Properties.prefixOctets_encodePrefix _ _ _, ?_⟩
  by_cases hle : at'.required.val ≤ at'.base.val
  · have hs : r.p.sign = false := by rw [r.sign]; simp [hle]
    rw [hs, r.deltaBase] at hw
    simp only [Bool.false_eq_true, ↓reduceIte, hle] at hw
    simp only [Qpack.encodePrefix, henc, hle, ↓reduceIte]
    exact hw
  · have hs : r.p.sign = true := by rw [r.sign]; simp [hle]
    rw [hs, r.deltaBase] at hw
    simp only [↓reduceIte, hle] at hw
    simp only [Qpack.encodePrefix, henc, hle, ↓reduceIte]
    exact hw

#print axioms prefix_emit_rfc

/-! ## Encoded field sections (Section 4.5) -/

theorem parts_writes (bytes : Slice U8) (coded : Bool) (hb : 4 * bytes.val.length ≤ Usize.max) :
    ∀ parts : List (qpack.Section × Qpack.Rep × Bool × Bool),
      (∀ x ∈ parts, PARTSPAN(bytes, x.1) ∧ PARTREP(bytes, coded, x.1, x.2.1, x.2.2.1, x.2.2.2)) →
      ∃ Ws : List (List UInt8),
        List.Forall₂ (fun (x : qpack.Section × Qpack.Rep × Bool × Bool) (w : List UInt8) =>
          ∃ put, qpack.Section.emitter x.1 bytes coded = ok (.Ok put) ∧ WRITES(put, w)) parts Ws ∧
        Qpack.RepsOctets (parts.map fun x => x.2.1) Ws.flatten
  | [], _ => ⟨[], .nil, by simpa using Qpack.RepsOctets.nil⟩
  | x :: rest, h => by
    obtain ⟨Ws, hall, hreps⟩ := parts_writes bytes coded hb rest (fun y hy => h y (by simp [hy]))
    obtain ⟨hsp, hrel⟩ := h x (by simp)
    obtain ⟨put, hput, hw⟩ := section_emit_rfc x.1 bytes coded hb hsp
    have hres := hw x.2.1 x.2.2.1 x.2.2.2 hrel
    refine ⟨(x.2.1.encode x.2.2.1 x.2.2.2) :: Ws, .cons ⟨put, hput, hres.2⟩ hall, ?_⟩
    simpa using Qpack.RepsOctets.cons hres.1 hreps

/-- Section 4.5: an encoded field section as the writers write it: the
prefix `Prefix::of` gives for a Required Insert Count and a Base, then each
field line representation in order. What they write together is a field
section the RFC permits (`SectionOctets`) for those representations. -/
theorem section_octets_rfc (maxCap : Nat) (me : U64) (hme : me.val = maxCap / 32)
    (at' : qpack.Base) (hok : at'.required.val = 0 ∨ (0 < me.val ∧ 2 * me.val ≤ U64.max))
    (bytes : Slice U8) (coded : Bool) (hb : 4 * bytes.val.length ≤ Usize.max)
    (parts : List (qpack.Section × Qpack.Rep × Bool × Bool))
    (hparts : ∀ x ∈ parts, PARTSPAN(bytes, x.1) ∧
      PARTREP(bytes, coded, x.1, x.2.1, x.2.2.1, x.2.2.2)) :
    ∃ p, qpack.Prefix.of at' me = ok (.Ok p) ∧
    ∃ (w0 : List UInt8) (Ws : List (List UInt8)),
      (∃ put, qpack.Section.emitter (.Prefix p) bytes coded = ok (.Ok put) ∧ WRITES(put, w0)) ∧
      List.Forall₂ (fun (x : qpack.Section × Qpack.Rep × Bool × Bool) (w : List UInt8) =>
        ∃ put, qpack.Section.emitter x.1 bytes coded = ok (.Ok put) ∧ WRITES(put, w)) parts Ws ∧
      Qpack.SectionOctets maxCap at'.required.val at'.base.val (parts.map fun x => x.2.1)
        (w0 ++ Ws.flatten) := by
  have hp := prefix_emit_rfc maxCap me hme at' hok bytes coded
  casesm* ∃ _, _
  casesm* _ ∧ _
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i p hp put hput hpre hw
  obtain ⟨Ws, hall, hreps⟩ := parts_writes bytes coded hb parts hparts
  exists p
  refine ⟨hp, ?_⟩
  exists Qpack.encodePrefix maxCap at'.required.val at'.base.val, Ws
  refine ⟨⟨put, hput, hw⟩, hall, ?_⟩
  exists Qpack.encodePrefix maxCap at'.required.val at'.base.val, Ws.flatten

#print axioms section_octets_rfc

end QpackEmitters
