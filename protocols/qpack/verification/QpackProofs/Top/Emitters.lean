import QpackProofs.Top.Refines
import Qpack.Witnesses.Core

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The writers, stated against the RFC spec alone

The emitters of `protocols/qpack/src/qpack.rs` against the QPACK RFC spec
(RFC 9204 Sections 4.1, 4.3, 4.4 and 4.5): what each writes is the spec's
encoding of the element it stands for (`DecoderInstr.encode`,
`EncoderInstr.encode`, `Rep.encode`, `encodePrefix`: shortest integers, and
each string literal Huffman-coded as the writer chose), and that encoding is
one the RFC permits (`DecoderInstrOctets`, `EncoderInstrOctets`,
`RepOctets`, `PrefixOctets`). What the writer writes is stated as one call
to `emit` with room for all of it: it writes those octets at the start of
the room and reports done.

A string literal is a text in the bytes the writer was given: its octets,
read through `Qpack.HuffmanDecodes` when its Huffman flag is set (a text
read from the wire keeps its coding and is copied with its flag). A text
without the flag is Huffman-coded when the writer is asked to (`coded`). -/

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

/-! ## Parts -/

theorem number_put (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (hf : flags.val % 2 ^ N.n = 0) (v : U64) :
    ∃ e, prefix_int.PutInteger.new p flags v = ok (.Ok e) ∧
      Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Number e)
        (Qpack.intEncode N.n flags.val v.val) := by
  obtain ⟨e, he, hw⟩ := int_whole N p hp flags hf v
  exact ⟨e, he, put_number_whole hw⟩

theorem named_put (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (hf : flags.val % 2 ^ N.n = 0) (idx : U64) (lit : fictionet_proto_hpack.hpack.Literal)
    (bytes : Slice U8) (hb : bytes.val.length ≤ Usize.max / 4) (coded : Bool)
    (hspan : SPAN(bytes, lit)) :
    ∃ e, prefix_int.PutInteger.new p flags idx = ok (.Ok e) ∧
    ∃ t, qpack.put_literal 7#u8 0#u8 lit bytes coded = ok (.Ok t) ∧ ∀ s : List UInt8,
      STR(bytes, lit, s) →
      Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Named ⟨e, t, false, false, false⟩)
        (Qpack.intEncode N.n flags.val idx.val ++ Qpack.strEncode 8 0 (lit.huffman || coded) s) := by
  obtain ⟨e, he, hw⟩ := int_whole N p hp flags hf idx
  obtain ⟨t, ht, hwt⟩ := put_literal_whole ⟨7, by decide, by decide⟩ 7#u8 rfl (by decide) 0#u8
    (by decide) lit bytes hb coded hspan
  exact ⟨e, he, t, ht, fun s hs => put_named_whole (seq_whole hw (hwt s hs) _ rfl)⟩

theorem literals_put (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (hN : N.n ≤ 7)
    (flags : U8) (hf : flags.val % 2 ^ (N.n + 1) = 0) (nm v : fictionet_proto_hpack.hpack.Literal)
    (bytes : Slice U8) (hb : bytes.val.length ≤ Usize.max / 4) (coded : Bool)
    (hsn : SPAN(bytes, nm)) (hsv : SPAN(bytes, v)) :
    ∃ t1, qpack.put_literal p flags nm bytes coded = ok (.Ok t1) ∧
    ∃ t2, qpack.put_literal 7#u8 0#u8 v bytes coded = ok (.Ok t2) ∧ ∀ sn sv : List UInt8,
      STR(bytes, nm, sn) → STR(bytes, v, sv) →
      Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Literal ⟨t1, t2, false, false, false⟩)
        (Qpack.strEncode (N.n + 1) flags.val (nm.huffman || coded) sn ++
          Qpack.strEncode 8 0 (v.huffman || coded) sv) := by
  obtain ⟨t1, ht1, hw1⟩ := put_literal_whole N p hp hN flags hf nm bytes hb coded hsn
  obtain ⟨t2, ht2, hw2⟩ := put_literal_whole ⟨7, by decide, by decide⟩ 7#u8 rfl (by decide) 0#u8
    (by decide) v bytes hb coded hsv
  exact ⟨t1, ht1, t2, ht2, fun sn sv hn hv =>
    put_literals_whole (seq_whole (hw1 sn hn) (hw2 sv hv) _ rfl)⟩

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
  refine ⟨fun k hk h0 => ?_, fun hnz => ?_⟩
  · subst hk
    have hk0 : k = 0#u64 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
    subst hk0
    rfl
  · cases i with
    | SectionAck s =>
      obtain ⟨e, he, hw⟩ := number_put ⟨7, by decide, by decide⟩ 7#u8 rfl 128#u8 (by decide) s
      refine ⟨.Number e, ?_, Qpack.Properties.decoderInstrOctets_encode _, hw⟩
      simp only [qpack.DecoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    | StreamCancel s =>
      obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 64#u8 (by decide) s
      refine ⟨.Number e, ?_, Qpack.Properties.decoderInstrOctets_encode _, hw⟩
      simp only [qpack.DecoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    | InsertCountIncrement k =>
      have hk := hnz k rfl
      obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 0#u8 (by decide) k
      refine ⟨.Number e, ?_, Qpack.Properties.decoderInstrOctets_encode _, hw⟩
      simp only [qpack.DecoderInstruction.emitter]
      split
      · simp_all
        exact hk rfl
      · simp only [he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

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
  have hb' : bytes.val.length ≤ Usize.max / 4 := by omega
  cases i with
  | SetCapacity c =>
    obtain ⟨e, he, hw⟩ := number_put ⟨5, by decide, by decide⟩ 5#u8 rfl 32#u8 (by decide) c
    refine ⟨.Number e, ?_, fun spec h1 h2 hrel => ?_⟩
    · simp only [qpack.EncoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    · subst hrel
      exact ⟨Qpack.Properties.encoderInstrOctets_encode _ _ _, hw⟩
  | Duplicate r =>
    obtain ⟨e, he, hw⟩ := number_put ⟨5, by decide, by decide⟩ 5#u8 rfl 0#u8 (by decide) r
    refine ⟨.Number e, ?_, fun spec h1 h2 hrel => ?_⟩
    · simp only [qpack.EncoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    · subst hrel
      exact ⟨Qpack.Properties.encoderInstrOctets_encode _ _ _, hw⟩
  | InsertWithNameRef st idx v =>
    cases st
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨6, by decide, by decide⟩ 6#u8 rfl 128#u8
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun spec h1 h2 hrel => ?_⟩
      · simp only [qpack.EncoderInstruction.emitter, Bool.false_eq_true, ↓reduceIte, he, ht,
          bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact ⟨Qpack.Properties.encoderInstrOctets_encode _ _ _, hw s hs⟩
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨6, by decide, by decide⟩ 6#u8 rfl 192#u8
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun spec h1 h2 hrel => ?_⟩
      · simp only [qpack.EncoderInstruction.emitter, ↓reduceIte, he, ht,
          bind_ok, core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact ⟨Qpack.Properties.encoderInstrOctets_encode _ _ _, hw s hs⟩
  | InsertWithLiteralName n v =>
    obtain ⟨t1, ht1, t2, ht2, hw⟩ := literals_put ⟨5, by decide, by decide⟩ 5#u8 rfl (by decide)
      64#u8 (by decide) n v bytes hb' coded hspan.1 hspan.2
    refine ⟨.Literal ⟨t1, t2, false, false, false⟩, ?_, fun spec h1 h2 hrel => ?_⟩
    · simp only [qpack.EncoderInstruction.emitter, ht1, ht2, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
    · obtain ⟨sn, sv, hn, hv, rfl, rfl, rfl⟩ := hrel
      exact ⟨Qpack.Properties.encoderInstrOctets_encode _ _ _, hw sn sv hn hv⟩

#print axioms encoder_instruction_emit_rfc

/-! ## Field line representations (Section 4.5.2 to 4.5.6) -/

/-- The spans a section part's texts need in `bytes`. -/
local macro "PARTSPAN(" bytes:term "," part:term ")" : term => `((match (generalizing := false) $part:term with | qpack.Section.LiteralWithNameRef _ _ _ v => SPAN($bytes, v) | qpack.Section.LiteralWithPostBaseName _ _ v => SPAN($bytes, v) | qpack.Section.LiteralWithLiteralName _ n v => SPAN($bytes, n) ∧ SPAN($bytes, v) | _ => True))

/-- The representation a section part stands for, with the Huffman choices
`h1` and `h2` of its strings. -/
local macro "PARTREP(" bytes:term "," coded:term "," part:term "," rep:term "," h1:term "," h2:term ")" : term => `((match (generalizing := false) $part:term with | qpack.Section.Indexed st idx => $rep = Qpack.Rep.indexed (if st then .static idx.val else .relative idx.val) | qpack.Section.IndexedPostBase idx => $rep = Qpack.Rep.indexed (.postBase idx.val) | qpack.Section.LiteralWithNameRef never st idx v => ∃ s, STR($bytes, v, s) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literalRef never (if st then .static idx.val else .relative idx.val) s | qpack.Section.LiteralWithPostBaseName never idx v => ∃ s, STR($bytes, v, s) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literalRef never (.postBase idx.val) s | qpack.Section.LiteralWithLiteralName never n v => ∃ sn sv, STR($bytes, n, sn) ∧ STR($bytes, v, sv) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman n || $coded) ∧ $h2 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literal never sn sv | _ => False))

/-- Sections 4.1 and 4.5.2 to 4.5.6: `Section::emitter` writes, for each
field line representation, the spec's encoding of the representation its
fields stand for, with the Huffman choice of each string as the writer makes
it, and that encoding is one the RFC permits. -/
theorem section_emit_rfc (part : qpack.Section) (bytes : Slice U8) (coded : Bool)
    (hb : 4 * bytes.val.length ≤ Usize.max) (hspan : PARTSPAN(bytes, part)) :
    ∃ put, qpack.Section.emitter part bytes coded = ok (.Ok put) ∧
      ∀ (rep : Qpack.Rep) (h1 h2 : Bool), PARTREP(bytes, coded, part, rep, h1, h2) →
        Qpack.RepOctets rep (rep.encode h1 h2) ∧ WRITES(put, rep.encode h1 h2) := by
  have hb' : bytes.val.length ≤ Usize.max / 4 := by omega
  cases part with
  | Prefix p =>
    obtain ⟨e1, he1, hw1⟩ := int_whole ⟨8, by decide, by decide⟩ 8#u8 rfl 0#u8 (by decide)
      p.insert_count
    cases hs : p.sign
    · obtain ⟨e2, he2, hw2⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 0#u8 (by decide)
        p.delta_base
      refine ⟨.Numbers ⟨e1, e2, false, false, false⟩, ?_, fun _ _ _ h => h.elim⟩
      simp only [qpack.Section.emitter, he1, he2, hs, Bool.false_eq_true, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
    · obtain ⟨e2, he2, hw2⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 128#u8 (by decide)
        p.delta_base
      refine ⟨.Numbers ⟨e1, e2, false, false, false⟩, ?_, fun _ _ _ h => h.elim⟩
      simp only [qpack.Section.emitter, he1, he2, hs, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
  | End =>
    exact ⟨.Nothing, by simp only [qpack.Section.emitter], fun _ _ _ h => h.elim⟩
  | Indexed st idx =>
    cases st
    · obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 128#u8 (by decide) idx
      refine ⟨.Number e, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, he, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · subst hrel
        exact ⟨Qpack.Properties.repOctets_encode _ _ _, hw⟩
    · obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 192#u8 (by decide) idx
      refine ⟨.Number e, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, he, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · subst hrel
        exact ⟨Qpack.Properties.repOctets_encode _ _ _, hw⟩
  | IndexedPostBase idx =>
    obtain ⟨e, he, hw⟩ := number_put ⟨4, by decide, by decide⟩ 4#u8 rfl 16#u8 (by decide) idx
    refine ⟨.Number e, ?_, fun rep h1 h2 hrel => ?_⟩
    · simp only [qpack.Section.emitter, he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    · subst hrel
      exact ⟨Qpack.Properties.repOctets_encode _ _ _, hw⟩
  | LiteralWithNameRef never st idx v =>
    cases never <;> cases st
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 0#u8 ||| 0#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, he, ht,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        refine ⟨Qpack.Properties.repOctets_encode _ _ _, ?_⟩
        have := hw s hs
        rw [show (64#u8 ||| 0#u8 ||| 0#u8).val = 0x40 + Qpack.bit false 0x20 by decide] at this
        exact this
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 0#u8 ||| 16#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, he, ht,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        refine ⟨Qpack.Properties.repOctets_encode _ _ _, ?_⟩
        have := hw s hs
        rw [show (64#u8 ||| 0#u8 ||| 16#u8).val = 0x40 + Qpack.bit false 0x20 + 0x10 by decide] at this
        exact this
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 32#u8 ||| 0#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, he, ht,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        refine ⟨Qpack.Properties.repOctets_encode _ _ _, ?_⟩
        have := hw s hs
        rw [show (64#u8 ||| 32#u8 ||| 0#u8).val = 0x40 + Qpack.bit true 0x20 by decide] at this
        exact this
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 32#u8 ||| 16#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, bind_ok, lift, he, ht,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        refine ⟨Qpack.Properties.repOctets_encode _ _ _, ?_⟩
        have := hw s hs
        rw [show (64#u8 ||| 32#u8 ||| 16#u8).val = 0x40 + Qpack.bit true 0x20 + 0x10 by decide] at this
        exact this
  | LiteralWithPostBaseName never idx v =>
    cases never
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨3, by decide, by decide⟩ 3#u8 rfl 0#u8 (by decide)
        idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, he, ht, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact ⟨Qpack.Properties.repOctets_encode _ _ _, hw s hs⟩
    · obtain ⟨e, he, t, ht, hw⟩ := named_put ⟨3, by decide, by decide⟩ 3#u8 rfl 8#u8 (by decide)
        idx v bytes hb' coded hspan
      refine ⟨.Named ⟨e, t, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, he, ht, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact ⟨Qpack.Properties.repOctets_encode _ _ _, hw s hs⟩
  | LiteralWithLiteralName never n v =>
    cases never
    · obtain ⟨t1, ht1, t2, ht2, hw⟩ := literals_put ⟨3, by decide, by decide⟩ 3#u8 rfl
        (by decide) (32#u8 ||| 0#u8) (by decide) n v bytes hb' coded hspan.1 hspan.2
      refine ⟨.Literal ⟨t1, t2, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, ht1, ht2,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨sn, sv, hn, hv, rfl, rfl, rfl⟩ := hrel
        refine ⟨Qpack.Properties.repOctets_encode _ _ _, ?_⟩
        have := hw sn sv hn hv
        rw [show (32#u8 ||| 0#u8).val = 0x20 + Qpack.bit false 0x10 by decide] at this
        exact this
    · obtain ⟨t1, ht1, t2, ht2, hw⟩ := literals_put ⟨3, by decide, by decide⟩ 3#u8 rfl
        (by decide) (32#u8 ||| 16#u8) (by decide) n v bytes hb' coded hspan.1 hspan.2
      refine ⟨.Literal ⟨t1, t2, false, false, false⟩, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, bind_ok, lift, ht1, ht2,
          core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
      · obtain ⟨sn, sv, hn, hv, rfl, rfl, rfl⟩ := hrel
        refine ⟨Qpack.Properties.repOctets_encode _ _ _, ?_⟩
        have := hw sn sv hn hv
        rw [show (32#u8 ||| 16#u8).val = 0x20 + Qpack.bit true 0x10 by decide] at this
        exact this
#print axioms section_emit_rfc

/-! ## The field section prefix (Section 4.5.1) -/

theorem u64_sat_sub_val (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U64.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U64.numBits
  scalar_tac

/-- The sign and Delta Base `Prefix::of` gives for a Base and a Required
Insert Count. -/
theorem prefix_sign (ic required base : U64) :
    ∃ p : qpack.Prefix, (match U64.checked_sub base required with
      | none => (ok (core.result.Result.Ok (⟨ic, true, core.num.U64.saturating_sub
            (core.num.U64.saturating_sub required base) 1#u64⟩ : qpack.Prefix)) :
            Result (core.result.Result qpack.Prefix qpack.Error))
      | some delta_base => ok (core.result.Result.Ok (⟨ic, false, delta_base⟩ : qpack.Prefix))) =
      ok (.Ok p) ∧ p.insert_count = ic ∧ p.sign = !decide (required.val ≤ base.val) ∧
      p.delta_base.val = (if required.val ≤ base.val then base.val - required.val
        else required.val - base.val - 1) := by
  have hs := U64.checked_sub_bv_spec base required
  cases hc : U64.checked_sub base required with
  | none =>
    rw [hc] at hs
    have hn : ¬ required.val ≤ base.val := by omega
    refine ⟨_, rfl, rfl, by simp [hn], ?_⟩
    simp only [hn, ↓reduceIte]
    rw [u64_sat_sub_val, u64_sat_sub_val]
    rfl
  | some d =>
    rw [hc] at hs
    obtain ⟨hle, hdv, -⟩ := hs
    refine ⟨_, rfl, rfl, by simp [hle], ?_⟩
    simp only [hle, ↓reduceIte]
    exact hdv

/-- Section 4.5.1: `Prefix::of` gives the encoded Required Insert Count
(Section 4.5.1.1) and the sign and Delta Base (Section 4.5.1.2) for a
Required Insert Count and a Base, at a decoder whose table holds `me`
entries; it refuses a nonzero count when the table holds none. -/
theorem prefix_of_eq (me : U64) (at' : qpack.Base)
    (hok : at'.required.val = 0 ∨ (0 < me.val ∧ 2 * me.val ≤ U64.max)) :
    ∃ p : qpack.Prefix, qpack.Prefix.of at' me = ok (.Ok p) ∧
      p.insert_count.val = (if at'.required.val = 0 then 0 else at'.required.val % (2 * me.val) + 1) ∧
      p.sign = !decide (at'.required.val ≤ at'.base.val) ∧
      p.delta_base.val = (if at'.required.val ≤ at'.base.val then at'.base.val - at'.required.val
        else at'.required.val - at'.base.val - 1) := by
  unfold qpack.Prefix.of
  by_cases h0 : at'.required = 0#u64
  · have h0v : at'.required.val = 0 := by rw [h0]; rfl
    simp only [h0, ↓reduceIte, lift, bind_ok]
    obtain ⟨p, hp, hic, hsg, hdl⟩ := prefix_sign 0#u64 0#u64 at'.base
    exact ⟨p, hp, by rw [hic]; simp [h0v], hsg, hdl⟩
  · have h0v : at'.required.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have hme : 0 < me.val ∧ 2 * me.val ≤ U64.max := by omega
    simp only [h0, ↓reduceIte, lift, bind_ok]
    have hm := U64.checked_mul_bv_spec me 2#u64
    cases hmo : U64.checked_mul me 2#u64 with
    | none =>
      rw [hmo] at hm
      simp at hm; omega
    | some full =>
    rw [hmo] at hm
    obtain ⟨-, hfv, -⟩ := hm
    have hfv' : full.val = 2 * me.val := by rw [hfv]; simp; omega
    simp only [core.option.Option.ok_or_some, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hr := U64.checked_rem_bv_spec at'.required full
    cases hro : U64.checked_rem at'.required full with
    | none =>
      rw [hro] at hr
      omega
    | some w =>
    rw [hro] at hr
    obtain ⟨-, hwv, -⟩ := hr
    simp only [core.option.Option.ok_or_some, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨p, hp, hic, hsg, hdl⟩ := prefix_sign (core.num.U64.saturating_add w 1#u64)
      at'.required at'.base
    refine ⟨p, hp, ?_, hsg, hdl⟩
    rw [hic, core.num.U64.saturating_add_val_eq, hwv, hfv']
    simp only [h0v, ↓reduceIte]
    have hlt : at'.required.val % (2 * me.val) < 2 * me.val := Nat.mod_lt _ (by omega)
    have : UScalar.max .U64 = 18446744073709551615 := by
      simp [UScalar.max, UScalarTy.numBits, U64.max_eq]
    have := U64.max_eq
    have h1 : (1#u64).val = 1 := rfl
    rw [h1]
    omega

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
  obtain ⟨p, hp, hic, hsign, hdel⟩ := prefix_of_eq me at' hok
  refine ⟨p, hp, ?_⟩
  obtain ⟨e1, he1, hw1⟩ := int_whole ⟨8, by decide, by decide⟩ 8#u8 rfl 0#u8 (by decide)
    p.insert_count
  have henc : Qpack.encodeRequiredInsertCount maxCap at'.required.val = p.insert_count.val := by
    rw [hic, Qpack.encodeRequiredInsertCount, Qpack.maxEntries, ← hme]
  by_cases hle : at'.required.val ≤ at'.base.val
  · have hs : p.sign = false := by rw [hsign]; simp [hle]
    obtain ⟨e2, he2, hw2⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 0#u8 (by decide)
      p.delta_base
    refine ⟨.Numbers ⟨e1, e2, false, false, false⟩, ?_,
      Qpack.Properties.prefixOctets_encodePrefix _ _ _, ?_⟩
    · simp only [qpack.Section.emitter, he1, he2, hs, Bool.false_eq_true, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
    · have := put_numbers_whole (seq_whole hw1 hw2 _ rfl)
      rw [hdel] at this
      simp only [hle, ↓reduceIte] at this
      simp only [Qpack.encodePrefix, henc, hle, ↓reduceIte]
      exact this
  · have hs : p.sign = true := by rw [hsign]; simp [hle]
    obtain ⟨e2, he2, hw2⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 128#u8 (by decide)
      p.delta_base
    refine ⟨.Numbers ⟨e1, e2, false, false, false⟩, ?_,
      Qpack.Properties.prefixOctets_encodePrefix _ _ _, ?_⟩
    · simp only [qpack.Section.emitter, he1, he2, hs, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, parse.Seq.new]
    · have := put_numbers_whole (seq_whole hw1 hw2 _ rfl)
      rw [hdel] at this
      simp only [hle, ↓reduceIte] at this
      simp only [Qpack.encodePrefix, henc, hle, ↓reduceIte]
      exact this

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
    obtain ⟨hoct, hwr⟩ := hw x.2.1 x.2.2.1 x.2.2.2 hrel
    refine ⟨(x.2.1.encode x.2.2.1 x.2.2.2) :: Ws, .cons ⟨put, hput, hwr⟩ hall, ?_⟩
    simpa using Qpack.RepsOctets.cons hoct hreps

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
  obtain ⟨p, hp, put, hput, hpre, hw⟩ := prefix_emit_rfc maxCap me hme at' hok bytes coded
  obtain ⟨Ws, hall, hreps⟩ := parts_writes bytes coded hb parts hparts
  exact ⟨p, hp, _, Ws, ⟨put, hput, hw⟩, hall, _, _, hpre, hreps, rfl⟩

#print axioms section_octets_rfc

end QpackEmitters
