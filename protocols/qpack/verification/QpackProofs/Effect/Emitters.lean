import QpackProofs.Top.Refines
import Qpack.Witnesses.Core

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Effect lemmas for QPACK emitters

Owns the unfolds of `qpack.DecoderInstruction.emitter`,
`qpack.EncoderInstruction.emitter`, `qpack.Section.emitter`, and
`qpack.Prefix.of`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_codec fictionet_proto_qpack fictionet_proto_huffman fictionet_proto_prefix_int
open QpackRefines

namespace QpackEmitters

/-- A text's span lies in the bytes. -/
local macro "SPAN(" bytes:term "," lit:term ")" : term => `((fictionet_proto_hpack.hpack.Literal.value $lit).start.val ≤ (fictionet_proto_hpack.hpack.Literal.value $lit).end.val ∧ (fictionet_proto_hpack.hpack.Literal.value $lit).end.val ≤ (Slice.val $bytes).length)

/-- The string `s` a text stands for. -/
local macro "STR(" bytes:term "," lit:term "," s:term ")" : term => `(if fictionet_proto_hpack.hpack.Literal.huffman $lit then Qpack.HuffmanDecodes ((((Slice.val $bytes).drop (fictionet_proto_hpack.hpack.Literal.value $lit).start.val).take ((fictionet_proto_hpack.hpack.Literal.value $lit).end.val - (fictionet_proto_hpack.hpack.Literal.value $lit).start.val)).map fun b : U8 => UInt8.ofNat b.val) $s else ((((Slice.val $bytes).drop (fictionet_proto_hpack.hpack.Literal.value $lit).start.val).take ((fictionet_proto_hpack.hpack.Literal.value $lit).end.val - (fictionet_proto_hpack.hpack.Literal.value $lit).start.val)).map fun b : U8 => UInt8.ofNat b.val) = $s)

/-- Named integer-plus-literal emitter parts. -/
structure NamedPut (N : PrefixInt.PrefixSize) (p flags : U8) (idx : U64)
    (lit : fictionet_proto_hpack.hpack.Literal) (bytes : Slice U8) (coded : Bool) where
  e : prefix_int.PutInteger
  he : prefix_int.PutInteger.new p flags idx = ok (.Ok e)
  t : parse.Seq prefix_int.PutInteger huffman.Body
  ht : qpack.put_literal 7#u8 0#u8 lit bytes coded = ok (.Ok t)
  whole : ∀ s : List UInt8, STR(bytes, lit, s) →
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Named (parse.Seq.mk e t false false false))
      (Qpack.intEncode N.n flags.val idx.val ++ Qpack.strEncode 8 0 (lit.huffman || coded) s)

/-- Literal name-plus-value emitter parts. -/
structure LiteralsPut (N : PrefixInt.PrefixSize) (p flags : U8)
    (nm v : fictionet_proto_hpack.hpack.Literal) (bytes : Slice U8) (coded : Bool) where
  t1 : parse.Seq prefix_int.PutInteger huffman.Body
  ht1 : qpack.put_literal p flags nm bytes coded = ok (.Ok t1)
  t2 : parse.Seq prefix_int.PutInteger huffman.Body
  ht2 : qpack.put_literal 7#u8 0#u8 v bytes coded = ok (.Ok t2)
  whole : ∀ sn sv : List UInt8, STR(bytes, nm, sn) → STR(bytes, v, sv) →
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Literal (parse.Seq.mk t1 t2 false false false))
      (Qpack.strEncode (N.n + 1) flags.val (nm.huffman || coded) sn ++
        Qpack.strEncode 8 0 (v.huffman || coded) sv)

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
    Nonempty (NamedPut N p flags idx lit bytes coded) := by
  obtain ⟨e, he, hw⟩ := int_whole N p hp flags hf idx
  obtain ⟨t, ht, hwt⟩ := put_literal_whole ⟨7, by decide, by decide⟩ 7#u8 rfl (by decide) 0#u8
    (by decide) lit bytes hb coded hspan
  exact ⟨{
    e := e, he := he, t := t, ht := ht,
    whole := fun s hs => put_named_whole (seq_whole hw (hwt s hs) _ (seq_new_eq _ _)) }⟩

theorem literals_put (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (hN : N.n ≤ 7)
    (flags : U8) (hf : flags.val % 2 ^ (N.n + 1) = 0) (nm v : fictionet_proto_hpack.hpack.Literal)
    (bytes : Slice U8) (hb : bytes.val.length ≤ Usize.max / 4) (coded : Bool)
    (hsn : SPAN(bytes, nm)) (hsv : SPAN(bytes, v)) :
    Nonempty (LiteralsPut N p flags nm v bytes coded) := by
  obtain ⟨t1, ht1, hw1⟩ := put_literal_whole N p hp hN flags hf nm bytes hb coded hsn
  obtain ⟨t2, ht2, hw2⟩ := put_literal_whole ⟨7, by decide, by decide⟩ 7#u8 rfl (by decide) 0#u8
    (by decide) v bytes hb coded hsv
  exact ⟨{
    t1 := t1, ht1 := ht1, t2 := t2, ht2 := ht2,
    whole := fun sn sv hn hv =>
      put_literals_whole (seq_whole (hw1 sn hn) (hw2 sv hv) _ (seq_new_eq _ _)) }⟩

theorem decoder_instruction_emitter_effect (i : qpack.DecoderInstruction) :
    (∀ k : U64, i = .InsertCountIncrement k → k.val = 0 →
      qpack.DecoderInstruction.emitter i = ok (.Err .ZeroIncrement)) ∧
    ((∀ k : U64, i = .InsertCountIncrement k → k.val ≠ 0) →
      ∃ put, qpack.DecoderInstruction.emitter i = ok (.Ok put) ∧
        Whole qpack.Put.Insts.Fictionet_codecEmitEmit put
          (match i with
            | .SectionAck s => Qpack.DecoderInstr.sectionAck s.val
            | .StreamCancel s => Qpack.DecoderInstr.streamCancel s.val
            | .InsertCountIncrement k => Qpack.DecoderInstr.insertCountIncrement k.val).encode) := by
  refine ⟨fun k hk h0 => ?_, fun hnz => ?_⟩
  · subst hk
    have hk0 : k = 0#u64 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
    subst hk0
    rfl
  · cases i with
    | SectionAck s =>
      obtain ⟨e, he, hw⟩ := number_put ⟨7, by decide, by decide⟩ 7#u8 rfl 128#u8 (by decide) s
      refine ⟨.Number e, ?_, hw⟩
      simp only [qpack.DecoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    | StreamCancel s =>
      obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 64#u8 (by decide) s
      refine ⟨.Number e, ?_, hw⟩
      simp only [qpack.DecoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    | InsertCountIncrement k =>
      have hk := hnz k rfl
      obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 0#u8 (by decide) k
      refine ⟨.Number e, ?_, hw⟩
      simp only [qpack.DecoderInstruction.emitter]
      split
      · simp_all
        exact hk rfl
      · simp only [he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem encoder_instruction_emitter_effect (i : qpack.EncoderInstruction) (bytes : Slice U8)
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
        Whole qpack.Put.Insts.Fictionet_codecEmitEmit put (spec.encode h1 h2) := by
  have hb' : bytes.val.length ≤ Usize.max / 4 := by omega
  cases i with
  | SetCapacity c =>
    obtain ⟨e, he, hw⟩ := number_put ⟨5, by decide, by decide⟩ 5#u8 rfl 32#u8 (by decide) c
    refine ⟨.Number e, ?_, fun spec h1 h2 hrel => ?_⟩
    · simp only [qpack.EncoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    · subst hrel; exact hw
  | Duplicate r =>
    obtain ⟨e, he, hw⟩ := number_put ⟨5, by decide, by decide⟩ 5#u8 rfl 0#u8 (by decide) r
    refine ⟨.Number e, ?_, fun spec h1 h2 hrel => ?_⟩
    · simp only [qpack.EncoderInstruction.emitter, he, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
    · subst hrel; exact hw
  | InsertWithNameRef st idx v =>
    cases st
    · obtain ⟨np⟩ := named_put ⟨6, by decide, by decide⟩ 6#u8 rfl 128#u8
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun spec h1 h2 hrel => ?_⟩
      · simp only [qpack.EncoderInstruction.emitter, Bool.false_eq_true, ↓reduceIte, np.he, np.ht,
          bind_ok, core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact np.whole s hs
    · obtain ⟨np⟩ := named_put ⟨6, by decide, by decide⟩ 6#u8 rfl 192#u8
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun spec h1 h2 hrel => ?_⟩
      · simp only [qpack.EncoderInstruction.emitter, ↓reduceIte, np.he, np.ht,
          bind_ok, core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact np.whole s hs
  | InsertWithLiteralName n v =>
    obtain ⟨lp⟩ := literals_put ⟨5, by decide, by decide⟩ 5#u8 rfl (by decide)
      64#u8 (by decide) n v bytes hb' coded hspan.1 hspan.2
    refine ⟨.Literal (parse.Seq.mk lp.t1 lp.t2 false false false), ?_, fun spec h1 h2 hrel => ?_⟩
    · simp only [qpack.EncoderInstruction.emitter, lp.ht1, lp.ht2, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
    · dsimp only at hrel
      obtain ⟨sn, sv, hn, htail⟩ := hrel
      have hv := htail.1
      have htail2 := htail.2
      have h1eq := htail2.1
      have h2eq := htail2.2.1
      have hseq := htail2.2.2
      subst h1eq h2eq hseq
      exact lp.whole sn sv hn hv

/-- The spans a section part's texts need in `bytes`. -/
local macro "PARTSPAN(" bytes:term "," part:term ")" : term => `((match (generalizing := false) $part:term with | qpack.Section.LiteralWithNameRef _ _ _ v => SPAN($bytes, v) | qpack.Section.LiteralWithPostBaseName _ _ v => SPAN($bytes, v) | qpack.Section.LiteralWithLiteralName _ n v => SPAN($bytes, n) ∧ SPAN($bytes, v) | _ => True))

/-- The representation a section part stands for, with the Huffman choices
`h1` and `h2` of its strings. -/
local macro "PARTREP(" bytes:term "," coded:term "," part:term "," rep:term "," h1:term "," h2:term ")" : term => `((match (generalizing := false) $part:term with | qpack.Section.Indexed st idx => $rep = Qpack.Rep.indexed (if st then .static idx.val else .relative idx.val) | qpack.Section.IndexedPostBase idx => $rep = Qpack.Rep.indexed (.postBase idx.val) | qpack.Section.LiteralWithNameRef never st idx v => ∃ s, STR($bytes, v, s) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literalRef never (if st then .static idx.val else .relative idx.val) s | qpack.Section.LiteralWithPostBaseName never idx v => ∃ s, STR($bytes, v, s) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literalRef never (.postBase idx.val) s | qpack.Section.LiteralWithLiteralName never n v => ∃ sn sv, STR($bytes, n, sn) ∧ STR($bytes, v, sv) ∧ $h1 = (fictionet_proto_hpack.hpack.Literal.huffman n || $coded) ∧ $h2 = (fictionet_proto_hpack.hpack.Literal.huffman v || $coded) ∧ $rep = Qpack.Rep.literal never sn sv | _ => False))

theorem section_emitter_effect (part : qpack.Section) (bytes : Slice U8) (coded : Bool)
    (hb : 4 * bytes.val.length ≤ Usize.max) (hspan : PARTSPAN(bytes, part)) :
    ∃ put, qpack.Section.emitter part bytes coded = ok (.Ok put) ∧
      ∀ (rep : Qpack.Rep) (h1 h2 : Bool), PARTREP(bytes, coded, part, rep, h1, h2) →
        Whole qpack.Put.Insts.Fictionet_codecEmitEmit put (rep.encode h1 h2) := by
  have hb' : bytes.val.length ≤ Usize.max / 4 := by omega
  cases part with
  | Prefix p =>
    obtain ⟨e1, he1, _⟩ := int_whole ⟨8, by decide, by decide⟩ 8#u8 rfl 0#u8 (by decide)
      p.insert_count
    cases hs : p.sign
    · obtain ⟨e2, he2, _⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 0#u8 (by decide)
        p.delta_base
      refine ⟨.Numbers (parse.Seq.mk e1 e2 false false false), ?_, fun _ _ _ h => h.elim⟩
      simp only [qpack.Section.emitter, he1, he2, hs, Bool.false_eq_true, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
    · obtain ⟨e2, he2, _⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 128#u8 (by decide)
        p.delta_base
      refine ⟨.Numbers (parse.Seq.mk e1 e2 false false false), ?_, fun _ _ _ h => h.elim⟩
      simp only [qpack.Section.emitter, he1, he2, hs, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
  | End =>
    exact ⟨.Nothing, by simp only [qpack.Section.emitter], fun _ _ _ h => h.elim⟩
  | Indexed st idx =>
    cases st
    · obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 128#u8 (by decide) idx
      refine ⟨.Number e, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, he, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · subst hrel; exact hw
    · obtain ⟨e, he, hw⟩ := number_put ⟨6, by decide, by decide⟩ 6#u8 rfl 192#u8 (by decide) idx
      refine ⟨.Number e, ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, he, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
      · subst hrel; exact hw
  | IndexedPostBase idx =>
    obtain ⟨e, he, hw⟩ := number_put ⟨4, by decide, by decide⟩ 4#u8 rfl 16#u8 (by decide) idx
    refine ⟨.Number e, ?_, fun rep h1 h2 hrel => ?_⟩
    · simp only [qpack.Section.emitter, he, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    · subst hrel; exact hw
  | LiteralWithNameRef never st idx v =>
    cases never <;> cases st
    · obtain ⟨np⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 0#u8 ||| 0#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, np.he, np.ht,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        have := np.whole s hs
        rw [show (64#u8 ||| 0#u8 ||| 0#u8).val = 0x40 + Qpack.bit false 0x20 by decide] at this
        exact this
    · obtain ⟨np⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 0#u8 ||| 16#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, np.he, np.ht,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        have := np.whole s hs
        rw [show (64#u8 ||| 0#u8 ||| 16#u8).val = 0x40 + Qpack.bit false 0x20 + 0x10 by decide] at this
        exact this
    · obtain ⟨np⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 32#u8 ||| 0#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, np.he, np.ht,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        have := np.whole s hs
        rw [show (64#u8 ||| 32#u8 ||| 0#u8).val = 0x40 + Qpack.bit true 0x20 by decide] at this
        exact this
    · obtain ⟨np⟩ := named_put ⟨4, by decide, by decide⟩ 4#u8 rfl (64#u8 ||| 32#u8 ||| 16#u8)
        (by decide) idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, bind_ok, lift, np.he, np.ht,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        have := np.whole s hs
        rw [show (64#u8 ||| 32#u8 ||| 16#u8).val = 0x40 + Qpack.bit true 0x20 + 0x10 by decide] at this
        exact this
  | LiteralWithPostBaseName never idx v =>
    cases never
    · obtain ⟨np⟩ := named_put ⟨3, by decide, by decide⟩ 3#u8 rfl 0#u8 (by decide)
        idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, np.he, np.ht, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact np.whole s hs
    · obtain ⟨np⟩ := named_put ⟨3, by decide, by decide⟩ 3#u8 rfl 8#u8 (by decide)
        idx v bytes hb' coded hspan
      refine ⟨.Named (parse.Seq.mk np.e np.t false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, np.he, np.ht, bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · obtain ⟨s, hs, rfl, rfl⟩ := hrel
        exact np.whole s hs
  | LiteralWithLiteralName never n v =>
    cases never
    · obtain ⟨lp⟩ := literals_put ⟨3, by decide, by decide⟩ 3#u8 rfl
        (by decide) (32#u8 ||| 0#u8) (by decide) n v bytes hb' coded hspan.1 hspan.2
      refine ⟨.Literal (parse.Seq.mk lp.t1 lp.t2 false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, lp.ht1, lp.ht2,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · dsimp only at hrel
        obtain ⟨sn, sv, hn, htail⟩ := hrel
        have hv := htail.1
        have htail2 := htail.2
        have h1eq := htail2.1
        have h2eq := htail2.2.1
        have hreq := htail2.2.2
        subst h1eq h2eq hreq
        have := lp.whole sn sv hn hv
        rw [show (32#u8 ||| 0#u8).val = 0x20 + Qpack.bit false 0x10 by decide] at this
        exact this
    · obtain ⟨lp⟩ := literals_put ⟨3, by decide, by decide⟩ 3#u8 rfl
        (by decide) (32#u8 ||| 16#u8) (by decide) n v bytes hb' coded hspan.1 hspan.2
      refine ⟨.Literal (parse.Seq.mk lp.t1 lp.t2 false false false), ?_, fun rep h1 h2 hrel => ?_⟩
      · simp only [qpack.Section.emitter, ↓reduceIte, bind_ok, lift, lp.ht1, lp.ht2,
          core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
      · dsimp only at hrel
        obtain ⟨sn, sv, hn, htail⟩ := hrel
        have hv := htail.1
        have htail2 := htail.2
        have h1eq := htail2.1
        have h2eq := htail2.2.1
        have hreq := htail2.2.2
        subst h1eq h2eq hreq
        have := lp.whole sn sv hn hv
        rw [show (32#u8 ||| 16#u8).val = 0x20 + Qpack.bit true 0x10 by decide] at this
        exact this

theorem section_prefix_emitter_effect (p : qpack.Prefix) (bytes : Slice U8) (coded : Bool) :
    ∃ put, qpack.Section.emitter (.Prefix p) bytes coded = ok (.Ok put) ∧
      Whole qpack.Put.Insts.Fictionet_codecEmitEmit put
        (Qpack.intEncode 8 0 p.insert_count.val ++
          Qpack.intEncode 7 (if p.sign then 0x80 else 0) p.delta_base.val) := by
  obtain ⟨e1, he1, hw1⟩ := int_whole ⟨8, by decide, by decide⟩ 8#u8 rfl 0#u8 (by decide)
    p.insert_count
  cases hs : p.sign
  · obtain ⟨e2, he2, hw2⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 0#u8 (by decide)
      p.delta_base
    refine ⟨.Numbers (parse.Seq.mk e1 e2 false false false), ?_, ?_⟩
    · simp only [qpack.Section.emitter, he1, he2, hs, Bool.false_eq_true, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
    · exact put_numbers_whole (seq_whole hw1 hw2 _ (seq_new_eq _ _))
  · obtain ⟨e2, he2, hw2⟩ := int_whole ⟨7, by decide, by decide⟩ 7#u8 rfl 128#u8 (by decide)
      p.delta_base
    refine ⟨.Numbers (parse.Seq.mk e1 e2 false false false), ?_, ?_⟩
    · simp only [qpack.Section.emitter, he1, he2, hs, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, seq_new_eq]
    · exact put_numbers_whole (seq_whole hw1 hw2 _ (seq_new_eq _ _))

theorem u64_sat_sub_val (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U64.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U64.numBits
  scalar_tac

/-- Result of computing a field section prefix from `required` and `base`. -/
structure PrefixResult (ic required base : U64) where
  p : qpack.Prefix
  insertCount : p.insert_count = ic
  sign : p.sign = !decide (required.val ≤ base.val)
  deltaBase : p.delta_base.val = (if required.val ≤ base.val then base.val - required.val
    else required.val - base.val - 1)

theorem prefix_sign (ic required base : U64) :
    ∃ r : PrefixResult ic required base, (match U64.checked_sub base required with
      | none => (ok (core.result.Result.Ok (qpack.Prefix.mk ic true (core.num.U64.saturating_sub
            (core.num.U64.saturating_sub required base) 1#u64))) :
            Result (core.result.Result qpack.Prefix qpack.Error))
      | some delta_base => ok (core.result.Result.Ok (qpack.Prefix.mk ic false delta_base))) =
      ok (.Ok r.p) := by
  have hs := U64.checked_sub_bv_spec base required
  cases hc : U64.checked_sub base required with
  | none =>
    rw [hc] at hs
    have hn : ¬ required.val ≤ base.val := by omega
    refine ⟨{
      p := qpack.Prefix.mk ic true (core.num.U64.saturating_sub
        (core.num.U64.saturating_sub required base) 1#u64),
      insertCount := rfl, sign := by simp [hn],
      deltaBase := by simp only [hn, ↓reduceIte]; rw [u64_sat_sub_val, u64_sat_sub_val]; rfl }, rfl⟩
  | some d =>
    rw [hc] at hs
    obtain ⟨hle, hdv, -⟩ := hs
    refine ⟨{
      p := qpack.Prefix.mk ic false d,
      insertCount := rfl, sign := by simp [hle],
      deltaBase := by simp only [hle, ↓reduceIte]; exact hdv }, rfl⟩

/-- Encoded prefix produced by `qpack.Prefix.of`. -/
structure PrefixOfResult (me : U64) (at' : qpack.Base) where
  p : qpack.Prefix
  eq : qpack.Prefix.of at' me = ok (.Ok p)
  insertCount : p.insert_count.val =
    (if at'.required.val = 0 then 0 else at'.required.val % (2 * me.val) + 1)
  sign : p.sign = !decide (at'.required.val ≤ at'.base.val)
  deltaBase : p.delta_base.val = (if at'.required.val ≤ at'.base.val then at'.base.val - at'.required.val
    else at'.required.val - at'.base.val - 1)

theorem prefix_of_effect (me : U64) (at' : qpack.Base)
    (hok : at'.required.val = 0 ∨ (0 < me.val ∧ 2 * me.val ≤ U64.max)) :
    Nonempty (PrefixOfResult me at') := by
  by_cases h0 : at'.required = 0#u64
  · have h0v : at'.required.val = 0 := by rw [h0]; rfl
    obtain ⟨r, hr⟩ := prefix_sign 0#u64 0#u64 at'.base
    refine ⟨{
      p := r.p, eq := ?_, insertCount := by rw [r.insertCount]; simp [h0v],
      sign := by rw [h0v]; exact r.sign, deltaBase := by rw [h0v]; exact r.deltaBase }⟩
    unfold qpack.Prefix.of
    simp only [h0, ↓reduceIte, lift, bind_ok]
    exact hr
  · have h0v : at'.required.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have hme : 0 < me.val ∧ 2 * me.val ≤ U64.max := by omega
    have hm := U64.checked_mul_bv_spec me 2#u64
    cases hmo : U64.checked_mul me 2#u64 with
    | none =>
      rw [hmo] at hm
      simp at hm; omega
    | some full =>
    rw [hmo] at hm
    obtain ⟨-, hfv, -⟩ := hm
    have hfv' : full.val = 2 * me.val := by rw [hfv]; simp; omega
    have hr := U64.checked_rem_bv_spec at'.required full
    cases hro : U64.checked_rem at'.required full with
    | none =>
      rw [hro] at hr
      omega
    | some w =>
    rw [hro] at hr
    obtain ⟨-, hwv, -⟩ := hr
    obtain ⟨r, hres⟩ := prefix_sign (core.num.U64.saturating_add w 1#u64) at'.required at'.base
    refine ⟨{ p := r.p, eq := ?_, insertCount := ?_, sign := r.sign, deltaBase := r.deltaBase }⟩
    · unfold qpack.Prefix.of
      simp only [h0, ↓reduceIte, lift, bind_ok, hmo, core.option.Option.ok_or_some,
        core.result.Result.Insts.CoreOpsTry.branch, hro]
      exact hres
    · rw [r.insertCount, core.num.U64.saturating_add_val_eq, hwv, hfv']
      simp only [h0v, ↓reduceIte]
      have hlt : at'.required.val % (2 * me.val) < 2 * me.val := Nat.mod_lt _ (by omega)
      have : UScalar.max .U64 = 18446744073709551615 := by
        simp [UScalar.max, UScalarTy.numBits, U64.max_eq]
      have := U64.max_eq
      have h1 : (1#u64).val = 1 := rfl
      rw [h1]
      omega

end QpackEmitters
