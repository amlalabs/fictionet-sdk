module

public import HpackProofs.Effect.Encode

@[expose] public section

set_option autoImplicit false

/-! # The encoder: top RFC theorems

`encode_rfc`, `literal_encode_rfc`, and `integer_octets_rfc`, proved
from `HpackProofs.Effect.Encode` without unfolding translated code. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

def litKindOf : hpack.Indexing → Hpack.LitKind
  | .Incremental => .incremental
  | .Without => .withoutIndexing
  | .Never => .neverIndexed

/-- What `Literal::emitter` gives for a span `d` inside the input. -/
def LitOut (l : hpack.Literal) (d : Slice U8) :
    core.result.Result (fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
      fictionet_proto_huffman.huffman.Body) hpack.Error → Prop
  | .Ok s => ∃ W, Call TextI s W ∧
      (l.huffman = true → ∃ str, Hpack.HuffDecodes (d.val.map oct) str) ∧
      ∀ str, StrOf l d str → Hpack.StrWire Hpack.anyInt str (W.map oct)
  | .Err e => Refused l d e

theorem literal_index_emits (i : U64) (v : hpack.Literal) (ix : hpack.Indexing)
    (input dv : Slice U8) (hdv : fictionet_codec.parse.Span.of v.value input = ok (some dv))
    (h0 : i.val ≠ 0) :
    ∃ r, hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok r ∧
      match r with
      | .Ok p => ∃ W, PutWhole p W ∧
          (v.huffman = true → ∃ sv, Hpack.HuffDecodes (dv.val.map oct) sv) ∧
          ∀ sv, StrOf v dv sv →
            Hpack.RepWire Hpack.anyInt (.literal (litKindOf ix) (.index i.val) sv) (W.map oct)
      | .Err e => Refused v dv e := by
  have hk : litKindOf ix = litKindOfEff ix := by cases ix <;> rfl
  rw [hk]
  exact literal_index_emits_eff i v ix input dv hdv h0

/-- RFC 7541 Section 6 for the encoder: `Representation::emitter`, and one
`Put::emit` call with room for the whole encoding, write a representation
the RFC allows an encoder to send (`Hpack.RepWire Hpack.anyInt`), and leave
the rest of the room as it was: an indexed field (refused for index 0,
which the RFC reserves), a size update, or a literal of the form the Rust
names, with an indexed name (refused for index 0) or a literal one. A
literal's strings are spans of `input`, written with the `H` flag the
literal carries. A span marked Huffman coded is the Huffman code of some
string (RFC 7541 Section 5.2), or the emitter refuses it: with
`Error::Huffman` when no string has it as its code, with `Error::TooLong`
when it is longer than half of `usize` (no Rust slice is). The octets stand
for every string the spans stand for (the span itself, or what its Huffman
code decodes to). The end of a block writes nothing. -/
theorem encode_rfc (r : hpack.Representation) (input : Slice U8) :
    match r with
    | .Indexed i =>
      (i.val = 0 → hpack.Representation.emitter (.Indexed i) input = ok (.Err .Index)) ∧
      (i.val ≠ 0 → ∃ (p : hpack.Put) (W : List U8),
        hpack.Representation.emitter (.Indexed i) input = ok (.Ok p) ∧
        (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
          hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
          n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
        Hpack.RepWire Hpack.anyInt (.indexed i.val) (W.map fun b => UInt8.ofNat b.val))
    | .SizeUpdate m => ∃ (p : hpack.Put) (W : List U8),
        hpack.Representation.emitter (.SizeUpdate m) input = ok (.Ok p) ∧
        (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
          hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
          n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
        Hpack.RepWire Hpack.anyInt (.sizeUpdate m.val) (W.map fun b => UInt8.ofNat b.val)
    | .Literal (.Index i) v ix => ∀ dv : Slice U8,
        fictionet_codec.parse.Span.of v.value input = ok (some dv) →
      (i.val = 0 →
        hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok (.Err .Index)) ∧
      (i.val ≠ 0 → ∃ r,
        hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok r ∧
        match r with
        | .Ok p => ∃ W : List U8,
          (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
            hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
            n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
          (v.huffman = true →
            ∃ sv : List UInt8, Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∧
          ∀ sv : List UInt8,
            (if v.huffman then Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv
              else (dv.val.map fun b => UInt8.ofNat b.val) = sv) →
            Hpack.RepWire Hpack.anyInt
              (.literal (match ix with
                | .Incremental => .incremental
                | .Without => .withoutIndexing
                | .Never => .neverIndexed) (.index i.val) sv)
              (W.map fun b => UInt8.ofNat b.val)
        | .Err e => v.huffman = true ∧
          ((e = .Huffman ∧ ∀ sv : List UInt8,
              ¬ Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∨
            (e = .TooLong ∧ Usize.max < 2 * dv.val.length)))
    | .Literal (.Literal n) v ix => ∀ dn dv : Slice U8,
        fictionet_codec.parse.Span.of n.value input = ok (some dn) →
        fictionet_codec.parse.Span.of v.value input = ok (some dv) →
      ∃ r, hpack.Representation.emitter (.Literal (.Literal n) v ix) input = ok r ∧
        match r with
        | .Ok p => ∃ W : List U8,
          (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
            hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
            n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
          (n.huffman = true →
            ∃ sn : List UInt8, Hpack.HuffDecodes (dn.val.map fun b => UInt8.ofNat b.val) sn) ∧
          (v.huffman = true →
            ∃ sv : List UInt8, Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∧
          ∀ sn sv : List UInt8,
            (if n.huffman then Hpack.HuffDecodes (dn.val.map fun b => UInt8.ofNat b.val) sn
              else (dn.val.map fun b => UInt8.ofNat b.val) = sn) →
            (if v.huffman then Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv
              else (dv.val.map fun b => UInt8.ofNat b.val) = sv) →
            Hpack.RepWire Hpack.anyInt
              (.literal (match ix with
                | .Incremental => .incremental
                | .Without => .withoutIndexing
                | .Never => .neverIndexed) (.literal sn) sv)
              (W.map fun b => UInt8.ofNat b.val)
        | .Err e =>
          (n.huffman = true ∧
            ((e = .Huffman ∧ ∀ sn : List UInt8,
                ¬ Hpack.HuffDecodes (dn.val.map fun b => UInt8.ofNat b.val) sn) ∨
              (e = .TooLong ∧ Usize.max < 2 * dn.val.length))) ∨
          (v.huffman = true ∧
            ((e = .Huffman ∧ ∀ sv : List UInt8,
                ¬ Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∨
              (e = .TooLong ∧ Usize.max < 2 * dv.val.length)))
    | .End => ∃ p, hpack.Representation.emitter .End input = ok (.Ok p) ∧
        ∀ out : Slice U8, ∃ n p' out',
          hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
          n.val = 0 ∧ out' = out := by
  have hkind : ∀ ix : hpack.Indexing, (match ix with
      | .Incremental => Hpack.LitKind.incremental
      | .Without => .withoutIndexing
      | .Never => .neverIndexed) = litKindOfEff ix := by
    intro ix; cases ix <;> rfl
  cases r with
  | Indexed i =>
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have : i = 0#u64 := UScalar.eq_of_val_eq h0
      subst this
      exact rep_emitter_indexed_zero input
    · obtain ⟨ie⟩ := indexed_emits i input h0
      exists ie.put, ie.bytes
      exact ⟨ie.emit_eq, ie.whole, ie.wire⟩
  | SizeUpdate m =>
    obtain ⟨se⟩ := sizeUpdate_emits m input
    exists se.put, se.bytes
    exact ⟨se.emit_eq, se.whole, se.wire⟩
  | End =>
    refine ⟨.End, rep_emitter_end input, fun out => ?_⟩
    obtain ⟨n, p', out', hrest⟩ := put_end_whole out (by simp)
    exists n, p', out'
    exact ⟨hrest.1, hrest.2.1, Slice.ext out' out (by simpa using hrest.2.2)⟩
  | Literal nm v ix =>
    cases nm with
    | Index i =>
      intro dv hdv
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · have : i = 0#u64 := UScalar.eq_of_val_eq h0
        subst this
        exact rep_emitter_literal_index_zero v ix input
      · obtain ⟨r, he, hr⟩ := literal_index_emits_eff i v ix input dv hdv h0
        refine ⟨r, he, ?_⟩
        cases r with
        | Ok p =>
          obtain ⟨W, hw, hcodes, hrep⟩ := hr
          exact ⟨W, hw, hcodes, fun sv hsv => by rw [hkind]; exact hrep sv hsv⟩
        | Err e => exact hr
    | Literal n =>
      intro dn dv hdn hdv
      obtain ⟨r, he, hr⟩ := literal_literal_emits n v ix input dn dv hdn hdv
      refine ⟨r, he, ?_⟩
      cases r with
      | Ok p =>
        obtain ⟨ok_out⟩ := hr
        exists ok_out.bytes
        exact ⟨ok_out.whole, ok_out.huff_name, ok_out.huff_value,
          fun sn sv hsn hsv => by rw [hkind]; exact ok_out.rep_wire sn sv hsn hsv⟩
      | Err e => exact hr

/-- RFC 7541 Section 5.2 for the encoder. -/
theorem literal_encode_rfc (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d)) :
    ∃ r, hpack.Literal.emitter l input = ok r ∧
      match r with
      | .Ok s => ∃ W : List U8,
        (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n s' out',
          fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
            fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit
            fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit s out =
            ok ((n, true), s', out') ∧
          n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
        (l.huffman = true →
          ∃ str : List UInt8, Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) str) ∧
        ∀ str : List UInt8,
          (if l.huffman then Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) str
            else (d.val.map fun b => UInt8.ofNat b.val) = str) →
          Hpack.StrWire Hpack.anyInt str (W.map fun b => UInt8.ofNat b.val)
      | .Err e => l.huffman = true ∧
        ((e = .Huffman ∧ ∀ str : List UInt8,
            ¬ Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) str) ∨
          (e = .TooLong ∧ Usize.max < 2 * d.val.length)) := by
  obtain ⟨r, he, hr⟩ := literal_result l input d hd
  refine ⟨r, he, ?_⟩
  cases r with
  | Ok s =>
    obtain ⟨W, hc, hcodes, hstr⟩ := hr
    exact ⟨W, fun out hroom => hc.whole out hroom, hcodes, hstr⟩
  | Err e => exact hr

/-- RFC 7541 Section 5.1, Figures 2 and 3, on the integer-only
representations the emitter writes. -/
theorem integer_octets_rfc (input : Slice U8) :
    (∀ i : U64, i.val ≠ 0 → ∃ (p : hpack.Put) (W : List U8),
      hpack.Representation.emitter (.Indexed i) input = ok (.Ok p) ∧
      (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
        hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
        n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
      ∃ (b : UInt8) (rest : List UInt8), (W.map fun b => UInt8.ofNat b.val) = b :: rest ∧
        b.toNat / 2 ^ 7 = 1 ∧
        if i.val < 2 ^ 7 - 1 then b.toNat % 2 ^ 7 = i.val ∧ rest = []
        else b.toNat % 2 ^ 7 = 2 ^ 7 - 1 ∧ Hpack.ContShape rest ∧
          Hpack.contValue rest = i.val - (2 ^ 7 - 1)) ∧
    (∀ m : U64, ∃ (p : hpack.Put) (W : List U8),
      hpack.Representation.emitter (.SizeUpdate m) input = ok (.Ok p) ∧
      (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
        hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
        n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
      ∃ (b : UInt8) (rest : List UInt8), (W.map fun b => UInt8.ofNat b.val) = b :: rest ∧
        b.toNat / 2 ^ 5 = 1 ∧
        if m.val < 2 ^ 5 - 1 then b.toNat % 2 ^ 5 = m.val ∧ rest = []
        else b.toNat % 2 ^ 5 = 2 ^ 5 - 1 ∧ Hpack.ContShape rest ∧
          Hpack.contValue rest = m.val - (2 ^ 5 - 1)) := by
  refine ⟨fun i h0 => ?_, fun m => ?_⟩
  · obtain ⟨ie⟩ := indexed_emits i input h0
    obtain ⟨-, hin, -⟩ := ie.wire
    exists ie.put, ie.bytes
    refine ⟨ie.emit_eq, ie.whole, ?_⟩
    cases hW : ie.bytes.map oct with
    | nil => rw [hW] at hin; exact absurd hin Hpack.intWire_nil
    | cons b rest =>
      rw [hW] at hin
      exact ⟨b, rest, hW, (Hpack.intWire_cons_iff (by decide) 1 i.val b rest).mp hin⟩
  · obtain ⟨se⟩ := sizeUpdate_emits m input
    obtain ⟨hin, -⟩ := se.wire
    exists se.put, se.bytes
    refine ⟨se.emit_eq, se.whole, ?_⟩
    cases hW : se.bytes.map oct with
    | nil => rw [hW] at hin; exact absurd hin Hpack.intWire_nil
    | cons b rest =>
      rw [hW] at hin
      exact ⟨b, rest, hW, (Hpack.intWire_cons_iff (by decide) 1 m.val b rest).mp hin⟩

end HpackRefines
