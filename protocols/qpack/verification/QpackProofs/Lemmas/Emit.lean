module

public import QpackProofs.Lemmas.Read
public import CodecMeaning.Emit
public import HuffmanProofs.Top.Top
public import PrefixIntProofs.Lemmas.Writer

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # What the writers write, given room for all of it

`Whole I e W`: one call to `emit` from `e`, with a room that holds all of
the octets `W`, writes exactly `W` at the start of the room, keeps the
room's length, and reports done. The writers of the QPACK crate are built
from four parts, each shown here to write its octets:

* `PutInteger` (`putInteger_whole`): the octets `bytesOf` gives, which the
  prefix-int proof shows are the RFC 7541 Section 5.1 encoding;
* `PutBytes` (`putBytes_whole`): its bytes, from codec's `putBytes_writes`;
* Huffman's `Encode` (`encode_whole`): the RFC 7541 Section 5.2 encoding
  of its bytes, `encodeHuffman`, from the Huffman proof's `emit_spec`;
* `Seq` (`seq_whole`): its first part's octets, then its second's.

`Body` and QPACK's `Put` pass each call to the part they hold. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_codec fictionet_proto_qpack fictionet_proto_huffman fictionet_proto_prefix_int
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace QpackRefines

/-- One call with room for all of `W` writes `W` and reports done. -/
def Whole {S : Type} (I : emit.Emit S) (e : S) (W : List UInt8) : Prop :=
  ∀ out : Slice U8, W.length ≤ out.val.length →
    ∃ (n : Usize) (e' : S) (out' : Slice U8), I.emit e out = ok ((n, true), e', out') ∧
      n.val = W.length ∧ out'.val.length = out.val.length ∧
      (out'.val.take n.val).map (fun b : U8 => UInt8.ofNat b.val) = W

theorem whole_of_writes {S : Type} {I : emit.Emit S} {e : S} {W : List U8}
    (h : CodecMeaning.Writes I e W) :
    Whole I e (W.map fun b : U8 => UInt8.ofNat b.val) := by
  intro out hroom
  rw [List.length_map] at hroom
  obtain ⟨n, done, e', out', h1, h2, h3, h4, -⟩ := h.step out
  have hn : n.val = W.length := by rw [h2]; omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨n, e', out', h1, by rw [hn, List.length_map], ?_, ?_⟩
  · rw [h3]; simp; omega
  · rw [h3, hn, List.take_left' (by simp)]
    simp

/-- `PutBytes::new(s)` writes the bytes of `s`. -/
theorem putBytes_whole (s : Slice U8) :
    Whole emit.PutBytes.Insts.Fictionet_codecEmitEmit ⟨s⟩ (s.val.map fun b : U8 => UInt8.ofNat b.val) :=
  whole_of_writes (CodecMeaning.putBytes_writes s ⟨s⟩ rfl)

/-- A prefixed integer writer writes the octets it holds (`bytesOf`). -/
theorem putInteger_whole (e : prefix_int.PutInteger) :
    Whole prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e (PrefixIntRefines.bytesOf e) := by
  intro out hroom
  obtain ⟨n, done, e', out', h, hn, hlen, hw, hd, hdone⟩ := PrefixIntRefines.emit_spec e out
  have hl := congrArg List.length hw
  simp only [List.length_append, List.length_map, List.length_take] at hl
  have he' : PrefixIntRefines.bytesOf e' = [] := by
    by_cases hlt : n.val < out.val.length
    · exact hd.mp (hdone hlt)
    · apply List.eq_nil_of_length_eq_zero
      omega
  have : done = true := hd.mpr he'
  subst this
  rw [he', List.append_nil] at hw
  rw [he', List.length_nil, Nat.add_zero] at hl
  refine ⟨n, e', out', h, ?_, hlen, hw⟩
  omega

/-- `Encode::new(s)` writes `encodeHuffman` of the octets of `s` (RFC 7541
Section 5.2), given room for all of it. -/
theorem encode_whole (plain : Slice U8) :
    Whole huffman.Encode.Insts.Fictionet_codecEmitEmit ⟨plain, 0#u64, 0#u32⟩
      (encodeHuffman (plain.val.map fun b : U8 => UInt8.ofNat b.val)) := by
  intro out hroom
  let e0 : huffman.Encode := ⟨plain, 0#u64, 0#u32⟩
  have hc0 : HuffmanRefines.Coded [] (HuffmanRefines.plainOf plain) e0.rest e0.pending.val
      e0.bits.val := HuffmanRefines.new_coded _
  obtain ⟨w, done, e', out', hem, hl, hw, hstate, hdone, hfill⟩ :=
    HuffmanRefines.emit_spec [] rfl (HuffmanRefines.plainOf plain) e0 out
      (Or.inl ⟨hc0, show (0#u32).val < 32 by decide⟩)
  have hplain : HuffmanRefines.plainOf plain = plain.val.map fun b : U8 => UInt8.ofNat b.val := rfl
  have henc := encodeHuffman_encodes (HuffmanRefines.plainOf plain)
  have hWl : 8 * (encodeHuffman (HuffmanRefines.plainOf plain)).length =
      (target (HuffmanRefines.plainOf plain)).length := by
    have := congrArg List.length henc
    rw [length_octetsBits] at this
    exact this
  have htl := target_length (HuffmanRefines.plainOf plain)
  rw [← hplain] at hroom
  have hlen : out'.val.length = out.val.length := hl
  have hd : done = true := by
    by_contra hf
    have hf' : done = false := by simpa using hf
    have hwfull : w.val = out.val.length := hfill hf'
    have hnot := (not_congr hdone).1 (by simp [hf'])
    rcases hstate with ⟨hc, _⟩ | ⟨he, hn, _⟩
    · have hl1 := congrArg List.length hc
      simp only [List.nil_append, List.length_append, HuffmanRefines.outBits, length_octetsBits,
        List.length_map, List.length_take, length_bitsOf] at hl1
      have hmin : min w.val out'.val.length = w.val := by omega
      rw [hmin] at hl1
      have hn : e'.bits.val = 0 := by omega
      have hrbits : huffBits (HuffmanRefines.plainOf e'.rest) = [] := by
        apply List.eq_nil_of_length_eq_zero
        omega
      have hrnil := huffBits_eq_nil _ hrbits
      have hrl := congrArg List.length hrnil
      simp only [HuffmanRefines.plainOf, List.length_map, List.length_nil] at hrl
      exact hnot ⟨hrl, hn⟩
    · exact hnot ⟨he, hn⟩
  subst hd
  obtain ⟨he, hn⟩ := hdone.1 rfl
  have ha : (HuffmanRefines.outBits (out'.val.take w.val)).length % 8 = 0 := by
    simp [HuffmanRefines.outBits, length_octetsBits]
  have ht := HuffmanRefines.finished_target _ ha (HuffmanRefines.plainOf plain) e'
    (by simpa only [List.nil_append] using hstate) he hn
  have hmap : encodeHuffman (HuffmanRefines.plainOf plain) =
      (out'.val.take w.val).map HuffmanRefines.oct :=
    (encodes_iff_encodeHuffman _ _).mp ht
  have hw' : w.val ≤ out.val.length := hw
  refine ⟨w, e', out', hem, ?_, hlen, ?_⟩
  · rw [← hplain, hmap, List.length_map, List.length_take]
    omega
  · rw [← hplain, hmap]
    rfl

/-- A `Seq` writes its first part's octets, then its second's. -/
theorem seq_whole {A B : Type} {IA : emit.Emit A} {IB : emit.Emit B} {a : A} {b : B}
    {WA WB : List UInt8} (ha : Whole IA a WA) (hb : Whole IB b WB) (s : parse.Seq A B)
    (hs : parse.Seq.new a b = ok s) :
    Whole (parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) s (WA ++ WB) := by
  simp only [parse.Seq.new, ok.injEq] at hs
  subst hs
  intro out hroom
  simp only [List.length_append] at hroom
  obtain ⟨c, t, out1, h1, hc, hl1, hw1⟩ := ha out (by omega)
  obtain ⟨rest, back, hr, hrv, hback⟩ := CodecMeaning.room_eq out1 c (by omega)
  have hrl : rest.val.length = out.val.length - WA.length := by
    rw [hrv, List.length_drop]; omega
  obtain ⟨c1, t1, s1, g1, hc1, gl, gw⟩ := hb rest (by omega)
  have hmax := out.property
  have hsum : (core.num.Usize.saturating_add c c1).val = c.val + c1.val := by
    rw [usize_sat_add_val]
    omega
  have hback' := hback s1 (by omega)
  refine ⟨core.num.Usize.saturating_add c c1,
    ⟨t, t1, true, false, false⟩, back s1,
    ?_, ?_, ?_, ?_⟩
  · simp only [parse.Seq.Insts.Fictionet_codecEmitEmit.emit, Bool.false_eq_true, ↓reduceIte, h1,
      bind_ok]
    simp only [Std.uncurry_apply_pair, ↓reduceIte, hr, bind_ok, g1, lift]
  · rw [hsum, List.length_append]; omega
  · rw [hback', List.length_append, List.length_take]; omega
  · rw [hback', hsum, List.take_append, List.take_take,
      List.length_take, List.map_append]
    have hm1 : min (c.val + c1.val) c.val = c.val := by omega
    have hm2 : c.val + c1.val - min c.val out1.val.length = c1.val := by omega
    rw [hm1, hm2, hw1, gw]

theorem body_plain_whole {pb : emit.PutBytes} {W : List UInt8}
    (h : Whole emit.PutBytes.Insts.Fictionet_codecEmitEmit pb W) :
    Whole huffman.Body.Insts.Fictionet_codecEmitEmit (.Plain pb) W := by
  intro out hroom
  obtain ⟨n, e', out', h1, h2, h3, h4⟩ := h out hroom
  refine ⟨n, .Plain e', out', ?_, h2, h3, h4⟩
  simp only [huffman.Body.Insts.Fictionet_codecEmitEmit.emit]
  rw [show emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out = _ from h1]
  simp only [bind_ok]
  rfl

theorem body_huffman_whole {e : huffman.Encode} {W : List UInt8}
    (h : Whole huffman.Encode.Insts.Fictionet_codecEmitEmit e W) :
    Whole huffman.Body.Insts.Fictionet_codecEmitEmit (.Huffman e) W := by
  intro out hroom
  obtain ⟨n, e', out', h1, h2, h3, h4⟩ := h out hroom
  refine ⟨n, .Huffman e', out', ?_, h2, h3, h4⟩
  simp only [huffman.Body.Insts.Fictionet_codecEmitEmit.emit]
  rw [show huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = _ from h1]
  simp only [bind_ok]
  rfl

/-- The writers of a string literal: its length, then its octets. -/
abbrev textEmit := parse.Seq.Insts.Fictionet_codecEmitEmit
  prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit huffman.Body.Insts.Fictionet_codecEmitEmit

theorem put_number_whole {e : prefix_int.PutInteger} {W : List UInt8}
    (h : Whole prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Number e) W := by
  intro out hroom
  obtain ⟨n, e', out', h1, h2, h3, h4⟩ := h out hroom
  refine ⟨n, .Number e', out', ?_, h2, h3, h4⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out = _ from h1]
  simp only [bind_ok]
  rfl

theorem put_numbers_whole {e : parse.Seq prefix_int.PutInteger prefix_int.PutInteger}
    {W : List UInt8}
    (h : Whole (parse.Seq.Insts.Fictionet_codecEmitEmit
      prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit
      prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit) e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Numbers e) W := by
  intro out hroom
  obtain ⟨n, e', out', h1, h2, h3, h4⟩ := h out hroom
  refine ⟨n, .Numbers e', out', ?_, h2, h3, h4⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ e out = _ from h1]
  simp only [bind_ok]
  rfl

theorem put_named_whole
    {e : parse.Seq prefix_int.PutInteger (parse.Seq prefix_int.PutInteger huffman.Body)}
    {W : List UInt8}
    (h : Whole (parse.Seq.Insts.Fictionet_codecEmitEmit
      prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit textEmit) e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Named e) W := by
  intro out hroom
  obtain ⟨n, e', out', h1, h2, h3, h4⟩ := h out hroom
  refine ⟨n, .Named e', out', ?_, h2, h3, h4⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ e out = _ from h1]
  simp only [bind_ok]
  rfl

theorem put_literals_whole
    {e : parse.Seq (parse.Seq prefix_int.PutInteger huffman.Body)
      (parse.Seq prefix_int.PutInteger huffman.Body)}
    {W : List UInt8}
    (h : Whole (parse.Seq.Insts.Fictionet_codecEmitEmit textEmit textEmit) e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Literal e) W := by
  intro out hroom
  obtain ⟨n, e', out', h1, h2, h3, h4⟩ := h out hroom
  refine ⟨n, .Literal e', out', ?_, h2, h3, h4⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ e out = _ from h1]
  simp only [bind_ok]
  rfl

theorem put_nothing_whole : Whole qpack.Put.Insts.Fictionet_codecEmitEmit .Nothing [] := by
  intro out _
  exact ⟨0#usize, .Nothing, out, rfl, rfl, rfl, by simp⟩

#print axioms encode_whole
#print axioms seq_whole

end QpackRefines
