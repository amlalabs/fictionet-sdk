module

public import QpackProofs.Effect.Read
public import CodecMeaning.Emit
public import HuffmanProofs.Effect.Encode
public import HuffmanProofs.Top.Top
public import PrefixIntProofs.Lemmas.Writer
import all FictionetCodec.Groups.emit_PutBytes_new
import all FictionetCodec.Groups.parse_Seq
import all FictionetCodec.Groups.parse_Seq_new
import all FictionetProtoQpack.Groups.qpack_Put_Insts_Fictionet_codecEmitEmit_emit

@[expose] public section

set_option autoImplicit false

/-! # What the writers write, given room for all of it

`Whole I e W`: one call to `emit` from `e`, with a room that holds all of
the octets `W`, writes exactly `W` at the start of the room, keeps the
room's length, and reports done. -/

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

/-- Unpacked step of `Whole`. -/
structure WholeStep {S : Type} (I : emit.Emit S) (e : S) (W : List UInt8) (out : Slice U8) where
  n : Usize
  next : S
  out' : Slice U8
  emits : I.emit e out = ok ((n, true), next, out')
  len : n.val = W.length
  outLen : out'.val.length = out.val.length
  written : (out'.val.take n.val).map (fun b : U8 => UInt8.ofNat b.val) = W

theorem whole_step {S : Type} {I : emit.Emit S} {e : S} {W : List UInt8}
    (h : Whole I e W) (out : Slice U8) (hroom : W.length ≤ out.val.length) :
    Nonempty (WholeStep I e W out) := by
  have h1 := h out hroom
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i n e' out' h1 h2 h3 h4
  exact ⟨{ n := n, next := e', out' := out', emits := h1, len := h2, outLen := h3, written := h4 }⟩

theorem whole_of_step {S : Type} {I : emit.Emit S} {e : S} {W : List UInt8}
    (h : ∀ out : Slice U8, W.length ≤ out.val.length → Nonempty (WholeStep I e W out)) :
    Whole I e W := by
  intro out hroom
  obtain ⟨s⟩ := h out hroom
  exists s.n, s.next, s.out'
  exact ⟨s.emits, s.len, s.outLen, s.written⟩

theorem whole_of_writes {S : Type} {I : emit.Emit S} {e : S} {W : List U8}
    (h : CodecMeaning.Writes I e W) :
    Whole I e (W.map fun b : U8 => UInt8.ofNat b.val) := by
  refine whole_of_step fun out hroom => ?_
  rw [List.length_map] at hroom
  have hs := h.step out
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i n done e' out' h1 h2 h3 h4 _
  have hn : n.val = W.length := by rw [h2]; omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨{
    n := n, next := e', out' := out', emits := h1,
    len := by rw [hn, List.length_map],
    outLen := by rw [h3]; simp; omega,
    written := by rw [h3, hn, List.take_left' (by simp)]; simp }⟩

/-- `PutBytes::new(s)` writes the bytes of `s`. -/
theorem putBytes_whole (s : Slice U8) :
    Whole emit.PutBytes.Insts.Fictionet_codecEmitEmit (emit.PutBytes.mk s)
      (s.val.map fun b : U8 => UInt8.ofNat b.val) :=
  whole_of_writes (CodecMeaning.putBytes_writes s (emit.PutBytes.mk s) rfl)

/-- A prefixed integer writer writes the octets it holds (`bytesOf`). -/
theorem putInteger_whole (e : prefix_int.PutInteger) :
    Whole prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e (PrefixIntRefines.bytesOf e) := by
  refine whole_of_step fun out hroom => ?_
  have hs := PrefixIntRefines.emit_spec e out
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i n done e' out' h hn hlen hw hd hdone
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
  exact ⟨{
    n := n, next := e', out' := out', emits := h, len := by omega, outLen := hlen,
    written := hw }⟩

/-- `Encode::new(s)` writes `encodeHuffman` of the octets of `s` (RFC 7541
Section 5.2), given room for all of it. -/
theorem encode_whole (plain : Slice U8) :
    Whole huffman.Encode.Insts.Fictionet_codecEmitEmit (huffman.Encode.mk plain 0#u64 0#u32)
      (encodeHuffman (plain.val.map fun b : U8 => UInt8.ofNat b.val)) := by
  refine whole_of_step fun out hroom => ?_
  let e0 : huffman.Encode := huffman.Encode.mk plain 0#u64 0#u32
  have hc0 : HuffmanRefines.Coded [] (HuffmanRefines.plainOf plain) e0.rest e0.pending.val
      e0.bits.val := HuffmanRefines.new_coded _
  have hs := HuffmanRefines.emit_spec [] rfl (HuffmanRefines.plainOf plain) e0 out
    (Or.inl ⟨hc0, show (0#u32).val < 32 by decide⟩)
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i w done e' out' hem hl hw hstate hdone hfill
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
  refine ⟨{
    n := w, next := e', out' := out', emits := hem, len := ?_, outLen := hlen,
    written := ?_ }⟩
  · rw [← hplain, hmap, List.length_map, List.length_take]
    omega
  · rw [← hplain, hmap]
    rfl

theorem seq_new_eq {A B : Type} (a : A) (b : B) :
    parse.Seq.new a b = ok (parse.Seq.mk a b false false false) := by rfl

/-- A `Seq` writes its first part's octets, then its second's. -/
theorem seq_whole {A B : Type} {IA : emit.Emit A} {IB : emit.Emit B} {a : A} {b : B}
    {WA WB : List UInt8} (ha : Whole IA a WA) (hb : Whole IB b WB) (s : parse.Seq A B)
    (hs : parse.Seq.new a b = ok s) :
    Whole (parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) s (WA ++ WB) := by
  simp only [parse.Seq.new, ok.injEq] at hs
  subst hs
  refine whole_of_step fun out hroom => ?_
  simp only [List.length_append] at hroom
  obtain ⟨sa⟩ := whole_step ha out (by omega)
  have hsal := sa.len
  have hsaol := sa.outLen
  have hrm := CodecMeaning.room_eq sa.out' sa.n (by omega)
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i rest back hr hrv hback
  have hrl : rest.val.length = out.val.length - WA.length := by
    rw [hrv, List.length_drop]; omega
  obtain ⟨sb⟩ := whole_step hb rest (by omega)
  have hsbl := sb.len
  have hsbol := sb.outLen
  have hmax := out.property
  have hsum : (core.num.Usize.saturating_add sa.n sb.n).val = sa.n.val + sb.n.val := by
    rw [usize_sat_add_val]
    omega
  have hback' := hback sb.out' (by omega)
  refine ⟨{
    n := core.num.Usize.saturating_add sa.n sb.n,
    next := parse.Seq.mk sa.next sb.next true false false,
    out' := back sb.out',
    emits := ?_,
    len := by rw [hsum, List.length_append]; omega,
    outLen := by rw [hback', List.length_append, List.length_take]; omega,
    written := ?_ }⟩
  · simp only [parse.Seq.Insts.Fictionet_codecEmitEmit.emit, Bool.false_eq_true, ↓reduceIte,
      sa.emits, bind_ok]
    simp only [Std.uncurry_apply_pair, ↓reduceIte, hr, bind_ok, sb.emits, lift]
  · rw [hback', hsum, List.take_append, List.take_take,
      List.length_take, List.map_append]
    have hm1 : min (sa.n.val + sb.n.val) sa.n.val = sa.n.val := by omega
    have hm2 : sa.n.val + sb.n.val - min sa.n.val sa.out'.val.length = sb.n.val := by omega
    rw [hm1, hm2, sa.written, sb.written]

theorem body_plain_whole {pb : emit.PutBytes} {W : List UInt8}
    (h : Whole emit.PutBytes.Insts.Fictionet_codecEmitEmit pb W) :
    Whole huffman.Body.Insts.Fictionet_codecEmitEmit (.Plain pb) W := by
  refine whole_of_step fun out hroom => ?_
  obtain ⟨s⟩ := whole_step h out hroom
  refine ⟨{
    n := s.n, next := .Plain s.next, out' := s.out', emits := ?_,
    len := s.len, outLen := s.outLen, written := s.written }⟩
  change huffman.Body.Insts.Fictionet_codecEmitEmit.emit (.Plain pb) out = _
  rw [HuffmanProofs.Effect.body_emit_plain_eq]
  rw [show emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out = _ from s.emits]
  simp only [bind_ok]
  rfl

theorem body_huffman_whole {e : huffman.Encode} {W : List UInt8}
    (h : Whole huffman.Encode.Insts.Fictionet_codecEmitEmit e W) :
    Whole huffman.Body.Insts.Fictionet_codecEmitEmit (.Huffman e) W := by
  refine whole_of_step fun out hroom => ?_
  obtain ⟨s⟩ := whole_step h out hroom
  refine ⟨{
    n := s.n, next := .Huffman s.next, out' := s.out', emits := ?_,
    len := s.len, outLen := s.outLen, written := s.written }⟩
  change huffman.Body.Insts.Fictionet_codecEmitEmit.emit (.Huffman e) out = _
  rw [HuffmanProofs.Effect.body_emit_huffman_eq]
  rw [show huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = _ from s.emits]
  simp only [bind_ok]
  rfl

/-- The writers of a string literal: its length, then its octets. -/
abbrev textEmit := parse.Seq.Insts.Fictionet_codecEmitEmit
  prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit huffman.Body.Insts.Fictionet_codecEmitEmit

theorem put_number_whole {e : prefix_int.PutInteger} {W : List UInt8}
    (h : Whole prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Number e) W := by
  refine whole_of_step fun out hroom => ?_
  obtain ⟨s⟩ := whole_step h out hroom
  refine ⟨{
    n := s.n, next := .Number s.next, out' := s.out', emits := ?_,
    len := s.len, outLen := s.outLen, written := s.written }⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out = _ from s.emits]
  simp only [bind_ok]
  rfl

theorem put_numbers_whole {e : parse.Seq prefix_int.PutInteger prefix_int.PutInteger}
    {W : List UInt8}
    (h : Whole (parse.Seq.Insts.Fictionet_codecEmitEmit
      prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit
      prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit) e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Numbers e) W := by
  refine whole_of_step fun out hroom => ?_
  obtain ⟨s⟩ := whole_step h out hroom
  refine ⟨{
    n := s.n, next := .Numbers s.next, out' := s.out', emits := ?_,
    len := s.len, outLen := s.outLen, written := s.written }⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ e out = _ from s.emits]
  simp only [bind_ok]
  rfl

theorem put_named_whole
    {e : parse.Seq prefix_int.PutInteger (parse.Seq prefix_int.PutInteger huffman.Body)}
    {W : List UInt8}
    (h : Whole (parse.Seq.Insts.Fictionet_codecEmitEmit
      prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit textEmit) e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Named e) W := by
  refine whole_of_step fun out hroom => ?_
  obtain ⟨s⟩ := whole_step h out hroom
  refine ⟨{
    n := s.n, next := .Named s.next, out' := s.out', emits := ?_,
    len := s.len, outLen := s.outLen, written := s.written }⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ e out = _ from s.emits]
  simp only [bind_ok]
  rfl

theorem put_literals_whole
    {e : parse.Seq (parse.Seq prefix_int.PutInteger huffman.Body)
      (parse.Seq prefix_int.PutInteger huffman.Body)}
    {W : List UInt8}
    (h : Whole (parse.Seq.Insts.Fictionet_codecEmitEmit textEmit textEmit) e W) :
    Whole qpack.Put.Insts.Fictionet_codecEmitEmit (.Literal e) W := by
  refine whole_of_step fun out hroom => ?_
  obtain ⟨s⟩ := whole_step h out hroom
  refine ⟨{
    n := s.n, next := .Literal s.next, out' := s.out', emits := ?_,
    len := s.len, outLen := s.outLen, written := s.written }⟩
  simp only [qpack.Put.Insts.Fictionet_codecEmitEmit.emit]
  rw [show parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ e out = _ from s.emits]
  simp only [bind_ok]
  rfl

theorem put_nothing_whole : Whole qpack.Put.Insts.Fictionet_codecEmitEmit .Nothing [] := by
  refine whole_of_step fun out _ => ?_
  exact ⟨{
    n := 0#usize, next := .Nothing, out' := out, emits := rfl,
    len := rfl, outLen := rfl, written := by simp }⟩

#print axioms encode_whole
#print axioms seq_whole

end QpackRefines
