module

public import QpackProofs.Effect.Integer
public import HuffmanProofs.Lemmas.Slice
import all FictionetProtoQpack.Groups.decoder_huffman_copy
import all FictionetProtoQpack.Groups.decoder_huffman_length

@[expose] public section

set_option autoImplicit false

/-! # Huffman-coded string literals

`decoder::huffman_length` gives the count of symbols the octets
`start..stop` of a block decode to, with the Huffman crate's
`decoded_len`; `decoder::huffman_copy` decodes the same octets into an
output slice with `decode_into`. Both are the Huffman proof's machine
(`decoded_len_decodeWith`, `decode_into_decodeWith`: `new`, then per octet
`byte` and a drain of `next`, then `end`), and `decode_obligation` with
`huffmanDecode_iff` turns that into the spec's `Qpack.huffmanDecode`.

`huffman_length_spec` needs the count to stay in a `usize`: an octet adds
at most two symbols, so twice the data length must fit. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack fictionet_proto_huffman
open HuffmanRefines
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace QpackRefines

/-- The data octets `start..stop` of a block. -/
def dataOf (block : List U8) (start stop : Nat) : List UInt8 :=
  octs ((block.drop start).take (stop - start))

theorem octs_eq_map (l : List U8) : octs l = l.map HuffmanRefines.oct := rfl

theorem nativeByte_oct (b : U8) : nativeByte (HuffmanRefines.oct b) = b :=
  u8_eq_of_val (HuffmanRefines.oct_toNat b)

theorem dataOf_self (block : List U8) (a : Nat) : dataOf block a a = [] := by
  simp [dataOf, octs]

/-- The octets `start..stop` of a block as the slice the decoders read. -/
theorem part_spec (block : Slice U8) (start stop : Usize) (hs : start.val ≤ stop.val)
    (he : stop.val ≤ block.val.length) :
    ∃ part, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) block
        { start := start, «end» := stop } = ok part ∧
      octsOf part.val = dataOf block.val start.val stop.val ∧
      part.val.length = stop.val - start.val := by
  have hsp := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec (α := U8)
    { start := start, «end» := stop } block (by scalar_tac) (by scalar_tac)
  obtain ⟨part, hp, hpv, hpl⟩ := ok_of_spec hsp
  refine ⟨part, by rw [Slice.index_SliceIndexRangeUsizeSliceInst]; exact hp, ?_, ?_⟩
  · rw [hpv]; rfl
  · simpa using hpl

theorem huffmanDecode_none (data : List UInt8) (h : ∀ s, decodeWith data ≠ .ok s) :
    Qpack.huffmanDecode data = none := by
  cases hd : Qpack.huffmanDecode data with
  | none => rfl
  | some s =>
    exact absurd ((decode_obligation data s).mpr ((huffmanDecode_iff data s).mp hd)) (h s)

/-! ## The decoded length -/

private structure DecodedLenOk (coded : Slice U8) (r : core.result.Result Usize fictionet_proto_huffman.huffman.Error) where
  n : Usize
  out : List UInt8
  resEq : r = .Ok n
  lenEq : n.val = out.length
  decEq : decodeWith (octsOf coded.val) = .ok out

private theorem decodedLenOk_of {coded : Slice U8} {r}
    (h : ∃ n out, r = .Ok n ∧ n.val = out.length ∧ decodeWith (octsOf coded.val) = .ok out) :
    Nonempty (DecodedLenOk coded r) := by
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{ n := _, out := _, resEq := by assumption, lenEq := by assumption, decEq := by assumption }⟩

private structure DecodeIntoOk {E : Type} (coded room to' : Slice U8)
    (res : core.result.Result Usize E) where
  n : Usize
  w : List U8
  resEq : res = .Ok n
  lenEq : n.val = w.length
  toEq : to'.val = w ++ room.val.drop w.length
  decEq : decodeWith (octsOf coded.val) = .ok (octsOf w)

private theorem decodeIntoOk_of {E : Type} {coded room to' : Slice U8} {res : core.result.Result Usize E}
    (h : ∃ n w, res = .Ok n ∧ n.val = w.length ∧ to'.val = w ++ room.val.drop w.length ∧
      decodeWith (octsOf coded.val) = .ok (octsOf w)) :
    Nonempty (DecodeIntoOk coded room to' res) := by
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    n := _, w := _, resEq := by assumption, lenEq := by assumption,
    toEq := by assumption, decEq := by assumption }⟩

/-- `huffman_length` when twice the data length fits in a `usize`. -/
theorem huffman_length_spec (block : Slice U8) (start stop : Usize)
    (hs : start.val ≤ stop.val) (he : stop.val ≤ block.val.length)
    (hb : 2 * (stop.val - start.val) ≤ Usize.max) :
    ∃ r, decoder.huffman_length block start stop = ok r ∧
      match r with
      | .Ok n => ∃ s, Qpack.huffmanDecode (dataOf block.val start.val stop.val) = some s ∧
          n.val = s.length
      | .Err f => f = .BadHuffman ∧ Qpack.huffmanDecode (dataOf block.val start.val stop.val) = none := by
  obtain ⟨part, hp, hpo, hpl⟩ := part_spec block start stop hs he
  obtain ⟨r, hr, hrel⟩ := decoded_len_decodeWith part (by rw [hpl]; omega)
  unfold decoder.huffman_length
  rw [hp, bind_ok, hr, bind_ok]
  rcases hrel with hok | ⟨e, rfl, hd⟩
  · obtain ⟨ok_d⟩ := decodedLenOk_of hok
    exists .Ok ok_d.n
    refine ⟨congrArg (fun (x : core.result.Result Usize fictionet_proto_huffman.huffman.Error) =>
      match x with
      | core.result.Result.Ok count => ok (core.result.Result.Ok count)
      | core.result.Result.Err _ => ok (core.result.Result.Err decoder.Fail.BadHuffman))
      ok_d.resEq, ok_d.out, ?_, ok_d.lenEq⟩
    rw [← hpo]
    exact (huffmanDecode_iff _ ok_d.out).mpr ((decode_obligation _ ok_d.out).mp ok_d.decEq)
  · refine ⟨.Err .BadHuffman, rfl, rfl, ?_⟩
    rw [← hpo]
    exact huffmanDecode_none _ (fun s h => by rw [hd] at h; cases h)

/-! ## Copying the decoded octets -/

/-- `huffman_copy` into a slice as long as the decoded string writes it. -/
theorem huffman_copy_spec (block : Slice U8) (start stop : Usize) («to» : Slice U8)
    (s : List UInt8) (hs : start.val ≤ stop.val) (he : stop.val ≤ block.val.length)
    (hd : Qpack.huffmanDecode (dataOf block.val start.val stop.val) = some s)
    (hl : «to».length = s.length) :
    ∃ to', decoder.huffman_copy block start stop «to» = ok to' ∧ octs to'.val = s := by
  obtain ⟨part, hp, hpo, _⟩ := part_spec block start stop hs he
  have hw : decodeWith (octsOf part.val) = .ok s := by
    rw [hpo]; exact (decode_obligation _ s).mpr ((huffmanDecode_iff _ s).mp hd)
  obtain ⟨⟨res, to'⟩, hr, hcases⟩ := decode_into_decodeWith part «to»
  obtain ⟨r', hr', hnr⟩ := decode_into_room part «to» s hw (by simp at hl; omega)
  rw [hr, ok.injEq] at hr'
  subst hr'
  unfold decoder.huffman_copy
  rw [hp, bind_ok, hr, bind_ok]
  rcases hcases with hroom | hok | ⟨e, _, hdw⟩
  · exact absurd hroom hnr
  · obtain ⟨ok_i⟩ := decodeIntoOk_of hok
    have hto := ok_i.toEq
    have hdw := ok_i.decEq
    let w := ok_i.w
    refine ⟨to', rfl, ?_⟩
    have hws : octsOf w = s := by
      rw [hw] at hdw; exact (Except.ok.inj hdw).symm
    have hlen : w.length = «to».val.length := by
      rw [← octsOf_length w, hws]; simp at hl; omega
    simp only at hto
    rw [hto, hlen, List.drop_length, List.append_nil]
    exact hws
  · rw [hw] at hdw; cases hdw

end QpackRefines
