module

public import HuffmanProofs.Lemmas.DecodeCodec
public import HuffmanProofs.Lemmas.Encode

@[expose] public section

open Aeneas Aeneas.Std Result Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- Plain octets as a slice. -/
def plainSlice (s : List UInt8) (h : s.length ≤ Usize.max) : Slice U8 :=
  Slice.from (s.map nativeByte) (by simpa using h)

theorem plainOf_plainSlice (s : List UInt8) (h : s.length ≤ Usize.max) : plainOf (plainSlice s h) = s := by
  simp only [plainOf, plainSlice, Slice.from_val, List.map_map]
  conv => rhs; rw [← List.map_id s]
  exact List.map_congr_left (fun b _ => oct_nativeByte b)

/-- The caller's output buffer. -/
def room (n : Nat) (h : n ≤ Usize.max) : Slice U8 := Slice.from (List.replicate n 0#u8) (by simpa using h)

/-- `Encode::new(plain)` emitted once into four octets of room per plain octet;
done means the encoding is complete. -/
noncomputable def encodeWith (s : List UInt8) : List UInt8 :=
  if h : 4 * s.length ≤ Usize.max then
    match (huffman.Encode.new (plainSlice s (by omega))).match with
    | .ok e =>
      match (huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e (room (4 * s.length) h)).match with
      | .ok ((w, true), _, out) => (out.val.take w.val).map oct
      | _ => []
    | _ => []
  else []

/-- `encoded_len(plain)`. -/
noncomputable def encodedLenWith (s : List UInt8) : Nat :=
  if h : s.length ≤ Usize.max then
    match (huffman.encoded_len (plainSlice s h)).match with
    | .ok n => n.val
    | _ => 0
  else 0

theorem finished_target (before : Bits) (hb8 : before.length % 8 = 0) (s : List UInt8)
    (e : huffman.Encode) (he : EncState before s e.rest e.pending.val e.bits.val)
    (hr : e.rest.length = 0) (hn : e.bits.val = 0) : before = target s := by
  rcases he with ⟨hc, _⟩ | ⟨_, _, ht⟩
  · have hrest : e.rest.val = [] := List.eq_nil_of_length_eq_zero hr
    have hbits : before = huffBits s := by
      simpa [Coded, hn, hrest, plainOf, bitsOf, huffBits, symsBits] using hc
    have hpad : padLen (huffBits s).length = 0 := by rw [← hbits]; unfold padLen; omega
    simp [Facts.target, hpad, hbits]
  · exact ht

/-- The actual constructor and emitter produce the unique Appendix B encoding. -/
theorem encode_obligation (s : List UInt8) (hs : s.length ≤ Usize.max / 4) :
    HuffmanEncodes s (encodeWith s) := by
  have h4 : 4 * s.length ≤ Usize.max := by omega
  have h1 : s.length ≤ Usize.max := by omega
  let e0 : huffman.Encode := huffman.Encode.mk (plainSlice s h1) 0#u64 0#u32
  have hplain : plainOf e0.rest = s := plainOf_plainSlice s h1
  have hc0 : Coded [] s e0.rest e0.pending.val e0.bits.val := by
    rw [← hplain]; exact new_coded _
  obtain ⟨em⟩ :=
    emit_outcome [] rfl s e0 (room (4 * s.length) h4)
      (Or.inl ⟨hc0, show (0#u32).val < 32 by decide⟩)
  have hroom : (room (4 * s.length) h4).length = 4 * s.length := by simp [room]
  have hd : em.done = true := by
    by_contra hf
    have hf' : em.done = false := by simpa using hf
    have hwfull := em.fullWhenNotDone hf'
    rw [hroom] at hwfull
    have hnot := (not_congr em.doneIff).1 (by simp [hf'])
    rcases em.state with ⟨hc, _⟩ | ⟨he, hn, _⟩
    · have hl1 := congrArg List.length hc
      simp only [List.nil_append, List.length_append, outBits, length_octetsBits,
        List.length_map, List.length_take, length_bitsOf] at hl1
      have hlen : em.out'.val.length = 4 * s.length := em.outLen.trans hroom
      have hmax := huffBits_length_le s
      have hz : s.length = 0 := by omega
      have hn : em.enc.bits.val = 0 := by omega
      have hrbits : huffBits (plainOf em.enc.rest) = [] := by
        apply List.eq_nil_of_length_eq_zero
        omega
      have hr0 : em.enc.rest.length = 0 := by
        have hrnil := huffBits_eq_nil _ hrbits
        have hrl := congrArg List.length hrnil
        simpa only [plainOf, List.length_map, List.length_nil] using hrl
      exact hnot ⟨hr0, hn⟩
    · exact hnot ⟨he, hn⟩
  have hout : outBits (em.out'.val.take em.w.val) = target s := by
    have ha : (outBits (em.out'.val.take em.w.val)).length % 8 = 0 := by
      simp [outBits, length_octetsBits]
    obtain ⟨he, hn⟩ := em.doneIff.1 hd
    exact finished_target _ ha s em.enc (by simpa only [List.nil_append] using em.state) he hn
  have henc : encodeWith s = (em.out'.val.take em.w.val).map oct := by
    unfold encodeWith
    simp only [h4, ↓reduceDIte, encode_new_spec, Result.match.ok]
    rw [show huffman.Encode.mk (plainSlice s (by omega)) 0#u64 0#u32 = e0 from rfl, em.call, hd]
    simp
  rw [henc]
  exact hout

theorem encodedLen_obligation (s : List UInt8) (hs : s.length ≤ Usize.max / 4) :
    encodedLenWith s = (encodeWith s).length := by
  have h1 : s.length ≤ Usize.max := by omega
  obtain ⟨n, hn, hnv⟩ := encoded_length_bounded (plainSlice s h1) (by simp [plainSlice]; omega)
  have hplain : lengthPlain (plainSlice s h1) = s := plainOf_plainSlice s h1
  rw [hplain] at hnv
  have he := encode_obligation s hs
  unfold HuffmanEncodes at he
  have hl := congrArg List.length he
  rw [length_octetsBits] at hl
  have ht := target_length s
  simp only [Facts.target] at ht
  have hc : encodedLenWith s = n.val := by
    unfold encodedLenWith
    simp only [h1, ↓reduceDIte, hn, Result.match.ok]
  rw [hc, hnv]
  omega

#print axioms encode_obligation
#print axioms encodedLen_obligation

end HuffmanRefines
