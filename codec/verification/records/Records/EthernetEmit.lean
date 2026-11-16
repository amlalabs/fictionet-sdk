import Records.Ethernet
import CodecMeaning.Fields

/-! # What the Ethernet MAC header writes

`layout!` writes `Header`'s emitter: it checks the source's and the
length/type's rules, refusing `Tag` when one fails, and otherwise gives the
fields' emitter. The theorem says what that emitter writes, from each
field's theorem; the round trip says the header's parser reads the same
header back from those bytes. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire

namespace CodecMeaning.Ethernet

local notation "HeaderLayout" =>
  ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw

/-- The header's rules: a source whose first byte is even (an individual
address), and a length/type up to 1500 or from 1536 on. -/
def headerRules (h : ethernet.Header) : Prop :=
  (h.source.val[0]!).val % 2 = 0 ∧ (h.length_type.val ≤ 1500 ∨ 1536 ≤ h.length_type.val)

instance (h : ethernet.Header) : Decidable (headerRules h) := by
  unfold headerRules; infer_instance

/-- The 14 bytes of a header: destination, source, then the length/type
big-endian. -/
def headerBytes (h : ethernet.Header) : Bytes :=
  h.destination.val ++ (h.source.val ++ beBytes 2 h.length_type.val)

/-- `Header`'s emitter, from a header: it refuses `Tag` exactly when a rule
fails, and otherwise gives an emitter that writes the destination, the
source, and the length/type big-endian. -/
theorem header_emitter (h : ethernet.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter h bytes)
      (if headerRules h then .Ok (headerBytes h) else .Err .Tag) := by
  have hw := emits_cons _ id (from_same _) _ _ h.destination _ bytes _ _
    (array_emitter h.destination bytes)
    (emits_cons _ id (from_same _) _ _ h.source _ bytes _ _ (array_emitter h.source bytes)
      (emits_last _ id (from_same _) _ h.length_type bytes _ (int16_be_emitter h.length_type bytes)))
  simp only [mapRefusal, thenOutcome] at hw
  have hlen : h.source.val.length = 6 := h.source.property
  have h0 : h.source.val[0]! = h.source.val[0]'(by omega) := getElem!_pos _ 0 (by omega)
  have hidx : Array.index_usize h.source 0#usize = ok (h.source.val[0]'(by omega)) := by
    simp [Array.index_usize, Array.getElem?_Usize_eq, hlen]
  have hbit : ((h.source.val[0]'(by omega)) &&& 1#u8 = 0#u8) ↔
      (h.source.val[0]'(by omega)).val % 2 = 0 := by
    rw [UScalar.eq_equiv, UScalar.val_and]
    simp [Nat.and_one_is_mod]
  simp only [
    ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.emitter,
    ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple.values,
    bind_ok, uncurry_apply_pair, hidx, lift, headerRules, h0]
  by_cases hs : (h.source.val[0]'(by omega)).val % 2 = 0
  · have hs' := hbit.mpr hs
    by_cases h1 : h.length_type.val ≤ 1500
    · have : h.length_type ≤ 1500#u16 := by scalar_tac
      simp only [hs', this, ↓reduceIte, hs, h1, true_or, and_self, headerBytes]
      exact hw
    · have : ¬ h.length_type ≤ 1500#u16 := by scalar_tac
      by_cases h2 : 1536 ≤ h.length_type.val
      · have h2' : h.length_type ≥ 1536#u16 := by scalar_tac
        simp only [hs', this, h2', ↓reduceIte, hs, h1, h2, or_true, and_self, headerBytes]
        exact hw
      · have h2' : ¬ h.length_type ≥ 1536#u16 := by scalar_tac
        simp only [hs', this, h2', ↓reduceIte, hs, h1, h2, or_self, and_false]
        rfl
  · have hs' : ¬ ((h.source.val[0]'(by omega)) &&& 1#u8 = 0#u8) := fun e => hs (hbit.mp e)
    simp only [hs', ↓reduceIte, hs, false_and]
    rfl

#print axioms header_emitter

/-- The round trip: on the bytes the emitter writes, followed by anything,
the header's verdict is the same header, after 14 bytes. With
`header_reads`, the header's parser reads back the header it was given. -/
theorem header_round_trip (h : ethernet.Header) (hr : headerRules h) (rest : Bytes) :
    headerReads (headerBytes h ++ rest) = .last h 14 := by
  obtain ⟨hs, hl⟩ := hr
  have hd : h.destination.val.length = 6 := h.destination.property
  have hsl : h.source.val.length = 6 := h.source.property
  have hlt := h.length_type.hBounds
  set l := headerBytes h ++ rest with hl_def
  have hlen : 14 ≤ l.length := by simp [l, headerBytes, hd, hsl]; omega
  have h6 : l[6]! = h.source.val[0]! := by
    simp only [l, headerBytes, List.append_assoc]
    rw [getElem!_pos _ 6 (by simp [hd, hsl]), getElem!_pos _ 0 (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [hd, Nat.sub_self]
    rw [List.getElem_append_left (by omega)]
  have hb : (l.drop 12).take 2 = beBytes 2 h.length_type.val := by
    simp only [l, headerBytes, List.append_assoc]
    rw [List.drop_append, List.drop_append]
    simp [hd, hsl]
  have hn : beNat ((l.drop 12).take 2) = h.length_type.val := by
    rw [hb, beNat_beBytes]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at hlt; omega)
  unfold headerReads
  have c1 : ¬ (12 ≤ l.length ∧ (l[6]!).val % 2 ≠ 0) := by rw [h6]; omega
  have c2 : beNat ((l.drop 12).take 2) ≤ 1500 ∨ 1536 ≤ beNat ((l.drop 12).take 2) := by
    rw [hn]; exact hl
  simp only [c1, ↓reduceIte, hlen, ↓reduceDIte, c2]
  congr 1
  have hdst : l.take 6 = h.destination.val := by
    simp only [l, headerBytes, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hsrc : (l.drop 6).take 6 = h.source.val := by
    simp only [l, headerBytes, List.append_assoc]
    rw [List.drop_append]
    simp [hd, hsl]
  cases h with
  | mk destination source length_type =>
    simp only [headerValue, ethernet.Header.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply Aeneas.Std.Array.ext; simp [hdst]
    · apply Aeneas.Std.Array.ext; simp [hsrc]
    · apply UScalar.eq_of_val_eq
      rw [uintOf_val, hn]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at hlt ⊢; omega)

#print axioms header_round_trip

end CodecMeaning.Ethernet
