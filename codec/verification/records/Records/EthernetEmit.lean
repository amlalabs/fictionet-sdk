module

public import Records.Ethernet
public import CodecMeaning.Fields

@[expose] public section

/-! The raw Ethernet header emitter and its round trip. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire

namespace CodecMeaning.Ethernet

local notation "HeaderLayout" =>
  ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw

/-- The 14 bytes of a header: destination, source, then the length/type
big-endian. -/
def headerBytes (h : ethernet.Header) : Bytes :=
  h.destination.val ++ (h.source.val ++ beBytes 2 h.length_type.val)

/-- Every raw header emits its fixed fields. -/
theorem header_emitter (h : ethernet.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter h bytes)
      (.Ok (headerBytes h)) := by
  have hw := emits_cons _ id (from_same _) _ _ h.destination _ bytes _ _
    (array_emitter h.destination bytes)
    (emits_cons _ id (from_same _) _ _ h.source _ bytes _ _ (array_emitter h.source bytes)
      (emits_last _ id (from_same _) _ h.length_type bytes _ (int16_be_emitter h.length_type bytes)))
  simp only [mapRefusal, thenOutcome] at hw
  simp only [
    ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.emitter,
    ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple.values,
    bind_ok]
  exact hw

#print axioms header_emitter

/-- The round trip: on the bytes the emitter writes, followed by anything,
the header's verdict is the same header, after 14 bytes. With
`header_reads`, the header's parser reads back the header it was given. -/
theorem header_round_trip (h : ethernet.Header) (rest : Bytes) :
    headerReads (headerBytes h ++ rest) = .last h 14 := by
  have hd : h.destination.val.length = 6 := h.destination.property
  have hsl : h.source.val.length = 6 := h.source.property
  have hlt := h.length_type.hBounds
  set l := headerBytes h ++ rest with hl_def
  have hlen : 14 ≤ l.length := by simp [l, headerBytes, hd, hsl]; omega
  have hb : (l.drop 12).take 2 = beBytes 2 h.length_type.val := by
    simp only [l, headerBytes, List.append_assoc]
    rw [List.drop_append, List.drop_append]
    simp [hd, hsl]
  have hn : beNat ((l.drop 12).take 2) = h.length_type.val := by
    rw [hb, beNat_beBytes]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at hlt; omega)
  unfold headerReads
  simp only [hlen, ↓reduceDIte]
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
