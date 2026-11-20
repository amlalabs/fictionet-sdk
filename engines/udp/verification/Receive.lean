import ChecksumSpec
import UdpHeader
import CodecMeaning.Pull

/-! # Receiving

`header_spec`: what the engine's `header` gives for every datagram. It
drives the UDP protocol parser with the shared driver (`step` over a
`Piece`), so its theorem is the parser's (`UdpHeader.header_reads`) through
codec's `Parser.pull_from` and `piece_fifo`: fewer than 8 octets are
`Short`, a Length below 8 is `BadLength` (RFC 768 Fields), and otherwise
the header is the four big-endian fields of the first 8 octets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire CodecMeaning CodecInputProofs
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpReceive

variable {P B : Type} {N M : Usize}

local notation "HeaderLayout" =>
  fictionet_proto_udp.udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error

/-- The header fields depend only on the first 8 octets. -/
theorem headerValue_take (l : Bytes) :
    UdpHeader.headerValue (l.take 8) = UdpHeader.headerValue l := by
  have hf : ∀ k, k + 2 ≤ 8 → UdpHeader.field16 (l.take 8) k = UdpHeader.field16 l k := by
    intro k hk
    simp only [UdpHeader.field16, List.drop_take, List.take_take]
    congr 3
    omega
  simp only [UdpHeader.headerValue, hf 0 (by omega), hf 2 (by omega), hf 4 (by omega),
    hf 6 (by omega)]

/-- The engine's header reading, on every datagram. -/
theorem header_spec (sl : Slice U8) :
    header sl = ok (if sl.val.length < 8 then .Err .Short
      else if beNat ((sl.val.drop 4).take 2) < 8 then .Err .BadLength
      else .Ok (UdpHeader.headerValue sl.val)) := by
  unfold header
  by_cases h8 : sl.val.length < 8
  · have hlt : Slice.len sl < fictionet_proto_udp.udp.HEADER_LEN :=
      (UScalar.lt_equiv _ _).mpr (by rw [Slice.len_val, header_len_val]; exact h8)
    simp [hlt, h8]
  · have hn : ¬ Slice.len sl < fictionet_proto_udp.udp.HEADER_LEN := fun h' => h8 (by
      have := (UScalar.lt_equiv _ _).mp h'; rwa [Slice.len_val, header_len_val] at this)
    simp only [hn, ↓reduceIte, h8]
    -- The header read straight from the slice gives only what the parser
    -- reads (`header_read_sound`): with 8 octets, the header, its Length
    -- at least 8.
    obtain ⟨o, hread, hsound⟩ := UdpHeader.header_read_sound sl
    rw [show (HeaderLayout).read = fictionet_proto_udp.udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.read
      from rfl] at hread
    rw [hread, bind_ok]
    rcases o with _ | ⟨v, n⟩
    swap
    · have hv := hsound v n rfl
      unfold UdpHeader.headerReads at hv
      have hge : ¬ (6 ≤ sl.val.length ∧ beNat ((sl.val.drop 4).take 2) < 8) := by
        intro hc
        rw [ite_eq_left hc] at hv
        cases hv
      rw [ite_eq_right hge,
        ite_eq_left (show 8 ≤ sl.val.length by omega)] at hv
      have hr : ¬ beNat ((sl.val.drop 4).take 2) < 8 := fun hc => hge ⟨by omega, hc⟩
      simp only [Verdict.last.injEq] at hv
      simp [hr, hv.1]
    simp only
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, sl.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
      match hm : sl.val, h8 with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
      | [_, _, _], h => simp at h
      | [_, _, _, _], h => simp at h
      | [_, _, _, _, _], h => simp at h
      | [_, _, _, _, _, _], h => simp at h
      | [_, _, _, _, _, _, _], h => simp at h
    have idx : ∀ (i : Usize) (b : U8), sl.val[i.val]? = some b → Slice.index_usize sl i = ok b := by
      intro i b hb
      have hi : i.val < sl.val.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
      rw [slice_index sl i hi, List.getElem?_eq_getElem hi] at *
      cases hb; rfl
    simp only [idx 0#usize b0 (by simp [hl]), idx 1#usize b1 (by simp [hl]),
      idx 2#usize b2 (by simp [hl]), idx 3#usize b3 (by simp [hl]),
      idx 4#usize b4 (by simp [hl]), idx 5#usize b5 (by simp [hl]),
      idx 6#usize b6 (by simp [hl]), idx 7#usize b7 (by simp [hl]), bind_ok]
    obtain ⟨s, hs⟩ : ∃ s, (HeaderLayout).parser = ok s := UdpHeader.header_shape.new_total
    have hs' : fictionet_proto_udp.udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.parser = ok s := hs
    rw [hs', bind_ok]
    generalize harr : Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] = arr
    have harrv : arr.val = [b0, b1, b2, b3, b4, b5, b6, b7] := by rw [← harr]; rfl
    have hpn : fictionet_core.piece.Piece.new (Array.Insts.CoreConvertAsRefSlice U8 8#usize) arr =
        ok ⟨arr, 0#usize, 8#usize⟩ := by
      simp [fictionet_core.piece.Piece.new,
        Array.Insts.CoreConvertAsRefSlice.as_ref]
      apply UScalar.eq_of_val_eq
      simp [harrv]
    rw [hpn, bind_ok]
    have hR := UdpHeader.header_reads s hs
    have hfifo := piece_fifo (fun a : Array U8 8#usize => Array.to_slice a)
      (Array.Insts.CoreConvertAsRefSlice U8 8#usize) (fun _ => rfl)
    obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser HeaderLayout).pull_from hR.lawful
      .start _ _ _ hfifo (0#u64) ⟨arr, 0#usize, 8#usize⟩ ⟨by simp, by simp [Array.to_slice, harrv]⟩
    have hstep : fictionet_codec.layout.Record.Insts.Fictionet_coreSMU8.step
        fictionet_proto_udp.udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts
        (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
          (Array.Insts.CoreConvertAsRefSlice U8 8#usize)) s 0#u64 ⟨arr, 0#usize, 8#usize⟩ =
        ok (tick, s1, i1) := hpull
    rw [hstep, bind_ok]
    have hheld : pieceHeld (fun a : Array U8 8#usize => Array.to_slice a) ⟨arr, 0#usize, 8#usize⟩ =
        [b0, b1, b2, b3, b4, b5, b6, b7] := by
      simp [pieceHeld, List.slice, Array.to_slice, harrv]
    rw [hheld] at hfeed
    have hm := hR.meets [b0, b1, b2, b3, b4, b5, b6, b7]
    have hb : beNat ((sl.val.drop 4).take 2) = beNat [b4, b5] := by simp [hl]
    rw [hb]
    have hv : UdpHeader.headerValue sl.val = UdpHeader.headerValue [b0, b1, b2, b3, b4, b5, b6, b7] := by
      rw [← headerValue_take sl.val, hl]; rfl
    by_cases hr : beNat [b4, b5] < 8
    · simp only [UdpHeader.headerReads, List.length_cons, List.length_nil, List.drop,
        List.take, hr, and_true, show 6 ≤ 8 from by omega, ↓reduceIte] at hm
      obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
      have he : s1 = s1' := by
        have := hfeed.symm.trans hf'
        exact (Prod.mk.inj this).1
      subst he
      have hnext' : fictionet_codec.layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next
          fictionet_proto_udp.udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts s1 =
          ok (some (.Err .Length), s2) := hnext
      simp [hnext', hr]
    · simp only [UdpHeader.headerReads, List.length_cons, List.length_nil, List.drop,
        List.take, hr, and_false, ↓reduceIte, show 8 ≤ 8 from le_refl 8] at hm
      obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
      have he : s1 = s1' := by
        have := hfeed.symm.trans hf'
        exact (Prod.mk.inj this).1
      subst he
      have hnext' : fictionet_codec.layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next
          fictionet_proto_udp.udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts s1 =
          ok (some (.Ok (.Last (UdpHeader.headerValue [b0, b1, b2, b3, b4, b5, b6, b7]))), s2) := hnext
      simp [hnext', hr, hv]

#print axioms header_spec

end UdpReceive
