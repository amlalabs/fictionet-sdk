import ModbusHeader
import ModbusProtoSpec
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFrame

local notation "HF" => modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "HL" => modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw

/-- Projection only: fields become numbers and spans select their bytes. -/
def view (bs : Bytes) : modbus.Frame → Modbus.Frame
  | .NeedMore => .needMore
  | .LengthTooSmall n => .error (.lengthTooSmall n.val)
  | .LengthTooLarge n => .error (.lengthTooLarge n.val)
  | .Adu h p e => .adu ⟨h.transaction.val, h.protocol.val, h.unit,
      (bs.drop p.start.val).take (p.end.val - p.start.val)⟩ (bs.drop e.val)

theorem frame_clone (f : modbus.Frame) : modbus.Frame.Insts.CoreCloneClone.clone f = ok f := rfl

theorem frame_header_spec (h : modbus.Header) (available : Usize) :
    ∃ r, modbus.frame_header h available = ok r ∧
      r = if h.length.val < 2 then .LengthTooSmall h.length
        else if 254 < h.length.val then .LengthTooLarge h.length
        else if available.val < 6 + h.length.val then .NeedMore
        else .Adu h ⟨7#usize, UScalar.ofNatCore (6 + h.length.val) (by
          have := h.length.hmax
          scalar_tac)⟩ (UScalar.ofNatCore (6 + h.length.val) (by
          have := h.length.hmax
          scalar_tac)) := by
  unfold modbus.frame_header
  by_cases hs : h.length.val < 2
  · have hh : h.length < 2#u16 := hs
    simp only [hh, hs, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · have hh : ¬h.length < 2#u16 := hs
    simp only [hh, hs, ↓reduceIte]
    by_cases hb : 254 < h.length.val
    · have hh : h.length > 254#u16 := hb
      simp only [hh, hb, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · have hh : ¬h.length > 254#u16 := hb
      simp only [hh, hb, ↓reduceIte]
      have hc : (UScalar.cast .Usize h.length).val = h.length.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := h.length.hmax
        scalar_tac
      have hmax : 6 + h.length.val ≤ Usize.max := by scalar_tac
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.add_spec (x := 6#usize)
        (y := UScalar.cast .Usize h.length) (by rw [hc]; exact hmax))
      simp only [lift, bind_ok, hn]
      have hnv' : n.val = 6 + h.length.val := by simpa [hc] using hnv
      have he : n = UScalar.ofNatCore (6 + h.length.val) (by
          have := h.length.hmax
          scalar_tac) := UScalar.eq_of_val_eq (by simpa using hnv')
      rw [he]
      simp only [UScalar.ofNatCore_val_eq, UScalar.lt_equiv]
      split <;> exact ⟨_, rfl, by simp [modbus.HEADER_LEN]⟩

theorem header_start : ∃ s, (HL).parser = ok s := by
  refine ⟨⟨0#usize, 0#usize, 0#usize, 0#usize, ModbusHeader.nothing,
    (ModbusHeader.wordStart, ModbusHeader.wordStart, ModbusHeader.wordStart,
      ModbusHeader.byteStart, ()), none⟩, ?_⟩
  show layout.Record.new HF = _
  unfold layout.Record.new
  rw [ModbusHeader.header_parts, bind_ok]
  erw [ModbusHeader.header_shape.nothing]
  simp only [bind_ok]

/-- The public reader returns, and its complete-header branch is the
translated helper applied to the exact fields the header parser read. -/
theorem frame_reads (sl : Slice U8) :
    modbus.frame sl = if sl.val.length < 7 then ok .NeedMore
      else modbus.frame_header (ModbusHeader.headerValue sl.val) (Slice.len sl) := by
  unfold modbus.frame
  have hlen : modbus.HEADER_LEN = 7#usize := by simp [modbus.HEADER_LEN]
  by_cases h7 : sl.val.length < 7
  · have hlt : Slice.len sl < modbus.HEADER_LEN := by
      rw [hlen]; exact h7
    simp [hlt, h7]
  · have hn : ¬Slice.len sl < modbus.HEADER_LEN := by
      rw [hlen]; exact h7
    simp only [hn, h7, ↓reduceIte]
    obtain ⟨s, hs⟩ := header_start
    have hs' : modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.parser = ok s := hs
    rw [hs', bind_ok]
    have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
        ok ⟨sl, 0#usize, Slice.len sl⟩ := by
      simp [fictionet_core.piece.Piece.new, parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref]
    rw [hp, bind_ok]
    have hr := ModbusHeader.header_reads s hs
    have hfifo := piece_fifo (fun s : Slice U8 => s)
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun _ => rfl)
    obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser HL).pull_from hr.lawful
      .start _ _ _ hfifo (0#u64) ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
    have hstep : layout.Record.Insts.Fictionet_coreSMU8.step HF
        (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
          parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64
          ⟨sl, 0#usize, Slice.len sl⟩ = ok (tick, s1, i1) := hpull
    rw [hstep, bind_ok]
    have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
      simp [pieceHeld, List.slice]
    rw [hheld] at hfeed
    have hm := hr.meets sl.val
    simp only [ModbusHeader.headerReads, show 7 ≤ sl.val.length by omega, ↓reduceIte] at hm
    obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
    have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
    subst he
    have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next HF s1 =
        ok (some (.Ok (.Last (ModbusHeader.headerValue sl.val))), s2) := hnext
    simp [hnext']

/-- Every byte string representable as a Rust slice has exactly the
specification's framing result, including all malformed and partial input. -/
theorem frame_spec (sl : Slice U8) :
    ∃ r, modbus.frame sl = ok r ∧ view sl.val r = Modbus.decodeFrame sl.val := by
  rw [frame_reads]
  by_cases h7 : sl.val.length < 7
  · simp only [h7, ↓reduceIte]
    refine ⟨.NeedMore, rfl, ?_⟩
    match sl.val, h7 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
    | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ => rfl
  · simp only [h7, ↓reduceIte]
    obtain ⟨r, hr, hv⟩ := frame_header_spec (ModbusHeader.headerValue sl.val) (Slice.len sl)
    refine ⟨r, hr, ?_⟩
    rw [hv]
    obtain ⟨t1, t0, p1, p0, l1, l0, u, tail, he⟩ :
        ∃ t1 t0 p1 p0 l1 l0 u tail, sl.val = t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail := by
      match hh : sl.val, h7 with
      | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
      | [_, _, _, _, _], h | [_, _, _, _, _, _], h => simp at h
    have hl : (ModbusHeader.headerValue sl.val).length.val = Modbus.be16 l1 l0 := by
      simp only [ModbusHeader.headerValue, ModbusHeader.field16_val, he, List.drop, List.take]
    have ht : (ModbusHeader.headerValue sl.val).transaction.val = Modbus.be16 t1 t0 := by
      simp only [ModbusHeader.headerValue, ModbusHeader.field16_val, he, List.drop, List.take]
    have hp : (ModbusHeader.headerValue sl.val).protocol.val = Modbus.be16 p1 p0 := by
      simp only [ModbusHeader.headerValue, ModbusHeader.field16_val, he, List.drop, List.take]
    have hu : (ModbusHeader.headerValue sl.val).unit = u := by
      apply UScalar.eq_of_val_eq
      simp [ModbusHeader.headerValue, he, beNat, uintOf_val, Nat.mod_eq_of_lt (val_lt u)]
    simp only [hl]
    by_cases hs : Modbus.be16 l1 l0 < 2
    · simp only [hs, ↓reduceIte, view, hl]
      simp [Modbus.decodeFrame, he, hs]
    · by_cases hb : 254 < Modbus.be16 l1 l0
      · simp only [hs, hb, ↓reduceIte, view, hl]
        simp [Modbus.decodeFrame, he, hs, hb, Modbus.maxPduLength]
      · have hsize : (Slice.len sl).val = tail.length + 7 := by simp [he]
        by_cases hm : tail.length < Modbus.be16 l1 l0 - 1
        · have hm' : (Slice.len sl).val < 6 + Modbus.be16 l1 l0 := by omega
          simp only [hs, hb, hm', ↓reduceIte, view]
          simp [Modbus.decodeFrame, he, Modbus.maxPduLength, hs, hb, hm]
        · have hm' : ¬(Slice.len sl).val < 6 + Modbus.be16 l1 l0 := by omega
          simp only [hs, hb, hm', ↓reduceIte, view, ht, hp, hu, UScalar.ofNatCore_val_eq]
          simp [Modbus.decodeFrame, he, Modbus.maxPduLength, hs, hb, hm,
            show 6 + Modbus.be16 l1 l0 - 7 = Modbus.be16 l1 l0 - 1 by omega]
          obtain ⟨n, hn⟩ : ∃ n, Modbus.be16 l1 l0 = n + 1 := ⟨Modbus.be16 l1 l0 - 1, by omega⟩
          simp [hn]

#print axioms frame_header_spec
#print axioms frame_reads
#print axioms frame_spec

end ModbusFrame
