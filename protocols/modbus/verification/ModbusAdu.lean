import ModbusFrame

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusAdu

local notation "HL" => modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw

abbrev HeaderEmitter := parse.Seq (emit.PutUint parse.Be 2#usize)
  (parse.Seq (emit.PutUint parse.Be 2#usize)
    (parse.Seq (emit.PutUint parse.Be 2#usize) (emit.PutUint parse.Be 1#usize)))
abbrev AduEmitter := parse.Seq HeaderEmitter emit.PutBytes

def emitter : emit.Emit AduEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit
  (HL).emitEmitInst emit.PutBytes.Insts.Fictionet_codecEmitEmit

/-- Fields and bytes, with no encoding decisions in the projection. -/
def adu (t p : U16) (u : U8) (bytes : Bytes) : Modbus.Adu := ⟨t.val, p.val, u, bytes⟩

/-- The translated constructor returns on every input. It refuses exactly
unrepresentable ADUs; otherwise its emitter writes their specification bytes,
across any sequence of output rooms. -/
theorem encode_adu_refines (t p : U16) (u : U8) (sl : Slice U8) :
    ∃ out, modbus.encode_adu t p u sl = ok out ∧ match out with
      | none => ¬(adu t p u sl.val).WellFormed
      | some e => (adu t p u sl.val).WellFormed ∧
          Writes emitter e (Modbus.encodeAdu (adu t p u sl.val)) := by
  unfold modbus.encode_adu
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases hz : sl.val.length = 0
  · simp only [hz, decide_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    simp [adu, Modbus.Adu.WellFormed, hz]
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmax : modbus.MAX_PDU = 253#usize := by simp [modbus.MAX_PDU]
    by_cases hb : 253 < sl.val.length
    · have hbig : Slice.len sl > modbus.MAX_PDU := by rw [hmax]; exact hb
      simp only [hbig, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [adu, Modbus.Adu.WellFormed, Modbus.maxPduLength]
      omega
    · have hsmall : ¬Slice.len sl > modbus.MAX_PDU := by rw [hmax]; exact hb
      simp only [hsmall, ↓reduceIte]
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.add_spec (x := Slice.len sl)
        (y := 1#usize) (by scalar_tac))
      have hnv' : n.val = sl.val.length + 1 := by simpa using hnv
      have hl : (UScalar.cast .U16 n).val = sl.val.length + 1 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hnv']
        simp only [UScalarTy.numBits]
        omega
      simp only [hn, bind_ok, lift]
      let h : modbus.Header := ⟨t, p, UScalar.cast .U16 n, u⟩
      obtain ⟨head, hhead, hwrite⟩ := ModbusHeader.header_emitter h sl
      have hhead' : modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.emitter h sl =
          ok (.Ok head) := hhead
      rw [hhead', bind_ok]
      obtain ⟨pb, hpb⟩ : ∃ pb, emit.PutBytes.new sl = ok pb := ⟨⟨sl⟩, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, parse.Seq.new head pb = ok e := ⟨⟨head, pb, false, false, false⟩, rfl⟩
      simp only [hpb, bind_ok, he]
      refine ⟨some e, rfl, ?_, ?_⟩
      · simp only [adu, Modbus.Adu.WellFormed, Modbus.maxPduLength]
        have ht := t.hmax
        have hp := p.hmax
        scalar_tac
      · have hw := seq_writes _ _ hwrite (putBytes_writes sl pb hpb) e he
        have hu : beBytes 1 u.val = [u] := by simp [beBytes, byte_val_self]
        simpa only [emitter, adu, Modbus.encodeAdu, h, hl, hu, List.append_assoc,
          List.singleton_append] using hw

theorem encodeAduSound (t p : U16) (u : U8) (sl : Slice U8) (e : AduEmitter)
    (he : modbus.encode_adu t p u sl = ok (some e)) :
    ∃ wire, Writes emitter e wire ∧ Modbus.EncodesAdu (adu t p u sl.val) wire := by
  obtain ⟨out, ho, hr⟩ := encode_adu_refines t p u sl
  rw [he] at ho
  have hout : some e = out := by simpa only [ok.injEq] using ho
  subst out
  exact ⟨_, hr.2, hr.1, rfl⟩

theorem encodeAduComplete_inputs (t p : U16) (u : U8) (sl : Slice U8)
    (h : (adu t p u sl.val).WellFormed) :
    ∃ e, modbus.encode_adu t p u sl = ok (some e) := by
  obtain ⟨out, ho, hr⟩ := encode_adu_refines t p u sl
  cases out with
  | none => exact False.elim (hr h)
  | some e => exact ⟨e, ho⟩

/-- Every well-formed ADU in the specification has representable inputs
and gets an emitter for exactly its bytes. No spec-valid value is omitted. -/
theorem encodeAduComplete (a : Modbus.Adu) (ha : a.WellFormed) :
    ∃ (t p : U16) (sl : Slice U8) (e : AduEmitter),
      adu t p a.unitId sl.val = a ∧ modbus.encode_adu t p a.unitId sl = ok (some e) ∧
      Writes emitter e (Modbus.encodeAdu a) := by
  obtain ⟨ht, hp, hmin, hmax⟩ := ha
  let t := uintOf .U16 a.transactionId
  let p := uintOf .U16 a.protocolId
  have htv : t.val = a.transactionId := by
    change (uintOf .U16 a.transactionId).val = a.transactionId
    rw [uintOf_val]
    exact Nat.mod_eq_of_lt ht
  have hpv : p.val = a.protocolId := by
    change (uintOf .U16 a.protocolId).val = a.protocolId
    rw [uintOf_val]
    exact Nat.mod_eq_of_lt hp
  have hsize : a.pdu.length ≤ Usize.max := by
    simp only [Modbus.maxPduLength] at hmax
    scalar_tac
  let sl := Slice.from a.pdu hsize
  have hv : adu t p a.unitId sl.val = a := by
    cases a
    simp only [adu, sl, Slice.from_val, htv, hpv]
  have hvalid : (adu t p a.unitId sl.val).WellFormed := by
    rw [hv]
    exact ⟨ht, hp, hmin, hmax⟩
  obtain ⟨e, he⟩ := encodeAduComplete_inputs t p a.unitId sl hvalid
  obtain ⟨wire, hw, _, hb⟩ := encodeAduSound t p a.unitId sl e he
  refine ⟨t, p, sl, e, hv, he, ?_⟩
  rwa [hb, hv] at hw

theorem encodeAdu_wire (t p : U16) (u : U8) (sl : Slice U8) (e : AduEmitter)
    (he : modbus.encode_adu t p u sl = ok (some e)) (rest : Bytes) :
    ∃ wire, Writes emitter e wire ∧
      Modbus.decodeFrame (wire ++ rest) = .adu (adu t p u sl.val) rest := by
  obtain ⟨wire, hw, ha, hb⟩ := encodeAduSound t p u sl e he
  exact ⟨wire, hw, hb ▸ Modbus.Interface.decodeFrame_encodeAdu _ rest ha⟩

#print axioms encode_adu_refines
#print axioms encodeAduSound
#print axioms encodeAduComplete
#print axioms encodeAdu_wire

end ModbusAdu
