import ModbusProofs.Effect.Header

/-! # Effect lemma for `modbus.encode_adu` -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusEffect

abbrev AduEmitter := parse.Seq (emit.PutArray 7#usize) emit.PutBytes

def aduEmitter : emit.Emit AduEmitter := parse.Seq.Insts.Fictionet_codecEmitEmit
  (emit.PutArray.Insts.Fictionet_codecEmitEmit 7#usize) emit.PutBytes.Insts.Fictionet_codecEmitEmit

theorem encode_adu_effect (t p : U16) (u : U8) (sl : Slice U8) :
    ∃ out, modbus.encode_adu t p u sl = ok out ∧ match out with
      | none => sl.val.length = 0 ∨ 253 < sl.val.length
      | some e => 1 ≤ sl.val.length ∧ sl.val.length ≤ 253 ∧
          Writes aduEmitter e
            (beBytes 2 t.val ++ beBytes 2 p.val ++ beBytes 2 (sl.val.length + 1) ++ (u :: sl.val)) := by
  unfold modbus.encode_adu
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases hz : sl.val.length = 0
  · exact ⟨none, by simp only [hz, decide_true, ↓reduceIte], Or.inl hz⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : 253 < sl.val.length
    · have hbig : Slice.len sl > modbus.MAX_PDU := by rw [max_pdu_eq]; exact hb
      simp only [hbig, ↓reduceIte]
      exact ⟨none, rfl, Or.inr hb⟩
    · have hsmall : ¬ Slice.len sl > modbus.MAX_PDU := by rw [max_pdu_eq]; exact hb
      simp only [hsmall, ↓reduceIte]
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.add_spec (x := Slice.len sl)
        (y := 1#usize) (by scalar_tac))
      have hnv' : n.val = sl.val.length + 1 := by simpa using hnv
      have hl : (UScalar.cast .U16 n).val = sl.val.length + 1 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hnv']
        simp only [UScalarTy.numBits]
        omega
      simp only [hn, bind_ok, lift]
      obtain ⟨h, hpost⟩ := header_new_effect t p (UScalar.cast .U16 n) u
      rw [hpost.run, bind_ok, modbus.Header.pz_write_eq, bind_ok]
      have ha : (modbus.Header.toBytes h).val =
          beBytes 2 t.val ++ (beBytes 2 p.val ++ (beBytes 2 (sl.val.length + 1) ++ [u])) := by
        rw [modbus.Header.toBytes_val, hpost.bytes, hl]
      obtain ⟨pa, hpa, hwpa⟩ := putArray_new_writes (modbus.Header.toBytes h) _ ha
      obtain ⟨pb, hpb, hwpb⟩ := putBytes_new_writes sl
      obtain ⟨e, he, hwe⟩ := seq_new_writes _ _ hwpa hwpb
      simp only [hpa, hpb, he, bind_ok]
      refine ⟨some e, rfl, ?_⟩
      exact ⟨by omega, by omega,
        by simpa only [aduEmitter, List.append_assoc, List.singleton_append] using hwe⟩

end ModbusEffect
