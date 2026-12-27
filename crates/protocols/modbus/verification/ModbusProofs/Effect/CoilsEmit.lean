import ModbusProofs.Effect.Header

/-! # Effect lemmas for Write Multiple Coils emission (`coil_mask`, `encode_write_coils`) -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusEffect

abbrev CoilsEmitter :=
  parse.Seq (parse.Seq (emit.PutArray 6#usize) emit.PutBytes) (emit.PutArray 1#usize)

def coilsEmitter : emit.Emit CoilsEmitter :=
  parse.Seq.Insts.Fictionet_codecEmitEmit
    (parse.Seq.Insts.Fictionet_codecEmitEmit
      (emit.PutArray.Insts.Fictionet_codecEmitEmit 6#usize)
      emit.PutBytes.Insts.Fictionet_codecEmitEmit)
    (emit.PutArray.Insts.Fictionet_codecEmitEmit 1#usize)

theorem coil_mask_effect (q : U16) :
    ∃ m, modbus.coil_mask q = ok m ∧
      m.val = 2 ^ (if q.val % 8 = 0 then 8 else q.val % 8) - 1 := by
  unfold modbus.coil_mask
  have hr : q.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr1, hr2⟩ := Library.ok_of_spec (U16.rem_spec q (y := 8#u16) (by decide))
  rw [hr1, bind_ok]
  have hrv : r.val = q.val % 8 := by simpa using hr2
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast UScalarTy.Usize r).val = q.val % 8 := by simp [hrv]
  rw [Pz.arr_index _ _ (by rw [hcv]; simpa using hr)]
  refine ⟨_, rfl, ?_⟩
  rw [hcv, coil_masks_val]
  generalize q.val % 8 = j at hr
  interval_cases j <;> rfl

/-- Postcondition of `modbus.encode_write_coils start quantity packed` when it
produces an emitter. -/
structure WriteCoilsEmitPost (start quantity : U16) (packed : Slice U8) (e : CoilsEmitter) : Prop where
  quantity_pos : 1 ≤ quantity.val
  quantity_le : quantity.val ≤ 1968
  span_ok : start.val + quantity.val ≤ 65536
  packed_len : packed.val.length = (quantity.val + 7) / 8
  writes : ∃ m : U8, m.val = 2 ^ (if quantity.val % 8 = 0 then 8 else quantity.val % 8) - 1 ∧
    Writes coilsEmitter e
      ([15#u8] ++ beBytes 2 start.val ++ beBytes 2 quantity.val ++
       [Wire.byte ((quantity.val + 7) / 8)] ++
       packed.val.take ((quantity.val + 7) / 8 - 1) ++
       [packed.val[(quantity.val + 7) / 8 - 1]! &&& m])

theorem encode_write_coils_effect (start quantity : U16) (packed : Slice U8) :
    ∃ out, modbus.encode_write_coils start quantity packed = ok out ∧ match out with
      | none => ¬ (1 ≤ quantity.val ∧ quantity.val ≤ 1968 ∧
          start.val + quantity.val ≤ 65536 ∧ packed.val.length = (quantity.val + 7) / 8)
      | some e => WriteCoilsEmitPost start quantity packed e := by
  unfold modbus.encode_write_coils
  by_cases h0 : quantity = 0#u16
  · refine ⟨none, by simp only [h0, ↓reduceIte], ?_⟩
    rintro ⟨h1, -, -, -⟩
    have : quantity.val = 0 := by rw [h0]; rfl
    omega
  have h0' : quantity.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
  simp only [h0, ↓reduceIte]
  by_cases hbig : quantity > 1968#u16
  · refine ⟨none, by simp only [hbig, ↓reduceIte], ?_⟩
    rintro ⟨-, h2, -, -⟩
    have : 1968 < quantity.val := by scalar_tac
    omega
  have hbig' : quantity.val ≤ 1968 := by scalar_tac
  simp only [hbig, ↓reduceIte, lift, bind_ok]
  obtain ⟨sum, hsum, hsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast UScalarTy.U32 start) (y := UScalar.cast UScalarTy.U32 quantity)
    (by scalar_tac))
  rw [hsum, bind_ok]
  have hsumv' : sum.val = start.val + quantity.val := by simpa using hsumv
  by_cases hover : sum > 65536#u32
  · refine ⟨none, by simp only [hover, ↓reduceIte], ?_⟩
    rintro ⟨-, -, h3, -⟩
    have : 65536 < sum.val := by scalar_tac
    omega
  have hover' : start.val + quantity.val ≤ 65536 := by scalar_tac
  simp only [hover, ↓reduceIte]
  obtain ⟨count, hcount, hcountv⟩ := Library.ok_of_spec (UScalar.div_ceil.spec
    (UScalar.cast UScalarTy.Usize quantity) 8#usize (by simp))
  rw [show core.num.Usize.div_ceil (UScalar.cast UScalarTy.Usize quantity) 8#usize = ok count
    from hcount, bind_ok]
  have hc : count.val = (quantity.val + 7) / 8 := by
    rw [hcountv, Nat.ceilDiv_eq_add_pred_div]
    simp
  by_cases hne : (Slice.len packed != count) = true
  · refine ⟨none, by simp only [hne, ↓reduceIte], ?_⟩
    rintro ⟨-, -, -, hl⟩
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (UScalar.eq_of_val_eq (by simpa [hc] using hl))
  have hl : packed.val.length = (quantity.val + 7) / 8 := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
    rw [← hc, ← hne]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hc1 : 1 ≤ count.val := by rw [hc]; omega
  obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := count) (y := 1#usize)
    (by scalar_tac))
  rw [hi5, bind_ok, byte_at_spec]
  have hi5v' : i5.val = count.val - 1 := by simpa using hi5v.1
  have hlast : i5.val < packed.val.length := by rw [hl, ← hc]; omega
  rw [List.getElem?_eq_getElem hlast, bind_ok]
  have hle : i5.val ≤ packed.length := by
    have : packed.length = packed.val.length := rfl
    omega
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    show i5 ≤ packed.length from hle, ↓reduceIte, bind_ok]
  obtain ⟨s1, s0, hs⟩ : ∃ s1 s0, (core.num.U16.to_be_bytes start).val = [s1, s0] := by
    rw [to_be_bytes_val]; exact ⟨_, _, rfl⟩
  obtain ⟨q1, q0, hq⟩ : ∃ q1 q0, (core.num.U16.to_be_bytes quantity).val = [q1, q0] := by
    rw [to_be_bytes_val]; exact ⟨_, _, rfl⟩
  simp only [Pz.arr_index _ _ (by decide : (0#usize).val < (2#usize).val),
    Pz.arr_index _ _ (by decide : (1#usize).val < (2#usize).val), hs, hq, bind_ok]
  obtain ⟨m, hm, hmv⟩ := coil_mask_effect quantity
  have e0 : [s1, s0][(0#usize).val]! = s1 := rfl
  have e1 : [s1, s0][(1#usize).val]! = s0 := rfl
  have e2 : [q1, q0][(0#usize).val]! = q1 := rfl
  have e3 : [q1, q0][(1#usize).val]! = q0 := rfl
  simp only [e0, e1, e2, e3]
  let full : Slice U8 := Slice.from (packed.val.slice 0 i5.val) (by scalar_tac)
  obtain ⟨pa, hpa, hw1⟩ := putArray_new_writes
    (Std.Array.make 6#usize [15#u8, s1, s0, q1, q0, UScalar.cast UScalarTy.U8 count])
    [15#u8, s1, s0, q1, q0, UScalar.cast UScalarTy.U8 count] rfl
  obtain ⟨pb, hpb, hw2⟩ := putBytes_new_writes full
  obtain ⟨seq1, hseq1, hw12⟩ := seq_new_writes _ _ hw1 hw2
  obtain ⟨pa1, hpa1, hw3⟩ := putArray_new_writes
    (Std.Array.make 1#usize [packed.val[i5.val] &&& m])
    [packed.val[i5.val] &&& m] rfl
  obtain ⟨seq2, hseq2, hw123⟩ := seq_new_writes _ _ hw12 hw3
  have hfull_eq : Slice.from (packed.val.slice 0 i5.val)
      (by have := packed.property; scalar_tac) = full := rfl
  simp only [hfull_eq, hpa, hpb, hseq1, hm, hpa1, hseq2, bind_ok]
  refine ⟨some seq2, rfl, {
    quantity_pos := by omega
    quantity_le := hbig'
    span_ok := hover'
    packed_len := hl
    writes := ⟨m, hmv, ?_⟩
  }⟩
  have hfull_val : full.val = packed.val.take ((quantity.val + 7) / 8 - 1) := by
    simp [full, List.slice, hi5v', hc]
  have hc8 : UScalar.cast UScalarTy.U8 count = Wire.byte ((quantity.val + 7) / 8) := by
    apply UScalar.eq_of_val_eq
    rw [byte_val]
    simp [hc]
  have hsb : [s1, s0] = beBytes 2 start.val := by rw [← hs, to_be_bytes_val]
  have hqb : [q1, q0] = beBytes 2 quantity.val := by rw [← hq, to_be_bytes_val]
  have hget : packed.val[i5.val] = packed.val[(quantity.val + 7) / 8 - 1]! := by
    have idx_eq : i5.val = (quantity.val + 7) / 8 - 1 := by omega
    have hlt : (quantity.val + 7) / 8 - 1 < packed.val.length := by omega
    simp only [idx_eq, getElem!_pos packed.val ((quantity.val + 7) / 8 - 1) hlt]
  unfold coilsEmitter
  convert hw123 using 1
  rw [hfull_val, hc8, ← hsb, ← hqb, hget]
  simp

end ModbusEffect
