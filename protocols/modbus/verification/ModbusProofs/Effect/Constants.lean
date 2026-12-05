import FictionetProtoModbusPz
import PzBe
import CodecMeaning.Uint
import CodecMeaning.Emit
import CodecMeaning.Seq
import CodecMeaning.Pull

/-! # Modbus constants and codec emitter effects

Effect lemmas for the crate's size constants, coil mask table, and the
`fictionet-codec` emitters used across Modbus encoders. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusEffect

/-- A byte span whose start and end indices match the given bounds. -/
structure SpanIs (s : parse.Span) (start finish : Nat) : Prop where
  start_eq : s.start.val = start
  end_eq : s.end.val = finish

theorem max_pdu_eq : modbus.MAX_PDU = 253#usize := by
  simp [modbus.MAX_PDU]

theorem max_pdu_sub_one : modbus.MAX_PDU - 1#usize = ok 252#usize := by
  obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
  have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
  simpa only [modbus.MAX_PDU, he] using hn

theorem header_len_eq : modbus.HEADER_LEN = 7#usize := by
  simp [modbus.HEADER_LEN]

theorem file_read_sub_len_eq : modbus.FILE_READ_SUB_LEN = 7#usize := by
  simp [modbus.FILE_READ_SUB_LEN]

theorem coil_masks_val :
    modbus.COIL_MASKS.val = [255#u8, 1#u8, 3#u8, 7#u8, 15#u8, 31#u8, 63#u8, 127#u8] := by
  simp [modbus.COIL_MASKS, Std.Array.make]

/-- `PutArray::new(a)` returns an emitter that writes `a.val`. -/
theorem putArray_new_writes {N : Usize} (a : Std.Array U8 N) (W : Bytes) (h : a.val = W) :
    ∃ pa, emit.PutArray.new a = ok pa ∧
      Writes (emit.PutArray.Insts.Fictionet_codecEmitEmit N) pa W := by
  refine ⟨_, rfl, ?_⟩
  exact h ▸ putArray_writes a _ rfl

/-- `PutArray::new(a)` wrapped in `some` writes `W`. -/
theorem putArray_some_writes {N : Usize} (a : Std.Array U8 N) (W : Bytes) (h : a.val = W) :
    ∃ e, (do let pa ← emit.PutArray.new a; ok (some pa)) = ok (some e) ∧
      Writes (emit.PutArray.Insts.Fictionet_codecEmitEmit N) e W := by
  obtain ⟨pa, hpa, hw⟩ := putArray_new_writes a W h
  exact ⟨pa, by rw [hpa, bind_ok], hw⟩

/-- `PutBytes::new(sl)` returns an emitter that writes `sl.val`. -/
theorem putBytes_new_writes (sl : Slice U8) :
    ∃ pb, emit.PutBytes.new sl = ok pb ∧
      Writes emit.PutBytes.Insts.Fictionet_codecEmitEmit pb sl.val := by
  exact ⟨_, putBytes_new sl, putBytes_writes sl _ (putBytes_new sl)⟩

/-- `Seq::new(a, b)` returns an emitter that writes `W1 ++ W2`. -/
theorem seq_new_writes {A B : Type} (IA : emit.Emit A) (IB : emit.Emit B)
    {a : A} {b : B} {W1 W2 : Bytes}
    (h1 : Writes IA a W1) (h2 : Writes IB b W2) :
    ∃ s, parse.Seq.new a b = ok s ∧
      Writes (parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) s (W1 ++ W2) := by
  exact ⟨_, seq_new a b, seq_writes IA IB h1 h2 _ (seq_new a b)⟩

theorem u16_get_eq (x : fictionet_pz.byteorder.U16) :
    fictionet_pz.byteorder.U16.get x = ok (core.num.U16.from_be_bytes x) :=
  Pz.u16_get x

end ModbusEffect
