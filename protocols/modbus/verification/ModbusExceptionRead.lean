import CodecMeaning.RecordRead
import ModbusException
import CodecMeaning.Fields

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning Library

namespace ModbusExceptionRead

local notation "EF" => modbus.ExceptionPdu.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "EL" => modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw
local notation "EW" => modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple
local notation "UP" => parse.Uint.Insts.Fictionet_codecParseParseTUintError
  1#usize parse.Be.Insts.Fictionet_codecParseEndian U8.Insts.Fictionet_codecParseNumber
local notation "UB" => parse.Uint.Insts.Fictionet_codecParseBytewise
  1#usize parse.Be.Insts.Fictionet_codecParseEndian U8.Insts.Fictionet_codecParseNumber
local notation "P1" => Pair.Insts.Fictionet_codecLayoutParts UP UB
  Tuple.Insts.Fictionet_codecLayoutParts
local notation "P2" => Pair.Insts.Fictionet_codecLayoutParts UP UB P1

local notation "ExceptionEmpty" =>
  modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.EMPTY

/-! `layout_record` proves from `layout!`'s field list (`protocols/modbus/src/modbus.rs`)
what the parser, `Layout::read` and the emitter do; `reads_spec` joins that to the
byte-level `reads`, and the theorems below about the layout's size, shifts, view
and parts build on it. -/

layout_record exceptionPdu : modbus.ExceptionPdu {
  function: u8 where { 128 ≤ «function».val, else .Tag },
  code: u8,
}

theorem empty_spec : (EL).EMPTY = ok ⟨0#u8, 0#u8⟩ := by
  simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.EMPTY,
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.EMPTY]

theorem nothing_spec : (EF).NOTHING = ok (nothing : Seen) := rfl

theorem name_spec : (EW).NAME = ok (toStr "ExceptionPdu") := by
  simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.NAME]

theorem names_spec : (EW).NAMES = ok
    (Array.to_slice (Array.make 2#usize [toStr "function", toStr "code"])) := by
  simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.NAMES]

theorem opens_spec : (EW).OPENS = ok 0#u64 := by
  simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.OPENS,
    lift, zero_shl_u32]

theorem value_spec (s : Seen) : (EF).value s = ok (value s) := rfl

theorem done_spec : (EF).DONE = ok 2#usize := by
  simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE,
    lift, ModbusHeader.place0, ModbusHeader.place1]
  rfl

theorem covered_spec : (EF).COVERED = ok 0#u64 := by
  simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED,
    lift, zero_shl_u32]

theorem parts_spec : (EF).parts = ok
    ((ModbusHeader.byteStart, (ModbusHeader.byteStart, ())) : Parts) := by
  simp only [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    u8_parser, bind_ok]
  rfl

theorem parts_reset_spec (pt : Parts) :
    modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset pt =
      ok ((ModbusHeader.byteStart, (ModbusHeader.byteStart, ())) : Parts) := by
  rcases pt with ⟨p, q, u⟩
  unfold modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset
  simp [pair_parts_reset, tuple_parts_reset, uint_reset, uint_new,
    ModbusHeader.byteStart]

theorem parts_past (pt : Parts) : PartsPast (EF).PartsInst pt 2 := by
  have h : PartsPast P2 pt 2 := pair_parts_past UP UB P1 pt 1
    (pair_parts_past UP UB Tuple.Insts.Fictionet_codecLayoutParts pt.2 0
      tuple_parts_past)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    change (P2).full_at pt a = ok false
    exact h.full a ha
  · intro a x ha
    change (do let p ← (P2).byte_at pt a x; ok p) = ok pt
    rw [h.byte a x ha]
    simp only [bind_ok]
  · intro a bytes used limit ha
    change (do let (n, p) ← (P2).run_at pt a bytes used limit; ok (n, p)) =
      ok (0#usize, pt)
    rw [h.run a bytes used limit ha]
    simp only [bind_ok]
    cases pt
    rfl

theorem size_delegates (v : modbus.ExceptionPdu) :
    (EL).size v = layout.record_size EW v := rfl

theorem values_size (v : modbus.ExceptionPdu) :
    (EW).WiresInst.size (v.function, v.code, ()) = ok 2#usize := by
  have hadd10 : core.num.Usize.saturating_add 1#usize 0#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sat_add_val]
    scalar_tac
  have hadd11 : core.num.Usize.saturating_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_sat_add_val]
    scalar_tac
  have hs1 := wires_pair_size
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    Tuple.Insts.Fictionet_codecLayoutWiresTuple
    v.code () 1#usize 0#usize (u8_size v.code).1 wires_unit_size
  have hs2 := wires_pair_size
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    (Pair.Insts.Fictionet_codecLayoutWiresPair
      U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
      Tuple.Insts.Fictionet_codecLayoutWiresTuple)
    v.function (v.code, ()) 1#usize 1#usize (u8_size v.function).1
    (by simpa only [hadd10] using hs1)
  simpa only [hadd11] using hs2

theorem size_spec (v : modbus.ExceptionPdu) : (EL).size v = ok 2#usize := by
  rw [size_delegates]
  exact record_size_of EW v (v.function, v.code, ()) 2#usize
    (ModbusException.values_spec v) (values_size v)

theorem shifted_delegates (v : modbus.ExceptionPdu) (n : Usize) :
    (EL).shifted v n = layout.record_shifted EW v n := rfl

theorem shifted_spec (v : modbus.ExceptionPdu) (n : Usize) :
    (EL).shifted v n = ok (.Ok v) := by
  have hs1 := wires_pair_shifted
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    Tuple.Insts.Fictionet_codecLayoutWiresTuple
    v.code () n (u8_shifted v.code n) (wires_unit_shifted n)
  have hs2 := wires_pair_shifted
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    (Pair.Insts.Fictionet_codecLayoutWiresPair
      U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
      Tuple.Insts.Fictionet_codecLayoutWiresTuple)
    v.function (v.code, ()) n (u8_shifted v.function n) hs1
  rw [shifted_delegates]
  exact record_shifted_of EW v (v.function, v.code, ()) n
    (ModbusException.values_spec v) hs2
    (ModbusException.from_values_spec v.function v.code)

theorem show_delegates {V : Type} (vv : view.View V) (v : modbus.ExceptionPdu)
    (nm : view.Name) (pos : Usize) (bytes : Slice U8) (output : V) :
    (EL).«show» vv v nm pos bytes output =
      layout.record_show EW vv v nm pos bytes output := rfl

theorem show_total {V : Type} (vv : view.View V) (htotal : ViewTotal vv)
    (v : modbus.ExceptionPdu) (nm : view.Name) (pos : Usize)
    (bytes : Slice U8) (output : V) :
    ∃ shown, (EL).«show» vv v nm pos bytes output = ok shown := by
  have htailSizes := wires_pair
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    Tuple.Insts.Fictionet_codecLayoutWiresTuple
    v.code () 1#usize [] (u8_size v.code).1 wires_unit
  have htail : ∀ fields pos bytes output, ∃ shown,
      (Pair.Insts.Fictionet_codecLayoutWiresPair
        U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
        Tuple.Insts.Fictionet_codecLayoutWiresTuple).«show» vv
        (v.code, ()) fields pos bytes output = ok shown := by
    intro fields pos bytes output
    exact wires_pair_show_total _ _ vv htotal v.code ()
      ⟨1#usize, (u8_size v.code).1⟩
      (fun c => let ⟨n, hn, _⟩ := wires_unit.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => u8_show_total vv htotal v.code nm pos bytes output)
      (fun fields pos bytes output =>
        ⟨output, wires_unit_show_total vv fields pos bytes output⟩)
      fields pos bytes output
  have hshow : ∀ opened, ∃ shown,
      (EW).WiresInst.«show» vv (v.function, v.code, ())
        { names := Array.to_slice (Array.make 2#usize [toStr "function", toStr "code"]),
          nth := 0#usize, opens := 0#u64, covered := 0#u64 } pos bytes opened = ok shown := by
    intro opened
    exact wires_pair_show_total _ _ vv htotal v.function (v.code, ())
      ⟨1#usize, (u8_size v.function).1⟩
      (fun c => let ⟨n, hn, _⟩ := htailSizes.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => u8_show_total vv htotal v.function nm pos bytes output)
      htail _ _ _ opened
  rw [show_delegates]
  exact record_show_total EW vv htotal v nm pos bytes output
    (v.function, v.code, ()) 2#usize
    (Array.to_slice (Array.make 2#usize [toStr "function", toStr "code"]))
    0#u64 0#u64 (ModbusException.values_spec v)
    (values_size v)
    names_spec opens_spec covered_spec hshow

/-- Includes incomplete input and rejection of a response function with
its exception bit clear. The parser stops after its two-byte PDU. -/
def reads : Bytes → Verdict modbus.ExceptionPdu error.Flaw
  | [] => .short .nothing
  | f :: rest =>
    if f.val < 128 then .refuse .Tag 1
    else match rest with
    | [] => .short (.refuse .Cut)
    | c :: _ => .last ⟨f, c⟩ 2

theorem reads_spec (l : Bytes) : recordReads value Refusals.flaw fields nothing l = reads l := by
  have hmax : 2 ≤ Usize.max := by scalar_tac
  have hmax1 : 1 ≤ Usize.max := by omega
  cases l with
  | nil => simp [reads, recordReads, fields, readFields_plain, field.function,
      CodecMeaning.Parts.u8Field, uintReads, capped, endWith]
  | cons f rest =>
    have hfv : f.val ≤ 255 := by have := f.hmax; scalar_tac
    have hbyte : beNat [f] = f.val := by simp [beNat]
    have hf : uintOf .U8 f.val = f := by
      apply UScalar.eq_of_val_eq
      simp [uintOf_val, Nat.mod_eq_of_lt (val_lt f)]
    by_cases h : f.val < 128
    · simp [reads, h, recordReads, fields, readFields_plain, field.function,
        CodecMeaning.Parts.u8Field, uintReads, capped, hbyte, hf, hfv,
        show ¬128 ≤ f.val by omega, hmax1]
    · cases rest with
      | nil =>
        simp [reads, h, recordReads, fields, readFields_plain, field.function, field.code,
          CodecMeaning.Parts.u8Field, uintReads, capped, after, hbyte, hf, hfv,
          show 128 ≤ f.val by omega, endWith, show Usize.max ≠ 0 by omega]
      | cons c rest =>
        have hc : uintOf .U8 c.val = c := by
          apply UScalar.eq_of_val_eq
          simp [uintOf_val, Nat.mod_eq_of_lt (val_lt c)]
        have hcv : c.val ≤ 255 := by have := c.hmax; scalar_tac
        simp [reads, h, recordReads, fields, readFields_plain, readFields_nil, field.function,
          field.code, CodecMeaning.Parts.u8Field, uintReads, capped, after, value, hf, hc, hfv,
          hcv, show 128 ≤ f.val by omega, hmax, beNat]

theorem parser_spec : ∃ s, (EL).parser = ok s := exceptionPdu_shape.new_total

theorem parser_reads (s : layout.Record modbus.ExceptionPdu error.Flaw Seen Parts)
    (hs : (EL).parser = ok s) : (layoutParser EL).ReadsFrom s reads := by
  have h := exceptionPdu_reads s hs
  rw [show exceptionPduReads = reads from funext reads_spec] at h
  exact h

theorem exception_pdu_read_sound : ReadSound (EL).read (reads) := by
  have h := exceptionPdu_read_sound
  rw [show exceptionPduReads = reads from funext reads_spec] at h
  exact h

#print axioms exception_pdu_read_sound
#print axioms parser_reads
#print axioms exceptionPdu_shape
#print axioms nothing_spec
#print axioms opens_spec
#print axioms parts_past
#print axioms size_spec
#print axioms shifted_spec
#print axioms show_total

end ModbusExceptionRead
