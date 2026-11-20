import CodecMeaning.RecordRead
import ModbusRead
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusMaskWrite

local notation "MF" => modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "ML" => modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw
local notation "MW" => modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple
local notation "W16" => layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
  parse.Be.Insts.Fictionet_codecParseEndian
local notation "W1" => Pair.Insts.Fictionet_codecLayoutWiresPair W16 Tuple.Insts.Fictionet_codecLayoutWiresTuple
local notation "W2" => Pair.Insts.Fictionet_codecLayoutWiresPair W16 W1
local notation "W3" => Pair.Insts.Fictionet_codecLayoutWiresPair W16 W2
local notation "UP" => parse.Uint.Insts.Fictionet_codecParseParseTUintError
  2#usize parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber
local notation "UB" => parse.Uint.Insts.Fictionet_codecParseBytewise
  2#usize parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber
local notation "P1" => Pair.Insts.Fictionet_codecLayoutParts UP UB Tuple.Insts.Fictionet_codecLayoutParts
local notation "P2" => Pair.Insts.Fictionet_codecLayoutParts UP UB P1
local notation "P3" => Pair.Insts.Fictionet_codecLayoutParts UP UB P2

local notation "MaskEmpty" =>
  modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.EMPTY

/-! `layout_record` proves from `layout!`'s field list (`protocols/modbus/src/modbus.rs`)
what the parser, `Layout::read` and the emitter do; the theorems below about the
layout's size, shifts, view and parts, and about `read_mask_write`, build on it. -/

layout_record maskWrite : modbus.MaskWrite {
  address: u16 be,
  and_mask: u16 be,
  or_mask: u16 be,
}

theorem values_spec (v : modbus.MaskWrite) :
    (MW).values v = ok (v.address, v.and_mask, v.or_mask, ()) := rfl
theorem from_values_spec (a n o : U16) :
    (MW).from_values (a, n, o, ()) = ok ⟨a, n, o⟩ := rfl
theorem value_spec (s : Seen) : (MF).value s = ok (value s) := rfl

theorem empty_spec : (ML).EMPTY = ok ⟨0#u16, 0#u16, 0#u16⟩ := by
  simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.EMPTY,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.EMPTY]

theorem nothing_spec : (MF).NOTHING = ok (nothing : Seen) := rfl
theorem name_spec : (MW).NAME = ok (toStr "MaskWrite") := by
  simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.NAME]
theorem names_spec : (MW).NAMES = ok
    (Array.to_slice (Array.make 3#usize [toStr "address", toStr "and_mask", toStr "or_mask"])) := by
  simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.NAMES]
theorem opens_spec : (MW).OPENS = ok 0#u64 := by
  simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.OPENS,
    lift, zero_shl_u32]

theorem word_sizes (a n o : U16) : WiresSizes W3 (a, n, o, ()) [2, 2, 2] :=
  wires_pair _ _ a (n, o, ()) 2#usize [2, 2]
    (int16_size _ a) (wires_pair _ _ n (o, ()) 2#usize [2]
      (int16_size _ n) (wires_pair _ _ o () 2#usize [] (int16_size _ o) wires_unit))

theorem values_size (v : modbus.MaskWrite) :
    (MW).WiresInst.size (v.address, v.and_mask, v.or_mask, ()) = ok 6#usize := by
  obtain ⟨n, hn, hv⟩ := (word_sizes v.address v.and_mask v.or_mask).size
  have hmax : 6 ≤ Usize.max := by scalar_tac
  have he : n = 6#usize := UScalar.eq_of_val_eq (by simpa [Nat.min_eq_right hmax] using hv)
  simpa only [he] using hn

theorem size_spec (v : modbus.MaskWrite) : (ML).size v = ok 6#usize :=
  record_size_of MW v (v.address, v.and_mask, v.or_mask, ()) 6#usize
    (values_spec v) (values_size v)

theorem shifted_spec (v : modbus.MaskWrite) (n : Usize) :
    (ML).shifted v n = ok (.Ok v) := by
  have hs : (MW).WiresInst.shifted (v.address, v.and_mask, v.or_mask, ()) n =
      ok (.Ok (v.address, v.and_mask, v.or_mask, ())) :=
    wires_pair_shifted _ _ v.address (v.and_mask, v.or_mask, ()) n
      (int16_shifted _ v.address n)
      (wires_pair_shifted _ _ v.and_mask (v.or_mask, ()) n
        (int16_shifted _ v.and_mask n)
        (wires_pair_shifted _ _ v.or_mask () n (int16_shifted _ v.or_mask n)
          (wires_unit_shifted n)))
  exact record_shifted_of MW v (v.address, v.and_mask, v.or_mask, ()) n
    (values_spec v) hs (from_values_spec v.address v.and_mask v.or_mask)

theorem show_total {V : Type} (vv : view.View V) (htotal : ViewTotal vv)
    (v : modbus.MaskWrite) (nm : view.Name) (pos : Usize)
    (bytes : Slice U8) (output : V) :
    ∃ shown, (ML).«show» vv v nm pos bytes output = ok shown := by
  have h1 : ∀ fields pos bytes output, ∃ shown,
      (W1).«show» vv (v.or_mask, ()) fields pos bytes output = ok shown := by
    intro fields pos bytes output
    exact wires_pair_show_total _ _ vv htotal v.or_mask ()
      ⟨2#usize, int16_size _ v.or_mask⟩
      (fun c => let ⟨n, hn, _⟩ := wires_unit.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => int16_show_total _ vv htotal v.or_mask nm pos bytes output)
      (fun fields pos bytes output =>
        ⟨output, wires_unit_show_total vv fields pos bytes output⟩)
      fields pos bytes output
  have hs1 := wires_pair W16 _ v.or_mask () 2#usize [] (int16_size _ v.or_mask) wires_unit
  have h2 : ∀ fields pos bytes output, ∃ shown,
      (W2).«show» vv (v.and_mask, v.or_mask, ()) fields pos bytes output = ok shown := by
    intro fields pos bytes output
    exact wires_pair_show_total _ _ vv htotal v.and_mask (v.or_mask, ())
      ⟨2#usize, int16_size _ v.and_mask⟩
      (fun c => let ⟨n, hn, _⟩ := hs1.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => int16_show_total _ vv htotal v.and_mask nm pos bytes output)
      h1 fields pos bytes output
  have hs2 := wires_pair W16 _ v.and_mask (v.or_mask, ()) 2#usize [2]
    (int16_size _ v.and_mask) hs1
  exact record_show_total MW vv htotal v nm pos bytes output
    (v.address, v.and_mask, v.or_mask, ()) 6#usize
    (Array.to_slice (Array.make 3#usize [toStr "address", toStr "and_mask", toStr "or_mask"]))
    0#u64 0#u64 (values_spec v) (values_size v) names_spec opens_spec
    (by simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED,
      lift, zero_shl_u32])
    (fun opened => wires_pair_show_total _ _ vv htotal v.address (v.and_mask, v.or_mask, ())
      ⟨2#usize, int16_size _ v.address⟩
      (fun c => let ⟨n, hn, _⟩ := hs2.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => int16_show_total _ vv htotal v.address nm pos bytes output)
      h2 _ _ _ opened)

theorem done_spec : (MF).DONE = ok 3#usize := by
  simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE,
    lift, ModbusHeader.place0, ModbusHeader.place1, ModbusHeader.place2]
  rfl

theorem covered_spec : (MF).COVERED = ok 0#u64 := by
  simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED,
    lift, zero_shl_u32]

theorem parts_spec : (MF).parts = ok
    ((ModbusHeader.wordStart, ModbusHeader.wordStart, ModbusHeader.wordStart, ()) : Parts) := by
  simp only [modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    int16_be_parser, bind_ok]
  rfl

theorem parts_reset_spec (pt : Parts) :
    (MF).PartsInst.reset pt = ok
      ((ModbusHeader.wordStart, ModbusHeader.wordStart, ModbusHeader.wordStart, ()) : Parts) := by
  change modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset pt = _
  rcases pt with ⟨p, q, r, u⟩
  unfold modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset
  have hword (x : parse.Uint parse.Be U16 2#usize) :
      (UP).reset x = ok ModbusHeader.wordStart := by
    change parse.Uint.Insts.Fictionet_codecParseParseTUintError.reset
      parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber x = _
    rw [uint_reset, uint_new]
    rfl
  have hp := pair_parts_reset UP UB P2 p (q, r, u) _ _ (hword p)
    (pair_parts_reset UP UB P1 q (r, u) _ _ (hword q)
      (pair_parts_reset UP UB Tuple.Insts.Fictionet_codecLayoutParts r u _ _
        (hword r) (tuple_parts_reset u)))
  rw [hp]
  simp only [bind_ok]

theorem parts_past (pt : Parts) : PartsPast (MF).PartsInst pt 3 := by
  have h : PartsPast P3 pt 3 := pair_parts_past UP UB P2 pt 2
    (pair_parts_past UP UB P1 pt.2 1
      (pair_parts_past UP UB Tuple.Insts.Fictionet_codecLayoutParts pt.2.2 0 tuple_parts_past))
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    change (P3).full_at pt a = ok false
    exact h.full a ha
  · intro a x ha
    change (do let p ← (P3).byte_at pt a x; ok p) = ok pt
    rw [h.byte a x ha]
    simp only [bind_ok]
  · intro a bytes used limit ha
    change (do let (n, p) ← (P3).run_at pt a bytes used limit; ok (n, p)) = ok (0#usize, pt)
    rw [h.run a bytes used limit ha]
    simp only [bind_ok]
    cases pt
    rfl

theorem parser_spec : ∃ s, (ML).parser = ok s := by
  exact maskWrite_shape.new_total

theorem parser_reads (s : layout.Record modbus.MaskWrite error.Flaw Seen Parts)
    (hs : (ML).parser = ok s) :
    (layoutParser ML).ReadsFrom s (recordReads value Refusals.flaw fields nothing) :=
  maskWrite_reads s hs

theorem mask_write_read_sound : ReadSound (ML).read (recordReads value Refusals.flaw fields nothing) :=
  maskWrite_read_sound

theorem layout_emitter (v : modbus.MaskWrite) (bytes : Slice U8) :
    EmitsAs (ML).emitEmitInst ((ML).emitter v bytes)
      (.Ok (beBytes 2 v.address.val ++ (beBytes 2 v.and_mask.val ++ beBytes 2 v.or_mask.val))) :=
  maskWrite_emits v bytes

def parsed (l : Bytes) : modbus.MaskWrite :=
  ⟨ModbusHeader.field16 l 0, ModbusHeader.field16 l 2, ModbusHeader.field16 l 4⟩

theorem reads_six (a1 a0 n1 n0 o1 o0 : U8) :
    recordReads value Refusals.flaw fields nothing [a1, a0, n1, n0, o1, o0] =
      .last (parsed [a1, a0, n1, n0, o1, o0]) 6 := by
  have hmax : 6 ≤ Usize.max := by scalar_tac
  have b0 : beNat [a1, a0] ≤ 65535 := by
    simpa using ModbusHeader.beNat2 [a1, a0] 0
  have b2 : beNat [n1, n0] ≤ 65535 := by
    simpa using ModbusHeader.beNat2 [n1, n0] 0
  have b4 : beNat [o1, o0] ≤ 65535 := by
    simpa using ModbusHeader.beNat2 [o1, o0] 0
  simp [recordReads, fields, readFields_nil, readFields_plain, field.address, field.and_mask,
    field.or_mask, CodecMeaning.Parts.u16Field, uintReads, after, capped, parsed, value,
    ModbusHeader.field16, b0, b2, b4, hmax]

open ModbusRecordRead in
/-- On six bytes or more, the slice read gives the three masks' fields. -/
theorem mask_write_read_some (bytes : Slice U8) (h : 6 ≤ bytes.val.length) :
    GivesSome ((ML).read bytes) := by
  show GivesSome (modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read bytes)
  unfold modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read
  have hopen : modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.OPENS = ok 0#u64 := by
    simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of MW MaskEmpty
    ((MaskEmpty).address, (MaskEmpty).and_mask, (MaskEmpty).or_mask, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size)))
  rw [show modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.size
      MaskEmpty = layout.record_size MW MaskEmpty
      from rfl, hsz, bind_ok]
  split
  · rename_i hlt
    have hv := (UScalar.lt_equiv _ _).mp hlt
    simp only [core.num.Usize.saturating_add_val_eq] at hv
    simp at hv
    scalar_tac
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨w, hw⟩ :=
    pair_read_some _ _ (fun _ _ => rfl) bytes 0#usize 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac))
      (by scalar_tac) fun a0 h0 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a0 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac))
      (by scalar_tac) fun a1 h1 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a1 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac))
      (by scalar_tac) fun a2 _ =>
    tuple_read_some bytes a2
  rcases w with ⟨⟨v0, v1, v2, ⟨⟩⟩, e⟩
  rw [ModbusRecordRead.pair_read_proj, hw, bind_ok]
  change GivesSome (Std.bind (modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.from_values (v0, v1, v2, ())) (fun h => ok (some (h, e))))
  rw [show modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.from_values
      (v0, v1, v2, ()) = ok (⟨v0, v1, v2⟩ : modbus.MaskWrite) from rfl, bind_ok]
  exact ⟨_, rfl⟩

/-- On six bytes, the slice read gives the masks the parser reads. -/
theorem mask_write_read_six (sl : Slice U8) (h : sl.val.length = 6) :
    modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read sl =
      ok (some (parsed sl.val, 6#usize)) := by
  obtain ⟨v, n, hw, hd⟩ := ModbusRecordRead.read_of_some mask_write_read_sound sl
    (mask_write_read_some sl (by omega))
  obtain ⟨a1, a0, n1, n0, o1, o0, he⟩ :
      ∃ a1 a0 n1 n0 o1 o0, sl.val = [a1, a0, n1, n0, o1, o0] := by
    match he : sl.val, h with
    | [a1, a0, n1, n0, o1, o0], _ => exact ⟨_, _, _, _, _, _, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
      | [_, _, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp_all
  rw [he, reads_six, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 6#usize from UScalar.eq_of_val_eq hn.symm] at hw
  rw [he]
  exact hw

#print axioms mask_write_read_six

def view : core.result.Result modbus.MaskWrite modbus.MaskWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Ok v => .ok (.maskWriteRegister v.address.val v.and_mask.val v.or_mask.val)

theorem read_mask_write_reads (sl : Slice U8) :
    modbus.read_mask_write sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 6 then ok (.Err .LengthMismatch)
      else ok (.Ok (parsed sl.val)) := by
  unfold modbus.read_mask_write
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hh : Slice.len sl > 252#usize := hl
    simp [hl, hh]
  · have hh : ¬Slice.len sl > 252#usize := hl
    simp only [hl, hh, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 6
    · have hh : Slice.len sl ≠ 6#usize := by intro h; exact hn (congrArg UScalar.val h)
      simp [hn, hh]
    · have h6 : sl.val.length = 6 := by omega
      have hh : Slice.len sl = 6#usize := UScalar.eq_of_val_eq h6
      have hcheck : (Slice.len sl != 6#usize) = false := by simp [hh]
      simp only [hn, hcheck, Bool.false_eq_true, ↓reduceIte]
      simp only [mask_write_read_six sl h6, bind_ok]
      rfl

theorem read_mask_write_spec (sl : Slice U8) :
    ∃ r, modbus.read_mask_write sl = ok r ∧
      view r = Modbus.decodeRequest (Wire.byte 22 :: sl.val) := by
  rw [read_mask_write_reads, ModbusReadSpec.decode_mask_write]
  by_cases hl : 252 < sl.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.maskWrite, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 6
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.maskWrite, hl, ↓reduceIte]
      match sl.val, hn with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
        | [_, _, _, _, _], _ | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
    · refine ⟨.Ok (parsed sl.val), by simp [hn], ?_⟩
      match he : sl.val, hn with
      | [a1, a0, n1, n0, o1, o0], _ =>
        simp [view, ModbusReadSpec.maskWrite, ModbusReadSpec.maskFields, parsed,
          ModbusHeader.field16_val, Modbus.be16]
      | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
        | [_, _, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp_all

theorem clone_spec (v : modbus.MaskWrite) : modbus.MaskWrite.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) : modbus.MaskWrite.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem assert_fields (v : modbus.MaskWrite) :
    modbus.MaskWrite.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem eq_spec (v w : modbus.MaskWrite) :
    ∃ r, modbus.MaskWrite.Insts.CoreCmpPartialEqMaskWrite.eq v w = ok r ∧ (r = true ↔ v = w) := by
  obtain ⟨a, n, o⟩ := v
  obtain ⟨a', n', o'⟩ := w
  by_cases ha : a = a' <;> by_cases hn : n = n' <;>
    simp [modbus.MaskWrite.Insts.CoreCmpPartialEqMaskWrite.eq, ha, hn, modbus.MaskWrite.mk.injEq]
theorem error_clone (e : modbus.MaskWriteError) :
    modbus.MaskWriteError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms mask_write_read_sound
#print axioms parser_reads
#print axioms layout_emitter
#print axioms read_mask_write_reads
#print axioms read_mask_write_spec
#print axioms eq_spec
#print axioms parts_past
#print axioms parts_reset_spec
#print axioms size_spec
#print axioms shifted_spec
#print axioms show_total

end ModbusMaskWrite
