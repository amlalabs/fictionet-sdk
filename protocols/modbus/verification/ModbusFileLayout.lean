import CodecMeaning.RecordRead
import ModbusMaskWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileLayout

local notation "FF" => modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "FL" => modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw
local notation "FW" => modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple
local notation "W16" => layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
  parse.Be.Insts.Fictionet_codecParseEndian
local notation "W8" => U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
local notation "W1" => Pair.Insts.Fictionet_codecLayoutWiresPair W16 Tuple.Insts.Fictionet_codecLayoutWiresTuple
local notation "W2" => Pair.Insts.Fictionet_codecLayoutWiresPair W16 W1
local notation "W3" => Pair.Insts.Fictionet_codecLayoutWiresPair W16 W2
local notation "UP" => parse.Uint.Insts.Fictionet_codecParseParseTUintError
  2#usize parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber
local notation "UB" => parse.Uint.Insts.Fictionet_codecParseBytewise
  2#usize parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber
local notation "BP" => parse.Uint.Insts.Fictionet_codecParseParseTUintError
  1#usize parse.Be.Insts.Fictionet_codecParseEndian U8.Insts.Fictionet_codecParseNumber
local notation "BB" => parse.Uint.Insts.Fictionet_codecParseBytewise
  1#usize parse.Be.Insts.Fictionet_codecParseEndian U8.Insts.Fictionet_codecParseNumber
local notation "P1" => Pair.Insts.Fictionet_codecLayoutParts UP UB Tuple.Insts.Fictionet_codecLayoutParts
local notation "P2" => Pair.Insts.Fictionet_codecLayoutParts UP UB P1
local notation "P3" => Pair.Insts.Fictionet_codecLayoutParts UP UB P2
local notation "P4" => Pair.Insts.Fictionet_codecLayoutParts BP BB P3

local notation "FileEmpty" =>
  modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.EMPTY

def parsed (l : Bytes) : modbus.FileReadSub :=
  ⟨uintOf .U8 (beNat (l.take 1)), ModbusHeader.field16 l 1,
    ModbusHeader.field16 l 3, ModbusHeader.field16 l 5⟩

def reads (l : Bytes) : Verdict modbus.FileReadSub error.Flaw :=
  if 7 ≤ l.length then .last (parsed l) 7
  else .short (if l = [] then .nothing else .refuse .Cut)

/-! `layout_record` proves from `layout!`'s field list (`protocols/modbus/src/modbus.rs`)
what the parser, `Layout::read` and the emitter do, and that the parser reads
`reads`; the theorems below about the parser's start, the layout's size, shifts,
view and parts build on it. -/

layout_record fileReadSub : modbus.FileReadSub reads reads {
  reference: u8,
  file: u16 be,
  record: u16 be,
  quantity: u16 be,
}

theorem values_spec (v : modbus.FileReadSub) :
    (FW).values v = ok (v.reference, v.file, v.record, v.quantity, ()) := rfl
theorem from_values_spec (r : U8) (f a n : U16) :
    (FW).from_values (r, f, a, n, ()) = ok ⟨r, f, a, n⟩ := rfl
theorem value_spec (s : Seen) : (FF).value s = ok (value s) := rfl
theorem nothing_spec : (FF).NOTHING = ok (nothing : Seen) := rfl

theorem done_spec : (FF).DONE = ok 4#usize := by
  simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE,
    lift, ModbusHeader.place0, ModbusHeader.place1, ModbusHeader.place2,
    ModbusHeader.place3]
  rfl

theorem covered_spec : (FF).COVERED = ok 0#u64 := by
  simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED,
    lift, zero_shl_u32]

theorem parts_spec : (FF).parts = ok
    ((ModbusHeader.byteStart, ModbusHeader.wordStart, ModbusHeader.wordStart,
      ModbusHeader.wordStart, ()) : Parts) := by
  simp only [modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    u8_parser, int16_be_parser, bind_ok]
  rfl

theorem parts_reset_spec (pt : Parts) :
    modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset pt =
      ok ((ModbusHeader.byteStart, ModbusHeader.wordStart, ModbusHeader.wordStart,
        ModbusHeader.wordStart, ()) : Parts) := by
  rcases pt with ⟨p, q, r, s, u⟩
  unfold modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset
  have hword (x : parse.Uint parse.Be U16 2#usize) :
      (UP).reset x = ok ModbusHeader.wordStart := by
    change parse.Uint.Insts.Fictionet_codecParseParseTUintError.reset
      parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber x = _
    rw [uint_reset, uint_new]
    rfl
  have hbyte : (BP).reset p = ok ModbusHeader.byteStart := by
    change parse.Uint.Insts.Fictionet_codecParseParseTUintError.reset
      parse.Be.Insts.Fictionet_codecParseEndian U8.Insts.Fictionet_codecParseNumber p = _
    rw [uint_reset, uint_new]
    rfl
  have hp := pair_parts_reset BP BB P3 p (q, r, s, u) _ _ hbyte
    (pair_parts_reset UP UB P2 q (r, s, u) _ _ (hword q)
      (pair_parts_reset UP UB P1 r (s, u) _ _ (hword r)
        (pair_parts_reset UP UB Tuple.Insts.Fictionet_codecLayoutParts s u _ _
          (hword s) (tuple_parts_reset u))))
  rw [hp]
  simp only [bind_ok]

theorem parser_spec : ∃ s, (FL).parser = ok s := fileReadSub_shape.new_total

def start : layout.Record modbus.FileReadSub error.Flaw Seen Parts :=
  ⟨0#usize, 0#usize, 0#usize, 0#usize, nothing,
    (ModbusHeader.byteStart, ModbusHeader.wordStart, ModbusHeader.wordStart,
      ModbusHeader.wordStart, ()), none⟩

/-- Construction settles nothing: the first field, the reference type,
waits for its byte. -/
theorem parser_start : (FL).parser = ok start := by
  obtain ⟨pt, hpt, hstart⟩ := fileReadSub_shape.parts
  rw [parts_spec, Result.ok.injEq] at hpt
  subst hpt
  obtain ⟨f, hf⟩ : ∃ f, fields[0]? = some f := ⟨_, rfl⟩
  have ho : Open fields start 0 f [] :=
    ⟨hf, rfl, rfl, fun j g hg _ => hstart j g hg, by
      simp only [start]
      rw [hstart 0 f hf]
      simp [Parser.feed, CodecInputProofs.feed], rfl⟩
  obtain ⟨d, hd, _⟩ := fileReadSub_shape.done
  have hf' : f = field.reference := by simpa [fields] using hf.symm
  subst hf'
  have hw : field.reference.parser.full (field.reference.get start.parts) = false := by
    simp only [start]; rw [hstart 0 field.reference hf]
    rfl
  have hs := fileReadSub_shape.settle_waits start 0 field.reference [] ho rfl
    (fileReadSub_shape.waits_next start 0 field.reference [] ho hw)
  show layout.Record.new FF = _
  rw [record_new FF _ _ parts_spec fileReadSub_shape.nothing]
  exact settle_pending_of FF d start start hd (Or.inl hs)

/-- Reset settles the parts' constructors again, as construction does. -/
theorem parser_reset (s : layout.Record modbus.FileReadSub error.Flaw Seen Parts) :
    layout.Record.Insts.Fictionet_codecParseParse.reset FW s = ok start := by
  rw [record_reset FW s _ nothing (parts_reset_spec s.parts) parts_spec nothing_spec]
  exact parser_start

theorem parser_reads (s : layout.Record modbus.FileReadSub error.Flaw Seen Parts)
    (hs : (FL).parser = ok s) :
    (layoutParser FL).ReadsFrom s (recordReads value Refusals.flaw fields nothing) :=
  record_reads FW fields value refusals nothing fileReadSub_shape s hs

theorem file_read_sub_read_sound : ReadSound (FL).read (recordReads value Refusals.flaw fields nothing) := by
  rw [show recordReads value Refusals.flaw fields nothing = reads from funext reads_eq]
  exact fileReadSub_read_sound
theorem parser_meaning (s : layout.Record modbus.FileReadSub error.Flaw Seen Parts)
    (hs : (FL).parser = ok s) : (layoutParser FL).ReadsFrom s reads := by
  have h := parser_reads s hs
  rw [show recordReads value Refusals.flaw fields nothing = reads from funext reads_eq] at h
  exact h

theorem empty_spec : (FL).EMPTY = ok ⟨0#u8, 0#u16, 0#u16, 0#u16⟩ := by
  simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.EMPTY,
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.EMPTY,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.EMPTY]

theorem name_spec : (FW).NAME = ok (toStr "FileReadSub") := by
  simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.NAME]

theorem names_spec : (FW).NAMES = ok
    (Array.to_slice (Array.make 4#usize
      [toStr "reference", toStr "file", toStr "record", toStr "quantity"])) := by
  simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.NAMES]

theorem opens_spec : (FW).OPENS = ok 0#u64 := by
  simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.OPENS,
    lift, zero_shl_u32]

theorem parts_past (pt : Parts) : PartsPast (FF).PartsInst pt 4 := by
  have h : PartsPast P4 pt 4 := pair_parts_past BP BB P3 pt 3
    (pair_parts_past UP UB P2 pt.2 2
      (pair_parts_past UP UB P1 pt.2.2 1
        (pair_parts_past UP UB Tuple.Insts.Fictionet_codecLayoutParts pt.2.2.2 0
          tuple_parts_past)))
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    change (P4).full_at pt a = ok false
    exact h.full a ha
  · intro a x ha
    change (do let p ← (P4).byte_at pt a x; ok p) = ok pt
    rw [h.byte a x ha]
    simp only [bind_ok]
  · intro a bytes used limit ha
    change (do let (n, p) ← (P4).run_at pt a bytes used limit; ok (n, p)) =
      ok (0#usize, pt)
    rw [h.run a bytes used limit ha]
    simp only [bind_ok]
    cases pt
    rfl

theorem layout_emitter (v : modbus.FileReadSub) (bytes : Slice U8) :
    EmitsAs (FL).emitEmitInst ((FL).emitter v bytes)
      (.Ok (beBytes 1 v.reference.val ++ (beBytes 2 v.file.val ++
        (beBytes 2 v.record.val ++ beBytes 2 v.quantity.val)))) :=
  fileReadSub_emits v bytes
theorem wire_sizes (v : modbus.FileReadSub) :
    WiresSizes (FW).WiresInst (v.reference, v.file, v.record, v.quantity, ()) [1, 2, 2, 2] :=
  wires_pair W8 _ v.reference (v.file, v.record, v.quantity, ()) 1#usize [2, 2, 2]
    (u8_size v.reference).1
    (wires_pair W16 _ v.file (v.record, v.quantity, ()) 2#usize [2, 2]
      (int16_size _ v.file)
      (wires_pair W16 _ v.record (v.quantity, ()) 2#usize [2]
        (int16_size _ v.record)
        (wires_pair W16 _ v.quantity () 2#usize [] (int16_size _ v.quantity) wires_unit)))

theorem values_size (v : modbus.FileReadSub) :
    (FW).WiresInst.size (v.reference, v.file, v.record, v.quantity, ()) = ok 7#usize := by
  obtain ⟨n, hn, hv⟩ := (wire_sizes v).size
  have hmax : 7 ≤ Usize.max := by scalar_tac
  have he : n = 7#usize := UScalar.eq_of_val_eq (by simpa [Nat.min_eq_right hmax] using hv)
  simpa only [he] using hn

theorem size_spec (v : modbus.FileReadSub) : (FL).size v = ok 7#usize :=
  record_size_of FW v (v.reference, v.file, v.record, v.quantity, ()) 7#usize
    (values_spec v) (values_size v)

theorem shifted_spec (v : modbus.FileReadSub) (n : Usize) :
    (FL).shifted v n = ok (.Ok v) := by
  have hs : (FW).WiresInst.shifted (v.reference, v.file, v.record, v.quantity, ()) n =
      ok (.Ok (v.reference, v.file, v.record, v.quantity, ())) :=
    wires_pair_shifted W8 _ v.reference (v.file, v.record, v.quantity, ()) n
      (u8_shifted v.reference n)
      (wires_pair_shifted W16 _ v.file (v.record, v.quantity, ()) n
        (int16_shifted _ v.file n)
        (wires_pair_shifted W16 _ v.record (v.quantity, ()) n
          (int16_shifted _ v.record n)
          (wires_pair_shifted W16 _ v.quantity () n (int16_shifted _ v.quantity n)
            (wires_unit_shifted n))))
  exact record_shifted_of FW v (v.reference, v.file, v.record, v.quantity, ()) n
    (values_spec v) hs (from_values_spec v.reference v.file v.record v.quantity)

theorem show_total {V : Type} (vv : view.View V) (htotal : ViewTotal vv)
    (v : modbus.FileReadSub) (nm : view.Name) (pos : Usize)
    (bytes : Slice U8) (output : V) :
    ∃ shown, (FL).«show» vv v nm pos bytes output = ok shown := by
  have h1 : ∀ fields pos bytes output, ∃ shown,
      (W1).«show» vv (v.quantity, ()) fields pos bytes output = ok shown := by
    intro fields pos bytes output
    exact wires_pair_show_total W16 _ vv htotal v.quantity ()
      ⟨2#usize, int16_size _ v.quantity⟩
      (fun c => let ⟨n, hn, _⟩ := wires_unit.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => int16_show_total _ vv htotal v.quantity nm pos bytes output)
      (fun fields pos bytes output =>
        ⟨output, wires_unit_show_total vv fields pos bytes output⟩)
      fields pos bytes output
  have hs1 := wires_pair W16 _ v.quantity () 2#usize [] (int16_size _ v.quantity) wires_unit
  have h2 : ∀ fields pos bytes output, ∃ shown,
      (W2).«show» vv (v.record, v.quantity, ()) fields pos bytes output = ok shown := by
    intro fields pos bytes output
    exact wires_pair_show_total W16 _ vv htotal v.record (v.quantity, ())
      ⟨2#usize, int16_size _ v.record⟩
      (fun c => let ⟨n, hn, _⟩ := hs1.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => int16_show_total _ vv htotal v.record nm pos bytes output)
      h1 fields pos bytes output
  have hs2 := wires_pair W16 _ v.record (v.quantity, ()) 2#usize [2]
    (int16_size _ v.record) hs1
  have h3 : ∀ fields pos bytes output, ∃ shown,
      (W3).«show» vv (v.file, v.record, v.quantity, ()) fields pos bytes output = ok shown := by
    intro fields pos bytes output
    exact wires_pair_show_total W16 _ vv htotal v.file (v.record, v.quantity, ())
      ⟨2#usize, int16_size _ v.file⟩
      (fun c => let ⟨n, hn, _⟩ := hs2.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => int16_show_total _ vv htotal v.file nm pos bytes output)
      h2 fields pos bytes output
  have hs3 := wires_pair W16 _ v.file (v.record, v.quantity, ()) 2#usize [2, 2]
    (int16_size _ v.file) hs2
  exact record_show_total FW vv htotal v nm pos bytes output
    (v.reference, v.file, v.record, v.quantity, ()) 7#usize
    (Array.to_slice (Array.make 4#usize
      [toStr "reference", toStr "file", toStr "record", toStr "quantity"]))
    0#u64 0#u64 (values_spec v) (values_size v) names_spec opens_spec covered_spec
    (fun opened => wires_pair_show_total W8 _ vv htotal v.reference (v.file, v.record, v.quantity, ())
      ⟨1#usize, (u8_size v.reference).1⟩
      (fun c => let ⟨n, hn, _⟩ := hs3.covered c; ⟨n, hn⟩)
      (fun nm pos bytes output => u8_show_total vv htotal v.reference nm pos bytes output)
      h3 _ _ _ opened)

theorem clone_spec (v : modbus.FileReadSub) :
    modbus.FileReadSub.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) :
    modbus.FileReadSub.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem assert_fields (v : modbus.FileReadSub) :
    modbus.FileReadSub.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl

theorem eq_spec (v w : modbus.FileReadSub) :
    ∃ r, modbus.FileReadSub.Insts.CoreCmpPartialEqFileReadSub.eq v w = ok r ∧
      (r = true ↔ v = w) := by
  rcases v with ⟨r, f, a, n⟩
  rcases w with ⟨r', f', a', n'⟩
  by_cases hr : r = r' <;> by_cases hf : f = f' <;> by_cases ha : a = a' <;>
    by_cases hn : n = n' <;>
    simp [modbus.FileReadSub.Insts.CoreCmpPartialEqFileReadSub.eq, hr, hf, ha, hn,
      modbus.FileReadSub.mk.injEq]

#print axioms file_read_sub_read_sound
#print axioms parts_reset_spec
#print axioms parser_reads
#print axioms parser_meaning
#print axioms parser_reset
#print axioms layout_emitter
#print axioms size_spec
#print axioms shifted_spec
#print axioms eq_spec
#print axioms show_total

open ModbusRecordRead in
/-- On seven bytes or more, the slice read gives a sub-request. -/
theorem file_read_sub_read_some (bytes : Slice U8) (h : 7 ≤ bytes.val.length) :
    GivesSome ((FL).read bytes) := by
  show GivesSome (modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read bytes)
  unfold modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read
  have hopen : modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.OPENS = ok 0#u64 := by
    simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of FW FileEmpty
    ((FileEmpty).reference, (FileEmpty).file, (FileEmpty).record, (FileEmpty).quantity, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (u8_size (FileEmpty).reference).1
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size))))
  rw [show modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.size
      FileEmpty = layout.record_size FW FileEmpty
      from rfl, hsz, bind_ok]
  split
  · rename_i hlt
    have hv := (UScalar.lt_equiv _ _).mp hlt
    simp only [core.num.Usize.saturating_add_val_eq] at hv
    simp at hv
    scalar_tac
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨w, hw⟩ :=
    pair_read_some _ _ (fun _ _ => rfl) bytes 0#usize 1#usize
      (fun s hs => u8_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a0 h0 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a0 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a1 h1 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a1 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a2 h2 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a2 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a3 _ =>
    tuple_read_some bytes a3
  rcases w with ⟨⟨v0, v1, v2, v3, ⟨⟩⟩, e⟩
  rw [ModbusRecordRead.pair_read_proj, hw, bind_ok]
  change GivesSome (Std.bind (modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.from_values (v0, v1, v2, v3, ())) (fun h => ok (some (h, e))))
  rw [show modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.from_values
      (v0, v1, v2, v3, ()) = ok (⟨v0, v1, v2, v3⟩ : modbus.FileReadSub) from rfl, bind_ok]
  exact ⟨_, rfl⟩

/-- On seven bytes or more, the slice read gives the sub-request the parser
reads, and its seven bytes. -/
theorem file_read_sub_read_eq (bytes : Slice U8) (h : 7 ≤ bytes.val.length) :
    modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read bytes =
      ok (some (parsed bytes.val, 7#usize)) := by
  obtain ⟨v, n, hw, hd⟩ := ModbusRecordRead.read_of_some file_read_sub_read_sound bytes
    (file_read_sub_read_some bytes h)
  rw [show recordReads value Refusals.flaw fields nothing = reads from funext reads_eq] at hd
  simp only [reads, h, ↓reduceIte, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 7#usize from UScalar.eq_of_val_eq hn.symm] at hw
  exact hw

#print axioms file_read_sub_read_eq

end ModbusFileLayout
