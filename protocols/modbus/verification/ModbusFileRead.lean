import ModbusFileLayout
import ModbusFileScan
import ModbusFileSpec
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileRead

local notation "FF" => modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "FL" => modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw
local notation "FW" => modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple

abbrev Part := layout.Record modbus.FileReadSub error.Flaw
  ModbusFileLayout.Seen ModbusFileLayout.Parts

def parser : Parser Part modbus.FileReadSub error.Flaw := layoutParser FL

noncomputable def partAt (pre : Bytes) : Part :=
  (parser.feed ModbusFileLayout.start pre).1

theorem part_short (pre : Bytes) (hp : pre.length < 7) :
    parser.feed ModbusFileLayout.start pre = (partAt pre, []) ∧
      parser.full (partAt pre) = false ∧
      parser.next (partAt pre) = ok (none, partAt pre) := by
  have h := (ModbusFileLayout.parser_meaning _ ModbusFileLayout.parser_start).meets pre
  simp only [ModbusFileLayout.reads, show ¬7 ≤ pre.length by omega, ↓reduceIte] at h
  obtain ⟨s, hf, hfull, hn, -⟩ := h
  have hs : partAt pre = s := congrArg Prod.fst hf
  rw [hs]
  exact ⟨hf, hfull, hn⟩

theorem part_byte (pre : Bytes) (b : U8) (hp : pre.length < 7) :
    layout.Record.Insts.Fictionet_codecParseBytewise.byte FF (partAt pre) b =
      ok (partAt (pre ++ [b])) := by
  have h := ModbusFileLayout.parser_meaning _ ModbusFileLayout.parser_start
  obtain ⟨hf, hfull, -⟩ := part_short pre hp
  have hr : parser.Reach ModbusFileLayout.start (partAt pre) :=
    parser.feed_reach .start pre
  have hb := h.lawful.byte_eq _ hr b
  change parser.bytes.byte (partAt pre) b = ok (parser.byte (partAt pre) b) at hb
  have ha := parser.feed_append_eq pre [b] hf
  have hbfeed : parser.feed ModbusFileLayout.start (pre ++ [b]) =
      (parser.byte (partAt pre) b, []) := by
    rw [ha]
    simp [Parser.feed, CodecInputProofs.feed, hfull]
  have he : parser.byte (partAt pre) b = partAt (pre ++ [b]) :=
    (congrArg Prod.fst hbfeed).symm
  rw [he] at hb
  exact hb

theorem part_last (pre : Bytes) (hp : pre.length = 7) :
    ∃ after, parser.next (partAt pre) =
      ok (some (.Ok (.Last (ModbusFileLayout.parsed pre))), after) := by
  have h := (ModbusFileLayout.parser_meaning _ ModbusFileLayout.parser_start).meets pre
  simp only [ModbusFileLayout.reads, show 7 ≤ pre.length by omega, ↓reduceIte] at h
  obtain ⟨-, s, t, hf, -, hn⟩ := h
  have hs : partAt pre = s := congrArg Prod.fst hf
  exact ⟨t, by rw [hs]; exact hn⟩

theorem byte_idle (s : modbus.FileReadScan) (b : U8) (h : s.left = 0#usize) :
    modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte s b = ok s := by
  simp only [modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte, h, ↓reduceIte]

theorem byte_partial (s : modbus.FileReadScan) (pre : Bytes) (b : U8)
    (hp : s.part = partAt pre) (hlen : pre.length < 6) (hl : s.left ≠ 0#usize) :
    ∃ left, left.val = s.left.val - 1 ∧
      modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte s b =
        ok { s with part := partAt (pre ++ [b]), left := left } := by
  obtain ⟨left, hleft, hv⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := s.left) (y := 1#usize) (by
      have : s.left.val ≠ 0 := fun h => hl (UScalar.eq_of_val_eq h)
      scalar_tac))
  refine ⟨left, by simpa using hv.1, ?_⟩
  unfold modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte
  simp only [hl, ↓reduceIte, hleft, bind_ok, hp, part_byte pre b (by omega)]
  have hn := (part_short (pre ++ [b]) (by simp; omega)).2.2
  change layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next FF _ = _ at hn
  simp only [hn, bind_ok, uncurry_apply_pair]

theorem byte_last (s : modbus.FileReadScan) (pre : Bytes) (b : U8)
    (hp : s.part = partAt pre) (hlen : pre.length = 6) (hl : s.left ≠ 0#usize) :
    ∃ left accounted after,
      left.val = s.left.val - 1 ∧
      modbus.FileReadScan.account
        { s with part := after, left := left } (ModbusFileLayout.parsed (pre ++ [b])) =
          ok accounted ∧
      modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte s b =
        ok { accounted with part := ModbusFileLayout.start } := by
  obtain ⟨left, hleft, hv⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := s.left) (y := 1#usize) (by
      have : s.left.val ≠ 0 := fun h => hl (UScalar.eq_of_val_eq h)
      scalar_tac))
  obtain ⟨after, hnext⟩ := part_last (pre ++ [b]) (by simp [hlen])
  obtain ⟨accounted, ha, -⟩ := ModbusFileScan.account_spec
    { s with part := after, left := left } (ModbusFileLayout.parsed (pre ++ [b]))
  refine ⟨left, accounted, after, by simpa using hv.1, ha, ?_⟩
  unfold modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte
  simp only [hl, ↓reduceIte, hleft, bind_ok, hp, part_byte pre b (by omega)]
  change layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next FF _ = _ at hnext
  simp only [hnext, bind_ok, uncurry_apply_pair, ha, ModbusFileLayout.parser_reset]

def Inv (s : modbus.FileReadScan) : Prop :=
  ∃ pre : Bytes, pre.length < 7 ∧ s.part = partAt pre

theorem partAt_nil : partAt [] = ModbusFileLayout.start := rfl

theorem byte_spec (s : modbus.FileReadScan) (hs : Inv s) (b : U8) :
    ∃ t, modbus.FileReadScan.Insts.Fictionet_codecParseBytewise.byte s b = ok t ∧ Inv t := by
  by_cases hl : s.left = 0#usize
  · exact ⟨s, byte_idle s b hl, hs⟩
  obtain ⟨pre, hlen, hp⟩ := hs
  by_cases hshort : pre.length < 6
  · obtain ⟨left, -, hb⟩ := byte_partial s pre b hp hshort hl
    exact ⟨_, hb, pre ++ [b], by simp; omega, rfl⟩
  · obtain ⟨left, accounted, after, -, -, hb⟩ := byte_last s pre b hp (by omega) hl
    exact ⟨_, hb, [], by simp, partAt_nil.symm⟩

local notation "BI" => modbus.FileReadScan.Insts.Fictionet_codecParseBytewise

def full (s : modbus.FileReadScan) : Bool := decide (s.left = 0#usize)

noncomputable def byte : modbus.FileReadScan → U8 → modbus.FileReadScan := byteMeaning BI

theorem lawful : LawfulOn BI full byte Inv where
  full_eq := fun s _ => ModbusFileScan.full_spec s
  byte_eq := by
    intro s hs b
    obtain ⟨t, ht, -⟩ := byte_spec s hs b
    rw [show byte s b = t from byteMeaning_of_eq BI s t b ht]
    exact ht
  run_eq := by
    intro s _ r _
    exact default_run_eq_byte full byte s r
  byte_inv := by
    intro s hs b
    obtain ⟨t, ht, hi⟩ := byte_spec s hs b
    rw [show byte s b = t from byteMeaning_of_eq BI s t b ht]
    exact hi

theorem full_false (s : modbus.FileReadScan) (h : 0 < s.left.val) : full s = false := by
  have hn : s.left ≠ 0#usize := by
    intro he
    have hz := congrArg UScalar.val he
    simp only [show (0#usize).val = 0 from rfl] at hz
    omega
  simp only [full, hn, decide_false]

theorem feed_short (bs : Bytes) : ∀ (s : modbus.FileReadScan) (pre : Bytes),
    s.part = partAt pre → pre.length + bs.length ≤ 6 → bs.length ≤ s.left.val →
    ∃ left, left.val = s.left.val - bs.length ∧
      feed full byte s bs =
        ({ s with part := partAt (pre ++ bs), left := left }, []) := by
  induction bs with
  | nil =>
    intro s pre hp _ _
    refine ⟨s.left, by simp, ?_⟩
    simp only [feed, List.append_nil]
    cases s
    simp_all
  | cons b bs ih =>
    intro s pre hp hlen hleft
    have hpos : 0 < s.left.val := by simp only [List.length_cons] at hleft; omega
    have hn : s.left ≠ 0#usize := by
      intro he
      have hz := congrArg UScalar.val he
      simp only [show (0#usize).val = 0 from rfl] at hz
      omega
    obtain ⟨left, hv, hb⟩ := byte_partial s pre b hp
      (by simp only [List.length_cons] at hlen; omega) hn
    obtain ⟨last, hlast, hf⟩ := ih
      { s with part := partAt (pre ++ [b]), left := left } (pre ++ [b]) rfl
      (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
      (by simp only [List.length_cons] at hleft; dsimp only; omega)
    refine ⟨last, ?_, ?_⟩
    · simp only at hlast
      simp only [List.length_cons]
      omega
    · rw [feed, full_false s hpos]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show byte s b = { s with part := partAt (pre ++ [b]), left := left }
        from byteMeaning_of_eq BI _ _ b hb, hf]
      simp only [List.append_assoc, List.singleton_append]

theorem feed_record (s : modbus.FileReadScan) (pre : Bytes) (b : U8)
    (hp : s.part = ModbusFileLayout.start) (hlen : pre.length = 6)
    (hleft : 7 ≤ s.left.val) :
    ∃ left accounted after,
      left.val = s.left.val - 7 ∧
      modbus.FileReadScan.account
        { s with part := after, left := left } (ModbusFileLayout.parsed (pre ++ [b])) =
          ok accounted ∧
      feed full byte s (pre ++ [b]) =
        ({ accounted with part := ModbusFileLayout.start }, []) := by
  obtain ⟨mid, hmid, hf⟩ := feed_short pre s []
    (by rw [partAt_nil]; exact hp) (by simp [hlen]) (by omega)
  simp only [List.nil_append] at hf
  let t : modbus.FileReadScan := { s with part := partAt pre, left := mid }
  have hn : t.left ≠ 0#usize := by
    intro he
    have hz := congrArg UScalar.val he
    change mid.val = 0 at hz
    omega
  obtain ⟨left, accounted, after, hv, ha, hb⟩ := byte_last t pre b rfl hlen hn
  refine ⟨left, accounted, after, ?_, ha, ?_⟩
  · change left.val = mid.val - 1 at hv
    omega
  · rw [feed_append full byte s _ pre [b] hf]
    have ht : full t = false := full_false t (by dsimp only [t]; omega)
    change feed full byte t [b] = _
    simp only [feed, ht, Bool.false_eq_true, ↓reduceIte]
    rw [show byte t b = { accounted with part := ModbusFileLayout.start }
      from byteMeaning_of_eq BI _ _ b hb]

theorem pull_spec (s : modbus.FileReadScan) (hs : Inv s) (sl : Slice U8) :
    ∃ tick t input,
      parse.pull BI
        (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
          parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
        s 0#u64 ⟨sl, 0#usize, Slice.len sl⟩ = ok (tick, t, input) ∧
      Inv t ∧ feed full byte s sl.val = (t, pieceHeld (fun s : Slice U8 => s) input) := by
  have hfifo := piece_fifo (fun s : Slice U8 => s)
    parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun s => borrowed_as_ref s)
  obtain ⟨tick, t, input, he, _, hm⟩ := pull_refines_on BI
    (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
    full byte (pieceHeld (fun s : Slice U8 => s)) (pieceValid (fun s : Slice U8 => s))
    Inv lawful hfifo s hs 0#u64 ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
  have hi := feed_inv full byte Inv lawful.byte_inv s
    (pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩) hs
  rw [hm] at hi
  refine ⟨tick, t, input, he, hi, ?_⟩
  have held : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
    simp [pieceHeld, List.slice]
  simpa only [held] using hm

def Budget (s : modbus.FileReadScan) (used : Nat) : Prop :=
  s.response_too_long = decide (245 < used) ∧
    (used ≤ 245 → s.response_left.val = 245 - used)

theorem account_budget (s : modbus.FileReadScan) (sub : modbus.FileReadSub)
    (used : Nat) (hs : Budget s used) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      Budget t (used + (2 + 2 * sub.quantity.val)) := by
  obtain ⟨t, ht, -, -, -, hleft, hover, -⟩ := ModbusFileScan.account_spec s sub
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hover]
    by_cases hc : s.response_left.val < 2 + 2 * sub.quantity.val
    · simp only [hc, ↓reduceIte]
      symm
      apply decide_eq_true
      by_cases hu : used ≤ 245
      · have := hs.2 hu; omega
      · omega
    · simp only [hc, ↓reduceIte, hs.1]
      congr 1
      apply propext
      constructor
      · omega
      · intro h
        by_contra hu
        have := hs.2 (by omega)
        omega
  · intro h
    have hu : used ≤ 245 := by omega
    have hrem := hs.2 hu
    have hc : ¬s.response_left.val < 2 + 2 * sub.quantity.val := by omega
    simp only [hc, ↓reduceIte] at hleft
    omega

theorem parsed_fields (r f1 f0 a1 a0 n1 n0 : U8) :
    let sub := ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]
    sub.reference = r ∧ sub.file.val = Modbus.be16 f1 f0 ∧
      sub.record.val = Modbus.be16 a1 a0 ∧ sub.quantity.val = Modbus.be16 n1 n0 := by
  dsimp only [ModbusFileLayout.parsed]
  constructor
  · apply UScalar.eq_of_val_eq
    simp only [uintOf_val, beNat, List.take_succ_cons, List.take_zero,
      List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_eq_of_lt r.hmax
  · simp only [ModbusHeader.field16_val, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, and_self]

def subView (sub : modbus.FileReadSub) : Modbus.FileReadSub :=
  ⟨sub.reference, sub.file.val, sub.record.val, sub.quantity.val⟩

theorem account_address (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      t.address_ok = (s.address_ok &&
        (Modbus.Request.readFileRecord [subView sub]).staticAddressOk) := by
  obtain ⟨t, ht, -, -, -, -, -, ha⟩ := ModbusFileScan.account_spec s sub
  refine ⟨t, ht, ?_⟩
  rw [ha]
  have hfile : (sub.file = 0#u16) ↔ sub.file.val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  have href : (sub.reference = 6#u8) ↔ sub.reference = Wire.byte 6 := Iff.rfl
  have hf : sub.file.val < 65536 := by have := sub.file.hmax; scalar_tac
  apply Bool.eq_iff_iff.mpr
  simp only [Modbus.Request.staticAddressOk, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, and_true,
    bne_iff_ne, ne_eq, hfile, href, UScalar.le_equiv, subView,
    show (9999#u16).val = 9999 from rfl]
  change _ ↔ (s.address_ok = true ∧
    (((sub.reference = Wire.byte 6 ∧ 1 ≤ sub.file.val) ∧ sub.file.val ≤ 65535) ∧
      sub.record.val ≤ 9999) ∧ sub.record.val + sub.quantity.val ≤ 10000)
  constructor
  · rintro ⟨⟨⟨⟨hs, hr⟩, hf0⟩, ha⟩, hn⟩
    exact ⟨hs, ⟨⟨⟨hr, by omega⟩, by omega⟩, ha⟩, hn⟩
  · rintro ⟨hs, ⟨⟨⟨hr, hfmin⟩, _⟩, ha⟩, hn⟩
    exact ⟨⟨⟨⟨hs, hr⟩, by omega⟩, ha⟩, hn⟩

theorem subView_parsed (r f1 f0 a1 a0 n1 n0 : U8) :
    subView (ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]) =
      ⟨r, Modbus.be16 f1 f0, Modbus.be16 a1 a0, Modbus.be16 n1 n0⟩ := by
  obtain ⟨hr, hf, ha, hn⟩ := parsed_fields r f1 f0 a1 a0 n1 n0
  simp only [subView, hr, hf, ha, hn]

theorem feed_subs (bs : Bytes) : ∀ subs,
    Modbus.parseReadSubs bs = some subs →
    ∀ (s : modbus.FileReadScan) (used : Nat),
      s.part = ModbusFileLayout.start → bs.length ≤ s.left.val → Budget s used →
      ∃ t, feed full byte s bs = (t, []) ∧
        t.part = ModbusFileLayout.start ∧ t.left.val = s.left.val - bs.length ∧
        t.layout_ok = s.layout_ok ∧ Budget t (used + ModbusFileSpec.charge subs) ∧
        t.address_ok = (s.address_ok && (Modbus.Request.readFileRecord subs).staticAddressOk) := by
  fun_induction Modbus.parseReadSubs bs with
  | case1 r f1 f0 a1 a0 n1 n0 rest ih =>
    intro subs h s used hp hleft hbudget
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    let head : Modbus.FileReadSub :=
      ⟨r, Modbus.be16 f1 f0, Modbus.be16 a1 a0, Modbus.be16 n1 n0⟩
    let sub := ModbusFileLayout.parsed [r, f1, f0, a1, a0, n1, n0]
    have hqty : sub.quantity.val = head.recordLength := (parsed_fields r f1 f0 a1 a0 n1 n0).2.2.2
    obtain ⟨left, accounted, after, hl, ha, hfeed⟩ :=
      feed_record s [r, f1, f0, a1, a0, n1] n0 hp rfl
        (by simp only [List.length_cons] at hleft; omega)
    let source := { s with part := after, left := left }
    have ha' : modbus.FileReadScan.account source sub = ok accounted := ha
    obtain ⟨a, hacc, hbud⟩ := account_budget source sub used hbudget
    have he : a = accounted := by simpa only [ok.injEq] using hacc.symm.trans ha'
    subst a
    obtain ⟨a, hacc, -, hleftAcc, hlayout, -, -, -⟩ := ModbusFileScan.account_spec source sub
    have he : a = accounted := by simpa only [ok.injEq] using hacc.symm.trans ha'
    subst a
    obtain ⟨a, hacc, haddress⟩ := account_address source sub
    have he : a = accounted := by simpa only [ok.injEq] using hacc.symm.trans ha'
    subst a
    let next := { accounted with part := ModbusFileLayout.start }
    obtain ⟨t, hf, hp', hl', hlay', hb', hadr'⟩ := ih tail ht next
      (used + (2 + 2 * sub.quantity.val)) rfl
      (by dsimp only [next]; rw [hleftAcc]; dsimp only [source];
          simp only [List.length_cons] at hleft; omega) hbud
    refine ⟨t, ?_, hp', ?_, hlay'.trans hlayout, ?_, ?_⟩
    · change feed full byte s
        (([r, f1, f0, a1, a0, n1] ++ [n0]) ++ rest) = _
      rw [feed_append full byte s next _ rest hfeed]
      exact hf
    · change t.left.val = accounted.left.val - rest.length at hl'
      rw [hleftAcc] at hl'
      change t.left.val = left.val - rest.length at hl'
      simp only [List.length_cons]
      omega
    · have he : used + (2 + 2 * sub.quantity.val) + ModbusFileSpec.charge tail =
          used + ModbusFileSpec.charge (head :: tail) := by
        simp only [ModbusFileSpec.charge, List.map_cons, List.sum_cons, hqty]
        omega
      rw [he] at hb'
      exact hb'
    · change t.address_ok = (accounted.address_ok &&
        (Modbus.Request.readFileRecord tail).staticAddressOk) at hadr'
      rw [hadr', haddress]
      simp only [source, sub, subView_parsed, Modbus.Request.staticAddressOk,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  | case2 =>
    intro subs h s used hp _ hb
    cases h
    refine ⟨s, rfl, hp, by simp, rfl, ?_, ?_⟩
    · simpa only [ModbusFileSpec.charge, List.map_nil, List.sum_nil, Nat.add_zero] using hb
    · simp only [Modbus.Request.staticAddressOk, List.all_nil, Bool.and_true]
  | case3 => intro subs h; cases h

#print axioms part_byte
#print axioms byte_partial
#print axioms byte_last
#print axioms byte_spec
#print axioms lawful
#print axioms feed_record
#print axioms pull_spec
#print axioms account_budget
#print axioms parsed_fields
#print axioms account_address
#print axioms feed_subs

end ModbusFileRead
