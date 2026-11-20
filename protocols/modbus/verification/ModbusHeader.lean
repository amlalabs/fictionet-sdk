import ModbusRecordRead
import CodecMeaning.RecordRead
import CodecMeaning.Record
import CodecMeaning.Uint
import CodecMeaning.Counted
import CodecMeaning.Fields
import FictionetProtoModbus

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning

namespace ModbusHeader

local notation "HF" => modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "HL" => modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw
local notation "HW" => modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple

local notation "HeaderEmpty" =>
  modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.EMPTY

abbrev Seen := modbus.Header.CODEC.Seen
abbrev Parts := modbus.Header.CODEC.Parts

def wordStart : parse.Uint parse.Be U16 2#usize :=
  ⟨0#u64, 0#usize, false, none, ()⟩
def byteStart : parse.Uint parse.Be U8 1#usize :=
  ⟨0#u64, 0#usize, false, none, ()⟩

def transaction : Field error.Flaw Seen Parts where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := wordStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := fun s v => { s with transaction := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.1
  put := fun pt p => (p, pt.2)

def protocol : Field error.Flaw Seen Parts where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := wordStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := fun s v => { s with protocol := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.2.1
  put := fun pt p => (pt.1, (p, pt.2.2))

def length : Field error.Flaw Seen Parts where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := wordStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := fun s v => { s with length := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.2.2.1
  put := fun pt p => (pt.1, (pt.2.1, (p, pt.2.2.2)))

def unit : Field error.Flaw Seen Parts where
  L := U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := byteStart
  reads := uintReads 1#usize beNat 255 (uintOf .U8)
  into := uintFlaw
  set := fun s v => { s with unit := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.2.2.2.1
  put := fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (p, ()))))

def fields : List (Field error.Flaw Seen Parts) := [transaction, protocol, length, unit]
def nothing : Seen := modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : modbus.Header := ⟨s.transaction, s.protocol, s.length, s.unit⟩

theorem header_values (v : modbus.Header) :
    modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.values v =
      ok (v.transaction, v.protocol, v.length, v.unit, ()) := rfl

theorem header_from_values (t p l : U16) (u : U8) :
    (HW).from_values (t, p, l, u, ()) = ok ⟨t, p, l, u⟩ := rfl

theorem header_value (s : Seen) : (HF).value s = ok (value s) := rfl

theorem place0 : IScalar.hcast .Usize 0#isize = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem place1 : IScalar.hcast .Usize 1#isize = 1#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place2 : IScalar.hcast .Usize 2#isize = 2#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place3 : IScalar.hcast .Usize 3#isize = 3#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])

theorem header_done : (HF).DONE = ok 4#usize := by
  simp [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift,
    place0, place1, place2, place3]
  rfl

theorem header_covered : (HF).COVERED = ok 0#u64 := by
  simp [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED, lift,
    zero_shl_u32]

theorem header_parts : (HF).parts = ok
    ((wordStart, (wordStart, (wordStart, (byteStart, ())))) : Parts) := by
  simp only [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    int16_be_parser, u8_parser, bind_ok]
  rfl

theorem settle_transaction (R : layout.Record modbus.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 0) :
    (HF).settle_field R ending = settleAt transaction Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1⟩, o⟩ := R
  simp only at ha
  simp [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    transaction, lift,
    at_place a 0#isize 0 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem settle_protocol (R : layout.Record modbus.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 1) :
    (HF).settle_field R ending = settleAt protocol Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2⟩, o⟩ := R
  simp only at ha
  simp [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    protocol, lift,
    at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem settle_length (R : layout.Record modbus.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 2) :
    (HF).settle_field R ending = settleAt length Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, p3⟩, o⟩ := R
  simp only at ha
  simp [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    length, lift,
    at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega),
    at_place a 2#isize 2 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem settle_unit (R : layout.Record modbus.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 3) :
    (HF).settle_field R ending = settleAt unit Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, p3, ⟨⟩⟩, o⟩ := R
  simp only at ha
  simp [modbus.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    unit, lift,
    at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega),
    at_place a 2#isize 2 (by simp) (by omega), at_place a 3#isize 3 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (HF).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show modbus.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold modbus.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_full_at_zero _ _ _ pt a ha
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2 b hb
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 1 ha
    obtain ⟨c, hc, h2⟩ := pair_full_at_succ _ _ _ pt.2 b 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2.2 c hc
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 2 ha
    obtain ⟨c, hc, h2⟩ := pair_full_at_succ _ _ _ pt.2 b 1 hb
    obtain ⟨d, hd, h3⟩ := pair_full_at_succ _ _ _ pt.2.2 c 0 hc
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h3]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2.2.2 d hd

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (HF).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show modbus.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold modbus.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [protocol]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 1 ha
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2 c x hc]
    simp [length]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 2 ha
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 1 hb
    obtain ⟨d, hd, h3⟩ := pair_byte_at_succ _ _ _ pt.2.2 c x 0 hc
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h3]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2.2 d x hd]
    simp [unit]

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (HF).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show modbus.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold modbus.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [protocol]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 1 ha
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2 c bytes used limit hc]
    simp [length]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 2 ha
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 1 hb
    obtain ⟨d, hd, h3⟩ := pair_run_at_succ _ _ _ pt.2.2 c bytes used limit 0 hc
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h3]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2.2 d bytes used limit hd]
    simp [unit]

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) (hg : fields[j]? = some g)
    (hij : i < j) (pt : Parts) (p : f.P) : g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | j <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record modbus.Header error.Flaw Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (HF).settle_field R ending = settleAt f Refusals.flaw R ending := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact settle_transaction R ending ha
  · exact settle_protocol R ending ha
  · exact settle_length R ending ha
  · exact settle_unit R ending ha

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  all_goals refine {
    reads := ?_
    single := ?_
    opens := ?_
    shifted := ?_
    into := ?_
    cut := from_same _ _
    long := from_same _ _
    short := fun h => by cases h
    ends_full := fun h => by cases h
    get_put := fun _ _ => rfl
    put_get := fun _ => rfl
    put_put := fun _ _ _ => rfl }
  all_goals dsimp only [transaction, protocol, length, unit]
  all_goals first
    | exact u16_be_reads wordStart int16_be_parser
    | exact u8_reads byteStart u8_parser
    | (intro l v n rest h; simp only [uintReads] at h; split_ifs at h)
    | exact Or.inl ⟨.nothing, by simp [uintReads]⟩
    | (intro v b; exact int16_shifted parse.Be.Insts.Fictionet_codecParseEndian v b)
    | (intro v b; exact u8_shifted v b)
    | (intro e; simp only [into_from, uint_flaw_from, bind_ok]; exact from_same _ _)

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, uint_next_none_repeat 2#usize _ _ p2 p3 hn⟩

theorem header_shape : Shape HW fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨4#usize, header_done, rfl⟩
  covered := ⟨0#u64, header_covered, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, header_parts, fun i f hf => by
    rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := header_value
  long := rfl

def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))
def headerValue (l : Bytes) : modbus.Header :=
  ⟨field16 l 0, field16 l 2, field16 l 4, uintOf .U8 (beNat ((l.drop 6).take 1))⟩

def headerReads (l : Bytes) : Verdict modbus.Header error.Flaw :=
  if 7 ≤ l.length then .last (headerValue l) 7
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem beNat2 (l : Bytes) (k : Nat) : beNat ((l.drop k).take 2) ≤ 65535 := by
  have hn := beNat_lt ((l.drop k).take 2)
  have h2 : ((l.drop k).take 2).length ≤ 2 := by simp
  have : 256 ^ ((l.drop k).take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
  omega

theorem field16_val (l : Bytes) (k : Nat) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have := beNat2 l k
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem reads_eq (l : Bytes) : recordReads value Refusals.flaw fields nothing l = headerReads l := by
  have hmax : 7 ≤ Usize.max := by scalar_tac
  have b0 := beNat2 l 0
  have b2 := beNat2 l 2
  have b4 := beNat2 l 4
  simp only [List.drop_zero] at b0
  have b6 : beNat ((l.drop 6).take 1) ≤ 255 := by
    have hb := beNat_lt ((l.drop 6).take 1)
    have hn : ((l.drop 6).take 1).length ≤ 1 := by simp
    have : 256 ^ ((l.drop 6).take 1).length ≤ 256 ^ 1 := Nat.pow_le_pow_right (by omega) hn
    omega
  by_cases h2 : 2 ≤ l.length
  · have hne : l ≠ [] := by intro h; subst h; simp at h2
    by_cases h4 : 4 ≤ l.length
    · by_cases h6 : 6 ≤ l.length
      · by_cases h7 : 7 ≤ l.length
        · simp [recordReads, fields, readFields_nil, readFields_plain, transaction, protocol, length, unit,
            uintReads, h2,
            show 2 ≤ l.length - 2 by omega, show 2 ≤ l.length - 4 by omega,
            show 1 ≤ l.length - 6 by omega, headerReads, h7, after, capped,
            b0, b2, b4, b6, List.drop_drop, headerValue, field16, value, hmax]
        · simp [recordReads, fields, readFields_plain, transaction, protocol, length, unit,
            uintReads, h2,
            show 2 ≤ l.length - 2 by omega, show 2 ≤ l.length - 4 by omega,
            show ¬ 1 ≤ l.length - 6 by omega, headerReads, h7, after, capped,
            b0, b2, b4, List.drop_drop, endWith, endRest, hne,
            show l.length ≤ Usize.max by omega, uintFlaw]
          by_cases hk : l.length ≤ 6 <;> simp [hk]
      · simp [recordReads, fields, readFields_plain, transaction, protocol, length, unit,
          uintReads, h2,
          show 2 ≤ l.length - 2 by omega, show ¬ 2 ≤ l.length - 4 by omega,
          headerReads, show ¬ 7 ≤ l.length by omega, after, capped,
          b0, b2, List.drop_drop, endWith, endRest, hne,
          show l.length ≤ Usize.max by omega, uintFlaw]
        by_cases hk : l.length ≤ 4 <;> simp [hk]
    · simp [recordReads, fields, readFields_plain, transaction, protocol, length, unit,
        uintReads, h2,
        show ¬ 2 ≤ l.length - 2 by omega, headerReads, show ¬ 7 ≤ l.length by omega,
        after, capped, b0, endWith, endRest, hne, show l.length ≤ Usize.max by omega, uintFlaw]
      by_cases hk : l.length ≤ 2 <;> simp [hk]
  · simp [recordReads, fields, readFields_plain, transaction,
      uintReads, h2, headerReads, show ¬ 7 ≤ l.length by omega, capped, endWith, endRest,
      show l.length ≤ Usize.max by omega]
    by_cases hl : l = [] <;> simp [hl, uintFlaw]

theorem header_reads (s : layout.Record modbus.Header error.Flaw Seen Parts)
    (hs : (HL).parser = ok s) : (layoutParser HL).ReadsFrom s headerReads := by
  have h := record_reads HW fields value Refusals.flaw nothing header_shape s hs
  rw [show recordReads value Refusals.flaw fields nothing = headerReads from funext reads_eq] at h
  exact h

theorem header_read_sound : ReadSound (HL).read (headerReads) := by
  apply Gives.sound
  intro bytes
  rw [← reads_eq]
  show Gives (modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes) _
  unfold modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read
  have hopen : modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.OPENS = ok 0#u64 := by
    simp [modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of HW HeaderEmpty
    ((HeaderEmpty).transaction, (HeaderEmpty).protocol, (HeaderEmpty).length, (HeaderEmpty).unit, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).unit).1 wires_unit_size))))
  rw [show modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.size
      HeaderEmpty = layout.record_size HW HeaderEmpty
      from rfl, hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a1 _ fun a2 =>
      pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes a2 _ fun a3 =>
      tuple_read_gives bytes a3)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, v3, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, n2, a2, h2, e2, n3, a3, h3, e3, he⟩
  simp only at he h0 h1 h2 h3
  change Gives (Std.bind (modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.from_values (v0, v1, v2, v3, ())) (fun h => ok (some (h, e)))) _
  rw [show modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.from_values
      (v0, v1, v2, v3, ()) = ok (⟨v0, v1, v2, v3⟩ : modbus.Header) from rfl, bind_ok]
  refine ⟨some ((⟨v0, v1, v2, v3⟩ : modbus.Header), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  have hsum : e.val = n0.val + (n1.val + (n2.val + (n3.val + 0))) := by
    subst he
    simp at e0
    omega
  have hp0 : a0.val = n0.val := by simp at e0; omega
  rw [hp0] at h1
  have hp1 : a1.val = n0.val + n1.val := by simp at e0; omega
  rw [hp1] at h2
  have hp2 : a2.val = n0.val + n1.val + n2.val := by simp at e0; omega
  rw [hp2] at h3
  rw [hsum]
  apply recordReads_last
  · rw [← hsum]
    have := e.hmax
    scalar_tac
  change readFields value Refusals.flaw [transaction, protocol, length, unit] nothing true 0 0 bytes.val = _
  refine readFields_plain_last value Refusals.flaw transaction _ _ _ _ _ _
    rfl (fun _ _ => rfl) v0 n0.val ?_ ?_ _ _ ?_
  · simpa only [transaction, protocol, length, unit,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, List.drop_zero] using h0
  · rfl
  refine readFields_plain_last value Refusals.flaw protocol _ _ _ _ _ _
    rfl (fun _ _ => rfl) v1 n1.val ?_ ?_ _ _ ?_
  · simpa only [transaction, protocol, length, unit,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h1
  · rfl
  refine readFields_plain_last value Refusals.flaw length _ _ _ _ _ _
    rfl (fun _ _ => rfl) v2 n2.val ?_ ?_ _ _ ?_
  · simpa only [transaction, protocol, length, unit,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h2
  · rfl
  refine readFields_plain_last value Refusals.flaw unit _ _ _ _ _ _
    rfl (fun _ _ => rfl) v3 n3.val ?_ ?_ _ _ ?_
  · simpa only [transaction, protocol, length, unit,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h3
  · rfl
  simp [readFields_nil, value, transaction, protocol, length, unit, Nat.add_assoc]

open ModbusRecordRead in
/-- On seven bytes or more, the slice read gives the header. -/
theorem header_read_some (bytes : Slice U8) (h : 7 ≤ bytes.val.length) :
    GivesSome ((HL).read bytes) := by
  show GivesSome (modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes)
  unfold modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read
  have hopen : modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.OPENS = ok 0#u64 := by
    simp [modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of HW HeaderEmpty
    ((HeaderEmpty).transaction, (HeaderEmpty).protocol, (HeaderEmpty).length, (HeaderEmpty).unit, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).unit).1 wires_unit_size))))
  rw [show modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.size
      HeaderEmpty = layout.record_size HW HeaderEmpty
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
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a0 h0 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a0 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a1 h1 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a1 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a2 h2 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a2 1#usize
      (fun s hs => u8_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a3 _ =>
    tuple_read_some bytes a3
  rcases w with ⟨⟨v0, v1, v2, v3, ⟨⟩⟩, e⟩
  rw [ModbusRecordRead.pair_read_proj, hw, bind_ok]
  change GivesSome (Std.bind (modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.from_values (v0, v1, v2, v3, ())) (fun h => ok (some (h, e))))
  rw [show modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.from_values
      (v0, v1, v2, v3, ()) = ok (⟨v0, v1, v2, v3⟩ : modbus.Header) from rfl, bind_ok]
  exact ⟨_, rfl⟩

/-- On seven bytes or more, the slice read gives the header the parser
reads, and its seven bytes. -/
theorem header_read_eq (bytes : Slice U8) (h : 7 ≤ bytes.val.length) :
    modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes =
      ok (some (headerValue bytes.val, 7#usize)) := by
  obtain ⟨v, n, hw, hd⟩ := ModbusRecordRead.read_of_some header_read_sound bytes
    (header_read_some bytes h)
  simp only [headerReads, h, ↓reduceIte, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 7#usize from UScalar.eq_of_val_eq hn.symm] at hw
  exact hw

/-- On fewer than seven bytes, it gives nothing. -/
theorem header_read_short (bytes : Slice U8) (h : bytes.val.length < 7) :
    modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes = ok none :=
  ModbusRecordRead.read_none header_read_sound bytes (by
    intro v n
    simp [headerReads, show ¬ 7 ≤ bytes.val.length by omega])

#print axioms header_read_eq
#print axioms header_read_short

theorem header_emitter (v : modbus.Header) (bytes : Slice U8) :
    EmitsAs (HL).emitEmitInst ((HL).emitter v bytes)
      (.Ok (beBytes 2 v.transaction.val ++ (beBytes 2 v.protocol.val ++
        (beBytes 2 v.length.val ++ beBytes 1 v.unit.val)))) := by
  have hc := emits_cons _ id (from_same _) _ _ v.transaction _ bytes _ _
    (int16_be_emitter v.transaction bytes)
    (emits_cons _ id (from_same _) _ _ v.protocol _ bytes _ _
      (int16_be_emitter v.protocol bytes)
      (emits_cons _ id (from_same _) _ _ v.length _ bytes _ _
        (int16_be_emitter v.length bytes)
        (emits_last _ id (from_same _) _ v.unit bytes _ (u8_emitter v.unit bytes))))
  simp only [mapRefusal, thenOutcome] at hc
  change EmitsAs _ (modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.emitter v bytes) _
  unfold modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.emitter
  rw [header_values, bind_ok]
  exact hc

theorem header_clone (v : modbus.Header) : modbus.Header.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) : modbus.Header.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem header_assert_fields (v : modbus.Header) :
    modbus.Header.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl

theorem header_eq (v w : modbus.Header) :
    ∃ r, modbus.Header.Insts.CoreCmpPartialEqHeader.eq v w = ok r ∧ (r = true ↔ v = w) := by
  obtain ⟨t, p, l, u⟩ := v
  obtain ⟨t', p', l', u'⟩ := w
  by_cases ht : t = t' <;> by_cases hp : p = p' <;> by_cases hl : l = l' <;>
    simp [modbus.Header.Insts.CoreCmpPartialEqHeader.eq, ht, hp, hl, modbus.Header.mk.injEq]

#print axioms header_read_sound
#print axioms header_reads
#print axioms header_emitter

end ModbusHeader
