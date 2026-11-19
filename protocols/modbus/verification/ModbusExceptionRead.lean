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

abbrev Seen := modbus.ExceptionPdu.CODEC.Seen
abbrev Parts := modbus.ExceptionPdu.CODEC.Parts

def function : Field error.Flaw Seen Parts where
  L := U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := ModbusHeader.byteStart
  reads := uintReads 1#usize beNat 255 (uintOf .U8)
  into := uintFlaw
  set := fun s v => { s with function := v }
  rule := fun s => if 128 ≤ s.function.val then none else some .Tag
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.1
  put := fun pt p => (p, pt.2)

def code : Field error.Flaw Seen Parts where
  L := U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := ModbusHeader.byteStart
  reads := uintReads 1#usize beNat 255 (uintOf .U8)
  into := uintFlaw
  set := fun s v => { s with code := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.2.1
  put := fun pt p => (pt.1, (p, ()))

def fields : List (Field error.Flaw Seen Parts) := [function, code]
def nothing : Seen := modbus.ExceptionPdu.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : modbus.ExceptionPdu := ⟨s.function, s.code⟩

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

theorem full_at_spec (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (EF).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_full_at_zero _ _ _ pt a ha
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2 b hb

theorem byte_at_spec (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (EF).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [code]

theorem run_at_spec (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (EF).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold modbus.ExceptionPdu.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [code]

theorem settle_spec (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record modbus.ExceptionPdu error.Flaw Seen Parts) (ending : Bool)
    (ha : R.at.val = i) : (EF).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, ⟨⟩⟩, o⟩ := R
  simp only at ha
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  all_goals
    simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field,
      settleAt, function, code, lift,
      at_place a 0#isize 0 (by simp) (by omega),
      at_place a 1#isize 1 (by simp) (by omega), ha]
    apply congrArg (Std.bind _)
    funext x
    obtain ⟨r, p⟩ := x
    cases r with
    | Ok o =>
      cases o <;> simp [moved, uintOf_self]
      all_goals split_ifs <;> simp_all
    | Err e => rfl

theorem later_spec (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) (hg : fields[j]? = some g)
    (hij : i < j) (pt : Parts) (p : f.P) : g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | j <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)

theorem laws_spec (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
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
  all_goals dsimp only [function, code]
  all_goals first
    | exact u8_reads ModbusHeader.byteStart u8_parser
    | (intro l v n rest h; simp only [uintReads] at h; split_ifs at h)
    | exact Or.inl ⟨.nothing, by simp [uintReads]⟩
    | (intro v b; exact u8_shifted v b)
    | (intro e; simp only [into_from, uint_flaw_from, bind_ok]; exact from_same _ _)

theorem first_nothing_spec (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f)
    (p2 p3 : f.P) (hs : f.parser.stop f.start = ok (.Ok (), p2))
    (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, uint_next_none_repeat 1#usize _ _ p2 p3 hn⟩

theorem shape : Shape EW fields value Refusals.flaw nothing where
  fields := laws_spec
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing_spec
  done := ⟨2#usize, done_spec, rfl⟩
  covered := ⟨0#u64, covered_spec, covered_none (fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, parts_spec, fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_spec
  full_at := full_at_spec
  byte_at := byte_at_spec
  run_at := run_at_spec
  settle := settle_spec
  value := value_spec
  long := rfl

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
  | nil => simp [reads, recordReads, fields, readFields_plain, function, uintReads, capped,
      endWith]
  | cons f rest =>
    have hfv : f.val ≤ 255 := by have := f.hmax; scalar_tac
    have hbyte : beNat [f] = f.val := by simp [beNat]
    have hf : uintOf .U8 f.val = f := by
      apply UScalar.eq_of_val_eq
      simp [uintOf_val, Nat.mod_eq_of_lt (val_lt f)]
    by_cases h : f.val < 128
    · simp [reads, h, recordReads, fields, readFields_plain, function,
        uintReads, capped, hbyte, hf, hfv, show ¬128 ≤ f.val by omega, hmax1]
    · cases rest with
      | nil =>
        simp [reads, h, recordReads, fields, readFields_plain, function, code,
          uintReads, capped, after, hbyte, hf, hfv, show 128 ≤ f.val by omega,
          endWith, show Usize.max ≠ 0 by omega]
      | cons c rest =>
        have hc : uintOf .U8 c.val = c := by
          apply UScalar.eq_of_val_eq
          simp [uintOf_val, Nat.mod_eq_of_lt (val_lt c)]
        have hcv : c.val ≤ 255 := by have := c.hmax; scalar_tac
        simp [reads, h, recordReads, fields, readFields_plain, readFields_nil, function,
          code, uintReads, capped, after, value, hf, hc, hfv, hcv,
          show 128 ≤ f.val by omega, hmax, beNat]

theorem parser_spec : ∃ s, (EL).parser = ok s := shape.new_total

theorem parser_reads (s : layout.Record modbus.ExceptionPdu error.Flaw Seen Parts)
    (hs : (EL).parser = ok s) : (layoutParser EL).ReadsFrom s reads := by
  have h := record_reads EW fields value Refusals.flaw nothing shape s hs
  rw [show recordReads value Refusals.flaw fields nothing = reads from funext reads_spec] at h
  exact h

theorem exception_pdu_read_sound : ReadSound (EL).read (reads) := by
  apply Gives.sound
  intro bytes
  rw [← reads_spec]
  show Gives (modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.read bytes) _
  unfold modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.read
  have hopen : modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.OPENS = ok 0#u64 := by
    simp [modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of EW ExceptionEmpty
    ((ExceptionEmpty).function, (ExceptionEmpty).code, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (u8_size (ExceptionEmpty).function).1
      (wires_pair_size _ _ _ _ _ _ (u8_size (ExceptionEmpty).code).1 wires_unit_size))
  rw [show modbus.ExceptionPdu.Insts.Fictionet_codecLayoutLayoutAExceptionPduFlawRecordExceptionPduFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.size
      ExceptionEmpty = layout.record_size EW ExceptionEmpty
      from rfl, hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
      pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
      tuple_read_gives bytes a1)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, he⟩
  simp only at he h0 h1
  change Gives (ite (v0 ≥ 128#u8) _ _) _
  by_cases hrule : v0 ≥ 128#u8
  swap
  · simp only [hrule, ↓reduceIte]
    exact gives_none _
  simp only [hrule, ↓reduceIte]
  rw [show modbus.ExceptionPdu.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.from_values
      (v0, v1, ()) = ok (⟨v0, v1⟩ : modbus.ExceptionPdu) from rfl, bind_ok]
  refine ⟨some ((⟨v0, v1⟩ : modbus.ExceptionPdu), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  have hsum : e.val = n0.val + (n1.val + 0) := by
    subst he
    simp at e0
    omega
  have hp0 : a0.val = n0.val := by simp at e0; omega
  rw [hp0] at h1
  rw [hsum]
  apply recordReads_last
  · rw [← hsum]
    have := e.hmax
    scalar_tac
  change readFields value Refusals.flaw [function, code] nothing true 0 0 bytes.val = _
  refine readFields_plain_last value Refusals.flaw function _ _ _ _ _ _
    rfl (fun _ _ => rfl) v0 n0.val ?_ ?_ _ _ ?_
  · simpa only [function, code,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, List.drop_zero] using h0
  · have hr : 128 ≤ v0.val := by simpa using hrule
    simp [function, hr]
  refine readFields_plain_last value Refusals.flaw code _ _ _ _ _ _
    rfl (fun _ _ => rfl) v1 n1.val ?_ ?_ _ _ ?_
  · simpa only [function, code,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h1
  · rfl
  simp [readFields_nil, value, function, code]

#print axioms exception_pdu_read_sound
#print axioms parser_reads
#print axioms shape
#print axioms nothing_spec
#print axioms opens_spec
#print axioms parts_past
#print axioms size_spec
#print axioms shifted_spec
#print axioms show_total

end ModbusExceptionRead
