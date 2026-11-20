import CodecMeaning.RecordRead
import ModbusHeader

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning

namespace ModbusReadRange

local notation "RF" => modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "RL" => modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw
local notation "RW" => modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple

local notation "RangeEmpty" =>
  modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.EMPTY

abbrev Seen := modbus.ReadRange.CODEC.Seen
abbrev Parts := modbus.ReadRange.CODEC.Parts

def address : Field error.Flaw Seen Parts where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := ModbusHeader.wordStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := fun s v => { s with start := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.1
  put := fun pt p => (p, pt.2)

def quantity : Field error.Flaw Seen Parts where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := ModbusHeader.wordStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := fun s v => { s with quantity := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.2.1
  put := fun pt p => (pt.1, (p, ()))

def fields : List (Field error.Flaw Seen Parts) := [address, quantity]
def nothing : Seen := modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : modbus.ReadRange := ⟨s.start, s.quantity⟩

theorem range_values (v : modbus.ReadRange) :
    modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.values v =
      ok (v.start, v.quantity, ()) := rfl

theorem range_from_values (a q : U16) : (RW).from_values (a, q, ()) = ok ⟨a, q⟩ := rfl

theorem range_value (s : Seen) : (RF).value s = ok (value s) := rfl

theorem range_done : (RF).DONE = ok 2#usize := by
  simp [modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE,
    lift, ModbusHeader.place0, ModbusHeader.place1]
  rfl

theorem range_covered : (RF).COVERED = ok 0#u64 := by
  simp [modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED, lift, zero_shl_u32]

theorem range_parts : (RF).parts = ok
    ((ModbusHeader.wordStart, (ModbusHeader.wordStart, ())) : Parts) := by
  simp only [modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    int16_be_parser, bind_ok]
  rfl

theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (RF).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show modbus.ReadRange.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold modbus.ReadRange.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_full_at_zero _ _ _ pt a ha
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2 b hb

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (RF).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show modbus.ReadRange.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold modbus.ReadRange.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [quantity]

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (RF).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show modbus.ReadRange.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold modbus.ReadRange.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [quantity]

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record modbus.ReadRange error.Flaw Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (RF).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, ⟨⟩⟩, o⟩ := R
  simp only at ha
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  all_goals
    simp [modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field,
      settleAt, address, quantity, lift,
      at_place a 0#isize 0 (by simp) (by omega),
      at_place a 1#isize 1 (by simp) (by omega), ha]
    apply congrArg (Std.bind _)
    funext x
    obtain ⟨r, p⟩ := x
    cases r with
    | Ok o => cases o <;> simp [moved, uintOf_self]
    | Err e => rfl

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) (hg : fields[j]? = some g)
    (hij : i < j) (pt : Parts) (p : f.P) : g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | j <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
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
  all_goals dsimp only [address, quantity]
  all_goals first
    | exact u16_be_reads ModbusHeader.wordStart int16_be_parser
    | (intro l v n rest h; simp only [uintReads] at h; split_ifs at h)
    | exact Or.inl ⟨.nothing, by simp [uintReads]⟩
    | (intro v b; exact int16_shifted parse.Be.Insts.Fictionet_codecParseEndian v b)
    | (intro e; simp only [into_from, uint_flaw_from, bind_ok]; exact from_same _ _)

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, uint_next_none_repeat 2#usize _ _ p2 p3 hn⟩

theorem range_shape : Shape RW fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨2#usize, range_done, rfl⟩
  covered := ⟨0#u64, range_covered, covered_none (fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, range_parts, fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := range_value
  long := rfl

def rangeValue (l : Bytes) : modbus.ReadRange :=
  ⟨ModbusHeader.field16 l 0, ModbusHeader.field16 l 2⟩

def rangeReads (l : Bytes) : Verdict modbus.ReadRange error.Flaw :=
  if 4 ≤ l.length then .last (rangeValue l) 4
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem reads_eq (l : Bytes) : recordReads value Refusals.flaw fields nothing l = rangeReads l := by
  have hmax : 4 ≤ Usize.max := by scalar_tac
  have b0 := ModbusHeader.beNat2 l 0
  have b2 := ModbusHeader.beNat2 l 2
  simp only [List.drop_zero] at b0
  by_cases h2 : 2 ≤ l.length
  · have hne : l ≠ [] := by intro h; subst h; simp at h2
    by_cases h4 : 4 ≤ l.length
    · simp [recordReads, fields, readFields_nil, readFields_plain, address, quantity,
        uintReads, h2, show 2 ≤ l.length - 2 by omega, rangeReads, h4, after, capped,
        b0, b2, List.drop_drop, rangeValue, ModbusHeader.field16, value, hmax]
    · simp [recordReads, fields, readFields_plain, address, quantity,
        uintReads, h2, show ¬ 2 ≤ l.length - 2 by omega,
        rangeReads, h4, after, capped, b0, endWith, endRest, hne,
        show l.length ≤ Usize.max by omega, uintFlaw]
      by_cases hk : l.length ≤ 2 <;> simp [hk]
  · simp [recordReads, fields, readFields_plain, address,
      uintReads, h2, rangeReads, show ¬ 4 ≤ l.length by omega, capped, endWith, endRest,
      show l.length ≤ Usize.max by omega]
    by_cases hl : l = [] <;> simp [hl, uintFlaw]

theorem range_reads (s : layout.Record modbus.ReadRange error.Flaw Seen Parts)
    (hs : (RL).parser = ok s) : (layoutParser RL).ReadsFrom s rangeReads := by
  have h := record_reads RW fields value Refusals.flaw nothing range_shape s hs
  rw [show recordReads value Refusals.flaw fields nothing = rangeReads from funext reads_eq] at h
  exact h

theorem range_read_sound : ReadSound (RL).read (rangeReads) := by
  apply Gives.sound
  intro bytes
  rw [← reads_eq]
  show Gives (modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes) _
  unfold modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read
  have hopen : modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.OPENS = ok 0#u64 := by
    simp [modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of RW RangeEmpty
    ((RangeEmpty).start, (RangeEmpty).quantity, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size))
  rw [show modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.size
      RangeEmpty = layout.record_size RW RangeEmpty
      from rfl, hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
      tuple_read_gives bytes a1)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, he⟩
  simp only at he h0 h1
  change Gives (Std.bind (modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values (v0, v1, ())) (fun h => ok (some (h, e)))) _
  rw [show modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values
      (v0, v1, ()) = ok (⟨v0, v1⟩ : modbus.ReadRange) from rfl, bind_ok]
  refine ⟨some ((⟨v0, v1⟩ : modbus.ReadRange), e), rfl, ?_⟩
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
  change readFields value Refusals.flaw [address, quantity] nothing true 0 0 bytes.val = _
  refine readFields_plain_last value Refusals.flaw address _ _ _ _ _ _
    rfl (fun _ _ => rfl) v0 n0.val ?_ ?_ _ _ ?_
  · simpa only [address, quantity,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, List.drop_zero] using h0
  · rfl
  refine readFields_plain_last value Refusals.flaw quantity _ _ _ _ _ _
    rfl (fun _ _ => rfl) v1 n1.val ?_ ?_ _ _ ?_
  · simpa only [address, quantity,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h1
  · rfl
  simp [readFields_nil, value, address, quantity]

open ModbusRecordRead in
/-- On four bytes or more, the slice read gives the range. -/
theorem range_read_some (bytes : Slice U8) (h : 4 ≤ bytes.val.length) :
    GivesSome ((RL).read bytes) := by
  show GivesSome (modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes)
  unfold modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read
  have hopen : modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.OPENS = ok 0#u64 := by
    simp [modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.OPENS, lift, zero_shl_u32]
  rw [hopen, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of RW RangeEmpty
    ((RangeEmpty).start, (RangeEmpty).quantity, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size))
  rw [show modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.size
      RangeEmpty = layout.record_size RW RangeEmpty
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
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a1 _ =>
    tuple_read_some bytes a1
  rcases w with ⟨⟨v0, v1, ⟨⟩⟩, e⟩
  rw [ModbusRecordRead.pair_read_proj, hw, bind_ok]
  change GivesSome (Std.bind (modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values (v0, v1, ())) (fun h => ok (some (h, e))))
  rw [show modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values
      (v0, v1, ()) = ok (⟨v0, v1⟩ : modbus.ReadRange) from rfl, bind_ok]
  exact ⟨_, rfl⟩

/-- On four bytes or more, the slice read gives the range the parser reads,
and its four bytes. -/
theorem range_read_eq (bytes : Slice U8) (h : 4 ≤ bytes.val.length) :
    modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes =
      ok (some (rangeValue bytes.val, 4#usize)) := by
  obtain ⟨v, n, hw, hd⟩ := ModbusRecordRead.read_of_some range_read_sound bytes
    (range_read_some bytes h)
  simp only [rangeReads, h, ↓reduceIte, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 4#usize from UScalar.eq_of_val_eq hn.symm] at hw
  exact hw

/-- On fewer than four bytes, it gives nothing. -/
theorem range_read_short (bytes : Slice U8) (h : bytes.val.length < 4) :
    modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes = ok none :=
  ModbusRecordRead.read_none range_read_sound bytes (by
    intro v n
    simp [rangeReads, show ¬ 4 ≤ bytes.val.length by omega])

#print axioms range_read_eq
#print axioms range_read_short

theorem range_start : ∃ s, (RL).parser = ok s := by
  exact range_shape.new_total

theorem range_emitter (v : modbus.ReadRange) (bytes : Slice U8) :
    EmitsAs (RL).emitEmitInst ((RL).emitter v bytes)
      (.Ok (beBytes 2 v.start.val ++ beBytes 2 v.quantity.val)) := by
  have hc := emits_cons _ id (from_same _) _ _ v.start _ bytes _ _
    (int16_be_emitter v.start bytes)
    (emits_last _ id (from_same _) _ v.quantity bytes _ (int16_be_emitter v.quantity bytes))
  simp only [mapRefusal, thenOutcome] at hc
  change EmitsAs _ (modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.emitter v bytes) _
  unfold modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.emitter
  rw [range_values, bind_ok]
  exact hc

theorem range_clone (v : modbus.ReadRange) : modbus.ReadRange.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) : modbus.ReadRange.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem range_assert_fields (v : modbus.ReadRange) :
    modbus.ReadRange.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem range_eq (v w : modbus.ReadRange) :
    ∃ r, modbus.ReadRange.Insts.CoreCmpPartialEqReadRange.eq v w = ok r ∧ (r = true ↔ v = w) := by
  obtain ⟨a, q⟩ := v
  obtain ⟨a', q'⟩ := w
  by_cases ha : a = a' <;>
    simp [modbus.ReadRange.Insts.CoreCmpPartialEqReadRange.eq, ha, modbus.ReadRange.mk.injEq]

#print axioms range_read_sound
#print axioms range_reads
#print axioms range_emitter

end ModbusReadRange
