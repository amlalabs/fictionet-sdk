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

abbrev Seen := modbus.MaskWrite.CODEC.Seen
abbrev Parts := modbus.MaskWrite.CODEC.Parts

def word (set : Seen → U16 → Seen)
    (get : Parts → parse.Uint parse.Be U16 2#usize)
    (put : Parts → parse.Uint parse.Be U16 2#usize → Parts) :
    Field error.Flaw Seen Parts where
  L := layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := ModbusHeader.wordStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := uintFlaw
  set := set
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := get
  put := put

def address := word (fun s v => { s with address := v })
  (fun p => p.1) (fun p v => (v, p.2))
def andMask := word (fun s v => { s with and_mask := v })
  (fun p => p.2.1) (fun p v => (p.1, v, p.2.2))
def orMask := word (fun s v => { s with or_mask := v })
  (fun p => p.2.2.1) (fun p v => (p.1, p.2.1, v, ()))

def fields : List (Field error.Flaw Seen Parts) := [address, andMask, orMask]
def nothing : Seen := modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : modbus.MaskWrite := ⟨s.address, s.and_mask, s.or_mask⟩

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

theorem full_at_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (pt : Parts) (a : Usize) (ha : a.val = i) :
    (MF).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_full_at_zero _ _ _ pt a ha
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2 b hb
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 1 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_full_at_succ _ _ _ pt.2 b 0 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2.2 c hc

theorem byte_at_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (MF).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [andMask, word]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 1 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 0 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2 c x hc]
    simp [orMask, word]

theorem run_at_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (pt : Parts) (a : Usize)
    (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (MF).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold modbus.MaskWrite.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [andMask, word]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 1 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 0 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2 c bytes used limit hc]
    simp [orMask, word]

theorem settle_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (R : layout.Record modbus.MaskWrite error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = i) :
    (MF).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, ⟨⟩⟩, o⟩ := R
  simp only at ha
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  all_goals
    simp [modbus.MaskWrite.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field,
      settleAt, address, andMask, orMask, word, lift,
      at_place a 0#isize 0 (by simp) (by omega),
      at_place a 1#isize 1 (by simp) (by omega),
      at_place a 2#isize 2 (by simp) (by omega), ha]
    apply congrArg (Std.bind _)
    funext x
    obtain ⟨r, p⟩ := x
    cases r with
    | Ok o => cases o <;> simp [moved, uintOf_self]
    | Err e => rfl

theorem later_spec (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) (hg : fields[j]? = some g)
    (hij : i < j) (pt : Parts) (p : f.P) : g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem laws_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) : f.Laws Refusals.flaw := by
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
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
  all_goals dsimp only [address, andMask, orMask, word]
  all_goals first
    | exact u16_be_reads ModbusHeader.wordStart int16_be_parser
    | (intro l v n rest h; simp only [uintReads] at h; split_ifs at h)
    | exact Or.inl ⟨.nothing, by simp [uintReads]⟩
    | (intro v b; exact int16_shifted parse.Be.Insts.Fictionet_codecParseEndian v b)
    | (intro e; simp only [into_from, uint_flaw_from, bind_ok]; exact from_same _ _)

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f)
    (p2 p3 : f.P) (hs : f.parser.stop f.start = ok (.Ok (), p2))
    (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, uint_next_none_repeat 2#usize _ _ p2 p3 hn⟩

theorem shape : Shape MW fields value Refusals.flaw nothing where
  fields := laws_spec
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨3#usize, done_spec, rfl⟩
  covered := ⟨0#u64, covered_spec, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, parts_spec, fun i f hf => by
    rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_spec
  full_at := full_at_spec
  byte_at := byte_at_spec
  run_at := run_at_spec
  settle := settle_spec
  value := value_spec
  long := rfl

theorem parser_spec : ∃ s, (ML).parser = ok s := by
  exact shape.new_total

theorem parser_reads (s : layout.Record modbus.MaskWrite error.Flaw Seen Parts)
    (hs : (ML).parser = ok s) :
    (layoutParser ML).ReadsFrom s (recordReads value Refusals.flaw fields nothing) :=
  record_reads MW fields value Refusals.flaw nothing shape s hs

theorem mask_write_read_sound : ReadSound (ML).read (recordReads value Refusals.flaw fields nothing) := by
  apply Gives.sound
  intro bytes
  show Gives (modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read bytes) _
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
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a1 _ fun a2 =>
      tuple_read_gives bytes a2)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, n2, a2, h2, e2, he⟩
  simp only at he h0 h1 h2
  change Gives (Std.bind (modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.from_values (v0, v1, v2, ())) (fun h => ok (some (h, e)))) _
  rw [show modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.from_values
      (v0, v1, v2, ()) = ok (⟨v0, v1, v2⟩ : modbus.MaskWrite) from rfl, bind_ok]
  refine ⟨some ((⟨v0, v1, v2⟩ : modbus.MaskWrite), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  have hsum : e.val = n0.val + (n1.val + (n2.val + 0)) := by
    subst he
    simp at e0
    omega
  have hp0 : a0.val = n0.val := by simp at e0; omega
  rw [hp0] at h1
  have hp1 : a1.val = n0.val + n1.val := by simp at e0; omega
  rw [hp1] at h2
  rw [hsum]
  apply recordReads_last
  · rw [← hsum]
    have := e.hmax
    scalar_tac
  change readFields value Refusals.flaw [address, andMask, orMask] nothing true 0 0 bytes.val = _
  refine readFields_plain_last value Refusals.flaw address _ _ _ _ _ _
    rfl (fun _ _ => rfl) v0 n0.val ?_ ?_ _ _ ?_
  · simpa only [address, andMask, orMask, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, List.drop_zero] using h0
  · rfl
  refine readFields_plain_last value Refusals.flaw andMask _ _ _ _ _ _
    rfl (fun _ _ => rfl) v1 n1.val ?_ ?_ _ _ ?_
  · simpa only [address, andMask, orMask, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h1
  · rfl
  refine readFields_plain_last value Refusals.flaw orMask _ _ _ _ _ _
    rfl (fun _ _ => rfl) v2 n2.val ?_ ?_ _ _ ?_
  · simpa only [address, andMask, orMask, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h2
  · rfl
  simp [readFields_nil, value, address, andMask, orMask, word, Nat.add_assoc]

theorem layout_emitter (v : modbus.MaskWrite) (bytes : Slice U8) :
    EmitsAs (ML).emitEmitInst ((ML).emitter v bytes)
      (.Ok (beBytes 2 v.address.val ++ (beBytes 2 v.and_mask.val ++ beBytes 2 v.or_mask.val))) := by
  have hc := emits_cons _ id (from_same _) _ _ v.address _ bytes _ _
    (int16_be_emitter v.address bytes)
    (emits_cons _ id (from_same _) _ _ v.and_mask _ bytes _ _
      (int16_be_emitter v.and_mask bytes)
      (emits_last _ id (from_same _) _ v.or_mask bytes _ (int16_be_emitter v.or_mask bytes)))
  simp only [mapRefusal, thenOutcome] at hc
  change EmitsAs _ (modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.emitter v bytes) _
  unfold modbus.MaskWrite.Insts.Fictionet_codecLayoutLayoutAMaskWriteFlawRecordMaskWriteFlawSeenPartsSeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.emitter
  have hv : modbus.MaskWrite.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU16Tuple.values v =
      ok (v.address, v.and_mask, v.or_mask, ()) := values_spec v
  rw [hv, bind_ok]
  exact hc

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
  simp [recordReads, fields, readFields_nil, readFields_plain, address, andMask, orMask,
    word, uintReads, after, capped, parsed, value, ModbusHeader.field16, b0, b2, b4, hmax]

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
