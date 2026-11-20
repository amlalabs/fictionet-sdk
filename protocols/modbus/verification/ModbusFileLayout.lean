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

abbrev Seen := modbus.FileReadSub.CODEC.Seen
abbrev Parts := modbus.FileReadSub.CODEC.Parts

def reference : Field error.Flaw Seen Parts where
  L := W8
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := ModbusHeader.byteStart
  reads := uintReads 1#usize beNat 255 (uintOf .U8)
  into := uintFlaw
  set := fun s v => { s with reference := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun p => p.1
  put := fun p v => (v, p.2)

def word (set : Seen → U16 → Seen)
    (get : Parts → parse.Uint parse.Be U16 2#usize)
    (put : Parts → parse.Uint parse.Be U16 2#usize → Parts) :
    Field error.Flaw Seen Parts where
  L := W16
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

def file := word (fun s v => { s with file := v })
  (fun p => p.2.1) (fun p v => (p.1, v, p.2.2))
def record := word (fun s v => { s with record := v })
  (fun p => p.2.2.1) (fun p v => (p.1, p.2.1, v, p.2.2.2))
def quantity := word (fun s v => { s with quantity := v })
  (fun p => p.2.2.2.1) (fun p v => (p.1, p.2.1, p.2.2.1, v, ()))

def fields : List (Field error.Flaw Seen Parts) := [reference, file, record, quantity]
def nothing : Seen := modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : modbus.FileReadSub := ⟨s.reference, s.file, s.record, s.quantity⟩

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

theorem full_at_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (pt : Parts) (a : Usize) (ha : a.val = i) :
    (FF).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_full_at_zero _ _ _ pt a ha
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2 b hb
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 1 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_full_at_succ _ _ _ pt.2 b 0 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2.2 c hc
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 2 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_full_at_succ _ _ _ pt.2 b 1 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨d, hd, h3⟩ := pair_full_at_succ _ _ _ pt.2.2 c 0 hc
    rw [h3]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2.2.2 d hd

theorem byte_at_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (FF).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [file, word]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 1 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 0 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2 c x hc]
    simp [record, word]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 2 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 1 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨d, hd, h3⟩ := pair_byte_at_succ _ _ _ pt.2.2 c x 0 hc
    rw [h3]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2.2 d x hd]
    simp [quantity, word]

theorem run_at_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (pt : Parts) (a : Usize)
    (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (FF).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold modbus.FileReadSub.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [file, word]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 1 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 0 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2 c bytes used limit hc]
    simp [record, word]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 2 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 1 hb
    rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    obtain ⟨d, hd, h3⟩ := pair_run_at_succ _ _ _ pt.2.2 c bytes used limit 0 hc
    rw [h3]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2.2 d bytes used limit hd]
    simp [quantity, word]

theorem settle_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (R : layout.Record modbus.FileReadSub error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = i) :
    (FF).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, p3, ⟨⟩⟩, o⟩ := R
  simp only at ha
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  all_goals
    simp [modbus.FileReadSub.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field,
      settleAt, reference, file, record, quantity, word, lift,
      at_place a 0#isize 0 (by simp) (by omega),
      at_place a 1#isize 1 (by simp) (by omega),
      at_place a 2#isize 2 (by simp) (by omega),
      at_place a 3#isize 3 (by simp) (by omega), ha]
    apply congrArg (Std.bind _)
    funext x
    obtain ⟨r, p⟩ := x
    cases r with
    | Ok o => cases o <;> simp [moved, uintOf_self]
    | Err e => rfl

theorem later_spec (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) (hg : fields[j]? = some g)
    (hij : i < j) (pt : Parts) (p : f.P) : g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem laws_spec (i : Nat) (f : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) : f.Laws Refusals.flaw := by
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
  all_goals dsimp only [reference, file, record, quantity, word]
  all_goals first
    | exact u8_reads ModbusHeader.byteStart u8_parser
    | exact u16_be_reads ModbusHeader.wordStart int16_be_parser
    | (intro l v n rest h; simp only [uintReads] at h; split_ifs at h)
    | exact Or.inl ⟨.nothing, by simp [uintReads]⟩
    | (intro v b; exact u8_shifted v b)
    | (intro v b; exact int16_shifted parse.Be.Insts.Fictionet_codecParseEndian v b)
    | (intro e; simp only [into_from, uint_flaw_from, bind_ok]; exact from_same _ _)

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f)
    (p2 p3 : f.P) (hs : f.parser.stop f.start = ok (.Ok (), p2))
    (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, uint_next_none_repeat 1#usize _ _ p2 p3 hn⟩

theorem shape : Shape FW fields value Refusals.flaw nothing where
  fields := laws_spec
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨4#usize, done_spec, rfl⟩
  covered := ⟨0#u64, covered_spec, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, parts_spec, fun i f hf => by
    rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_spec
  full_at := full_at_spec
  byte_at := byte_at_spec
  run_at := run_at_spec
  settle := settle_spec
  value := value_spec
  long := rfl

theorem parser_spec : ∃ s, (FL).parser = ok s := shape.new_total

def start : layout.Record modbus.FileReadSub error.Flaw Seen Parts :=
  ⟨0#usize, 0#usize, 0#usize, 0#usize, nothing,
    (ModbusHeader.byteStart, ModbusHeader.wordStart, ModbusHeader.wordStart,
      ModbusHeader.wordStart, ()), none⟩

/-- Construction settles nothing: the first field, the reference type,
waits for its byte. -/
theorem parser_start : (FL).parser = ok start := by
  obtain ⟨pt, hpt, hstart⟩ := shape.parts
  rw [parts_spec, Result.ok.injEq] at hpt
  subst hpt
  obtain ⟨f, hf⟩ : ∃ f, fields[0]? = some f := ⟨_, rfl⟩
  have ho : Open fields start 0 f [] :=
    ⟨hf, rfl, rfl, fun j g hg _ => hstart j g hg, by
      simp only [start]
      rw [hstart 0 f hf]
      simp [Parser.feed, CodecInputProofs.feed], rfl⟩
  obtain ⟨d, hd, _⟩ := shape.done
  have hf' : f = reference := by simpa [fields] using hf.symm
  subst hf'
  have hw : reference.parser.full (reference.get start.parts) = false := by
    simp only [start]; rw [hstart 0 reference hf]
    rfl
  have hs := shape.settle_waits start 0 reference [] ho rfl
    (shape.waits_next start 0 reference [] ho hw)
  show layout.Record.new FF = _
  rw [record_new FF _ _ parts_spec shape.nothing]
  exact settle_pending_of FF d start start hd (Or.inl hs)

/-- Reset settles the parts' constructors again, as construction does. -/
theorem parser_reset (s : layout.Record modbus.FileReadSub error.Flaw Seen Parts) :
    layout.Record.Insts.Fictionet_codecParseParse.reset FW s = ok start := by
  rw [record_reset FW s _ nothing (parts_reset_spec s.parts) parts_spec nothing_spec]
  exact parser_start

theorem parser_reads (s : layout.Record modbus.FileReadSub error.Flaw Seen Parts)
    (hs : (FL).parser = ok s) :
    (layoutParser FL).ReadsFrom s (recordReads value Refusals.flaw fields nothing) :=
  record_reads FW fields value Refusals.flaw nothing shape s hs

theorem file_read_sub_read_sound : ReadSound (FL).read (recordReads value Refusals.flaw fields nothing) := by
  apply Gives.sound
  intro bytes
  show Gives (modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.read bytes) _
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
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a1 _ fun a2 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a2 _ fun a3 =>
      tuple_read_gives bytes a3)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, v3, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, n2, a2, h2, e2, n3, a3, h3, e3, he⟩
  simp only at he h0 h1 h2 h3
  change Gives (Std.bind (modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.from_values (v0, v1, v2, v3, ())) (fun h => ok (some (h, e)))) _
  rw [show modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.from_values
      (v0, v1, v2, v3, ()) = ok (⟨v0, v1, v2, v3⟩ : modbus.FileReadSub) from rfl, bind_ok]
  refine ⟨some ((⟨v0, v1, v2, v3⟩ : modbus.FileReadSub), e), rfl, ?_⟩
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
  change readFields value Refusals.flaw [reference, file, record, quantity] nothing true 0 0 bytes.val = _
  refine readFields_plain_last value Refusals.flaw reference _ _ _ _ _ _
    rfl (fun _ _ => rfl) v0 n0.val ?_ ?_ _ _ ?_
  · simpa only [reference, file, record, quantity, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, List.drop_zero] using h0
  · rfl
  refine readFields_plain_last value Refusals.flaw file _ _ _ _ _ _
    rfl (fun _ _ => rfl) v1 n1.val ?_ ?_ _ _ ?_
  · simpa only [reference, file, record, quantity, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h1
  · rfl
  refine readFields_plain_last value Refusals.flaw record _ _ _ _ _ _
    rfl (fun _ _ => rfl) v2 n2.val ?_ ?_ _ _ ?_
  · simpa only [reference, file, record, quantity, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h2
  · rfl
  refine readFields_plain_last value Refusals.flaw quantity _ _ _ _ _ _
    rfl (fun _ _ => rfl) v3 n3.val ?_ ?_ _ _ ?_
  · simpa only [reference, file, record, quantity, word,
      show (0#usize : Usize).val = 0 from rfl, List.drop_drop,
      Nat.zero_add, Nat.add_assoc] using h3
  · rfl
  simp [readFields_nil, value, reference, file, record, quantity, word, Nat.add_assoc]

def parsed (l : Bytes) : modbus.FileReadSub :=
  ⟨uintOf .U8 (beNat (l.take 1)), ModbusHeader.field16 l 1,
    ModbusHeader.field16 l 3, ModbusHeader.field16 l 5⟩

def reads (l : Bytes) : Verdict modbus.FileReadSub error.Flaw :=
  if 7 ≤ l.length then .last (parsed l) 7
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem reads_eq (l : Bytes) : recordReads value Refusals.flaw fields nothing l = reads l := by
  have hmax : 7 ≤ Usize.max := by scalar_tac
  have b0 : beNat (l.take 1) ≤ 255 := by
    have hn := beNat_lt (l.take 1)
    have hl : (l.take 1).length ≤ 1 := by simp
    have hp := Nat.pow_le_pow_right (n := 256) (by omega) hl
    omega
  have b1 := ModbusHeader.beNat2 l 1
  simp only [List.drop_one] at b1
  have b3 := ModbusHeader.beNat2 l 3
  have b5 := ModbusHeader.beNat2 l 5
  by_cases h1 : 1 ≤ l.length
  · have hne : l ≠ [] := by intro h; subst h; simp at h1
    by_cases h3 : 3 ≤ l.length
    · by_cases h5 : 5 ≤ l.length
      · by_cases h7 : 7 ≤ l.length
        · simp [recordReads, fields, readFields_nil, readFields_plain, reference,
            file, record, quantity, word, uintReads, h1,
            show 2 ≤ l.length - 1 by omega, show 2 ≤ l.length - 3 by omega,
            show 2 ≤ l.length - 5 by omega, reads, h7, after, capped,
            b0, b1, b3, b5, List.drop_drop, parsed, ModbusHeader.field16, value, hmax]
        · simp [recordReads, fields, readFields_plain, reference, file, record, quantity,
            word, uintReads, h1, show 2 ≤ l.length - 1 by omega,
            show 2 ≤ l.length - 3 by omega, show ¬2 ≤ l.length - 5 by omega,
            reads, h7, after, capped, b0, b1, b3, List.drop_drop, endWith, endRest,
            hne, show l.length ≤ Usize.max by omega, uintFlaw]
          by_cases hk : l.length ≤ 5 <;> simp [hk]
      · simp [recordReads, fields, readFields_plain, reference, file, record, quantity,
          word, uintReads, h1, show 2 ≤ l.length - 1 by omega,
          show ¬2 ≤ l.length - 3 by omega, reads, show ¬7 ≤ l.length by omega,
          after, capped, b0, b1, endWith, endRest, hne,
          show l.length ≤ Usize.max by omega, uintFlaw]
        by_cases hk : l.length ≤ 3 <;> simp [hk]
    · simp [recordReads, fields, readFields_plain, reference, file, record, quantity,
        word, uintReads, h1, show ¬2 ≤ l.length - 1 by omega,
        reads, show ¬7 ≤ l.length by omega, after, capped, b0,
        endWith, endRest, hne, show l.length ≤ Usize.max by omega, uintFlaw]
      by_cases ht : l.tail = [] <;> simp [ht]
  · have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [recordReads, fields, readFields_plain, reference, uintReads, reads,
      capped, endWith]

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
        (beBytes 2 v.record.val ++ beBytes 2 v.quantity.val)))) := by
  have hc := emits_cons _ id (from_same _) _ _ v.reference _ bytes _ _
    (u8_emitter v.reference bytes)
    (emits_cons _ id (from_same _) _ _ v.file _ bytes _ _
      (int16_be_emitter v.file bytes)
      (emits_cons _ id (from_same _) _ _ v.record _ bytes _ _
        (int16_be_emitter v.record bytes)
        (emits_last _ id (from_same _) _ v.quantity bytes _ (int16_be_emitter v.quantity bytes))))
  simp only [mapRefusal, thenOutcome] at hc
  change EmitsAs _ (modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.emitter v bytes) _
  unfold modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.emitter
  have hv : modbus.FileReadSub.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairIntU16BeTupleFlawSeenPartsPairU8PairU16PairU16PairU16Tuple.values v =
      ok (v.reference, v.file, v.record, v.quantity, ()) := values_spec v
  rw [hv, bind_ok]
  exact hc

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
  rw [reads_eq] at hd
  simp only [reads, h, ↓reduceIte, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 7#usize from UScalar.eq_of_val_eq hn.symm] at hw
  exact hw

#print axioms file_read_sub_read_eq

end ModbusFileLayout
