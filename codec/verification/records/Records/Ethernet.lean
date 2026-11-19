module

public import CodecMeaning.Record
public import CodecMeaning.RecordRead
public import CodecMeaning.Array
public import CodecMeaning.Uint
public import CodecMeaning.List
public import FictionetProtoLink

@[expose] public section

/-! # The Ethernet MAC header

`protocols/link/src/ethernet.rs` declares the header with `layout!`:

```
pub struct Header {
    destination: [u8; 6],
    source: [u8; 6],
    length_type: u16 be,
}
```

Its proof is its field list: three fields, each with its part's theorem
and its rule, and the facts `Shape` asks of the code `layout!` wrote,
discharged place by place. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire

namespace CodecMeaning.Ethernet

local notation "HeaderFields" => ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "HeaderLayout" =>
  ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw
local notation "HeaderWrites" =>
  ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple
local notation "Bytes6" => ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut 6#usize
local notation "U16Be" =>
  layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian

abbrev Seen := ethernet.Header.CODEC.Seen
abbrev Parts := ethernet.Header.CODEC.Parts

/-- A `ReadArray<6>` at its start. -/
def arrayStart : parse.ReadArray 6#usize :=
  { held := Array.repeat 6#usize 0#u8, «have» := 0#usize, given := false, out := none }

/-- A `Uint<2, Be, u16>` at its start. -/
def uintStart : parse.Uint parse.Be U16 2#usize :=
  { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () }

/-- `destination: [u8; 6]`, no rule. -/
def destination : Field error.Flaw Seen Parts where
  L := Bytes6
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := arrayStart
  reads := arrayReads 6#usize
  into := fun _ => .Cut
  set := fun s v => { s with destination := v }
  rule := fun _ => none
  role := .plain
  length := fun _ => 0
  shift := fun v _ => some v
  get := fun pt => pt.1
  put := fun pt p => (p, pt.2)

/-- The source address, without a receive restriction. -/
def source : Field error.Flaw Seen Parts where
  L := Bytes6
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := arrayStart
  reads := arrayReads 6#usize
  into := fun _ => .Cut
  set := fun s v => { s with source := v }
  rule := fun _ => none
  role := .plain
  length := fun _ => 0
  shift := fun v _ => some v
  get := fun pt => pt.2.1
  put := fun pt p => (pt.1, (p, pt.2.2))

/-- Raw Length/Type; whole-frame validation supplies its meaning. -/
def lengthType : Field error.Flaw Seen Parts where
  L := U16Be
  fromPart := core.convert.FromSame error.Flaw
  fromFlaw := core.convert.FromSame error.Flaw
  start := uintStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := fun e => match e with
    | .Large => .Long
    | .Cut => .Cut
  set := fun s v => { s with length_type := v }
  rule := fun _ => none
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := fun pt => pt.2.2.1
  put := fun pt p => (pt.1, (pt.2.1, (p, ())))

/-- The header's fields, in order. -/
def fields : List (Field error.Flaw Seen Parts) := [destination, source, lengthType]

/-- No field read: the code's `NOTHING`. -/
def nothing : Seen := ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING

/-- The struct the fields make. -/
def value (s : Seen) : ethernet.Header :=
  { destination := s.destination, source := s.source, length_type := s.length_type }

/-! ## Each field's laws -/

theorem array_start : parse.ReadArray.new 6#usize = ok arrayStart := rfl

theorem array_single (l : Bytes) (v : Array U8 6#usize) (n : Nat)
    (rest : Verdict (Array U8 6#usize) error.Cut) : arrayReads 6#usize l ≠ .more v n rest := by
  unfold arrayReads; split <;> simp

theorem uint_single (l : Bytes) (v : U16) (n : Nat) (rest : Verdict U16 parse.UintError) :
    uintReads 2#usize beNat 65535 (uintOf .U16) l ≠ .more v n rest := by
  unfold uintReads
  repeat' split
  all_goals simp

theorem destination_laws : destination.Laws Refusals.flaw where
  reads := (array_reads 6#usize arrayStart array_start)
  single := array_single
  opens := Or.inl ⟨.nothing, by simp [destination, arrayReads]⟩
  shifted := fun _ _ => rfl
  into := fun _ => by
    simp [destination, core.convert.IntoFrom.into, error.Flaw.Insts.CoreConvertFromCut.from,
      core.convert.FromSame.from]
  cut := rfl
  long := rfl
  short := fun h => by simp [destination, Role.covered] at h
  ends_full := fun h => by simp [destination, Role.covered] at h
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl

theorem source_laws : source.Laws Refusals.flaw where
  reads := (array_reads 6#usize arrayStart array_start)
  single := array_single
  opens := Or.inl ⟨.nothing, by simp [source, arrayReads]⟩
  shifted := fun _ _ => rfl
  into := fun _ => by
    simp [source, core.convert.IntoFrom.into, error.Flaw.Insts.CoreConvertFromCut.from,
      core.convert.FromSame.from]
  cut := rfl
  long := rfl
  short := fun h => by simp [source, Role.covered] at h
  ends_full := fun h => by simp [source, Role.covered] at h
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl

theorem lengthType_laws : lengthType.Laws Refusals.flaw where
  reads := (u16_be_reads uintStart rfl)
  single := uint_single
  opens := Or.inl ⟨.nothing, by simp [lengthType, uintReads]⟩
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [lengthType, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, core.convert.FromSame.from]
  cut := rfl
  long := rfl
  short := fun h => by simp [lengthType, Role.covered] at h
  ends_full := fun h => by simp [lengthType, Role.covered] at h
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl

/-! ## The code `layout!` wrote, place by place -/

theorem place0 : IScalar.hcast .Usize 0#isize = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem place1 : IScalar.hcast .Usize 1#isize = 1#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place2 : IScalar.hcast .Usize 2#isize = 2#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])

theorem header_done : (HeaderFields).DONE = ok 3#usize := by
  simp [ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift, place0,
    place1, place2]
  rfl

theorem header_covered : (HeaderFields).COVERED = ok 0#u64 := by
  simp [ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED, lift,
    zero_shl_u32]

theorem header_parts :
    (HeaderFields).parts = ok ((arrayStart, (arrayStart, (uintStart, ()))) : Parts) := by
  simp [ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.parser,
    parse.ReadArray.new,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    parse.Uint.new, arrayStart, uintStart]

theorem settle_destination (R : layout.Record ethernet.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 0) :
    (HeaderFields).settle_field R ending = settleAt destination Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1⟩, o⟩ := R
  simp only at ha
  simp [ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    destination, lift, at_place a 0#isize 0 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem settle_source (R : layout.Record ethernet.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 1) :
    (HeaderFields).settle_field R ending = settleAt source Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2⟩, o⟩ := R
  simp only at ha
  simp [ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    source, lift, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e <;> simp [moved, uintOf_self]

theorem settle_lengthType (R : layout.Record ethernet.Header error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = 2) :
    (HeaderFields).settle_field R ending = settleAt lengthType Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, ⟨⟩⟩, o⟩ := R
  simp only at ha
  simp [ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
    lengthType, lift, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e <;> simp [moved, uintOf_self]


theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (HeaderFields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_full_at_zero _ _ _ pt a ha
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2 b hb
  · obtain ⟨b, hb, h1⟩ := pair_full_at_succ _ _ _ pt a 1 ha
    obtain ⟨c, hc, h2⟩ := pair_full_at_succ _ _ _ pt.2 b 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    exact pair_full_at_zero _ _ _ pt.2.2 c hc

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (HeaderFields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [source]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 1 ha
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [pair_byte_at_zero _ _ _ pt.2.2 c x hc]
    simp [lengthType]

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (HeaderFields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [source]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 1 ha
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [pair_run_at_zero _ _ _ pt.2.2 c bytes used limit hc]
    simp [lengthType]

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat) (g : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | j <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record ethernet.Header error.Flaw Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (HeaderFields).settle_field R ending = settleAt f Refusals.flaw R ending := by
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact settle_destination R ending ha
  · exact settle_source R ending ha
  · exact settle_lengthType R ending ha

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact destination_laws
  · exact source_laws
  · exact lengthType_laws

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  simp [Field.parser, layoutParser, destination, arrayStart,
    parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end] at hs
  obtain ⟨_, hp⟩ := Prod.mk.inj hs
  subst hp
  simp [Field.parser, layoutParser, destination,
    parse.ReadArray.Insts.Fictionet_coreSourceResultFedArrayU8NCut.next,
    core.option.Option.take] at hn ⊢
  obtain ⟨_, hp⟩ := Prod.mk.inj hn
  subst hp
  simp

/-- The header's `Shape`: its field list and the code `layout!` wrote for it. -/
theorem header_shape :
    Shape HeaderWrites fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨3#usize, header_done, rfl⟩
  covered := ⟨0#u64, header_covered, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, header_parts, fun i f hf => by
    rcases i with _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl


/-! ## What the header reads -/

/-- The header in the first 14 bytes: destination the first 6, source the
next 6, length/type the big-endian number of the 2 after them. -/
def headerValue (l : Bytes) (h : 14 ≤ l.length) : ethernet.Header :=
  { destination := Array.from (l.take 6) (by simp; omega)
    source := Array.from ((l.drop 6).take 6) (by simp; omega)
    length_type := uintOf .U16 (beNat ((l.drop 12).take 2)) }

/-- Raw fields, or an incomplete header. -/
def headerReads (l : Bytes) : Verdict ethernet.Header error.Flaw :=
  if h : 14 ≤ l.length then .last (headerValue l h) 14
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem max_ge : 14 ≤ Usize.max := by scalar_tac

theorem reads_eq (l : Bytes) :
    recordReads value Refusals.flaw fields nothing l = headerReads l := by
  have hmax := max_ge
  by_cases h6 : 6 ≤ l.length
  · by_cases h12 : 12 ≤ l.length
    · by_cases h14 : 14 ≤ l.length
      · have hn := beNat_lt ((l.drop 12).take 2)
        have h2 : ((l.drop 12).take 2).length = 2 := by simp; omega
        rw [h2] at hn
        simp [recordReads, fields, readFields_nil, readFields_plain, destination, source, lengthType,
          arrayReads, uintReads, h6, h14, show 6 ≤ l.length - 6 by omega,
          show 2 ≤ l.length - 12 by omega, headerReads, after, capped,
          show beNat ((l.drop 12).take 2) ≤ 65535 by omega, Nat.add_comm,
          show 14 ≤ Usize.max by omega, value, headerValue]
      · simp [recordReads, fields, readFields_plain, destination, source, lengthType,
          arrayReads, uintReads, h6, h14, show 6 ≤ l.length - 6 by omega,
          show ¬ 2 ≤ l.length - 12 by omega, headerReads, after, capped, endWith, endRest,
          show l.length ≤ Usize.max by omega,
          show l ≠ [] by intro h; subst h; simp at h6]
        by_cases h13 : l.length ≤ 12 <;> simp [h13]
    · have hne : l ≠ [] := by intro h; subst h; simp at h6
      simp [recordReads, fields, readFields_plain, Role.covered, destination, source, lengthType,
        arrayReads, h6, headerReads, show ¬ 14 ≤ l.length by omega, hne, after, capped,
        endWith, endRest, show ¬ 6 ≤ l.length - 6 by omega]
      by_cases h7 : l.length ≤ 6 <;> simp [h7, show l.length ≤ Usize.max by omega]
  · simp [recordReads, fields, readFields_plain, destination, arrayReads, h6, headerReads,
      show ¬ 14 ≤ l.length by omega, capped, endWith]
    by_cases hl : l = [] <;> simp [hl, show l.length ≤ Usize.max by omega]

/-- From its parser's start, the Ethernet `Header` reads `headerReads`, on
every input: 14 bytes as destination, source and raw length/type,
and wanting more on shorter input. -/
theorem header_reads (s : layout.Record ethernet.Header error.Flaw Seen Parts)
    (hs : (HeaderLayout).parser = ok s) :
    (layoutParser HeaderLayout).ReadsFrom s headerReads := by
  have h := record_reads HeaderWrites fields value Refusals.flaw nothing
    header_shape s hs
  have he : recordReads value Refusals.flaw fields nothing =
      headerReads := funext reads_eq
  rw [he] at h
  exact h

#print axioms header_reads

theorem header_read_sound : ReadSound (HeaderLayout).read headerReads := by
  apply Gives.sound
  intro bytes
  show Gives (ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.read bytes) _
  unfold ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.read
  have hopens : ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple.OPENS = ok 0#u64 := by
    simp [ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple.OPENS,
      lift, zero_shl_u32]
  rw [hopens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of HeaderWrites ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.EMPTY
    (ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.EMPTY.destination, (ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.EMPTY.source,
      (ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.EMPTY.length_type, ()))) _ rfl
    (wires_pair_size _ _ _ _ _ _ (array_size _).1
      (wires_pair_size _ _ _ _ _ _ (array_size _).1
        (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size)))
  rw [show ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.size ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.EMPTY =
    layout.record_size HeaderWrites ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.EMPTY from rfl, hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ (array_read_sound 6#usize) (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
      pair_read_gives _ _ (array_read_sound 6#usize) (fun _ _ => rfl) bytes n1 _ fun n2 =>
        pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes n2 _ fun n3 =>
          tuple_read_gives bytes n3)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, n2, a2, h2, e2, he⟩
  change Gives (Std.bind
    (ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple.from_values
      (v0, (v1, (v2, ())))) fun _ => _) _
  rw [show ethernet.Header.Insts.Fictionet_codecLayoutWritesPairArrayU86PairArrayU86PairIntU16BeTupleFlawSeenPartsPairArrayU86PairArrayU86PairU16Tuple.from_values
    (v0, (v1, (v2, ()))) = ok ({ destination := v0, source := v1, length_type := v2 } : ethernet.Header) from rfl,
    bind_ok]
  refine ⟨_, rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  simp only at h0 h1 h2 he
  rw [← reads_eq]
  have p0 : a0.val = n0.val := by simp at e0; omega
  have p1 : a1.val = n0.val + n1.val := by omega
  have pe : e.val = n0.val + n1.val + n2.val := by subst he; omega
  rw [pe]
  apply recordReads_last
  · have : e.val ≤ Usize.max := by scalar_tac
    omega
  simp only [fields]
  rw [Nat.add_assoc]
  apply readFields_plain_last _ _ destination _ _ _ _ _ _ rfl (fun _ _ => rfl) v0 n0.val
  · simpa [destination, show (0#usize : Usize).val = 0 from rfl] using h0
  · rfl
  apply readFields_plain_last _ _ source _ _ _ _ _ _ rfl (fun _ _ => rfl) v1 n1.val
  · simpa [source, p0] using h1
  · rfl
  apply readFields_plain_last _ _ lengthType _ _ _ _ _ _ rfl (fun _ _ => rfl) v2 n2.val (m := 0)
  · simpa [lengthType, p1, List.drop_drop, Nat.add_comm] using h2
  · rfl
  simp [readFields_nil, value, destination, source, lengthType]

#print axioms header_read_sound


/-! ## A list of headers -/

/-- The header's verdicts never give `more`. -/
theorem header_flat (l : Bytes) : (headerReads l).Flat := by
  unfold headerReads
  repeat' first | trivial | split

/-- The header's parts at their start, as `layout!`'s `parts` gives them. -/
theorem header_parts_eq : ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts =
    ok ((arrayStart, (arrayStart, (uintStart, ()))) : Parts) :=
  header_parts

/-- Resetting the header's parts returns each field to its constructor. -/
theorem header_parts_reset (pt : Parts) : (HeaderFields).PartsInst.reset pt =
    ok ((arrayStart, (arrayStart, (uintStart, ()))) : Parts) := by
  rcases pt with ⟨a, b, c, u⟩
  simp only [ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset, Std.bind_pure]
  apply pair_parts_reset (pa := (Bytes6).parseParseInst) (ba := (Bytes6).parseBytewiseInst)
  · exact (array_reset 6#usize a).trans array_start
  · apply pair_parts_reset (pa := (Bytes6).parseParseInst) (ba := (Bytes6).parseBytewiseInst)
    · exact (array_reset 6#usize b).trans array_start
    · apply pair_parts_reset (pa := (U16Be).parseParseInst) (ba := (U16Be).parseBytewiseInst)
      · exact (uint_reset 2#usize parse.Be.Insts.Fictionet_codecParseEndian
          U16.Insts.Fictionet_codecParseNumber c).trans rfl
      · exact tuple_parts_reset u

/-- The header parser's `reset` gives its start, from every state. -/
theorem header_reset (s t : layout.Record ethernet.Header error.Flaw Seen Parts)
    (hs : (HeaderLayout).parser = ok s) : (HeaderLayout).parseParseInst.reset t = ok s := by
  exact (record_reset HeaderWrites t _ nothing (header_parts_reset t.parts)
    header_parts header_shape.nothing).trans hs

/-- `ListOf<Header>` (`list(Header)`), from its parser, reads Ethernet
headers one after another until the input ends: each as `headerReads`
says, 14 bytes as destination, source and length/type, with a rule's
refusal refusing the list. -/
theorem header_list_reads (s : layout.Listed ethernet.Header
      (layout.Record ethernet.Header error.Flaw Seen Parts) error.Flaw)
    (hs : layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser
      HeaderLayout = ok s) :
    (listedParser HeaderLayout).ReadsFrom s (listReads headerReads id id none) := by
  obtain ⟨s0, hs0⟩ : ∃ s0, (HeaderLayout).parser = ok s0 := header_shape.new_total
  exact listed_reads HeaderLayout (fun _ => rfl) (fun _ => rfl) s0 hs0 (header_reads s0 hs0)
    header_flat _ (Keeps.always _ _ s0 (fun t => header_reset s0 t hs0)) s hs

#print axioms header_list_reads

end CodecMeaning.Ethernet
