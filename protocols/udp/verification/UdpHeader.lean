import CodecMeaning.Record
import CodecMeaning.Uint
import CodecMeaning.Fields
import CodecMeaning.RecordRead
import FictionetProtoUdp
import UdpProtoSpec

/-! # The UDP header

`protocols/udp/src/udp.rs` declares the header with `layout!`:

```
pub struct Header else Error {
    source: u16 be,
    destination: u16 be,
    length: u16 be where { length >= 8, else Error::Length },
    checksum: u16 be,
}
```

Its proof is its field list: four big-endian 16-bit fields, each with the
`u16 be` part's theorem, and the rule on `length`; the facts `Shape` asks of
the code `layout!` wrote are discharged place by place (`header_shape`).
`header_reads` says what the translated parser reads on every input, and
`header_parse_spec` joins it to the wire spec's `parseHeader` and its
`truncatedHeader` and `lengthBelowMinimum` rejections (RFC 768, Format and
Fields). On 6 or 7 octets with a Length below 8 the parser already refuses
with `Error::Length`, where the spec finds no header (`truncatedHeader`);
a receiver that checks for 8 octets first, as the UDP engine does, reports
the spec's reason. `header_emitter` says what `Layout::emitter` writes and
`header_layout` that it is the spec's `layout` of a datagram's header. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_udp CodecInputProofs Wire

namespace UdpHeader

open CodecMeaning

local notation "HeaderFields" => udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts
local notation "HeaderLayout" =>
  udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error
local notation "HeaderWrites" =>
  udp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairIntU16BeTupleErrorSeenPartsPairU16PairU16PairU16PairU16Tuple
local notation "U16Be" =>
  layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian

abbrev Seen := udp.Header.CODEC.Seen
abbrev Parts := udp.Header.CODEC.Parts

/-- A `Uint<2, Be, u16>` at its start. -/
def uintStart : parse.Uint parse.Be U16 2#usize :=
  { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () }

/-- The header's own refusals, each a `Flaw` in `Shape`. -/
def refusals : Refusals udp.Error := ⟨.Shape .Cut, .Shape .Short, .Shape .Long, .Shape .Spare⟩

@[simp] theorem refusals_cut : refusals.cut = .Shape .Cut := rfl

/-- How a `u16 be` part's refusal becomes the header's: through `Flaw`. -/
def intoError : parse.UintError → udp.Error
  | .Large => .Shape .Long
  | .Cut => .Shape .Cut

/-- A `u16 be` field of the header at place `get`/`put` among the parts. -/
def u16Field (set : Seen → U16 → Seen) (rule : Seen → Option udp.Error)
    (get : Parts → parse.Uint parse.Be U16 2#usize)
    (put : Parts → parse.Uint parse.Be U16 2#usize → Parts) : Field udp.Error Seen Parts where
  L := U16Be
  fromPart := udp.Error.Insts.CoreConvertFromFlaw
  fromFlaw := udp.Error.Insts.CoreConvertFromFlaw
  start := uintStart
  reads := uintReads 2#usize beNat 65535 (uintOf .U16)
  into := intoError
  set := set
  rule := rule
  role := .plain
  length := fun v => v.val
  shift := fun v _ => some v
  get := get
  put := put

/-- `source: u16 be`. -/
def source : Field udp.Error Seen Parts :=
  u16Field (fun s v => { s with source := v }) (fun _ => none) (fun pt => pt.1)
    (fun pt p => (p, pt.2))

/-- `destination: u16 be`. -/
def destination : Field udp.Error Seen Parts :=
  u16Field (fun s v => { s with destination := v }) (fun _ => none) (fun pt => pt.2.1)
    (fun pt p => (pt.1, (p, pt.2.2)))

/-- `length: u16 be where { length >= 8, else Error::Length }`. -/
def length : Field udp.Error Seen Parts :=
  u16Field (fun s v => { s with length := v })
    (fun s => if s.length ≥ 8#u16 then none else some .Length) (fun pt => pt.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (p, pt.2.2.2))))

/-- `checksum: u16 be`. -/
def checksum : Field udp.Error Seen Parts :=
  u16Field (fun s v => { s with checksum := v }) (fun _ => none) (fun pt => pt.2.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (p, ())))))

/-- The header's fields, in order. -/
def fields : List (Field udp.Error Seen Parts) := [source, destination, length, checksum]

/-- No field read: the code's `NOTHING`. -/
def nothing : Seen := udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.NOTHING

/-- The struct the fields make. -/
def value (s : Seen) : udp.Header :=
  { source := s.source, destination := s.destination, length := s.length,
    checksum := s.checksum }

/-! ## Each field's laws -/

theorem uint_single (l : Bytes) (v : U16) (n : Nat) (rest : Verdict U16 parse.UintError) :
    uintReads 2#usize beNat 65535 (uintOf .U16) l ≠ .more v n rest := by
  unfold uintReads
  repeat' split
  all_goals simp

theorem u16Field_laws (set : Seen → U16 → Seen) (rule : Seen → Option udp.Error)
    (get : Parts → parse.Uint parse.Be U16 2#usize)
    (put : Parts → parse.Uint parse.Be U16 2#usize → Parts)
    (get_put : ∀ pt p, get (put pt p) = p) (put_get : ∀ pt, put pt (get pt) = pt)
    (put_put : ∀ pt p q, put (put pt p) q = put pt q) :
    (u16Field set rule get put).Laws refusals where
  reads := (u16_be_reads uintStart rfl)
  single := uint_single
  opens := Or.inl ⟨.nothing, by simp [u16Field, uintReads]⟩
  shifted := fun _ _ => rfl
  into := fun e => by
    cases e <;> simp [u16Field, intoError, core.convert.IntoFrom.into,
      error.Flaw.Insts.CoreConvertFromUintError.from, udp.Error.Insts.CoreConvertFromFlaw.from]
  cut := rfl
  long := rfl
  short := fun h => by simp [u16Field, Role.covered] at h
  ends_full := fun h => by simp [u16Field, Role.covered] at h
  get_put := get_put
  put_get := put_get
  put_put := put_put

/-! ## The code `layout!` wrote, place by place -/

theorem place0 : IScalar.hcast .Usize 0#isize = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem place1 : IScalar.hcast .Usize 1#isize = 1#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place2 : IScalar.hcast .Usize 2#isize = 2#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place3 : IScalar.hcast .Usize 3#isize = 3#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])

theorem header_done : (HeaderFields).DONE = ok 4#usize := by
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.DONE, lift, place0,
    place1, place2, place3]
  rfl

theorem header_covered : (HeaderFields).COVERED = ok 0#u64 := by
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.COVERED, lift,
    zero_shl_u32]

theorem header_parts :
    (HeaderFields).parts = ok ((uintStart, (uintStart, (uintStart, (uintStart, ())))) : Parts) := by
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.parts,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    parse.Uint.new, uintStart]

theorem settle_source (R : layout.Record udp.Header udp.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 0) :
    (HeaderFields).settle_field R ending = settleAt source refusals R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1⟩, o⟩ := R
  simp only at ha
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    source, u16Field, lift, at_place a 0#isize 0 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem settle_destination (R : layout.Record udp.Header udp.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 1) :
    (HeaderFields).settle_field R ending = settleAt destination refusals R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2⟩, o⟩ := R
  simp only at ha
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    destination, u16Field, lift, at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem settle_length (R : layout.Record udp.Header udp.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 2) :
    (HeaderFields).settle_field R ending = settleAt length refusals R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, p3⟩, o⟩ := R
  simp only at ha
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    length, u16Field, lift, at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o =>
    cases o with
    | none => rfl
    | some v => by_cases h1 : 8 ≤ v.val <;> simp [h1, moved, uintOf_self]
  | Err e => rfl

theorem settle_checksum (R : layout.Record udp.Header udp.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 3) :
    (HeaderFields).settle_field R ending = settleAt checksum refusals R ending := by
  obtain ⟨a, u, b, lf, sn, ⟨p0, p1, p2, p3, ⟨⟩⟩, o⟩ := R
  simp only at ha
  simp [udp.Header.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    checksum, u16Field, lift, at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega), at_place a 3#isize 3 (by simp) (by omega), ha]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  cases r with
  | Ok o => cases o <;> simp [moved, uintOf_self]
  | Err e => rfl

theorem full_at_eq (i : Nat) (f : Field udp.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (HeaderFields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show udp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold udp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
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

theorem byte_at_eq (i : Nat) (f : Field udp.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (HeaderFields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show udp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold udp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_byte_at_zero _ _ _ pt a x ha
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2 b x hb]
    simp [destination, u16Field]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 1 ha
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2 c x hc]
    simp [length, u16Field]
  · obtain ⟨b, hb, h1⟩ := pair_byte_at_succ _ _ _ pt a x 2 ha
    obtain ⟨c, hc, h2⟩ := pair_byte_at_succ _ _ _ pt.2 b x 1 hb
    obtain ⟨d, hd, h3⟩ := pair_byte_at_succ _ _ _ pt.2.2 c x 0 hc
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h3]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_byte_at_zero _ _ _ pt.2.2.2 d x hd]
    simp [checksum, u16Field]

theorem run_at_eq (i : Nat) (f : Field udp.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (HeaderFields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show udp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold udp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact pair_run_at_zero _ _ _ pt a bytes used limit ha
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 0 ha
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2 b bytes used limit hb]
    simp [destination, u16Field]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 1 ha
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 0 hb
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2 c bytes used limit hc]
    simp [length, u16Field]
  · obtain ⟨b, hb, h1⟩ := pair_run_at_succ _ _ _ pt a bytes used limit 2 ha
    obtain ⟨c, hc, h2⟩ := pair_run_at_succ _ _ _ pt.2 b bytes used limit 1 hb
    obtain ⟨d, hd, h3⟩ := pair_run_at_succ _ _ _ pt.2.2 c bytes used limit 0 hc
    rw [h1]; dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h2]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]; rw [h3]
    dsimp only [Pair.Insts.Fictionet_codecLayoutParts]
    rw [pair_run_at_zero _ _ _ pt.2.2.2 d bytes used limit hd]
    simp [checksum, u16Field]

theorem later_eq (i : Nat) (f : Field udp.Error Seen Parts) (j : Nat)
    (g : Field udp.Error Seen Parts) (hf : fields[i]? = some f) (hg : fields[j]? = some g)
    (hij : i < j) (pt : Parts) (p : f.P) : g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | j <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)

theorem settle_eq (i : Nat) (f : Field udp.Error Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record udp.Header udp.Error Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (HeaderFields).settle_field R ending = settleAt f refusals R ending := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact settle_source R ending ha
  · exact settle_destination R ending ha
  · exact settle_length R ending ha
  · exact settle_checksum R ending ha

theorem laws_eq (i : Nat) (f : Field udp.Error Seen Parts) (hf : fields[i]? = some f) :
    f.Laws refusals := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  all_goals exact u16Field_laws _ _ _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

theorem first_nothing (f : Field udp.Error Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  simp [Field.parser, layoutParser, source, u16Field, uintStart,
    parse.Uint.Insts.Fictionet_codecParseParseTUintError.end] at hs
  obtain ⟨_, hp⟩ := Prod.mk.inj hs
  subst hp
  simp [Field.parser, layoutParser, source, u16Field,
    parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
    core.option.Option.take] at hn ⊢
  obtain ⟨_, hp⟩ := Prod.mk.inj hn
  subst hp
  simp

/-- The header's `Shape`: its field list and the code `layout!` wrote for it. -/
theorem header_shape :
    Shape HeaderWrites fields value refusals nothing where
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
  value := fun _ => rfl
  long := rfl

/-! ## What the header reads -/

/-- The big-endian 16-bit field at octet `k`. -/
def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))

/-- The header in the first 8 octets: four big-endian 16-bit fields. -/
def headerValue (l : Bytes) : udp.Header :=
  { source := field16 l 0, destination := field16 l 2, length := field16 l 4,
    checksum := field16 l 6 }

/-- What the UDP header reads. After 6 octets, a Length below 8 is refused
with `Error::Length`; otherwise the first 8 octets are the header. On fewer
octets it takes them all and wants more; ending there refuses with `Cut`,
unless no octet came. -/
def headerReads (l : Bytes) : Verdict udp.Header udp.Error :=
  if 6 ≤ l.length ∧ beNat ((l.drop 4).take 2) < 8 then .refuse .Length 6
  else if 8 ≤ l.length then .last (headerValue l) 8
  else .short (if l = [] then .nothing else .refuse (.Shape .Cut))

theorem max_ge : 8 ≤ Usize.max := by scalar_tac

theorem beNat2 (l : Bytes) (k : Nat) (h : k + 2 ≤ l.length) :
    beNat ((l.drop k).take 2) ≤ 65535 := by
  have hn := beNat_lt ((l.drop k).take 2)
  have h2 : ((l.drop k).take 2).length = 2 := by simp; omega
  rw [h2] at hn
  omega

theorem field16_val (l : Bytes) (k : Nat) (h : k + 2 ≤ l.length) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have := beNat2 l k h
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem reads_eq (l : Bytes) :
    recordReads value refusals fields nothing l = headerReads l := by
  have hmax := max_ge
  by_cases h2 : 2 ≤ l.length
  · have b0 := beNat2 l 0 (by omega)
    simp only [List.drop_zero] at b0
    have hne : l ≠ [] := by intro h; subst h; simp at h2
    by_cases h4 : 4 ≤ l.length
    · have b2 := beNat2 l 2 (by omega)
      by_cases h6 : 6 ≤ l.length
      · have b4 := beNat2 l 4 (by omega)
        have m4 : beNat ((l.drop 4).take 2) % 65536 = beNat ((l.drop 4).take 2) := by omega
        by_cases hr : beNat ((l.drop 4).take 2) < 8
        · simp [recordReads, fields, readFields_plain, source, destination, length, checksum, u16Field,
            uintReads, h2, show 2 ≤ l.length - 2 by omega, show 2 ≤ l.length - 4 by omega,
            headerReads, h6, hr, after, capped, b0, b2, b4, List.drop_drop, uintOf_val, m4,
            show ¬ 8 ≤ beNat ((l.drop 4).take 2) by omega, show 6 ≤ Usize.max by omega]
        · by_cases h8 : 8 ≤ l.length
          · have b6 := beNat2 l 6 (by omega)
            have m6 : beNat ((l.drop 6).take 2) % 65536 = beNat ((l.drop 6).take 2) := by omega
            simp [recordReads, fields, readFields_nil, readFields_plain, source, destination, length, checksum,
              u16Field, uintReads, h2, show 2 ≤ l.length - 2 by omega,
              show 2 ≤ l.length - 4 by omega, show 2 ≤ l.length - 6 by omega,
              headerReads, h6, hr, h8, after, capped, b0, b2, b4, b6, List.drop_drop, uintOf_val,
              m4, show 8 ≤ beNat ((l.drop 4).take 2) by omega,
              show 8 ≤ Usize.max by omega, headerValue, field16, value]
          · simp [recordReads, fields, readFields_plain, source, destination, length, checksum,
              u16Field, uintReads, h2, show 2 ≤ l.length - 2 by omega,
              show 2 ≤ l.length - 4 by omega, show ¬ 2 ≤ l.length - 6 by omega,
              headerReads, h6, hr, h8, after, capped, b0, b2, b4, List.drop_drop, uintOf_val,
              m4, show 8 ≤ beNat ((l.drop 4).take 2) by omega, endWith, endRest, hne,
              show l.length ≤ Usize.max by omega]
            by_cases hk : l.length ≤ 6 <;> simp [hk, intoError]
      · simp [recordReads, fields, readFields_plain, source, destination, length, checksum,
          u16Field, uintReads, h2, show 2 ≤ l.length - 2 by omega,
          show ¬ 2 ≤ l.length - 4 by omega, headerReads, h6, show ¬ 8 ≤ l.length by omega,
          after, capped, b0, b2, List.drop_drop, endWith, endRest, hne,
          show l.length ≤ Usize.max by omega]
        by_cases hk : l.length ≤ 4 <;> simp [hk, intoError]
    · simp [recordReads, fields, readFields_plain, source, destination, length, checksum,
        u16Field, uintReads, h2, show ¬ 2 ≤ l.length - 2 by omega, headerReads,
        show ¬ 6 ≤ l.length by omega, show ¬ 8 ≤ l.length by omega,
        after, capped, b0, endWith, endRest, hne,
        show l.length ≤ Usize.max by omega]
      by_cases hk : l.length ≤ 2 <;> simp [hk, intoError]
  · simp [recordReads, fields, readFields_plain, source, u16Field, uintReads, h2, headerReads,
      show ¬ 6 ≤ l.length by omega, show ¬ 8 ≤ l.length by omega, capped, endWith, endRest,
      show l.length ≤ Usize.max by omega]
    by_cases hl : l = [] <;> simp [hl, intoError]

/-- From its parser's start, the UDP `Header` reads `headerReads`, on every
input: 8 octets as the four big-endian 16-bit fields, refusing
`Error::Length` after 6 octets exactly when Length is below 8, and wanting
more on shorter input. -/
theorem header_reads (s : layout.Record udp.Header udp.Error Seen Parts)
    (hs : (HeaderLayout).parser = ok s) :
    (layoutParser HeaderLayout).ReadsFrom s headerReads := by
  have h := record_reads HeaderWrites fields value refusals nothing
    header_shape s hs
  have he : recordReads value refusals fields nothing = headerReads :=
    funext reads_eq
  rw [he] at h
  exact h

/-! ## The wire spec -/

/-- The spec's octet for a translated byte. -/
def oct (b : U8) : UInt8 := ⟨b.bv⟩

theorem beNat_two (x y : U8) : beNat [x, y] = Udp.be16 (oct x) (oct y) := rfl

/-- The header's fields as the spec's `Udp.Header` (RFC 768, Format). -/
def specHeader (h : udp.Header) : Udp.Header :=
  { srcPort := h.source.val, dstPort := h.destination.val, length := h.length.val,
    checksum := h.checksum.val }

/-- The parser against the wire spec, on every input. With at least 8
octets, `parseHeader` finds a header; the parser gives exactly that header
when its Length is at least 8, and otherwise refuses with `Error::Length`,
which is the spec's `lengthBelowMinimum` rejection. With fewer than 8
octets `parseHeader` finds none (the spec's `truncatedHeader`) and the
parser gives no header. -/
theorem header_parse_spec (l : Bytes) :
    (8 ≤ l.length → ∃ h, Udp.parseHeader (l.map oct) = some h ∧
      ((Udp.headerLen ≤ h.length ∧ ∃ v, headerReads l = .last v 8 ∧ specHeader v = h) ∨
       (h.length < Udp.headerLen ∧ headerReads l = .refuse .Length 6 ∧
        ∀ ctx, Udp.RejectAllowed ctx (l.map oct) .lengthBelowMinimum))) ∧
    (l.length < 8 → Udp.parseHeader (l.map oct) = none ∧
      (∀ ctx, Udp.RejectAllowed ctx (l.map oct) .truncatedHeader) ∧
      ∀ v n, headerReads l ≠ .last v n) := by
  constructor
  · intro h8
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
      match l, h8 with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    have hp : Udp.parseHeader ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).map oct) =
        some ⟨Udp.be16 (oct b0) (oct b1), Udp.be16 (oct b2) (oct b3), Udp.be16 (oct b4) (oct b5),
          Udp.be16 (oct b6) (oct b7)⟩ := rfl
    refine ⟨_, hp, ?_⟩
    by_cases hr : Udp.be16 (oct b4) (oct b5) < 8
    · right
      refine ⟨by simpa [Udp.headerLen] using hr, ?_, fun ctx => ⟨_, hp, by simpa [Udp.headerLen] using hr⟩⟩
      simp [headerReads, beNat_two, hr]
    · left
      refine ⟨by simp [Udp.headerLen]; omega,
        headerValue (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest),
        by simp [headerReads, beNat_two, hr], ?_⟩
      have v : ∀ k (h : k + 2 ≤ 8), (field16 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) k).val =
          beNat (((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop k).take 2) :=
        fun k h => field16_val _ k (by simp; omega)
      simp only [specHeader, headerValue, v 0 (by omega), v 2 (by omega), v 4 (by omega),
        v 6 (by omega)]
      simp [beNat_two]
  · intro h8
    have hp : Udp.parseHeader (l.map oct) = none := by
      match l, h8 with
      | [], _ => rfl
      | [_], _ => rfl
      | [_, _], _ => rfl
      | [_, _, _], _ => rfl
      | [_, _, _, _], _ => rfl
      | [_, _, _, _, _], _ => rfl
      | [_, _, _, _, _, _], _ => rfl
      | [_, _, _, _, _, _, _], _ => rfl
    refine ⟨hp, fun _ => hp, fun v n he => ?_⟩
    unfold headerReads at he
    split at he
    · cases he
    · split at he
      · omega
      · cases he

/-! ## What the header writes -/

theorem from_shape : FromIs udp.Error.Insts.CoreConvertFromFlaw udp.Error.Shape := fun _ => rfl

/-- What `Layout::emitter` gives for a header: when Length is at least 8, an
emitter that writes the four fields big-endian, two octets each, in order;
otherwise the refusal `Error::Length` (RFC 768 Fields). -/
theorem header_emitter (v : udp.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter v bytes)
      (if 8 ≤ v.length.val then
        .Ok (beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
          (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val)))
      else .Err .Length) := by
  have hc := emits_cons _ udp.Error.Shape from_shape _ _ v.source _ bytes _ _
    (int16_be_emitter v.source bytes)
    (emits_cons _ udp.Error.Shape from_shape _ _ v.destination _ bytes _ _
      (int16_be_emitter v.destination bytes)
      (emits_cons _ udp.Error.Shape from_shape _ _ v.length _ bytes _ _
        (int16_be_emitter v.length bytes)
        (emits_last _ udp.Error.Shape from_shape _ v.checksum bytes _
          (int16_be_emitter v.checksum bytes))))
  show EmitsAs _ (udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.emitter v bytes) _
  unfold udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.emitter
  by_cases h8 : 8 ≤ v.length.val
  · simp only [mapRefusal, thenOutcome] at hc
    simp [udp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairIntU16BeTupleErrorSeenPartsPairU16PairU16PairU16PairU16Tuple.values, h8]
    exact hc
  · simp [udp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairIntU16BeTupleErrorSeenPartsPairU16PairU16PairU16PairU16Tuple.values, h8, EmitsAs]

/-- The header's bytes, followed by the data, are the wire spec's `layout`
of the datagram with that checksum field: ports, Length (header plus data)
and checksum, each two octets most significant first (RFC 768 Format). -/
theorem header_layout (v : udp.Header) (d : Udp.Datagram) (x : Nat)
    (hs : v.source.val = d.srcPort) (hd : v.destination.val = d.dstPort)
    (hl : v.length.val = Udp.headerLen + d.data.length) (hx : v.checksum.val = x) :
    (beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
      (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val))).map oct ++ d.data =
      Udp.layout d x := by
  simp only [List.map_append, Udp.layout, Udp.beBytes, List.append_assoc]
  rw [hs, hd, hl, hx]
  rfl


/-! ## Reading the header straight from a slice -/

local notation "HeaderEmpty" =>
  udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.EMPTY

local notation "U16Shift" =>
  layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.shifted
    parse.Be.Insts.Fictionet_codecParseEndian

theorem header_opens :
    udp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairIntU16BeTupleErrorSeenPartsPairU16PairU16PairU16PairU16Tuple.OPENS =
      ok 0#u64 := by
  simp [udp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairIntU16BeTupleErrorSeenPartsPairU16PairU16PairU16PairU16Tuple.OPENS,
    lift, zero_shl_u32]

/-- A `u16 be` part's verdict that is a value: two octets, their number. -/
theorem u16_last (l : Bytes) (v : U16) (n : Nat)
    (h : uintReads 2#usize beNat 65535 (uintOf .U16) l = .last v n) :
    n = 2 ∧ 2 ≤ l.length ∧ v = uintOf .U16 (beNat (l.take 2)) := by
  unfold uintReads at h
  split at h
  · simp at h
  · split at h
    · rename_i hl
      split at h
      · simp only [Verdict.last.injEq] at h
        exact ⟨h.2.symm, hl, h.1.symm⟩
      · simp at h
    · simp at h

/-- `Layout::read` for the header gives only what its parser reads. -/
theorem header_read_sound : ReadSound (HeaderLayout).read headerReads := by
  apply Gives.sound
  intro bytes
  show Gives (udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.read bytes) _
  unfold udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.read
  rw [header_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of HeaderWrites
    udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.EMPTY
    ((HeaderEmpty).source, ((HeaderEmpty).destination, ((HeaderEmpty).length,
      ((HeaderEmpty).checksum, ())))) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
        (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
          (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size))))
  rw [show udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.size
      udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.EMPTY =
      layout.record_size HeaderWrites
        udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorRecordHeaderErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe2Error.EMPTY
      from rfl, hsz, bind_ok]
  split
  · exact gives_none _
  have hsh : ∀ v p, U16Shift v p = ok (.Ok v) := fun _ _ => rfl
  refine gives_bind
    (pair_read_gives _ _ u16_be_read_sound hsh bytes 0#usize _ fun n1 =>
      pair_read_gives _ _ u16_be_read_sound hsh bytes n1 _ fun n2 =>
        pair_read_gives _ _ u16_be_read_sound hsh bytes n2 _ fun n3 =>
          pair_read_gives _ _ u16_be_read_sound hsh bytes n3 _ fun n4 =>
            tuple_read_gives bytes n4)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, v3, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, n2, a2, h2, e2, n3, a3, h3,
    e3, he⟩
  simp only at he h0 h1 h2 h3
  change Gives (ite (v2 ≥ 8#u16) _ _) _
  by_cases r2 : v2 ≥ 8#u16
  swap
  · simp only [r2, ↓reduceIte]
    exact gives_none _
  simp only [r2, ↓reduceIte]
  rw [show udp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairIntU16BeTupleErrorSeenPartsPairU16PairU16PairU16PairU16Tuple.from_values
      (v0, (v1, (v2, (v3, ())))) =
      ok { source := v0, destination := v1, length := v2, checksum := v3 } from rfl, bind_ok]
  refine ⟨some (({ source := v0, destination := v1, length := v2, checksum := v3 } : udp.Header), e),
    rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  obtain ⟨k0, l0, x0⟩ := u16_last _ _ _ h0
  obtain ⟨k1, l1, x1⟩ := u16_last _ _ _ h1
  obtain ⟨k2, l2, x2⟩ := u16_last _ _ _ h2
  obtain ⟨k3, l3, x3⟩ := u16_last _ _ _ h3
  have p1 : a0.val = 2 := by simp at e0; omega
  have p2 : a1.val = 4 := by omega
  have p3 : a2.val = 6 := by omega
  have p4 : e.val = 8 := by subst he; omega
  rw [p1] at l1 x1
  rw [p2] at l2 x2
  rw [p3] at l3 x3
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at l0 x0
  have hlen : 8 ≤ bytes.val.length := by simp at l3; omega
  have b4 := beNat2 bytes.val 4 (by omega)
  have hv2 : v2.val = beNat ((bytes.val.drop 4).take 2) := by
    rw [x2, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hr : ¬ beNat ((bytes.val.drop 4).take 2) < 8 := by
    have : 8 ≤ v2.val := by simpa using r2
    omega
  simp only [headerReads, hr, and_false, ↓reduceIte, hlen, p4, headerValue, field16,
    x0, x1, x2, x3, List.drop_zero]

#print axioms header_reads
#print axioms header_parse_spec
#print axioms header_emitter
#print axioms header_layout
#print axioms header_read_sound

end UdpHeader
