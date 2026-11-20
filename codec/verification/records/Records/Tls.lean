module

public import CodecMeaning.Parts
public import CodecMeaning.RecordRead
public import FictionetProtoTls

@[expose] public section

/-! # The TLS 1.3 protected record

`protocols/tls/src/tls.rs` declares the record with `layout!`:

```
pub struct Ciphertext13 else Error {
    opaque_type: u8 where (23, else Error::Value),
    legacy_version: u16 be where (0x0303, else Error::Version),
    length: u16 be where (1..=16640, else Error::Length) covers {
        encrypted_record: bytes,
    },
}
```

`length` is a length: it covers `encrypted_record`, which is the bytes from
the sixth to where `length` ends, as a span of the record. Its proof is its
field list, discharged place by place. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_tls CodecInputProofs Wire CodecMeaning.Parts

namespace CodecMeaning.Tls

local notation "RecordFields" => tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts
local notation "RecordLayout" =>
  tls.Ciphertext13.Insts.Fictionet_codecLayoutLayoutACiphertext13ErrorRecordCiphertext13ErrorSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutBytesError
local notation "RecordWrites" =>
  tls.Ciphertext13.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairToEndTupleErrorSeenPartsPairU8PairU16PairU16PairSpanTuple
local notation "FF" => tls.Error.Insts.CoreConvertFromFlaw

abbrev Seen := tls.Ciphertext13.CODEC.Seen
abbrev Parts := tls.Ciphertext13.CODEC.Parts

/-- The record's own refusals, each a `Flaw` in `Shape`. -/
abbrev refusals : Refusals tls.Error := Refusals.of .Shape

theorem from_shape : FromIs FF tls.Error.Shape := fun _ => rfl

/-- `opaque_type: u8 where (23, else Error::Value)`. -/
def opaqueType : Field tls.Error Seen Parts :=
  u8Field FF .Shape (fun s v => { s with opaque_type := v })
    (fun s => if s.opaque_type = 23#u8 then none else some .Value)
    (fun pt => pt.1) (fun pt p => (p, pt.2))

/-- `legacy_version: u16 be where (0x0303, else Error::Version)`. -/
def legacyVersion : Field tls.Error Seen Parts :=
  u16Field FF .Shape (fun s v => { s with legacy_version := v })
    (fun s => if s.legacy_version = 771#u16 then none else some .Version)
    (fun pt => pt.2.1) (fun pt p => (pt.1, (p, pt.2.2)))

/-- `length: u16 be where (1..=16640, else Error::Length) covers { .. }`. -/
def length : Field tls.Error Seen Parts :=
  u16Field FF .Shape (fun s v => { s with length := v })
    (fun s => if 1#u16 ≤ s.length ∧ s.length ≤ 16640#u16 then none else some .Length)
    (fun pt => pt.2.2.1) (fun pt p => (pt.1, (pt.2.1, (p, pt.2.2.2)))) .opens

/-- `encrypted_record: bytes`, the field `length` covers. -/
def encryptedRecord : Field tls.Error Seen Parts :=
  tailField FF .Shape (fun s v => { s with encrypted_record := v }) (fun _ => none)
    (fun pt => pt.2.2.2.1) (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (p, ()))))) .closes

/-- The record's fields, in order. -/
def fields : List (Field tls.Error Seen Parts) := [opaqueType, legacyVersion, length, encryptedRecord]

/-- No field read: the code's `NOTHING`. -/
def nothing : Seen := tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.NOTHING

/-- The struct the fields make. -/
def value (s : Seen) : tls.Ciphertext13 :=
  { opaque_type := s.opaque_type, legacy_version := s.legacy_version,
    encrypted_record := s.encrypted_record }

/-! ## Each field's laws -/

theorem lens {P : Type} (get : Parts → P) (put : Parts → P → Parts) (h1 : ∀ pt p, get (put pt p) = p)
    (h2 : ∀ pt, put pt (get pt) = pt) (h3 : ∀ pt p q, put (put pt p) q = put pt q) : Lens get put :=
  ⟨h1, h2, h3⟩

theorem laws_eq (i : Nat) (f : Field tls.Error Seen Parts) (hf : fields[i]? = some f) :
    f.Laws refusals := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u8_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact tail_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

/-! ## The code `layout!` wrote, place by place -/

theorem full_at_eq (i : Nat) (f : Field tls.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (RecordFields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show tls.Ciphertext13.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold tls.Ciphertext13.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field tls.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (RecordFields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show tls.Ciphertext13.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold tls.Ciphertext13.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field tls.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (RecordFields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show tls.Ciphertext13.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold tls.Ciphertext13.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply run_at_there

theorem later_eq (i : Nat) (f : Field tls.Error Seen Parts) (j : Nat) (g : Field tls.Error Seen Parts)
    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem record_done : (RecordFields).DONE = ok 4#usize := by
  simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.DONE, lift]
  rfl

theorem record_parts : (RecordFields).parts = ok ((uintStart U8 1#usize, (uintStart U16 2#usize,
    (uintStart U16 2#usize, (tailStart, ())))) : Parts) := by
  simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.parts,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser,
    layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.parser,
    parse.Uint.new, uintStart, tailStart]

/-- `COVERED`: bit 3, `encrypted_record`, which `length` covers. -/
theorem record_covered : ∃ c : U64, (RecordFields).COVERED = ok c ∧ c.val = 8 := by
  have h3 : (IScalar.hcast .U32 3#isize).val = 3 := by simp
  obtain ⟨z3, hz3, hv3⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec 1#u64 (IScalar.hcast .U32 3#isize) _ (by rw [h3]; decide) rfl)
  refine ⟨z3, ?_, ?_⟩
  · simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.COVERED, lift,
      zero_shl_u32, hz3]
  · rw [hv3.1, h3]; simp [u64_size]

theorem settle_opaqueType (R : layout.Record tls.Ciphertext13 tls.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 0) :
    (RecordFields).settle_field R ending = settleAt opaqueType refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    opaqueType, u8Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · simp; split <;> simp_all (config := {decide := true}) [UScalar.eq_equiv, uscalar_mk_val, moved, uintOf_self]
  · simp

theorem settle_legacyVersion (R : layout.Record tls.Ciphertext13 tls.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 1) :
    (RecordFields).settle_field R ending = settleAt legacyVersion refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    legacyVersion, u16Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · simp; split <;> simp_all (config := {decide := true}) [UScalar.eq_equiv, uscalar_mk_val, moved, uintOf_self]
  · simp

theorem settle_length (R : layout.Record tls.Ciphertext13 tls.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 2) :
    (RecordFields).settle_field R ending = settleAt length refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    length, u16Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · have hvm : v.val ≤ Usize.max := by scalar_tac
    by_cases h1 : 1 ≤ v.val <;> by_cases h2 : v.val ≤ 16640 <;>
      simp [h1, h2, U16.Insts.Fictionet_codecParseNumber.wide, count_of_eq, hvm, moved]
  · simp

theorem settle_encryptedRecord (R : layout.Record tls.Ciphertext13 tls.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 3) :
    (RecordFields).settle_field R ending = settleAt encryptedRecord refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    encryptedRecord, tailField, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega),
    at_place a 3#isize 3 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · by_cases h0 : lf = 0#usize
    · simp [h0, moved]; rfl
    · have : lf.val ≠ 0 := by intro h; apply h0; scalar_tac
      simp [h0, this, tls.Error.Insts.CoreConvertFromFlaw.from]
  · simp

theorem settle_eq (i : Nat) (f : Field tls.Error Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record tls.Ciphertext13 tls.Error Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (RecordFields).settle_field R ending = settleAt f refusals R ending := by
  rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact settle_opaqueType R ending ha
  · exact settle_legacyVersion R ending ha
  · exact settle_length R ending ha
  · exact settle_encryptedRecord R ending ha

theorem first_nothing (f : Field tls.Error Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  simp [Field.parser, layoutParser, opaqueType, u8Field, uintStart,
    parse.Uint.Insts.Fictionet_codecParseParseTUintError.end] at hs
  obtain ⟨_, hp⟩ := Prod.mk.inj hs
  subst hp
  simp [Field.parser, layoutParser, opaqueType, u8Field,
    parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
    core.option.Option.take] at hn ⊢
  obtain ⟨_, hp⟩ := Prod.mk.inj hn
  subst hp
  simp

/-- The record's `Shape`: its field list and the code `layout!` wrote for it. -/
theorem record_shape : Shape RecordWrites fields value refusals nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨4#usize, record_done, rfl⟩
  covered := by
    obtain ⟨c, hc, hcv⟩ := record_covered
    refine ⟨c, hc, fun i f hf => ?_⟩
    rw [hcv]
    rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> decide
  nothing := rfl
  parts := ⟨_, record_parts, fun i f hf => by
    rcases i with _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl

/-! ## What the record reads -/

/-- The big-endian number of the `n` bytes from offset `i`. -/
def num (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

theorem max_ge : 16650 ≤ Usize.max := by scalar_tac

/-- The record in the first `5 + len` bytes, its length field `len`: the
encrypted record is the span from byte 5 to where the length ends. -/
def recordValue (l : Bytes) (len : Nat) (h : len ≤ 16640) : tls.Ciphertext13 :=
  { opaque_type := uintOf .U8 (num l 0 1), legacy_version := uintOf .U16 (num l 1 2),
    encrypted_record := spanOf ⟨5, 5 + len⟩ (by
      show 5 ≤ Usize.max ∧ 5 + len ≤ Usize.max
      have := max_ge; exact ⟨by omega, by omega⟩) }

/-- What the TLS 1.3 protected record reads. After 1 byte, an opaque type
other than 23 refuses `Value`; after 3, a legacy version other than 0x0303
refuses `Version`; after 5, a length outside 1 to 16640 refuses `Length`;
then the encrypted record as the span of the bytes up to where the length
ends, 5 + length bytes in all. On fewer bytes it takes them all and wants
more; ending there refuses with `Cut` within the header, unless no byte
came, and with `Spare` after it, since the length's bytes are not all
there. -/
def recordReads13 (l : Bytes) : Verdict tls.Ciphertext13 tls.Error :=
  if l = [] then .short .nothing
  else if num l 0 1 ≠ 23 then .refuse .Value 1
  else if l.length < 3 then .short (.refuse (.Shape .Cut))
  else if num l 1 2 ≠ 771 then .refuse .Version 3
  else if l.length < 5 then .short (.refuse (.Shape .Cut))
  else if h : 1 ≤ num l 3 2 ∧ num l 3 2 ≤ 16640 then
    if l.length < 5 + num l 3 2 then .short (.refuse (.Shape .Spare))
    else .last (recordValue l (num l 3 2) h.2) (5 + num l 3 2)
  else .refuse .Length 5

theorem num_lt (l : Bytes) (i n : Nat) : num l i n < 256 ^ n := by
  have := beNat_lt ((l.drop i).take n)
  have hl : ((l.drop i).take n).length ≤ n := by simp
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hl)

theorem num_drop (l : Bytes) (i j n : Nat) : num (l.drop i) j n = num l (i + j) n := by
  simp [num, List.drop_drop]

theorem u16_reads_at (l : Bytes) (h : 2 ≤ l.length) :
    uintReads 2#usize beNat 65535 (uintOf .U16) l = .last (uintOf .U16 (num l 0 2)) 2 := by
  have := num_lt l 0 2
  simp only [num, List.drop_zero] at this
  simp [uintReads, h, num, show beNat (l.take 2) ≤ 65535 by omega]

theorem u8_reads_at (l : Bytes) (h : 1 ≤ l.length) :
    uintReads 1#usize beNat 255 (uintOf .U8) l = .last (uintOf .U8 (num l 0 1)) 1 := by
  have := num_lt l 0 1
  simp only [num, List.drop_zero] at this
  simp [uintReads, h, num, show beNat (l.take 1) ≤ 255 by omega]

theorem u16_reads_short (l : Bytes) (h : l.length < 2) :
    uintReads 2#usize beNat 65535 (uintOf .U16) l =
      .short (if l = [] then .nothing else .refuse .Cut) := by
  simp [uintReads, show ¬ 2 ≤ l.length by omega]

/-- The encrypted record, `k` bytes of the length left, the field starting
at byte 5. -/
theorem encrypted_reads (s : Seen) (k : Nat) (hk : 1 ≤ k) (hk2 : k ≤ 16640) (l : Bytes) :
    readFields value refusals [encryptedRecord] s false k 5 l =
      if k ≤ l.length then
        .last (value { s with encrypted_record := spanOf ⟨5, k + 5⟩ (by
          show 5 ≤ Usize.max ∧ k + 5 ≤ Usize.max
          have := max_ge; exact ⟨by omega, by omega⟩) }) k
      else .short (.refuse (.Shape .Spare)) := by
  have hm := max_ge
  have hlen : (l.take k).length ≤ Usize.max := by simp; omega
  simp only [readFields, encryptedRecord, tailField, Role.covered, ↓reduceIte, tailReads, hlen,
    ↓reduceDIte]
  by_cases h : k ≤ l.length
  · have hc : 5 ≤ Usize.max ∧ k + 5 ≤ Usize.max := ⟨by omega, by omega⟩
    simp [h, thenRest, Field.got, spanShift, Field.settle, after, hc]
  · have hc : 5 ≤ Usize.max ∧ min k l.length + 5 ≤ Usize.max := ⟨by omega, by omega⟩
    have hs : k - l.length ≠ 0 := by omega
    simp [h, endWith, Field.got, spanShift, Field.settle, hc, hs]

/-- The length, the field starting at byte 3. -/
theorem length_reads (s : Seen) (l : Bytes) (h2 : 2 ≤ l.length) :
    readFields value refusals [length, encryptedRecord] s false 0 3 l =
      if 1 ≤ num l 0 2 ∧ num l 0 2 ≤ 16640 then
        after 2 (readFields value refusals [encryptedRecord]
          { s with length := uintOf .U16 (num l 0 2) } false (num l 0 2) 5 (l.drop 2))
      else .refuse .Length 2 := by
  have hlt := num_lt l 0 2
  have hm := max_ge
  have hv : (uintOf .U16 (num l 0 2)).val = num l 0 2 := by
    rw [uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [readFields, length, u16Field, Role.covered, Bool.false_eq_true, ↓reduceIte,
    u16_reads_at _ h2]
  by_cases h : 1 ≤ num l 0 2 ∧ num l 0 2 ≤ 16640
  · have hr : 1#u16 ≤ uintOf .U16 (num l 0 2) ∧ uintOf .U16 (num l 0 2) ≤ 16640#u16 := by
      constructor <;> scalar_tac
    simp [h, thenRest, Field.got, Field.settle, hr, hv, show num l 0 2 ≤ Usize.max by omega]
  · simp [h, thenRest, Field.got, Field.settle, hv]

theorem reads_eq (l : Bytes) :
    recordReads value refusals fields nothing l = recordReads13 l := by
  have hm := max_ge
  have ho : opaqueType.role = .plain ∧ ∀ v p, opaqueType.shift v p = some v :=
    ⟨rfl, fun _ _ => rfl⟩
  have hv : legacyVersion.role = .plain ∧ ∀ v p, legacyVersion.shift v p = some v :=
    ⟨rfl, fun _ _ => rfl⟩
  simp only [recordReads, fields]
  rw [readFields_plain _ _ _ _ _ _ _ _ _ ho.1 ho.2]
  by_cases he : l = []
  · subst he
    simp [recordReads13, opaqueType, u8Field, uintReads, endWith, capped]
  have hr : opaqueType.reads l = .last (uintOf .U8 (num l 0 1)) 1 :=
    u8_reads_at l (by cases l with | nil => exact absurd rfl he | cons _ _ => simp)
  rw [hr]
  have hlt0 := num_lt l 0 1
  have hz0 : uintOf .U8 (num l 0 1) = 23#u8 ↔ num l 0 1 = 23 := by
    rw [UScalar.eq_equiv, uintOf_val, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]; simp
  by_cases h23 : num l 0 1 = 23
  swap
  · simp [opaqueType, u8Field, hz0, h23, recordReads13, he, capped,
      show 1 ≤ Usize.max by omega]
  have hz0' : uintOf .U8 (num l 0 1) = 23#u8 := hz0.mpr h23
  simp only [opaqueType, u8Field, hz0', ↓reduceIte]
  rw [readFields_plain _ _ _ _ _ _ _ _ _ hv.1 hv.2]
  by_cases h3 : l.length < 3
  · have hr2 : legacyVersion.reads (l.drop 1) =
        .short (if l.length = 1 then .nothing else .refuse .Cut) := by
      show uintReads 2#usize beNat 65535 (uintOf .U16) (l.drop 1) = _
      rw [u16_reads_short (l.drop 1) (by simp; omega)]
      by_cases h11 : l.length = 1
      · have hd : l.drop 1 = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [ite_eq_left hd, ite_eq_left h11]; rfl
      · have hl1 : 1 ≤ l.length := by cases l with | nil => exact absurd rfl he | cons _ _ => simp
        have hd : l.drop 1 ≠ [] := fun h => by have := List.drop_eq_nil_iff.mp h; omega
        rw [ite_eq_right hd, ite_eq_right h11]; rfl
    rw [hr2]
    by_cases h11 : l.length = 1 <;>
      simp [h11, recordReads13, he, h23, h3, endWith, capped, after, legacyVersion, u16Field,
        uintFlaw, show l.length ≤ Usize.max by omega, show Usize.max ≠ 0 by omega]
  have hr2 : legacyVersion.reads (l.drop 1) = .last (uintOf .U16 (num l 1 2)) 2 := by
    have := u16_reads_at (l.drop 1) (by simp; omega)
    rw [num_drop] at this; exact this
  rw [hr2]
  have hlt1 := num_lt l 1 2
  have hz1 : uintOf .U16 (num l 1 2) = 771#u16 ↔ num l 1 2 = 771 := by
    rw [UScalar.eq_equiv, uintOf_val, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]; simp
  by_cases h771 : num l 1 2 = 771
  swap
  · simp [legacyVersion, u16Field, hz1, h771, recordReads13, he, h23, h3, after, capped,
      show 3 ≤ Usize.max by omega]
  have hz1' : uintOf .U16 (num l 1 2) = 771#u16 := hz1.mpr h771
  simp only [legacyVersion, u16Field, hz1', ↓reduceIte]
  by_cases h5 : l.length < 5
  · have hl : ((l.drop 1).drop 2).length < 2 := by simp; omega
    have hr3 : length.reads ((l.drop 1).drop 2) =
        .short (if l.length = 3 then .nothing else .refuse .Cut) := by
      show uintReads 2#usize beNat 65535 (uintOf .U16) ((l.drop 1).drop 2) = _
      rw [u16_reads_short _ hl]
      by_cases h33 : l.length = 3 <;> simp [h33, List.drop_eq_nil_iff] <;>
        first | rfl | (rw [ite_eq_right (by omega)]; rfl)
    rw [show length :: encryptedRecord :: [] = [length, encryptedRecord] from rfl]
    simp only [readFields, length, u16Field, Role.covered] at hr3 ⊢
    rw [hr3]
    by_cases h33 : l.length = 3 <;>
      simp [h33, endWith, recordReads13, he, h23, h3, h771, h5, after, capped, uintFlaw,
        show 3 ≤ Usize.max by omega, show l.length ≤ Usize.max by omega]
  rw [List.drop_drop, show 1 + 2 = 3 from rfl,
    show length :: encryptedRecord :: [] = [length, encryptedRecord] from rfl,
    length_reads _ _ (by simp; omega), num_drop]
  simp only [Nat.add_zero]
  by_cases hn : 1 ≤ num l 3 2 ∧ num l 3 2 ≤ 16640
  swap
  · simp [hn, recordReads13, he, h23, h3, h771, h5, after, capped, show 5 ≤ Usize.max by omega]
  simp only [hn, and_self, ↓reduceIte]
  rw [List.drop_drop, show 2 + 3 = 5 from rfl, encrypted_reads _ _ hn.1 hn.2]
  by_cases hl : 5 + num l 3 2 ≤ l.length
  · have hl2 : num l 3 2 ≤ (l.drop 5).length := by simp; omega
    have hl' : ¬ l.length < 5 + num l 3 2 := by omega
    rw [ite_eq_left hl2]
    simp only [recordReads13, he, h23, h3, h771, h5, hn, hl', after, capped]
    simp
    have hsum : 1 + (2 + (2 + num l 3 2)) = 5 + num l 3 2 := by omega
    rw [hsum, ite_eq_left (show 5 + num l 3 2 ≤ Usize.max by omega)]
    simp only [value, recordValue, hz0', hz1']
    congr 1; congr 1
    exact eq_spanOf _ _ _ (by simp) (by simp; omega)
  · have hl2 : ¬ num l 3 2 ≤ (l.drop 5).length := by simp; omega
    have hl' : l.length < 5 + num l 3 2 := by omega
    rw [ite_eq_right hl2]
    simp [recordReads13, he, h23, h3, h771, h5, hn, hl', after, capped,
      show l.length ≤ Usize.max by omega]

/-- From its parser's start, the TLS 1.3 protected record `Ciphertext13`
reads `recordReads13`, on every input: the opaque type, the legacy version
and the length, then the encrypted record as the span of the bytes up to
where the length ends; refusing `Value`, `Version` or `Length` exactly when
those rules fail, and wanting more on shorter input. -/
theorem ciphertext13_reads (s : layout.Record tls.Ciphertext13 tls.Error Seen Parts)
    (hs : (RecordLayout).parser = ok s) :
    (layoutParser RecordLayout).ReadsFrom s recordReads13 := by
  have h := record_reads RecordWrites fields value refusals nothing record_shape s hs
  have he : recordReads value refusals fields nothing = recordReads13 := funext reads_eq
  rw [he] at h
  exact h

#print axioms ciphertext13_reads

theorem ciphertext13_read_sound : ReadSound (RecordLayout).read recordReads13 := by
  apply Gives.sound
  intro bytes
  show Gives (tls.Ciphertext13.Insts.Fictionet_codecLayoutLayoutACiphertext13ErrorRecordCiphertext13ErrorSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutBytesError.read bytes) _
  unfold tls.Ciphertext13.Insts.Fictionet_codecLayoutLayoutACiphertext13ErrorRecordCiphertext13ErrorSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutBytesError.read
  have hopens : tls.Ciphertext13.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairToEndTupleErrorSeenPartsPairU8PairU16PairU16PairSpanTuple.OPENS = ok 4#u64 := by
    simp [tls.Ciphertext13.Insts.Fictionet_codecLayoutWritesPairU8PairIntU16BePairIntU16BePairToEndTupleErrorSeenPartsPairU8PairU16PairU16PairSpanTuple.OPENS,
      lift, zero_shl_u32]
    obtain ⟨v, hv, he⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_spec 1#u64 (IScalar.hcast .U32 2#isize) _ (by simp) rfl)
    rw [hv]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [he.1]
    simp [u64_size]
  rw [hopens, bind_ok]
  exact gives_none _

#print axioms ciphertext13_read_sound

end CodecMeaning.Tls
