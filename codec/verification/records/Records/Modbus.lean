import Records.Parts
import FictionetProtoModbus

/-! # The Modbus/TCP frame

`protocols/modbus/src/modbus.rs` declares the frame with `layout!`:

```
pub struct Frame else Error {
    transaction: u16 be,
    protocol: u16 be where (0, else Error::Protocol),
    length: u16 be where (2..=254, else Error::Length) covers {
        unit: u8,
        pdu: bytes,
    },
}
```

`length` is a length: it covers `unit` and `pdu`, so `pdu` is the bytes
from the eighth to where `length` ends, as a span of the frame. Its proof is
its field list, discharged place by place. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning.Parts

namespace CodecMeaning.Modbus

local notation "FrameFields" => modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts
local notation "FrameLayout" =>
  modbus.Frame.Insts.Fictionet_codecLayoutLayoutAFrameErrorRecordFrameErrorSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2SeqPutUintBe1PutBytesError
local notation "FrameWrites" =>
  modbus.Frame.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8PairToEndTupleErrorSeenPartsPairU16PairU16PairU16PairU8PairSpanTuple
local notation "FF" => modbus.Error.Insts.CoreConvertFromFlaw

abbrev Seen := modbus.Frame.CODEC.Seen
abbrev Parts := modbus.Frame.CODEC.Parts

/-- The frame's own refusals, each a `Flaw` in `Shape`. -/
abbrev refusals : Refusals modbus.Error := Refusals.of .Shape

theorem from_shape : FromIs FF modbus.Error.Shape := fun _ => rfl

/-- `transaction: u16 be`. -/
def transaction : Field modbus.Error Seen Parts :=
  u16Field FF .Shape (fun s v => { s with transaction := v }) (fun _ => none)
    (fun pt => pt.1) (fun pt p => (p, pt.2))

/-- `protocol: u16 be where (0, else Error::Protocol)`. -/
def protocol : Field modbus.Error Seen Parts :=
  u16Field FF .Shape (fun s v => { s with protocol := v })
    (fun s => if s.protocol = 0#u16 then none else some .Protocol)
    (fun pt => pt.2.1) (fun pt p => (pt.1, (p, pt.2.2)))

/-- `length: u16 be where (2..=254, else Error::Length) covers { .. }`. -/
def length : Field modbus.Error Seen Parts :=
  u16Field FF .Shape (fun s v => { s with length := v })
    (fun s => if 2#u16 ≤ s.length ∧ s.length ≤ 254#u16 then none else some .Length)
    (fun pt => pt.2.2.1) (fun pt p => (pt.1, (pt.2.1, (p, pt.2.2.2)))) .opens

/-- `unit: u8`, which `length` covers. -/
def unit : Field modbus.Error Seen Parts :=
  u8Field FF .Shape (fun s v => { s with unit := v }) (fun _ => none)
    (fun pt => pt.2.2.2.1) (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (p, pt.2.2.2.2))))) .inside

/-- `pdu: bytes`, the last field `length` covers. -/
def pdu : Field modbus.Error Seen Parts :=
  tailField FF .Shape (fun s v => { s with pdu := v }) (fun _ => none)
    (fun pt => pt.2.2.2.2.1) (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (pt.2.2.2.1, (p, ())))))) .closes

/-- The frame's fields, in order. -/
def fields : List (Field modbus.Error Seen Parts) := [transaction, protocol, length, unit, pdu]

/-- No field read: the code's `NOTHING`. -/
def nothing : Seen := modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.NOTHING

/-- The struct the fields make. -/
def value (s : Seen) : modbus.Frame :=
  { transaction := s.transaction, protocol := s.protocol, unit := s.unit, pdu := s.pdu }


/-! ## Each field's laws -/

theorem lens {P : Type} (get : Parts → P) (put : Parts → P → Parts) (h1 : ∀ pt p, get (put pt p) = p)
    (h2 : ∀ pt, put pt (get pt) = pt) (h3 : ∀ pt p q, put (put pt p) q = put pt q) : Lens get put :=
  ⟨h1, h2, h3⟩

theorem laws_eq (i : Nat) (f : Field modbus.Error Seen Parts) (hf : fields[i]? = some f) :
    f.Laws refusals := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u16_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact tail_laws _ _ from_shape _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

/-! ## The code `layout!` wrote, place by place -/

theorem full_at_eq (i : Nat) (f : Field modbus.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (FrameFields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show modbus.Frame.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold modbus.Frame.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field modbus.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (FrameFields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show modbus.Frame.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold modbus.Frame.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field modbus.Error Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (FrameFields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show modbus.Frame.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold modbus.Frame.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply run_at_there

theorem later_eq (i : Nat) (f : Field modbus.Error Seen Parts) (j : Nat) (g : Field modbus.Error Seen Parts)
    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem frame_done : (FrameFields).DONE = ok 5#usize := by
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.DONE, lift]
  rfl

theorem frame_parts : (FrameFields).parts = ok ((uintStart U16 2#usize, (uintStart U16 2#usize,
    (uintStart U16 2#usize, (uintStart U8 1#usize, (tailStart, ()))))) : Parts) := by
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.parts,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser,
    layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.parser,
    parse.Uint.new, uintStart, tailStart]


/-- `COVERED`: bits 3 and 4, `unit` and `pdu`, which `length` covers. -/
theorem frame_covered : ∃ c : U64, (FrameFields).COVERED = ok c ∧ c.val = 24 := by
  have h3 : (IScalar.hcast .U32 3#isize).val = 3 := by simp
  have h4 : (IScalar.hcast .U32 4#isize).val = 4 := by simp
  obtain ⟨z3, hz3, hv3⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec 1#u64 (IScalar.hcast .U32 3#isize) _ (by rw [h3]; decide) rfl)
  obtain ⟨z4, hz4, hv4⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_spec 1#u64 (IScalar.hcast .U32 4#isize) _ (by rw [h4]; decide) rfl)
  refine ⟨z3 ||| z4, ?_, ?_⟩
  · simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.COVERED, lift,
      zero_shl_u32, hz3, hz4]
  · rw [UScalar.val_or, hv3.1, hv4.1, h3, h4]; simp [u64_size]

theorem settle_transaction (R : layout.Record modbus.Frame modbus.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 0) :
    (FrameFields).settle_field R ending = settleAt transaction refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    transaction, u16Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e <;> simp [moved, uintOf_self]

theorem settle_protocol (R : layout.Record modbus.Frame modbus.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 1) :
    (FrameFields).settle_field R ending = settleAt protocol refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    protocol, u16Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · simp; split <;> simp_all (config := {decide := true}) [UScalar.eq_equiv, uscalar_mk_val, moved, uintOf_self]
  · simp

theorem settle_length (R : layout.Record modbus.Frame modbus.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 2) :
    (FrameFields).settle_field R ending = settleAt length refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    length, u16Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · have hw : (UScalar.cast .U64 v).val = v.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hvm : v.val ≤ Usize.max := by scalar_tac
    by_cases h2 : 2 ≤ v.val <;> by_cases h254 : v.val ≤ 254 <;>
      simp [h2, h254, U16.Insts.Fictionet_codecParseNumber.wide, count_of_eq, hvm, moved]
  · simp

theorem settle_unit (R : layout.Record modbus.Frame modbus.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 3) :
    (FrameFields).settle_field R ending = settleAt unit refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    unit, u8Field, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega),
    at_place a 3#isize 3 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · simp [moved, uintOf_self]
  · simp

theorem settle_pdu (R : layout.Record modbus.Frame modbus.Error Seen Parts)
    (ending : Bool) (ha : R.at.val = 4) :
    (FrameFields).settle_field R ending = settleAt pdu refusals R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  simp [modbus.Frame.Insts.Fictionet_codecLayoutFieldsErrorSeenParts.settle_field, settleAt,
    pdu, tailField, lift, ha, Role.boundary, at_place a 0#isize 0 (by simp) (by omega),
    at_place a 1#isize 1 (by simp) (by omega), at_place a 2#isize 2 (by simp) (by omega),
    at_place a 3#isize 3 (by simp) (by omega), at_place a 4#isize 4 (by simp) (by omega)]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r, p⟩ := x
  rcases r with (_ | v) | e
  · simp [moved]
  · by_cases h0 : lf = 0#usize
    · have : lf.val = 0 := by rw [h0]; rfl
      simp [h0, moved]; rfl
    · have : lf.val ≠ 0 := by intro h; apply h0; scalar_tac
      simp [h0, this, modbus.Error.Insts.CoreConvertFromFlaw.from]
  · simp


theorem settle_eq (i : Nat) (f : Field modbus.Error Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record modbus.Frame modbus.Error Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (FrameFields).settle_field R ending = settleAt f refusals R ending := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact settle_transaction R ending ha
  · exact settle_protocol R ending ha
  · exact settle_length R ending ha
  · exact settle_unit R ending ha
  · exact settle_pdu R ending ha

theorem first_nothing (f : Field modbus.Error Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  simp [Field.parser, layoutParser, transaction, u16Field, uintStart,
    parse.Uint.Insts.Fictionet_codecParseParseTUintError.end] at hs
  obtain ⟨_, hp⟩ := Prod.mk.inj hs
  subst hp
  simp [Field.parser, layoutParser, transaction, u16Field,
    parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
    core.option.Option.take] at hn ⊢
  obtain ⟨_, hp⟩ := Prod.mk.inj hn
  subst hp
  simp

/-- The frame's `Shape`: its field list and the code `layout!` wrote for it. -/
theorem frame_shape : Shape FrameWrites fields value refusals nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨5#usize, frame_done, rfl⟩
  covered := by
    obtain ⟨c, hc, hcv⟩ := frame_covered
    refine ⟨c, hc, fun i f hf => ?_⟩
    rw [hcv]
    rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> decide
  nothing := rfl
  parts := ⟨_, frame_parts, fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl


/-! ## What the frame reads -/

/-- The big-endian number of the `n` bytes from offset `i`. -/
def num (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

theorem max_ge : 260 ≤ Usize.max := by scalar_tac

/-- The frame in the first `6 + len` bytes, its length field `len`: the
PDU is the span from byte 7 to where the length ends. -/
def frameValue (l : Bytes) (len : Nat) (h : len ≤ 254) : modbus.Frame :=
  { transaction := uintOf .U16 (num l 0 2), protocol := uintOf .U16 (num l 2 2),
    unit := uintOf .U8 (num l 6 1),
    pdu := spanOf ⟨7, 6 + len⟩ (by
      show 7 ≤ Usize.max ∧ 6 + len ≤ Usize.max
      have := max_ge; exact ⟨by omega, by omega⟩) }

/-- What the Modbus/TCP frame reads. After 4 bytes, a protocol identifier
other than 0 refuses `Protocol`; after 6, a length outside 2 to 254 refuses
`Length`; then the unit, and the PDU as the span of the bytes up to where
the length ends, 6 + length bytes in all. On fewer bytes it takes them all
and wants more; ending there refuses with `Cut` before the unit, unless no
byte came, and with `Spare` after it, since the length's bytes are not all
there. -/
def frameReads (l : Bytes) : Verdict modbus.Frame modbus.Error :=
  if l.length < 4 then .short (if l = [] then .nothing else .refuse (.Shape .Cut))
  else if num l 2 2 ≠ 0 then .refuse .Protocol 4
  else if l.length < 6 then .short (.refuse (.Shape .Cut))
  else if h : 2 ≤ num l 4 2 ∧ num l 4 2 ≤ 254 then
    if l.length < 7 then .short (.refuse (.Shape .Cut))
    else if l.length < 6 + num l 4 2 then .short (.refuse (.Shape .Spare))
    else .last (frameValue l (num l 4 2) h.2) (6 + num l 4 2)
  else .refuse .Length 6

theorem num_lt (l : Bytes) (i n : Nat) : num l i n < 256 ^ n := by
  have := beNat_lt ((l.drop i).take n)
  have hl : ((l.drop i).take n).length ≤ n := by simp
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hl)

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


/-- The pdu, `k` bytes of the length left, the field starting at byte 7. -/
theorem pdu_reads (s : Seen) (k : Nat) (hk : 1 ≤ k) (hk2 : k ≤ 253) (l : Bytes) :
    readFields value refusals [pdu] s false k 7 l =
      if k ≤ l.length then
        .last (value { s with pdu := spanOf ⟨7, k + 7⟩ (by
          show 7 ≤ Usize.max ∧ k + 7 ≤ Usize.max
          have := max_ge; exact ⟨by omega, by omega⟩) }) k
      else .short (.refuse (.Shape .Spare)) := by
  have hm := max_ge
  have hlen : (l.take k).length ≤ Usize.max := by simp; omega
  simp only [readFields, pdu, tailField, Role.covered, ↓reduceIte, tailReads, hlen, ↓reduceDIte]
  by_cases h : k ≤ l.length
  · have hc : 7 ≤ Usize.max ∧ k + 7 ≤ Usize.max := ⟨by omega, by omega⟩
    simp [h, thenRest, Field.got, spanShift, Field.settle, after, hc]
  · have hc : 7 ≤ Usize.max ∧ min k l.length + 7 ≤ Usize.max := ⟨by omega, by omega⟩
    have hs : k - l.length ≠ 0 := by omega
    simp [h, endWith, Field.got, spanShift, Field.settle, hc, hs]


/-- The unit, `n` bytes of the length left, the field starting at byte 6. -/
theorem unit_reads (s : Seen) (n : Nat) (hn : 2 ≤ n) (hn2 : n ≤ 254) (l : Bytes) :
    readFields value refusals [unit, pdu] s false n 6 l =
      if l = [] then .short (.refuse (.Shape .Cut))
      else after 1 (readFields value refusals [pdu] { s with unit := uintOf .U8 (num l 0 1) } false
        (n - 1) 7 (l.drop 1)) := by
  by_cases hl : l = []
  · subst hl
    simp [readFields, unit, u8Field, Role.covered, uintReads, endWith, show ¬ n = 0 by omega]
  · have h1 : 1 ≤ (l.take n).length := by
      cases l with
      | nil => exact absurd rfl hl
      | cons _ _ => simp; omega
    have hnum : num (l.take n) 0 1 = num l 0 1 := by
      simp [num, List.take_take, show min 1 n = 1 by omega]
    simp only [readFields, unit, u8Field, Role.covered, ↓reduceIte, u8_reads_at _ h1, hl, hnum]
    simp [thenRest, Field.got, Field.settle]

/-- The length, the field starting at byte 4. -/
theorem length_reads (s : Seen) (l : Bytes) (h2 : 2 ≤ l.length) :
    readFields value refusals [length, unit, pdu] s false 0 4 l =
      if 2 ≤ num l 0 2 ∧ num l 0 2 ≤ 254 then
        after 2 (readFields value refusals [unit, pdu]
          { s with length := uintOf .U16 (num l 0 2) } false (num l 0 2) 6 (l.drop 2))
      else .refuse .Length 2 := by
  have hlt := num_lt l 0 2
  have hm := max_ge
  have hv : (uintOf .U16 (num l 0 2)).val = num l 0 2 := by
    rw [uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [readFields, length, u16Field, Role.covered, Bool.false_eq_true, ↓reduceIte,
    u16_reads_at _ h2]
  by_cases h : 2 ≤ num l 0 2 ∧ num l 0 2 ≤ 254
  · have hr : 2#u16 ≤ uintOf .U16 (num l 0 2) ∧ uintOf .U16 (num l 0 2) ≤ 254#u16 := by
      constructor <;> scalar_tac
    simp [h, thenRest, Field.got, Field.settle, hr, hv, show num l 0 2 ≤ Usize.max by omega]
  · simp [h, thenRest, Field.got, Field.settle, hv]


theorem num_drop (l : Bytes) (i j n : Nat) : num (l.drop i) j n = num l (i + j) n := by
  simp [num, List.drop_drop]

theorem u16_reads_short (l : Bytes) (h : l.length < 2) :
    uintReads 2#usize beNat 65535 (uintOf .U16) l =
      .short (if l = [] then .nothing else .refuse .Cut) := by
  simp [uintReads, show ¬ 2 ≤ l.length by omega]

theorem reads_eq (l : Bytes) :
    recordReads value refusals fields nothing l = frameReads l := by
  have hm := max_ge
  have pl : ∀ (g : Field modbus.Error Seen Parts), g = transaction ∨ g = protocol →
      g.role = .plain ∧ ∀ v p, g.shift v p = some v := by
    rintro g (rfl | rfl) <;> exact ⟨rfl, fun _ _ => rfl⟩
  have ht := pl transaction (Or.inl rfl)
  have hp := pl protocol (Or.inr rfl)
  simp only [recordReads, fields]
  rw [readFields_plain _ _ _ _ _ _ _ _ _ ht.1 ht.2]
  by_cases h2 : l.length < 2
  · have hr : transaction.reads l = .short (if l = [] then .nothing else .refuse .Cut) :=
      u16_reads_short l h2
    rw [hr]
    by_cases he : l = []
    · subst he; simp [frameReads, endWith, capped]
    · simp [he, frameReads, endWith, capped, transaction, u16Field, uintFlaw, show l.length < 4 by omega,
        show l.length ≤ Usize.max by omega]
  have hr : transaction.reads l = .last (uintOf .U16 (num l 0 2)) 2 := u16_reads_at l (by omega)
  rw [hr]
  simp only [transaction, u16Field]
  rw [readFields_plain _ _ _ _ _ _ _ _ _ hp.1 hp.2]
  have hne : l ≠ [] := by intro h; subst h; simp at h2
  by_cases h4 : l.length < 4
  · have hr2 : protocol.reads (l.drop 2) = .short (if l.length = 2 then .nothing else .refuse .Cut) := by
      show uintReads 2#usize beNat 65535 (uintOf .U16) (l.drop 2) = _
      rw [u16_reads_short (l.drop 2) (by simp; omega)]
      by_cases h22 : l.length = 2 <;> simp [h22, List.drop_eq_nil_iff] <;>
        first | rfl | (rw [ite_eq_right (by omega)]; rfl)
    rw [hr2]
    by_cases h22 : l.length = 2 <;>
      simp [h22, frameReads, h4, endWith, capped, after, protocol, u16Field, uintFlaw, hne,
        show 1 < Usize.max by omega,
        show l.length ≤ Usize.max by omega]
  have hr2 : protocol.reads (l.drop 2) = .last (uintOf .U16 (num l 2 2)) 2 := by
    have := u16_reads_at (l.drop 2) (by simp; omega)
    rw [num_drop] at this; exact this
  rw [hr2]
  have hlt2 := num_lt l 2 2
  have hz : uintOf .U16 (num l 2 2) = 0#u16 ↔ num l 2 2 = 0 := by
    rw [UScalar.eq_equiv, uintOf_val, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]; simp
  by_cases hp0 : num l 2 2 = 0
  swap
  · simp [protocol, u16Field, hz, hp0, frameReads, h4, after, capped,
      show 4 ≤ Usize.max by omega]
  have hz' : uintOf .U16 (num l 2 2) = 0#u16 := hz.mpr hp0
  simp only [protocol, u16Field, hz', ↓reduceIte]
  by_cases h6 : l.length < 6
  · have hl : (l.drop 4).length < 2 := by simp; omega
    have hr3 : length.reads ((l.drop 2).drop 2) =
        .short (if l.length = 4 then .nothing else .refuse .Cut) := by
      show uintReads 2#usize beNat 65535 (uintOf .U16) ((l.drop 2).drop 2) = _
      rw [List.drop_drop, u16_reads_short _ hl]
      by_cases h44 : l.length = 4 <;> simp [h44, List.drop_eq_nil_iff] <;>
        first | rfl | (rw [ite_eq_right (by omega)]; rfl)
    rw [show length :: unit :: pdu :: [] = [length, unit, pdu] from rfl]
    simp only [readFields, length, u16Field, Role.covered] at hr3 ⊢
    rw [hr3]
    by_cases h44 : l.length = 4 <;>
      simp [h44, endWith, frameReads, h4, hp0, h6, after, capped, uintFlaw, show 4 ≤ Usize.max by omega,
        show l.length ≤ Usize.max by omega]
  rw [List.drop_drop, show 2 + 2 = 4 from rfl,
    show length :: unit :: pdu :: [] = [length, unit, pdu] from rfl,
    length_reads _ _ (by simp; omega), num_drop]
  simp only [Nat.add_zero]
  by_cases hn : 2 ≤ num l 4 2 ∧ num l 4 2 ≤ 254
  swap
  · simp [hn, frameReads, h4, hp0, h6, after, capped, show 6 ≤ Usize.max by omega]
  simp only [hn, and_self, ↓reduceIte]
  rw [List.drop_drop, show 2 + 4 = 6 from rfl, unit_reads _ _ hn.1 hn.2]
  by_cases h7 : l.length < 7
  · have he : l.drop 6 = [] := by simp; omega
    simp [he, frameReads, h4, hp0, h6, hn, h7, after, capped, show l.length ≤ Usize.max by omega]
  have he : l.drop 6 ≠ [] := by simp; omega
  simp only [he, ↓reduceIte, List.drop_drop, show 1 + 6 = 7 from rfl, num_drop, Nat.add_zero]
  rw [pdu_reads _ _ (by omega) (by omega)]
  by_cases hl : 6 + num l 4 2 ≤ l.length
  · have hl2 : num l 4 2 - 1 ≤ (l.drop 7).length := by simp; omega
    have hl' : ¬ l.length < 6 + num l 4 2 := by omega
    rw [ite_eq_left hl2]
    simp only [frameReads, h4, hp0, h6, hn, h7, hl', after, capped]
    simp
    have hsum : 2 + (2 + (2 + (1 + (num l 4 2 - 1)))) = 6 + num l 4 2 := by omega
    rw [hsum, ite_eq_left (show 6 + num l 4 2 ≤ Usize.max by omega)]
    simp only [value, frameValue, hz']
    congr 1; congr 1
    exact eq_spanOf _ _ _ (by simp) (by simp; omega)
  · have hl2 : ¬ num l 4 2 - 1 ≤ (l.drop 7).length := by simp; omega
    have hl' : l.length < 6 + num l 4 2 := by omega
    rw [ite_eq_right hl2]
    simp [frameReads, h4, hp0, h6, hn, h7, hl', after, capped,
      show l.length ≤ Usize.max by omega]

/-- From its parser's start, the Modbus/TCP `Frame` reads `frameReads`, on
every input: the MBAP header's fields, then the unit and, as the span of
the bytes up to where the length field ends, the PDU; refusing `Protocol`
or `Length` exactly when those rules fail, and wanting more on shorter
input. -/
theorem frame_reads (s : layout.Record modbus.Frame modbus.Error Seen Parts)
    (hs : (FrameLayout).parser = ok s) :
    (layoutParser FrameLayout).ReadsFrom s frameReads := by
  have h := record_reads FrameWrites fields value refusals nothing frame_shape s hs
  have he : recordReads value refusals fields nothing = frameReads := funext reads_eq
  rw [he] at h
  exact h

#print axioms frame_reads

end CodecMeaning.Modbus
