import Http1BridgeFieldKnown
import Http1Numeral

/-! # Bridge: the Content-Length field

The digit scanner retains the run without its leading zeros. The field
reader compares these runs and applies the configured limit only to a
single, whole decimal value (RFC 9110 8.6, RFC 9112 6.3).
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-- Every line of the field from row `n - 1` on is empty or ends in an octet
that is not whitespace: a field line's value has no trailing OWS (RFC 9112 5,
RFC 9110 5.5), and `field::field_line` records the value so (`trimmed`). -/
inductive Trimmed (sec : List U8) (rows : List http1.lines.Row) : Nat → Prop
  | last : Trimmed sec rows 0
  | line {j : Nat} {r : http1.lines.Row} (hr : rows[j]? = some r)
      (hend : ∀ y, (seg sec r.value_start.val r.value_end.val).getLast? = some y →
        isWsp y = false)
      (ht : Trimmed sec rows r.next.val) : Trimmed sec rows (j + 1)

/-- The translated subtraction test recognizes exactly the reference's DIGIT. -/
theorem decimal_digit (b : U8) :
    (decide ((UScalar.cast .U16 b : U16) < 256#u16) &&
      decide (core.num.U16.wrapping_sub (UScalar.cast .U16 b) 48#u16 < 10#u16)) =
      isDigit (specByte b) := by
  exact by_octet (fun b => decide ((UScalar.cast .U16 b : U16) < 256#u16) &&
    decide (core.num.U16.wrapping_sub (UScalar.cast .U16 b) 48#u16 < 10#u16))
    isDigit (by decide +kernel) b

/-- The translated comparison with zero is the reference's zero octet. -/
theorem decimal_zero (b : U8) :
    (UScalar.cast .U16 b : U16) = UScalar.cast .U16 48#u8 ↔ specByte b = bZero := by
  rw [cast16_eq_iff]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    exact Http1ChunkLine.specByte_inj (h.trans (show bZero = specByte 48#u8 from rfl))

/-- Once stopped, the decimal loop returns its two positions. -/
theorem decimal_loop_stop (line : Slice U8) (e a : Usize) (z : Bool) :
    http1.field.decimal_loop line e a z false = ok (e, a) := by
  rw [http1.field.decimal_loop]
  rfl

/-- The decimal loop consumes the reference's digit run and skips its initial
zero octets in the retained run. -/
theorem decimal_loop_spec (line : Slice U8) :
    ∀ (k : Nat) (e a : Usize) (z : Bool), e.val ≤ line.val.length →
      line.val.length - e.val = k → (z = true → a = e) →
      ∃ stop first, http1.field.decimal_loop line e a z true = ok (stop, first) ∧
        stop.val = e.val + ((specBytes (line.val.drop e.val)).takeWhile isDigit).length ∧
        first.val = if z then e.val +
          (((specBytes (line.val.drop e.val)).takeWhile isDigit).takeWhile (· == bZero)).length
          else a.val := by
  intro k
  induction k with
  | zero =>
    intro e a z he hk hz
    have hge : line.val.length ≤ e.val := by omega
    rw [http1.field.decimal_loop]
    simp only [↓reduceIte, at_ge line e hge, bind_ok, lift]
    simp only [show ¬ ((256#u16 : U16) < 256#u16) by decide,
      decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, decimal_loop_stop]
    refine ⟨e, a, rfl, ?_, ?_⟩
    · rw [List.drop_eq_nil_of_le hge]
      rfl
    · rw [List.drop_eq_nil_of_le hge]
      cases z <;> simp_all [specBytes]
  | succ k ih =>
    intro e a z he hk hz
    have hlt : e.val < line.val.length := by omega
    have hmax : line.val.length ≤ Usize.max := by scalar_tac
    let e1 := core.num.Usize.wrapping_add e 1#usize
    have he1 : e1.val = e.val + 1 := wadd_val _ _ (by simp; omega)
    have hd : specBytes (line.val.drop e.val) =
        specByte line.val[e.val] :: specBytes (line.val.drop (e.val + 1)) :=
      by rw [List.drop_eq_getElem_cons hlt]; rfl
    rw [http1.field.decimal_loop]
    simp only [↓reduceIte, at_lt line e hlt, bind_ok, lift, decimal_digit]
    by_cases hx : isDigit (specByte line.val[e.val]) = true
    · rw [hx]
      simp only [↓reduceIte]
      by_cases h0 : (specByte line.val[e.val] == bZero) = true
      · have h0' : (UScalar.cast .U16 line.val[e.val] : U16) =
            UScalar.cast .U16 48#u8 := (decimal_zero _).mpr (beq_iff_eq.mp h0)
        cases z with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨stop, first, hf, hs, ha⟩ := ih e1 a false (by omega) (by omega) (by simp)
          refine ⟨stop, first, hf, ?_, ha⟩
          rw [hs, he1, hd]
          simp [hx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        | true =>
          simp only [h0', decide_true, Bool.true_and, ↓reduceIte]
          obtain ⟨stop, first, hf, hs, ha⟩ := ih e1 e1 true (by omega) (by omega) (by simp)
          refine ⟨stop, first, hf, ?_, ?_⟩
          · rw [hs, he1, hd]
            simp [hx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          · rw [ha, he1, hd]
            simp [hx, h0, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · have h0' : ¬ (UScalar.cast .U16 line.val[e.val] : U16) =
            UScalar.cast .U16 48#u8 := fun h => h0 (beq_iff_eq.mpr ((decimal_zero _).mp h))
        have hb : (z && decide ((UScalar.cast .U16 line.val[e.val] : U16) =
            UScalar.cast .U16 48#u8)) = false := by simp [h0']
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨stop, first, hf, hs, ha⟩ := ih e1 a false (by omega) (by omega) (by simp)
        refine ⟨stop, first, hf, ?_, ?_⟩
        · rw [hs, he1, hd]
          simp [hx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · rw [ha, hd]
          cases z <;> simp_all
    · have hx' : isDigit (specByte line.val[e.val]) = false := by simpa using hx
      rw [hx', if_f (by decide), decimal_loop_stop]
      refine ⟨e, a, rfl, ?_, ?_⟩
      · rw [hd]
        simp [hx]
      · rw [hd]
        cases z <;> simp_all

/-- Removing zero octets at the front preserves the reference's unbounded
decimal value. -/
theorem decValue_drop_zero (s : Bytes) :
    decValue (s.dropWhile (· == bZero)) = decValue s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    by_cases hx : x = bZero
    · subst x
      simpa [decValue, digitVal, bZero] using ih
    · simp [hx]

/-- Appending one digit multiplies the reference value by ten and adds the
digit's value. -/
theorem decValue_snoc (s : Bytes) (x : Http1Spec.Byte) :
    decValue (s ++ [x]) = decValue s * 10 + digitVal x := by
  simp [decValue, List.foldl_append]

/-- A decimal fold never decreases its initial nonnegative accumulator. -/
theorem decimal_fold_ge (s : Bytes) (acc : Nat) :
    acc ≤ s.foldl (fun a x => a * 10 + digitVal x) acc := by
  induction s generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    simp only [List.foldl_cons]
    have := ih (acc * 10 + digitVal x)
    omega

/-- A decimal digit's numeric value determines the octet. -/
theorem digitVal_injective {x y : Http1Spec.Byte} (hx : isDigit x = true)
    (hy : isDigit y = true) (h : digitVal x = digitVal y) : x = y := by
  have hx' : 48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
    simpa [isDigit, UInt8.le_iff_toNat_le] using hx
  have hy' : 48 ≤ y.toNat ∧ y.toNat ≤ 57 := by
    simpa [isDigit, UInt8.le_iff_toNat_le] using hy
  apply UInt8.toNat_inj.mp
  simp only [digitVal] at h
  omega

/-- An empty retained run is the only run without leading zeros whose
reference decimal value is zero. -/
theorem decimal_canonical_zero (s : Bytes) (hd : s.all isDigit = true)
    (hz : s.head? ≠ some bZero) : decValue s = 0 ↔ s = [] := by
  cases s with
  | nil => simp [decValue]
  | cons x s =>
    have hx : isDigit x = true := (show isDigit x = true ∧ s.all isDigit = true by
      simpa only [List.all_cons, Bool.and_eq_true] using hd).1
    have hn : digitVal x ≠ 0 := by
      intro h0
      have he := digitVal_injective hx (show isDigit bZero = true by decide) h0
      exact hz (by simp [he])
    have hg := decimal_fold_ge s (digitVal x)
    simp only [decValue, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    constructor
    · intro h0
      omega
    · intro h0
      cases h0

/-- Two retained digit runs compare octet for octet exactly when their
reference decimal values are equal. -/
theorem decimal_canonical_eq (a b : Bytes) (ha : a.all isDigit = true)
    (hb : b.all isDigit = true) (hza : a.head? ≠ some bZero)
    (hzb : b.head? ≠ some bZero) : a = b ↔ decValue a = decValue b := by
  constructor
  · intro h
    rw [h]
  · intro h
    induction a using List.reverseRecOn generalizing b with
    | nil =>
      have he : decValue b = 0 := h.symm
      rw [(decimal_canonical_zero b hb hzb).mp he]
    | append_singleton a x ih =>
      induction b using List.reverseRecOn with
      | nil =>
        have he := (decimal_canonical_zero (a ++ [x]) ha hza).mp h
        simp at he
      | append_singleton b y _ =>
        have ha' : a.all isDigit = true ∧ isDigit x = true := by simpa using ha
        have hb' : b.all isDigit = true ∧ isDigit y = true := by simpa using hb
        have hza' : a.head? ≠ some bZero := by cases a <;> simp_all
        have hzb' : b.head? ≠ some bZero := by cases b <;> simp_all
        have hx : digitVal x < 10 := by
          have hx' : 48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
            simpa [isDigit, UInt8.le_iff_toNat_le] using ha'.2
          simp only [digitVal]
          omega
        have hy : digitVal y < 10 := by
          have hy' : 48 ≤ y.toNat ∧ y.toNat ≤ 57 := by
            simpa [isDigit, UInt8.le_iff_toNat_le] using hb'.2
          simp only [digitVal]
          omega
        rw [decValue_snoc, decValue_snoc] at h
        have he : decValue a = decValue b := by omega
        have hd : digitVal x = digitVal y := by omega
        rw [ih b ha'.1 hb'.1 hza' hzb' he,
          digitVal_injective ha'.2 hb'.2 hd]

/-- Taking the number of octets in a leading run returns precisely that run. -/
theorem take_run (p : Http1Spec.Byte → Bool) (s : Bytes) :
    s.take (s.takeWhile p).length = s.takeWhile p := by
  conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile (p := p) (l := s)]
  exact List.take_left

/-- Dropping the number of octets in a leading run returns the reference's
unconsumed suffix. -/
theorem drop_run (p : Http1Spec.Byte → Bool) (s : Bytes) :
    s.drop (s.takeWhile p).length = s.dropWhile p := by
  conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile (p := p) (l := s)]
  exact List.drop_left

/-- The translated decimal scanner returns the reference's digit run and
retains its suffix after all leading zero octets. -/
theorem decimal_spec (line : Slice U8) (frm : Usize) (hf : frm.val ≤ line.val.length) :
    let s := specBytes (line.val.drop frm.val)
    let raw := s.takeWhile isDigit
    ∃ stop digits, http1.field.decimal line frm =
        ok (if raw.isEmpty then none else some (stop, digits)) ∧
      stop.val = frm.val + raw.length ∧ digits.end = stop ∧
      digits.start.val = frm.val + (raw.takeWhile (· == bZero)).length ∧
      frm.val ≤ digits.start.val ∧ digits.start.val ≤ stop.val ∧
      stop.val ≤ line.val.length ∧
      seg line.val digits.start.val stop.val = raw.dropWhile (· == bZero) := by
  dsimp only
  let raw := (specBytes (line.val.drop frm.val)).takeWhile isDigit
  obtain ⟨stop, first, hl, hs, ha⟩ := decimal_loop_spec line _ frm frm true hf rfl (by simp)
  simp only [↓reduceIte] at ha
  change stop.val = frm.val + raw.length at hs
  change first.val = frm.val + (raw.takeWhile (· == bZero)).length at ha
  have hr : raw.length ≤ line.val.length - frm.val := by
    have := takeWhile_length_le isDigit (specBytes (line.val.drop frm.val))
    simpa [specBytes, raw] using this
  have hz : (raw.takeWhile (· == bZero)).length ≤ raw.length :=
    takeWhile_length_le _ _
  have hstop : stop.val ≤ line.val.length := by change stop.val = frm.val + raw.length at hs; omega
  have hfirst : frm.val ≤ first.val ∧ first.val ≤ stop.val := by
    change first.val = frm.val + (raw.takeWhile (· == bZero)).length at ha
    change stop.val = frm.val + raw.length at hs
    omega
  have heq : (stop = frm) ↔ raw.isEmpty = true := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      change stop.val = frm.val + raw.length at hs
      have h0 : raw.length = 0 := by omega
      simp [List.length_eq_zero_iff.mp h0]
    · intro h
      apply UScalar.eq_of_val_eq
      have h0 : raw.length = 0 := by simpa using congrArg List.length (List.isEmpty_iff.mp h)
      change stop.val = frm.val + raw.length at hs
      omega
  refine ⟨stop, ⟨first, stop⟩, ?_, hs, rfl, ha, hfirst.1, hfirst.2, hstop, ?_⟩
  · unfold http1.field.decimal
    rw [hl, bind_ok]
    change (if stop = frm then ok (none : Option (Usize × http1.field.Digits))
      else ok (some (stop, { start := first, «end» := stop }))) =
      ok (if raw.isEmpty then none else some (stop, { start := first, «end» := stop }))
    by_cases h : raw.isEmpty = true
    · rw [if_t (heq.mpr h), if_t h]
    · rw [if_f (fun e => h (heq.mp e)), if_f h]
  · have hraw : seg line.val frm.val stop.val = raw := by
      have hsuf : seg line.val frm.val line.val.length =
          specBytes (line.val.drop frm.val) := by
        rw [seg_eq line.val hf (Nat.le_refl _)]
        simp [← specBytes_drop']
      rw [hs, ← seg_take line.val hf (Nat.le_refl _) raw.length (by omega), hsuf]
      exact take_run isDigit _
    have hdrop := seg_drop line.val (by omega : frm.val ≤ stop.val) hstop
      (raw.takeWhile (· == bZero)).length (by omega)
    rw [hraw, ← ha] at hdrop
    rw [← hdrop, drop_run]

/-- A retained digit run in the section denotes the reference number `n`.
Its octets are digits and its first octet, if any, is nonzero. -/
structure DigitsMean (sec : Slice U8) (d : http1.field.Digits) (n : Nat) : Prop where
  le : d.start.val ≤ d.end.val
  fits : d.end.val ≤ sec.val.length
  digits : (seg sec.val d.start.val d.end.val).all isDigit = true
  canonical : (seg sec.val d.start.val d.end.val).head? ≠ some bZero
  value : decValue (seg sec.val d.start.val d.end.val) = n

/-- Comparing retained runs is exactly comparing their reference decimal
values, including numbers larger than a machine integer. -/
theorem same_value_spec (sec : Slice U8) (a b : http1.field.Digits) (n m : Nat)
    (ha : DigitsMean sec a n) (hb : DigitsMean sec b m) :
    http1.field.same_value sec a b = ok (decide (n = m)) := by
  obtain ⟨sa, hsa, hva⟩ := part_spec sec a.start a.end
  obtain ⟨sb', hsb, hvb⟩ := part_spec sec b.start b.end
  unfold http1.field.same_value
  rw [hsa, bind_ok, hsb, bind_ok, exact_spec]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have he := decimal_canonical_eq _ _ ha.digits hb.digits ha.canonical hb.canonical
  rw [ha.value, hb.value] at he
  rw [← he]
  constructor
  · intro h
    simp only [seg, ← hva, ← hvb, h]
  · intro h
    apply Http1ChunkLine.specBytes_inj
    simpa only [seg, ← hva, ← hvb] using h

/-- The numeral reader's decimal class agrees with the reference's DIGIT. -/
theorem numeral_digit (b : U8) :
    Http1NumeralFacts.isDigitOf 10 b = isDigit (specByte b) :=
  by_octet (Http1NumeralFacts.isDigitOf 10) isDigit (by decide +kernel) b

#print axioms decimal_digit
#print axioms decimal_zero
#print axioms decimal_loop_stop
#print axioms decimal_loop_spec
#print axioms decValue_drop_zero
#print axioms decValue_snoc
#print axioms decimal_fold_ge
#print axioms digitVal_injective
#print axioms decimal_canonical_zero
#print axioms decimal_canonical_eq
#print axioms take_run
#print axioms drop_run
#print axioms decimal_spec
#print axioms same_value_spec
#print axioms numeral_digit

end Http1Bridge.Field
