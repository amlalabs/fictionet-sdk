module

public import HttpsigProofs.Lemmas.Interface
public import StructuredFields
public import FictionetProtoHttpsig.Groups.sf_serialize_decimal_place_loop
public import FictionetProtoHttpsig.Groups.sf_serialize_decimal_thousandths
public import FictionetProtoHttpsig.Groups.sf_serialize_round_decimal
import all FictionetProtoHttpsig.Groups.sf_serialize_MAX_INTEGER
import all FictionetProtoHttpsig.Groups.sf_serialize_decimal_place_loop
import all FictionetProtoHttpsig.Groups.sf_serialize_decimal_thousandths
import all FictionetProtoHttpsig.Groups.sf_serialize_round_decimal

@[expose] public section

/-! # `round_decimal` against RFC 9651 §4.1.5

`sf::serialize::round_decimal` rounds `coefficient × 10^-scale` to
thousandths, ties to even: the RFC's `StructuredFields.roundDecimal`, and
refuses exactly the results the RFC's Decimal serializer refuses (more than
twelve integer digits, `StructuredFields.maxDecimal`). -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

/-- The magnitude `StructuredFields.roundDecimal` rounds to, for a magnitude `a`. -/
def roundMagnitude (a places : Nat) : Nat :=
  if places ≤ 3 then a * 10 ^ (3 - places) else
    let divisor := 10 ^ (places - 3)
    let quotient := a / divisor
    let twiceRemainder := 2 * (a % divisor)
    if twiceRemainder > divisor || (twiceRemainder == divisor && quotient % 2 == 1) then quotient + 1
    else quotient

theorem roundDecimal_magnitude (c : Int) (places : Nat) :
    StructuredFields.roundDecimal c places =
      StructuredFields.signed (decide (c < 0)) (roundMagnitude c.natAbs places) := by
  by_cases small : places ≤ 3
  · simp only [StructuredFields.roundDecimal, roundMagnitude, small, ite_true, StructuredFields.signed]
    by_cases negative : c < 0
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (Int.le_of_lt negative)
      simp only [negative, decide_true, ite_true, Int.natAbs_neg, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      push_cast
      ring
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp negative)
      simp only [negative, decide_false, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      push_cast
      ring
  · simp only [StructuredFields.roundDecimal, roundMagnitude, small, ite_false]

theorem natAbs_signed (negative : Bool) (m : Nat) :
    (StructuredFields.signed negative m).natAbs = m := by
  cases negative <;> simp [StructuredFields.signed]

private theorem place_loop (e : U32) (n : Nat) :
    ∀ (place : U64) (d : U32), e.val - d.val = n → d.val ≤ e.val →
      place.val * 10 ^ (e.val - d.val) ≤ U64.max →
      ∃ r, sf.serialize.decimal_place_loop e place d = ok r ∧
        r.val = place.val * 10 ^ (e.val - d.val) := by
  induction n with
  | zero =>
    intro place d remaining _ _
    have stop : ¬ d < e := by scalar_tac
    refine ⟨place, ?_, by simp [show e.val - d.val = 0 by omega]⟩
    rw [sf.serialize.decimal_place_loop]
    simp [stop]
  | succ n ih =>
    intro place d remaining bound fits
    have more : d < e := by scalar_tac
    have shift : e.val - d.val = (e.val - (d.val + 1)) + 1 := by omega
    have grow : place.val * 10 ≤ place.val * 10 ^ (e.val - d.val) := by
      apply Nat.mul_le_mul_left
      rw [shift, pow_succ]
      exact Nat.le_mul_of_pos_left 10 (by positivity)
    obtain ⟨p1, times, p1Val⟩ := returns (U64.mul_spec (x := place) (y := 10#u64) (by scalar_tac))
    obtain ⟨d1, plus, d1Val⟩ := returns (U32.add_spec (x := d) (y := 1#u32) (by scalar_tac))
    have p1Nat : p1.val = place.val * 10 := by simpa using p1Val
    have d1Nat : d1.val = d.val + 1 := by simpa using d1Val
    have scaled : p1.val * 10 ^ (e.val - d1.val) = place.val * 10 ^ (e.val - d.val) := by
      rw [p1Nat, d1Nat, mul_assoc, ← pow_succ', ← shift]
    obtain ⟨r, run, rVal⟩ := ih p1 d1 (by omega) (by omega) (by rw [scaled]; exact fits)
    refine ⟨r, ?_, by rw [rVal, scaled]⟩
    rw [sf.serialize.decimal_place_loop]
    simp [more, times, plus, run]

private theorem place_spec (e : U32) (fits : 10 ^ e.val ≤ U64.max) :
    ∃ r, sf.serialize.decimal_place e = ok r ∧ r.val = 10 ^ e.val := by
  obtain ⟨r, run, rVal⟩ := place_loop e e.val 1#u64 0#u32 (by simp) (by simp) (by simpa using fits)
  exact ⟨r, run, by simpa using rVal⟩

private theorem limit_spec :
    ∃ limit : U64, lift (IScalar.hcast .U64 sf.serialize.MAX_INTEGER) = ok limit ∧
      limit.val = 999999999999999 := by
  have maxValue : sf.serialize.MAX_INTEGER.val = 999999999999999 := by simp [sf.serialize.MAX_INTEGER]
  obtain ⟨limit, cast, limitVal⟩ := returns
    (IScalar.hcast_inBounds_spec .U64 sf.serialize.MAX_INTEGER (by rw [maxValue]; scalar_tac))
  refine ⟨limit, cast, ?_⟩
  rw [maxValue] at limitVal
  omega

/-- The magnitude path of `round_decimal`: the RFC's rounded magnitude, or
    Syntax when it has more than fifteen digits. -/
private theorem thousandths_spec (a : U64) (s : U32) (bound : a.val ≤ 2 ^ 63) :
    ∃ r, sf.serialize.decimal_thousandths a s = ok r ∧
      (roundMagnitude a.val s.val ≤ 999999999999999 →
        ∃ v : U64, r = .Ok v ∧ v.val = roundMagnitude a.val s.val) ∧
      (999999999999999 < roundMagnitude a.val s.val → r = .Err .Syntax) := by
  obtain ⟨limit, cast, limitVal⟩ := limit_spec
  by_cases small : s.val ≤ 3
  · have smallS : s ≤ 3#u32 := by scalar_tac
    obtain ⟨k, sub, kVal⟩ := returns (U32.sub_spec (x := 3#u32) (y := s) (by scalar_tac))
    have kNat : k.val = 3 - s.val := by simpa using kVal.1
    obtain ⟨factor, place, factorVal⟩ := place_spec k
      (le_trans (Nat.pow_le_pow_right (by norm_num) (show k.val ≤ 3 by omega)) (by scalar_tac))
    have factorPos : 0 < factor.val := by rw [factorVal]; positivity
    obtain ⟨q, div, qVal⟩ := returns (U64.div_spec limit (y := factor) (by omega))
    have magnitude : roundMagnitude a.val s.val = a.val * factor.val := by
      simp [roundMagnitude, small, factorVal, kNat]
    by_cases over : a > q
    · have big : 999999999999999 < a.val * factor.val := by
        have : q.val < a.val := by scalar_tac
        rw [qVal, limitVal] at this
        exact (Nat.div_lt_iff_lt_mul factorPos).mp this
      refine ⟨.Err .Syntax, ?_, ?_, fun _ => rfl⟩
      · unfold sf.serialize.decimal_thousandths
        simp only [cast, bind_ok, smallS, ite_true, sub, place, div]
        simp only [over, ↓reduceIte]
      · intro within
        omega
    · have fitsLimit : a.val * factor.val ≤ 999999999999999 := by
        have : a.val ≤ q.val := by scalar_tac
        rw [qVal, limitVal] at this
        exact (Nat.le_div_iff_mul_le factorPos).mp this
      obtain ⟨v, mul, vVal⟩ := returns (U64.mul_spec (x := a) (y := factor) (by scalar_tac))
      refine ⟨.Ok v, ?_, ?_, ?_⟩
      · unfold sf.serialize.decimal_thousandths
        simp only [cast, bind_ok, smallS, ite_true, sub, place, div]
        simp only [over, ↓reduceIte]
        simp only [mul, bind_ok]
      · intro _
        exact ⟨v, rfl, by rw [magnitude]; exact vVal⟩
      · intro big
        omega
  · have notSmall : ¬ s ≤ 3#u32 := by scalar_tac
    by_cases huge : s.val > 22
    · have hugeS : s > 22#u32 := by scalar_tac
      have wide : 2 * a.val < 10 ^ (s.val - 3) := by
        have low : 2 * a.val < 10 ^ 20 := by omega
        exact lt_of_lt_of_le low (Nat.pow_le_pow_right (by norm_num) (by omega))
      have zero : roundMagnitude a.val s.val = 0 := by
        have quotient : a.val / 10 ^ (s.val - 3) = 0 := Nat.div_eq_of_lt (by omega)
        have remainder : a.val % 10 ^ (s.val - 3) = a.val := Nat.mod_eq_of_lt (by omega)
        simp only [roundMagnitude, small, ite_false, quotient, remainder]
        have notAbove : ¬ 2 * a.val > 10 ^ (s.val - 3) := by omega
        have notEqual : (2 * a.val == 10 ^ (s.val - 3)) = false := by
          rw [beq_eq_false_iff_ne]
          omega
        simp [notAbove, notEqual]
      refine ⟨.Ok 0#u64, by unfold sf.serialize.decimal_thousandths; simp [cast, notSmall, hugeS], ?_, ?_⟩
      · intro _
        exact ⟨0#u64, rfl, by rw [zero]; rfl⟩
      · intro big
        omega
    · have midS : ¬ s > 22#u32 := by scalar_tac
      obtain ⟨k, sub, kVal⟩ := returns (U32.sub_spec (x := s) (y := 3#u32) (by scalar_tac))
      have kNat : k.val = s.val - 3 := by simpa using kVal.1
      obtain ⟨d, place, dVal⟩ := place_spec k
        (le_trans (Nat.pow_le_pow_right (by norm_num) (show k.val ≤ 19 by omega)) (by scalar_tac))
      have dPos : 0 < d.val := by rw [dVal]; positivity
      obtain ⟨w, div, wVal⟩ := returns (U64.div_spec a (y := d) (by omega))
      obtain ⟨m, rem, mVal⟩ := returns (U64.rem_spec a (y := d) (by omega))
      obtain ⟨h, half, hVal⟩ := returns (U64.div_spec d (y := 2#u64) (by simp))
      obtain ⟨p, parity, pVal⟩ := returns (U64.rem_spec w (y := 2#u64) (by simp))
      have hNat : h.val = d.val / 2 := by simpa using hVal
      have pNat : p.val = w.val % 2 := by simpa using pVal
      have twoH : 2 * h.val = d.val := by
        have : 10 ^ k.val = 10 * 10 ^ (k.val - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        omega
      have wBound : w.val ≤ 2 ^ 63 := by rw [wVal]; exact le_trans (Nat.div_le_self _ _) bound
      have mBound : m.val < d.val := by rw [mVal]; exact Nat.mod_lt _ dPos
      have upIff : ((m > h) || ((m = h) && (p = 1#u64))) = true ↔
          (2 * m.val > d.val ∨ (2 * m.val = d.val ∧ w.val % 2 = 1)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (above | ⟨same, one⟩)
          · left
            have : m.val > h.val := above
            omega
          · right
            have e1 : m.val = h.val := by rw [same]
            have e2 : p.val = 1 := by rw [one]; rfl
            omega
        · rintro (above | ⟨same, odd⟩)
          · left
            show h.val < m.val
            omega
          · right
            constructor
            · apply UScalar.eq_imp
              omega
            · apply UScalar.eq_imp
              simp [pNat, odd]
      have specIff : (2 * (a.val % 10 ^ (s.val - 3)) > 10 ^ (s.val - 3) ||
            (2 * (a.val % 10 ^ (s.val - 3)) == 10 ^ (s.val - 3) && a.val / 10 ^ (s.val - 3) % 2 == 1)) = true ↔
          (2 * m.val > d.val ∨ (2 * m.val = d.val ∧ w.val % 2 = 1)) := by
        rw [mVal, wVal, dVal, kNat]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      have upSpec : ((m > h) || ((m = h) && (p = 1#u64))) =
          (2 * (a.val % 10 ^ (s.val - 3)) > 10 ^ (s.val - 3) ||
            (2 * (a.val % 10 ^ (s.val - 3)) == 10 ^ (s.val - 3) && a.val / 10 ^ (s.val - 3) % 2 == 1)) :=
        Bool.eq_iff_iff.mpr (upIff.trans specIff.symm)
      obtain ⟨b, bitRun, bitVal⟩ : ∃ b : U64,
          lift (UScalar.cast_fromBool .U64 ((m > h) || ((m = h) && (p = 1#u64)))) = ok b ∧
            b.val = ((m > h) || ((m = h) && (p = 1#u64))).toNat :=
        ⟨_, rfl, UScalar.cast_fromBool_val_eq _ _⟩
      have bBound : b.val ≤ 1 := by rw [bitVal]; exact Bool.toNat_le _
      obtain ⟨rounded, plus, roundedVal⟩ := returns (U64.add_spec (x := w) (y := b) (by scalar_tac))
      have magnitude : roundMagnitude a.val s.val = rounded.val := by
        rw [roundedVal, bitVal, upSpec, wVal, dVal, kNat]
        simp only [roundMagnitude, small, ite_false]
        split
        · rename_i up
          rw [up]
          rfl
        · rename_i down
          rw [Bool.not_eq_true] at down
          rw [down]
          rfl
      have run : sf.serialize.decimal_thousandths a s = (if rounded > limit then
          ok (core.result.Result.Err sf.Error.Syntax) else ok (core.result.Result.Ok rounded)) := by
        unfold sf.serialize.decimal_thousandths
        simp only [cast, bind_ok, notSmall, midS, ite_false, sub, place, div, rem, half, parity,
          bitRun, plus]
      by_cases over : rounded > limit
      · refine ⟨.Err .Syntax, ?_, ?_, fun _ => rfl⟩
        · rw [run]; simp only [over, ↓reduceIte]
        · intro within
          have : rounded.val > limit.val := over
          omega
      · refine ⟨.Ok rounded, ?_, fun _ => ⟨rounded, rfl, magnitude.symm⟩, ?_⟩
        · rw [run]; simp only [over, ↓reduceIte]
        · intro big
          have : ¬ rounded.val > limit.val := over
          omega

private theorem bare_residual :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      sf.Bare (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      sf.Bare (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem round_branch_ok (x : U64) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem round_branch_err :
    core.result.Result.Insts.CoreOpsTry.branch (T := U64) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := U64) sf.Error.Syntax)
  exact run

/-- The magnitude of the coefficient, as `round_decimal` computes it. -/
private theorem absolute_spec (c : I64) :
    ∃ a : U64, (if c < 0#i64 then
        (do
          let i ← c + 1#i64
          let i1 ← -. i
          let i2 ← lift (IScalar.hcast .U64 i1)
          i2 + 1#u64)
      else ok (IScalar.hcast .U64 c)) = ok a ∧ a.val = c.val.natAbs := by
  by_cases negative : c < 0#i64
  · have below : c.val < 0 := by scalar_tac
    obtain ⟨i, plus, iVal⟩ := returns (I64.add_spec (x := c) (y := 1#i64) (by scalar_tac) (by scalar_tac))
    have iInt : i.val = c.val + 1 := by simpa using iVal
    obtain ⟨i1, neg, i1Val⟩ := returns (HNeg.hNeg.step i (by scalar_tac))
    obtain ⟨i2, cast, i2Val⟩ := returns (IScalar.hcast_inBounds_spec .U64 i1 (by scalar_tac))
    obtain ⟨a, plus1, aVal⟩ := returns (U64.add_spec (x := i2) (y := 1#u64) (by scalar_tac))
    refine ⟨a, by simp [negative, plus, neg, cast, plus1], ?_⟩
    have : (a.val : Int) = -c.val := by
      have h2 : (i2.val : Int) = i1.val := i2Val
      have h1 : i1.val = -i.val := i1Val
      simp at aVal
      omega
    omega
  · have nonneg : 0 ≤ c.val := by scalar_tac
    refine ⟨IScalar.hcast .U64 c, by simp [negative], ?_⟩
    rw [IScalar.hcast_val_eq]
    have bound : c.val < 2 ^ 64 := by scalar_tac
    rw [Int.emod_eq_of_lt nonneg (by simpa using bound)]
    omega

/-- The public Decimal rounding of RFC 9651 §4.1.5 step 2 (round to three
    fractional digits, ties to even): on a result the RFC's Decimal
    serializer accepts it returns that Decimal, and on any other it refuses
    with `Syntax`. -/
theorem round_decimal_rfc (coefficient : I64) (scale : U32) :
    ((StructuredFields.roundDecimal coefficient.val scale.val).natAbs ≤ StructuredFields.maxDecimal →
      ∃ d, sf.serialize.round_decimal coefficient scale = .ok (.Ok (.Decimal d)) ∧
        d.val = StructuredFields.roundDecimal coefficient.val scale.val) ∧
    (StructuredFields.maxDecimal < (StructuredFields.roundDecimal coefficient.val scale.val).natAbs →
      sf.serialize.round_decimal coefficient scale = .ok (.Err .Syntax)) := by
  rw [roundDecimal_magnitude, natAbs_signed]
  have maxDec : StructuredFields.maxDecimal = 999999999999999 := rfl
  rw [maxDec]
  obtain ⟨a, absolute, aVal⟩ := absolute_spec coefficient
  have bound : a.val ≤ 2 ^ 63 := by
    rw [aVal]
    have := coefficient.hBounds
    scalar_tac
  obtain ⟨r, thousandths, within, over⟩ := thousandths_spec a scale bound
  rw [aVal] at within over
  refine ⟨fun fits => ?_, fun big => ?_⟩
  · obtain ⟨v, rfl, vVal⟩ := within fits
    obtain ⟨cast, castRun, castVal⟩ := returns (UScalar.hcast_inBounds_spec .I64 v (by scalar_tac))
    by_cases negative : coefficient < 0#i64
    · have below : coefficient.val < 0 := by scalar_tac
      obtain ⟨d, neg, dVal⟩ := returns (HNeg.hNeg.step cast (by scalar_tac))
      refine ⟨d, ?_, ?_⟩
      · unfold sf.serialize.round_decimal
        rw [absolute]
        simp [thousandths, round_branch_ok, negative, castRun, neg]
      · simp only [StructuredFields.signed, below, decide_true, ite_true]
        rw [dVal, castVal, vVal]
        rfl
    · have nonneg : 0 ≤ coefficient.val := by scalar_tac
      refine ⟨cast, ?_, ?_⟩
      · unfold sf.serialize.round_decimal
        rw [absolute]
        simp [thousandths, round_branch_ok, negative, castRun]
      · simp only [StructuredFields.signed, show ¬ coefficient.val < 0 by omega, decide_false,
          Bool.false_eq_true, ite_false]
        rw [castVal, vVal]
        rfl
  · have refused := over big
    subst refused
    unfold sf.serialize.round_decimal
    rw [absolute]
    simp [thousandths, round_branch_err, bare_residual]

end HttpsigInterface
