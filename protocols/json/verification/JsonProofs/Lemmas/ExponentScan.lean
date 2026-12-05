module

public import JsonProofs.Lemmas.LexerRefinement
public import FictionetProtoJson.Groups.lex_exponent_digits_loop

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

def decimalOctet (byte : U8) : Bool := decide (48 ≤ byte.val ∧ byte.val ≤ 57)

/-- The consecutive decimal bytes at a source position. -/
def exponentDigits (source : Slice U8) (start : Nat) : List U8 :=
  (source.val.drop start).takeWhile decimalOctet

/-- Retain the first accumulator that reaches the magnitude cutoff. The
scanner still consumes the remaining digits after it reaches that cutoff. -/
def cappedExponent (cap value : Int) (byte : U8) : Int :=
  if value < cap then 10 * value + ((byte.val : Int) - 48) else value

/-- An unbounded decimal magnitude step. -/
def exactExponent (value : Int) (byte : U8) : Int := 10 * value + ((byte.val : Int) - 48)

private theorem exponent_step (cap value : I128) (digit : U8)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9)
    (decimal : 48 ≤ digit.val ∧ digit.val ≤ 57) :
    WP.spec (if value < cap then lex.accumulate_exponent value digit else ok value)
      (fun next => next.val = cappedExponent cap.val value.val digit ∧
        0 ≤ next.val ∧ next.val ≤ 10 * cap.val + 9) := by
  simp only [IScalar.lt_equiv, cappedExponent]
  split
  · rename_i room
    apply WP.spec_mono (lexerExponentDigit value digit valueNonnegative (by omega) decimal.1 decimal.2)
    intro next computed
    exact ⟨computed, by omega, by omega⟩
  · simp [valueNonnegative, valueBound]

/-- The translated exponent loop terminates after consuming the consecutive
digit run. The output is its capped decimal fold, with checked arithmetic
and a final source position still within the byte slice. -/
theorem exponent_digits_loop_spec (source : Slice U8) (start : Usize) (cap value : I128)
    (inBounds : start.val ≤ source.length)
    (capBound : cap.val ≤ (2 : Int) ^ 64 + 400) (capNonnegative : 0 ≤ cap.val)
    (valueNonnegative : 0 ≤ value.val) (valueBound : value.val ≤ 10 * cap.val + 9) :
    WP.spec (lex.exponent_digits_loop source start cap value) (fun result =>
      let digits := exponentDigits source start.val
      result.1.val = start.val + digits.length ∧ result.1.val ≤ source.length ∧
        result.2.val = digits.foldl (cappedExponent cap.val) value.val ∧
        0 ≤ result.2.val ∧ result.2.val ≤ 10 * cap.val + 9) := by
  induction rank : source.length - start.val using Nat.strong_induction_on generalizing start value with
  | h remaining ih =>
    rw [lex.exponent_digits_loop]
    dsimp only
    simp only [UScalar.lt_equiv, Slice.len_val]
    split
    · rename_i inside
      apply WP.spec_bind (Slice.index_usize_spec source start inside)
      intro digit read
      have suffix : source.val.drop start.val = digit :: source.val.drop (start.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, read]
      rw [lexerDecimalDigit, bind_ok]
      change WP.spec (if decimalOctet digit then _ else _) _
      by_cases decimal : decimalOctet digit = true
      · simp only [decimal, ↓reduceIte]
        have valid : 48 ≤ digit.val ∧ digit.val ≤ 57 := of_decide_eq_true decimal
        apply WP.spec_bind (exponent_step cap value digit capBound capNonnegative valueNonnegative valueBound valid)
        intro updated updatedSpec
        have sourceBound : source.length ≤ Usize.max := source.length_ineq
        apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro next nextSpec
        have nextIndex : next.val = start.val + 1 := nextSpec
        have smaller : source.length - next.val < remaining := by
          change start.val < source.length at inside
          omega
        apply WP.spec_mono (ih _ smaller next updated (by
          change start.val < source.length at inside
          omega) updatedSpec.2.1 updatedSpec.2.2 rfl)
        intro result checked
        obtain ⟨position, ending, accumulator, lower, upper⟩ := checked
        have run : exponentDigits source start.val = digit :: exponentDigits source next.val := by
          simp only [exponentDigits, suffix, nextIndex, List.takeWhile_cons, decimal, ↓reduceIte]
        rw [run]
        simp only [List.length_cons, List.foldl_cons]
        rw [← updatedSpec.1]
        exact ⟨by omega, ending, accumulator, lower, upper⟩
      · have run : exponentDigits source start.val = [] := by
          simp [exponentDigits, suffix, decimal]
        simp [decimal, run, inBounds, valueNonnegative, valueBound]
    · rename_i endOfSource
      have run : exponentDigits source start.val = [] := by
        have outside : source.val.length ≤ start.val := Nat.le_of_not_gt endOfSource
        simp [exponentDigits, List.drop_eq_nil_of_le outside]
      simp [run, inBounds, valueNonnegative, valueBound]

private theorem exponent_fold_cutoff (digits : List U8) (cap clipped original : Int)
    (decimal : ∀ byte ∈ digits, 48 ≤ byte.val) (nonnegative : 0 ≤ original)
    (agree : clipped = original ∨ (cap ≤ clipped ∧ cap ≤ original)) :
    digits.foldl (cappedExponent cap) clipped = digits.foldl exactExponent original ∨
      (cap ≤ digits.foldl (cappedExponent cap) clipped ∧ cap ≤ digits.foldl exactExponent original) := by
  induction digits generalizing clipped original with
  | nil => exact agree
  | cons digit tail ih =>
    have low : (48 : Int) ≤ digit.val := by exact_mod_cast decimal digit (by simp)
    have increases : original ≤ exactExponent original digit := by unfold exactExponent; omega
    simp only [List.foldl_cons]
    apply ih _ _ (fun byte member => decimal byte (List.mem_cons_of_mem _ member)) (by omega)
    rcases agree with same | ⟨clippedAbove, exactAbove⟩
    · subst clipped
      by_cases below : original < cap
      · exact Or.inl (by simp [cappedExponent, exactExponent, below])
      · have reached : cap ≤ original := by omega
        exact Or.inr ⟨by simpa [cappedExponent, below] using reached, by omega⟩
    · exact Or.inr ⟨by simpa [cappedExponent, not_lt_of_ge clippedAbove] using clippedAbove, by omega⟩

/-- Clipping a run of decimal digits preserves either its exact magnitude
or the fact that it and the exact decimal magnitude both crossed the cutoff.
For the runtime cutoff, neither sign can return to the accepted envelope
after a decimal-point adjustment no larger than the input. -/
theorem exponent_cutoff_agrees (digits : List U8) (sourceBytes : Nat) (shift : Int)
    (decimal : ∀ byte ∈ digits, 48 ≤ byte.val)
    (shiftLow : -(sourceBytes : Int) ≤ shift) (shiftHigh : shift ≤ sourceBytes) :
    let cap := (sourceBytes : Int) + 400
    let clipped := digits.foldl (cappedExponent cap) 0
    let original := digits.foldl exactExponent 0
    (clipped + shift = original + shift ∧ -clipped + shift = -original + shift) ∨
      (308 < clipped + shift ∧ 308 < original + shift ∧
        -clipped + shift < -324 ∧ -original + shift < -324) := by
  dsimp only
  rcases exponent_fold_cutoff digits ((sourceBytes : Int) + 400) 0 0 decimal (by omega)
      (Or.inl rfl) with same | ⟨clipped, original⟩
  · exact Or.inl (by simp [same])
  · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩

end JsonProtoSpec
