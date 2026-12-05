module

public import JsonProofs.Lemmas.CanonicalNumberGrammar
public import JsonProofs.Lemmas.EncoderNumberRender
import all JsonProofs.Lemmas.Render
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.EncoderNumberRender
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import all JsonProofs.Lemmas.CanonicalNumberReadiness
import all JsonProofs.Lemmas.EncoderUtf8
import all Init.Data.Repr
import Mathlib.Tactic.IntervalCases

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem digitChar_toNat {digit : Nat} (fits : digit < 10) :
    digit.digitChar.toNat = 48 + digit := by
  interval_cases digit <;> rfl

private theorem decimal_char_bounds {c : Char} (lo : 48 ≤ c.toNat) (hi : c.toNat ≤ 57) :
    '0' ≤ c ∧ c ≤ '9' := by
  simpa only [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val,
    show '0'.toNat = 48 from rfl, show '9'.toNat = 57 from rfl] using And.intro lo hi

private theorem decimal_char_properties {c : Char} (bounds : '0' ≤ c ∧ c ≤ '9') :
    c.toNat < 128 ∧ numberChar c = true := by
  refine ⟨?_, by simp [numberChar, decimalDigit, bounds.1, bounds.2]⟩
  have hi : c.toNat ≤ 57 := by
    simpa only [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val,
      show '9'.toNat = 57 from rfl] using bounds.2
  omega

private theorem digitChar_bounds {digit : Nat} (fits : digit < 10) :
    '0' ≤ digit.digitChar ∧ digit.digitChar ≤ '9' := by
  apply decimal_char_bounds <;> rw [digitChar_toNat fits] <;> omega

private structure PositiveToDigits (value : Nat) where
  first : Char
  rest : List Char
  digits_eq : Nat.toDigits 10 value = first :: rest
  nonzero : first ≠ '0'
  decimal : ∀ c ∈ first :: rest, '0' ≤ c ∧ c ≤ '9'
  folded : (first :: rest).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 = value

private theorem positive_toDigits (value : Nat) (positive : 0 < value) :
    Nonempty (PositiveToDigits value) := by
  induction value using Nat.strong_induction_on with
  | h value ih =>
    by_cases small : value < 10
    · exact ⟨{
        first := value.digitChar
        rest := []
        digits_eq := Nat.toDigits_of_lt_base small
        nonzero := fun zero => by
          have := congrArg Char.toNat zero
          rw [digitChar_toNat small, show '0'.toNat = 48 from rfl] at this
          omega
        decimal := by simpa using digitChar_bounds small
        folded := by simp [digitChar_toNat small]
      }⟩
    · have earlier : value / 10 < value := Nat.div_lt_self positive (by decide)
      have quotient : 0 < value / 10 := Nat.div_pos (by omega) (by decide)
      have remainder : value % 10 < 10 := Nat.mod_lt _ (by decide)
      obtain ⟨prev⟩ := ih _ earlier quotient
      have decomposition : 10 * (value / 10) + value % 10 = value := by omega
      exact ⟨{
        first := prev.first
        rest := prev.rest ++ [(value % 10).digitChar]
        digits_eq := by
          conv_lhs =>
            rw [← decomposition, ← Nat.toDigits_append_toDigits (by decide) quotient remainder,
              prev.digits_eq, Nat.toDigits_of_lt_base remainder]
          simp only [List.cons_append]
        nonzero := prev.nonzero
        decimal := fun c member => by
          have belongs : c ∈ (prev.first :: prev.rest) ++ [(value % 10).digitChar] := member
          rcases List.mem_append.mp belongs with previous | new
          · exact prev.decimal c previous
          · simpa using List.mem_singleton.mp new ▸ digitChar_bounds remainder
        folded := by
          change (((prev.first :: prev.rest) ++ [(value % 10).digitChar]).foldl _ 0) = _
          rw [List.foldl_append, prev.folded]
          simpa [digitChar_toNat remainder] using decomposition
      }⟩

private theorem renderExponent_canonical (adjusted : Int) :
    CanonicalExponentText (renderExponent adjusted) adjusted := by
  cases adjusted with
  | ofNat value =>
    cases value with
    | zero => exact .omitted
    | succ value =>
      obtain ⟨pd⟩ := positive_toDigits (value + 1) (by omega)
      change CanonicalExponentText ('e' :: Nat.toDigits 10 (value + 1)) ((value + 1 : Nat) : Int)
      have h : CanonicalExponentText ('e' :: pd.first :: pd.rest)
          (((pd.first :: pd.rest).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat) : Int) :=
        .positive pd.nonzero (pd.decimal pd.first (by simp)) (fun c m => pd.decimal c (by simp [m]))
      rw [pd.folded] at h
      exact (congrArg (fun d => CanonicalExponentText ('e' :: d) ((value + 1 : Nat) : Int)) pd.digits_eq).mpr h
  | negSucc value =>
    obtain ⟨pd⟩ := positive_toDigits (value + 1) (by omega)
    have minus : Int.negSucc value = -((value + 1 : Nat) : Int) := by omega
    have h : CanonicalExponentText ('e' :: '-' :: pd.first :: pd.rest)
        (-(((pd.first :: pd.rest).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat) : Int)) :=
      .negative pd.nonzero (pd.decimal pd.first (by simp)) (fun c m => pd.decimal c (by simp [m]))
    rw [pd.folded, ← minus] at h
    exact (congrArg (fun d => CanonicalExponentText ('e' :: '-' :: d) (Int.negSucc value)) pd.digits_eq).mpr h

private theorem rendered_coefficient {first : U8} {rest : List U8}
    (normalized : NormalizedOctets (first :: rest)) :
    Nat.toDigits 10 (decimalDigits (first :: rest)) = (first :: rest).map (fun b => Char.ofNat b.val) := by
  obtain ⟨leading, found, positive⟩ := normalized.first
  simp at found
  subst leading
  rw [coefficient_digits first rest ⟨positive, (normalized.decimal first (by simp)).2⟩
    (fun b m => normalized.decimal b (by simp [m]))]
  apply List.map_congr_left
  intro byte member
  have bound := normalized.decimal byte member
  apply Char.toNat_inj.mp
  rw [byte_char_value, digitChar_toNat (by omega)]
  omega

private theorem render_normalized_decimal {first : U8} {rest : List U8} {adjusted : Int}
    (negative : Bool) (normalized : NormalizedOctets (first :: rest))
    (lower : -324 ≤ adjusted) (upper : adjusted ≤ 308)
    (interoperable : (Decimal.nonzero negative (decimalDigits (first :: rest))
      (adjusted - (rest.length : Int))).interoperable = true) :
    canonicalNumber (renderDecimal (.nonzero negative (decimalDigits (first :: rest))
      (adjusted - (rest.length : Int)))) =
      some (.nonzero negative (decimalDigits (first :: rest)) (adjusted - (rest.length : Int))) := by
  let digits := rest.map (fun b => Char.ofNat b.val)
  have foldEq : (Char.ofNat first.val :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 =
      decimalDigits (first :: rest) := octet_decimal_fold (first :: rest) 0
  have size : digits.length = rest.length := List.length_map _
  obtain ⟨leading, found, positive⟩ := normalized.first
  simp at found
  subst leading
  have noTrailingZero : digits.getLast? ≠ some '0' := by
    intro last
    rw [show digits = rest.map (fun b => Char.ofNat b.val) from rfl, List.getLast?_map] at last
    cases ending : rest.getLast? with
    | none => simp [ending] at last
    | some byte =>
      have present : rest ≠ [] := by
        intro empty
        simp [empty] at ending
      have whole : (first :: rest).getLast? = some byte := by
        rw [List.getLast?_cons_of_ne_nil present, ending]
      have tail := normalized.last byte whole
      have equal : Char.ofNat byte.val = '0' := by simpa [ending] using last
      have zero := congrArg Char.toNat equal
      simp only [byte_char_value, show '0'.toNat = 48 from rfl] at zero
      omega
  have grammar := canonicalNumber_scientific negative (Char.ofNat first.val) digits (renderExponent adjusted)
    adjusted (byte_char_decimal (normalized.decimal first (by simp)))
    (byte_char_nonzero (by intro same; subst first; exact (by decide : ¬ 48 < (48#u8).val) positive))
    (fun c member => by
      obtain ⟨byte, found, rfl⟩ := List.mem_map.mp member
      exact byte_char_decimal (normalized.decimal byte (by simp [found])))
    noTrailingZero (renderExponent_canonical adjusted) lower upper
    (by rw [foldEq, size]; exact interoperable)
  rw [foldEq, size] at grammar
  simp only [renderDecimal, rendered_coefficient normalized, List.map_cons]
  change canonicalNumber ((if negative then ['-'] else []) ++
    (Char.ofNat first.val :: (if digits.isEmpty then [] else '.' :: digits)) ++
      renderExponent (adjusted - (rest.length : Int) + (digits.length : Int))) = _
  rw [size, sub_add_cancel, List.append_assoc, List.cons_append]
  exact grammar

/-- The independent canonical number reader recovers the exact decimal
rendered from any successful translated number scan. -/
theorem render_scanned_number_readable {source : Slice U8} {start : Usize} {number : lex.Number}
    (scanned : lex.scan_number source start = ok (.Ok number)) :
    match number.magnitude with
    | .Zero => canonicalNumber (renderDecimal .zero) = some .zero
    | .Nonzero => ∃ digits, SignificandDigits source number.point number.last number.first digits ∧
      let value := Decimal.nonzero (numberNegative number.sign) (decimalDigits digits)
        (number.exponent.val - (digits.length - 1 : Nat))
      canonicalNumber (renderDecimal value) = some value := by
  have exactRead := scan_number_decimal scanned
  cases magnitude : number.magnitude
  · exact canonicalNumber_zero
  · rw [magnitude] at exactRead
    obtain ⟨exactRead⟩ := exactRead
    have run := exactRead.run
    have normalized := exactRead.normalized
    have interoperable := exactRead.interoperable
    cases hDigits : exactRead.digits with
    | nil =>
      rw [hDigits] at normalized
      obtain ⟨_, impossible, _⟩ := normalized.first
      contradiction
    | cons first rest =>
      rw [hDigits] at run normalized interoperable
      exact ⟨first :: rest, run, render_normalized_decimal _ normalized exactRead.lower exactRead.upper interoperable⟩

private theorem canonical_number_char_properties {source : List Char} (read : canonicalNumber source = some value) :
    ∀ c ∈ source, c.toNat < 128 ∧ numberChar c = true := by
  intro c member
  by_cases zero : source = ['0']
  · subst source
    obtain rfl := List.mem_singleton.mp member
    decide
  · obtain ⟨src⟩ := canonical_nonzero_source read zero
    rw [src.shape] at member
    rcases List.mem_append.mp member with sign | unsigned
    · cases hNeg : src.negative <;> simp [hNeg] at sign
      subst c
      decide
    · rcases List.mem_cons.mp unsigned with rfl | tail
      · exact decimal_char_properties ⟨src.first_lo, src.first_hi⟩
      · rcases List.mem_append.mp tail with fraction | exponentDigit
        · by_cases empty : src.digits.isEmpty
          · simp [empty] at fraction
          · simp only [empty, Bool.false_eq_true, ↓reduceIte] at fraction
            rcases List.mem_cons.mp fraction with rfl | digit
            · decide
            · exact decimal_char_properties (src.digits_decimal c digit)
        · have hexp := src.exponent
          generalize src.text = expText at hexp exponentDigit
          generalize src.adjusted = expAdj at hexp
          cases hexp with
          | omitted => simp at exponentDigit
          | positive _ firstBound digitBounds =>
            rcases List.mem_cons.mp exponentDigit with rfl | later
            · decide
            · rcases List.mem_cons.mp later with rfl | digit
              · exact decimal_char_properties firstBound
              · exact decimal_char_properties (digitBounds c digit)
          | negative _ firstBound digitBounds =>
            rcases List.mem_cons.mp exponentDigit with rfl | later
            · decide
            · rcases List.mem_cons.mp later with rfl | later
              · decide
              · rcases List.mem_cons.mp later with rfl | digit
                · exact decimal_char_properties firstBound
                · exact decimal_char_properties (digitBounds c digit)

/-- A lexeme accepted by the independent canonical number grammar is ASCII,
so extracting its octets and UTF-8 encoding it give identical bytes. -/
theorem canonical_number_utf8 {source : List Char} (read : canonicalNumber source = some value) :
    (charOctets source).map (fun byte => UInt8.ofNat byte.val) = source.flatMap String.utf8EncodeChar := by
  have ascii : ∀ c ∈ source, c.toNat < 128 :=
    fun c member => (canonical_number_char_properties read c member).1
  clear read
  induction source with
  | nil => rfl
  | cons c rest ih =>
    have head : c.toNat ≤ 127 := by have := ascii c (by simp); omega
    have tail := ih (fun d member => ascii d (by simp [member]))
    have converted : String.utf8EncodeChar c = [UInt8.ofNat (octet c.toNat).val] := by
      rw [← utf8Bytes_agrees]
      simp [utf8Bytes, head]
    simp only [charOctets, List.map_cons, List.flatMap_cons, converted, List.singleton_append]
    exact congrArg (_ :: ·) tail

end JsonProtoSpec.Runtime
