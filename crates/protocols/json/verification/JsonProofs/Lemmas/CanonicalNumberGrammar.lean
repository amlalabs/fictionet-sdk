module

public import JsonProofs.Lemmas.CanonicalNumberReadiness
public import JsonProofs.Lemmas.ZeroNumberReadiness
import all JsonProofs.Lemmas.CanonicalNumberReadiness
import all JsonProofs.Lemmas.CanonicalDecimal
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.EncoderUtf8

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem sign_source (read : sign source = (negative, digits)) :
    source = (if negative then ['-'] else []) ++ digits := by
  unfold sign at read
  split at read <;> simp_all

private theorem fraction_source (read : fraction source = some (digits, rest)) :
    source = (if digits.isEmpty then [] else '.' :: digits) ++ rest ∧
      ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9' := by
  unfold fraction at read
  split at read
  · rename_i source
    dsimp only at read
    split at read
    · contradiction
    · rename_i notEmpty
      have ⟨digitRun, tail⟩ := Prod.mk.inj (Option.some.inj read)
      have whole : source.takeWhile decimalDigit ++ source.drop (source.takeWhile decimalDigit).length =
          source := by
        obtain ⟨suffix, parts⟩ := List.takeWhile_prefix (l := source) decimalDigit
        have remaining := congrArg (List.drop (source.takeWhile decimalDigit).length) parts
        rw [List.drop_left] at remaining
        rw [← remaining]
        exact parts
      refine ⟨?_, ?_⟩
      · rw [← digitRun, ← tail, ite_eq_right notEmpty, List.cons_append, whole]
      · intro c member
        rw [← digitRun] at member
        exact (decimalDigit_iff c).mp (List.mem_takeWhile_imp member)
  · have ⟨empty, remaining⟩ := Prod.mk.inj (Option.some.inj read)
    subst digits rest
    simp

private theorem exponent_source (read : exponent source = some adjusted) :
    CanonicalExponentText source adjusted := by
  cases source with
  | nil =>
    have same : 0 = adjusted := Option.some.inj read
    exact same ▸ .omitted
  | cons first suffix =>
    by_cases marker : first = 'e'
    · subst first
      cases signed : sign suffix with
      | mk negative digits =>
        have source := sign_source signed
        simp only [exponent, signed] at read
        cases digits with
        | nil => contradiction
        | cons digit digits =>
          have nonzero : digit ≠ '0' := by
            rintro rfl
            contradiction
          split at read
          · contradiction
          · contradiction
          · rename_i allowed
            split at read
            · rename_i allDigits
              have decimal := List.all_eq_true.mp allDigits
              have leading := (decimalDigit_iff digit).mp (decimal _ (by simp))
              have trailing : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9' := fun c member =>
                (decimalDigit_iff c).mp (decimal c (List.mem_cons_of_mem _ member))
              have value := Option.some.inj read
              rw [source]
              cases negative
              · simpa [digitsValue, digitValue, ← value] using
                  (CanonicalExponentText.positive nonzero leading trailing)
              · simpa [digitsValue, digitValue, ← value] using
                  (CanonicalExponentText.negative nonzero leading trailing)
            · contradiction
    · unfold exponent at read
      split at read
      all_goals try contradiction
      rename_i _ _ same
      exact (marker (List.cons.inj same).1).elim

structure CanonicalNonzeroSource (lexeme : List Char) (value : Decimal) where
  negative : Bool
  first : Char
  digits : List Char
  text : List Char
  adjusted : Int
  shape : lexeme = (if negative then ['-'] else []) ++ first ::
    ((if digits.isEmpty then [] else '.' :: digits) ++ text)
  first_lo : '0' ≤ first
  first_hi : first ≤ '9'
  first_ne : first ≠ '0'
  digits_decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9'
  last_ne : digits.getLast? ≠ some '0'
  exponent : CanonicalExponentText text adjusted
  value_eq : value = .nonzero negative ((first :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
    (adjusted - digits.length)
  interoperable : value.interoperable = true

theorem canonical_nonzero_source (read : canonicalNumber lexeme = some value) (nonzero : lexeme ≠ ['0']) :
    Nonempty (CanonicalNonzeroSource lexeme value) := by
  unfold canonicalNumber at read
  rw [ite_eq_right nonzero] at read
  cases signed : sign lexeme with
  | mk negative unsigned =>
    simp only [signed] at read
    cases unsigned with
    | nil => contradiction
    | cons first suffix =>
      have initial := sign_source signed
      have firstChecks : decimalDigit first = true ∧ first ≠ '0' := by
        by_contra! missing
        cases isDigit : decimalDigit first
        · simp [isDigit] at read
        · have zero := missing isDigit
          simp [zero] at read
      simp only [firstChecks.1, firstChecks.2, Bool.not_true, decide_false, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at read
      cases fractionRead : fraction suffix with
      | none => simp [fractionRead] at read
      | some result =>
        obtain ⟨digits, text⟩ := result
        obtain ⟨mantissa, decimal⟩ := fraction_source fractionRead
        simp only [fractionRead, Option.bind_eq_bind, Option.bind_some] at read
        split at read
        · contradiction
        · rename_i last
          cases exponentRead : exponent text with
          | none => simp [exponentRead] at read
          | some adjusted =>
            simp only [exponentRead, Option.bind_some] at read
            split at read
            · contradiction
            · split at read
              · rename_i interoperable
                have meaning := Option.some.inj read
                rw [← meaning]
                have leading := (decimalDigit_iff first).mp firstChecks.1
                exact ⟨{
                  negative := negative
                  first := first
                  digits := digits
                  text := text
                  adjusted := adjusted
                  shape := initial.trans (by rw [mantissa])
                  first_lo := leading.1
                  first_hi := leading.2
                  first_ne := firstChecks.2
                  digits_decimal := decimal
                  last_ne := last
                  exponent := exponent_source exponentRead
                  value_eq := rfl
                  interoperable := interoperable
                }⟩
              · contradiction

private theorem decimal_octet_bounds {c : Char} (digit : '0' ≤ c ∧ c ≤ '9') :
    48 ≤ (Runtime.octet c.toNat).val ∧ (Runtime.octet c.toNat).val ≤ 57 := by
  change '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat at digit
  rw [Runtime.octet_value (digit.2.trans_lt (by decide))]
  exact digit

private theorem decimal_ascii {c : Char} (digit : '0' ≤ c ∧ c ≤ '9') :
    c.toNat ≤ 57 := digit.2

private theorem digit_of_octet {c : Char} (digit : '0' ≤ c ∧ c ≤ '9') :
    Char.ofNat (Runtime.octet c.toNat).val = c := by
  rw [Runtime.octet_value ((decimal_ascii digit).trans_lt (by decide)), Char.ofNat_toNat]

private theorem canonical_coefficient (first : Char) (digits : List Char)
    (leading : '0' ≤ first ∧ first ≤ '9') (nonzero : first ≠ '0')
    (decimal : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') (last : digits.getLast? ≠ some '0') :
    NormalizedOctets (charOctets (first :: digits)) ∧
      decimalDigits (charOctets (first :: digits)) =
        (first :: digits).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 := by
  have allowed : ∀ c ∈ first :: digits, '0' ≤ c ∧ c ≤ '9' := by
    intro c member
    rcases List.mem_cons.mp member with rfl | contained
    · exact leading
    · exact decimal c contained
  have nonzeroByte (c : Char) (within : '0' ≤ c ∧ c ≤ '9') (nonzero : c ≠ '0') :
      48 < (Runtime.octet c.toNat).val := by
    have bounds := decimal_octet_bounds within
    by_contra! small
    have zeroByte : Runtime.octet c.toNat = 48#u8 := UScalar.eq_of_val_eq (by
      change (Runtime.octet c.toNat).val = 48
      omega)
    have restored := digit_of_octet within
    rw [zeroByte] at restored
    exact nonzero restored.symm
  refine ⟨{ decimal := ?_, first := ⟨Runtime.octet first.toNat, rfl, nonzeroByte first leading nonzero⟩, last := ?_ }, ?_⟩
  · intro byte member
    obtain ⟨c, found, rfl⟩ := List.mem_map.mp member
    exact decimal_octet_bounds (allowed c found)
  · intro byte atEnd
    have restored : (first :: digits).getLast?.map (fun c => Runtime.octet c.toNat) = some byte := by
      simpa only [charOctets, List.getLast?_map] using atEnd
    obtain ⟨c, found, mapped⟩ := Option.map_eq_some_iff.mp restored
    have member := List.mem_of_getLast? found
    have cNonzero : c ≠ '0' := by
      intro same
      subst c
      cases digits
      · exact nonzero (Option.some.inj found)
      · exact last (by simpa [List.getLast?_cons] using found)
    exact mapped ▸ nonzeroByte c (allowed c member) cNonzero
  · have reconstructed : (charOctets (first :: digits)).map (fun byte => Char.ofNat byte.val) =
        first :: digits := by
      rw [charOctets, List.map_map]
      calc
        _ = (first :: digits).map id :=
          List.map_congr_left (fun c member => digit_of_octet (allowed c member))
        _ = _ := List.map_id _
    have agreement := octet_decimal_fold (charOctets (first :: digits)) 0
    change ((charOctets (first :: digits)).map (fun byte => Char.ofNat byte.val)).foldl
      (fun n c => 10 * n + (c.toNat - 48)) 0 = decimalDigits (charOctets (first :: digits)) at agreement
    rw [reconstructed] at agreement
    exact agreement.symm

structure CanonicalNumberReady (source : Slice U8) (start : Usize) (lexeme : List Char)
    (value : Decimal) (number : lex.Number) : Prop where
  canonical : number.spelling = .Canonical
  end_eq : number.end.val = start.val + lexeme.length
  meaning :
    match number.magnitude with
    | .Zero => value = .zero
    | .Nonzero => ∃ digits,
        SignificandDigits source number.point number.last number.first digits ∧
        value = .nonzero (numberNegative number.sign) (decimalDigits digits)
          (number.exponent.val - (digits.length - 1 : Nat))

/-- Any accepted canonical number lexeme is consumed in full by the
translated scanner and yields the same exact decimal. The suffix begins
outside the number production. -/
theorem scan_canonical_number_ready (source : Slice U8) (start : Usize) (lexeme : List Char)
    (tail : List U8) (read : canonicalNumber lexeme = some value)
    (wire : source.val.drop start.val = charOctets lexeme ++ tail)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (noPoint : tail.head? ≠ some 46#u8) (noLower : tail.head? ≠ some 101#u8)
    (noUpper : tail.head? ≠ some 69#u8) :
    WP.spec (lex.scan_number source start) (fun result =>
      ∃ number, result = .Ok number ∧ CanonicalNumberReady source start lexeme value number) := by
  by_cases zero : lexeme = ['0']
  · subst lexeme
    have meaning : Decimal.zero = value := Option.some.inj (canonicalNumber_zero.symm.trans read)
    have ready := scan_canonical_zero_ready source start tail wire noPoint noLower noUpper
    apply WP.spec_mono ready
    rintro result ⟨number, found, zr⟩
    exact ⟨number, found, {
      canonical := zr.canonical
      end_eq := zr.end_eq
      meaning := by rw [zr.magnitude]; exact meaning.symm
    }⟩
  · obtain ⟨src⟩ := canonical_nonzero_source read zero
    obtain ⟨normalized, coefficients⟩ :=
      canonical_coefficient src.first src.digits ⟨src.first_lo, src.first_hi⟩ src.first_ne src.digits_decimal src.last_ne
    have range := src.interoperable
    rw [src.value_eq, ← coefficients] at range
    have sourceWire : source.val.drop start.val =
        (if src.negative then [45#u8] else []) ++ Runtime.octet src.first.toNat ::
          ((if (charOctets src.digits).isEmpty then [] else 46#u8 :: charOctets src.digits) ++
            (charOctets src.text ++ tail)) := by
      rw [wire]
      conv_lhs => rw [src.shape]
      have minus : Runtime.octet 45 = 45#u8 := rfl
      have point : Runtime.octet 46 = 46#u8 := rfl
      cases src.negative <;> cases src.digits <;> simp [charOctets, List.append_assoc, minus, point]
    let suffix := charOctets src.digits
    have digitCount : suffix.length = src.digits.length := List.length_map ..
    have modeledRange : (Decimal.nonzero src.negative (decimalDigits ((Runtime.octet src.first.toNat) :: suffix))
        (src.adjusted - suffix.length)).interoperable = true := by
      rw [digitCount]
      exact range
    have ready := scan_scientific_number_ready source start src.negative (Runtime.octet src.first.toNat) suffix tail
      src.exponent normalized modeledRange sourceWire stopped noPoint noLower noUpper
    apply WP.spec_mono ready
    rintro result ⟨number, found, sr⟩
    exact ⟨number, found, {
      canonical := sr.canonical
      end_eq := by
        rw [sr.end_eq]
        conv_rhs => rw [src.shape]
        cases src.negative <;> cases hDig : src.digits <;> simp [suffix, charOctets, hDig] <;> omega
      meaning := by
        rw [sr.nonzero]
        exact ⟨_, sr.run, src.value_eq.trans
          (by rw [← coefficients, sr.sign_eq, sr.exponent_eq]; simp [suffix, charOctets])⟩
    }⟩

end JsonProtoSpec
