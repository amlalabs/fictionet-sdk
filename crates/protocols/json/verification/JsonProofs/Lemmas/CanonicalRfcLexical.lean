module

public import JsonProofs.Lemmas.RfcLexical
import all JsonProofs.Lemmas.RfcLexical
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Rfc

public section

namespace JsonProtoSpec

private theorem exponent_refines (parsed : exponent chars = some value) :
    generalExponent chars = some value ∧ chars.takeWhile decimalDigit = [] := by
  unfold exponent at parsed
  split at parsed
  · exact ⟨parsed, rfl⟩
  · rename_i input
    cases signed : sign input with
    | mk negative digits =>
      rw [signed] at parsed
      cases digits with
      | nil => contradiction
      | cons first rest =>
        by_cases nonzero : first = '0'
        · subst first
          contradiction
        · have allDigits : (first :: rest).all decimalDigit = true := by
            by_cases recognized : (first :: rest).all decimalDigit = true
            · exact recognized
            · simp [nonzero, recognized] at parsed
          have noPlus : ∀ tail, input ≠ '+' :: tail := by
            intro tail same
            subst input
            have sameDigits := congrArg Prod.snd signed
            change '+' :: tail = first :: rest at sameDigits
            rw [← sameDigits] at allDigits
            simp [decimalDigit] at allDigits
          let signWithPlus : List Char → Bool × List Char := fun chars =>
            match chars with
            | '+' :: tail => (false, tail)
            | _ => sign chars
          have sameSign : signWithPlus input = sign input := by
            unfold signWithPlus
            split <;> simp_all
          refine ⟨?_, rfl⟩
          change (if ('e' ≠ 'e' && 'e' ≠ 'E') then none else
            let (negative, digits) := signWithPlus input
            if digits.isEmpty || !(digits.all decimalDigit) then none
            else some (if negative then -(digitsValue digits : Int) else digitsValue digits)) =
              some value
          rw [sameSign]
          simpa [nonzero, signed, allDigits] using parsed
  · contradiction

private theorem fraction_starts_after_integer
    (parsed : fraction input = some (digits, suffix))
    (exponentParsed : exponent suffix = some scientific) :
    input.takeWhile decimalDigit = [] := by
  unfold fraction at parsed
  split at parsed
  · rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨_, rfl⟩ := parsed
    exact (exponent_refines exponentParsed).2

private theorem decimal_coefficient
    (firstNonzero : first ≠ '0') (lastNonzero : digits.getLast? ≠ some '0') :
    ((first :: digits).reverse.dropWhile (· == '0')).reverse = first :: digits := by
  have last : (first :: digits).getLast? ≠ some '0' := by
    cases digits with
    | nil => simpa using firstNonzero
    | cons _ _ => simpa using lastNonzero
  simpa using congrArg List.reverse (List.dropWhile_beq_eq_self_of_head?_ne
    (l := (first :: digits).reverse) (a := '0') (by
      rw [← List.getLast?_reverse, List.reverse_reverse]
      exact last))

theorem canonicalNumber_refines_rfc (parsed : canonicalNumber chars = some number) :
    rfcNumber chars = some number := by
  by_cases zero : chars = ['0']
  · subst chars
    exact parsed
  · unfold canonicalNumber at parsed
    simp only [ite_eq_right zero] at parsed
    cases signed : sign chars with
    | mk negative input =>
      cases input with
      | nil => simp [signed] at parsed
      | cons first tail =>
        simp only [signed] at parsed
        by_cases digit : decimalDigit first = true
        · by_cases firstZero : first = '0'
          · simp [firstZero] at parsed
            contradiction
          · simp [digit, firstZero] at parsed
            cases frac : fraction tail with
            | none => simp [frac] at parsed
            | some pair =>
              obtain ⟨digits, suffix⟩ := pair
              by_cases lastZero : digits.getLast? = some '0'
              · simp [frac, lastZero] at parsed
                contradiction
              · simp [frac, lastZero] at parsed
                cases exp : exponent suffix with
                | none => simp [exp] at parsed
                | some scientific =>
                  have integer := fraction_starts_after_integer frac exp
                  have expRfc := (exponent_refines exp).1
                  have coefficient := decimal_coefficient firstZero lastZero
                  have coefficientLength := congrArg List.length coefficient
                  simp only [List.reverse_cons, List.length_reverse] at coefficientLength
                  simp only [List.reverse_cons] at coefficient
                  have same : numberParts chars = some
                      (.nonzero negative (digitsValue (first :: digits))
                        (scientific - digits.length), scientific) := by
                    simp [numberParts, signed, digit, integer, firstZero, frac, expRfc,
                      coefficient, coefficientLength]
                  unfold rfcNumber
                  rw [same]
                  simp [exp] at parsed
                  split at parsed
                  · contradiction
                  · split at parsed
                    · exact parsed
                    · contradiction
        · simp [digit] at parsed
          contradiction

private theorem canonicalHex_refines (parsed : lowerHex char = some digit) :
    generalHex char = some digit := by
  unfold generalHex
  split
  · rename_i uppercase
    have range : 65 ≤ char.toNat ∧ char.toNat ≤ 70 := by
      have h : 'A' ≤ char ∧ char ≤ 'F' := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using uppercase
      exact h
    unfold lowerHex at parsed
    split at parsed
    · rename_i decimal
      have h : '0' ≤ char ∧ char ≤ '9' := by
        simpa only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq] using decimal
      have decimalRange : 48 ≤ char.toNat ∧ char.toNat ≤ 57 := h
      omega
    · split at parsed
      · rename_i lowercase
        have h : 'a' ≤ char ∧ char ≤ 'f' := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using lowercase
        have lowercaseRange : 97 ≤ char.toNat ∧ char.toNat ≤ 102 := h
        omega
      · contradiction
  · exact parsed

private theorem canonicalUnicode_refines
    (parsed : canonicalUnicodeEscape chars = some (scalar, rest)) :
    unicodeEscape chars = some (scalar, rest) := by
  unfold canonicalUnicodeEscape at parsed
  split at parsed
  · rename_i hi lo tail
    cases high : lowerHex hi with
    | none => simp [high] at parsed
    | some highDigit =>
      cases low : lowerHex lo with
      | none => simp [high, low] at parsed
      | some lowDigit =>
        simp [high, low] at parsed
        split at parsed
        · contradiction
        · rename_i range
          have basic : 16 * highDigit + lowDigit < 0xd800 := by
            simp at range
            omega
          have unit : codeUnit ('0' :: '0' :: hi :: lo :: tail) =
              some (16 * highDigit + lowDigit, tail) := by
            have zero : generalHex '0' = some 0 := rfl
            simp [codeUnit, zero, canonicalHex_refines high, canonicalHex_refines low, Nat.mul_comm]
          simpa [unicodeEscape, unit, basic] using parsed
  · contradiction

private theorem canonicalQuoted_refines
    (parsed : quoted true fuel input = some (value, rest)) :
    quoted false fuel input = some (value, rest) := by
  induction fuel generalizing input value rest with
  | zero => contradiction
  | succ fuel ih =>
    unfold quoted at parsed
    split at parsed <;> (try contradiction) <;>
      simp_all only [Nat.succ_eq_add_one, Nat.add_right_cancel_iff]
    · exact parsed
    · rename_i nextFuel chars _
      subst nextFuel
      simp only [↓reduceIte] at parsed
      cases escape : canonicalUnicodeEscape chars with
      | none => simp [escape] at parsed
      | some pair =>
        obtain ⟨scalar, tail⟩ := pair
        cases suffix : quoted true fuel tail with
        | none => simp [escape, suffix] at parsed
        | some result =>
          obtain ⟨suffixValue, remainder⟩ := result
          simp [escape, suffix] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          simp [quoted, canonicalUnicode_refines escape, ih suffix]
    · rename_i nextFuel escape tail notUnicode _
      subst nextFuel
      by_cases slash : escape = '/'
      · subst escape
        simp [shortEscape] at parsed
      · cases scalar : shortEscape escape with
        | none => simp [scalar] at parsed
        | some scalarValue =>
          cases suffix : quoted true fuel tail with
          | none => simp [scalar, suffix] at parsed
          | some pair =>
            obtain ⟨decoded, remainder⟩ := pair
            simp [scalar, suffix] at parsed
            obtain ⟨rfl, rfl⟩ := parsed
            simp [quoted, slash, scalar, ih suffix]
    · rename_i nextFuel scalar tail notQuote _ notEscape notLoneEscape _
      subst nextFuel
      have notSlash : scalar ≠ '\\' := by
        intro slash
        cases tail with
        | nil => exact notLoneEscape slash rfl
        | cons _ _ => exact notEscape _ _ slash rfl
      split at parsed
      · contradiction
      · rename_i notControl
        cases suffix : quoted true fuel tail with
        | none => simp [suffix] at parsed
        | some pair =>
          obtain ⟨decoded, remainder⟩ := pair
          simp [suffix] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          simp [quoted, notControl, ih suffix]

private theorem rfc_token_no_whitespace (space : whitespace c = true) :
    readToken (fun chars => rfcQuoted chars.length chars) rfcNumber (c :: chars) = none := by
  have alternatives : c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' := by
    simpa [whitespace, or_assoc] using space
  rcases alternatives with rfl | rfl | rfl | rfl <;> rfl

private theorem lex_trim (parsed : lexWithFuel id
      (readToken (fun chars => rfcQuoted chars.length chars) rfcNumber)
      fuel input = some tokens) :
    lexWithFuel (·.dropWhile whitespace)
      (readToken (fun chars => rfcQuoted chars.length chars) rfcNumber)
      fuel input = some tokens := by
  induction fuel generalizing input tokens with
  | zero =>
    cases input with
    | nil => exact parsed
    | cons _ _ => contradiction
  | succ fuel ih =>
    cases input with
    | nil => exact parsed
    | cons head tail =>
      by_cases space : whitespace head = true
      · simp [lexWithFuel, rfc_token_no_whitespace space] at parsed
      · simp only [lexWithFuel, id_eq, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte] at parsed
        simp only [lexWithFuel, List.dropWhile_cons_of_neg space, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte]
        cases token : readToken (fun chars => rfcQuoted chars.length chars)
            rfcNumber (head :: tail) with
        | none => simp [token] at parsed
        | some pair =>
          obtain ⟨headToken, rest⟩ := pair
          cases suffix : lexWithFuel id
              (readToken (fun chars => rfcQuoted chars.length chars) rfcNumber) fuel rest with
          | none => simp [token, suffix] at parsed
          | some restTokens =>
            simp [token, suffix] at parsed
            subst tokens
            simp [ih suffix]

theorem canonicalTokens_refines_rfc (parsed : canonicalTokens chars = some tokens) :
    ∃ rfc, rfcTokens chars = some rfc ∧ RfcTokens rfc tokens := by
  unfold canonicalTokens at parsed
  obtain ⟨rfc, lexical, related⟩ := lexWithFuel_refines (readRfc :=
    readToken (fun chars => rfcQuoted chars.length chars) rfcNumber) (by
      intro input token rest read
      exact readToken_refines
        (fun _ _ _ checked => quoted_general_refines (Nat.le_refl _)
          (canonicalQuoted_refines checked))
        (fun _ _ => canonicalNumber_refines_rfc) read) parsed
  exact ⟨rfc, lex_trim lexical, related⟩

end JsonProtoSpec
