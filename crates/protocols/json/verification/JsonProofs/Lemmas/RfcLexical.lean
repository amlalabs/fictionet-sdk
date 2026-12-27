module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.InterfaceLexical
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProtoSpec.Rfc

public section

namespace JsonProtoSpec

/-- The token conversion resolves the RFC's escaped code units and keeps
decimal meanings and punctuation unchanged. -/
def decodeRfcToken : RfcToken → Option Token
  | .null => some .null
  | .boolean value => some (.boolean value)
  | .number value => some (.number value)
  | .string atoms => (Rfc.decodeAtoms atoms).map TokenOf.string
  | .leftBracket => some .leftBracket
  | .rightBracket => some .rightBracket
  | .leftBrace => some .leftBrace
  | .rightBrace => some .rightBrace
  | .comma => some .comma
  | .colon => some .colon

private theorem readToken_refines
    {readString : List Char → Option (List Char × List Char)}
    {readRfcString : List Char → Option (List StringAtom × List Char)}
    {readNumber : List Char → Option Decimal}
    (strings : ∀ input value rest, readString input = some (value, rest) →
      ∃ atoms, readRfcString input = some (atoms, rest) ∧ Rfc.decodeAtoms atoms = some value)
    (numbers : ∀ input value, readNumber input = some value → rfcNumber input = some value)
    (parsed : readToken readString readNumber input = some (token, rest)) :
    ∃ rfc, readToken readRfcString rfcNumber input = some (rfc, rest) ∧
      decodeRfcToken rfc = some token := by
  unfold readToken at parsed ⊢
  split at parsed <;> simp_all [decodeRfcToken]
  · rename_i tail
    change (readString tail >>= fun pair => some (.string pair.1, pair.2)) =
      some (token, rest) at parsed
    cases checked : readString tail with
    | none => simp [checked] at parsed
    | some pair =>
      obtain ⟨value, suffix⟩ := pair
      obtain ⟨atoms, wire, decoded⟩ := strings _ _ _ checked
      simp [checked] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact ⟨.string atoms, by simp [wire], by simp [decoded]⟩
  · change (readNumber (input.takeWhile numberChar) >>= fun number =>
      some (.number number, input.drop (input.takeWhile numberChar).length)) =
      some (token, rest) at parsed
    cases checked : readNumber (input.takeWhile numberChar) with
    | none => simp [checked] at parsed
    | some number =>
      have wire := numbers _ _ checked
      simp [checked] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact ⟨.number number, by simp [wire], rfl⟩

inductive RfcTokens : List RfcToken → List Token → Prop where
  | nil : RfcTokens [] []
  | cons : decodeRfcToken rfc = some token → RfcTokens rfcs tokens →
      RfcTokens (rfc :: rfcs) (token :: tokens)

private theorem lexWithFuel_refines
    {read : List Char → Option (Token × List Char)}
    {readRfc : List Char → Option (RfcToken × List Char)}
    (reads : ∀ input token rest, read input = some (token, rest) →
      ∃ rfc, readRfc input = some (rfc, rest) ∧ decodeRfcToken rfc = some token)
    (parsed : lexWithFuel trim read fuel input = some tokens) :
    ∃ rfc, lexWithFuel trim readRfc fuel input = some rfc ∧
      RfcTokens rfc tokens := by
  induction fuel generalizing input tokens with
  | zero =>
    simp only [lexWithFuel] at parsed ⊢
    split at parsed
    · have : tokens = [] := by simpa using parsed.symm
      subst tokens
      exact ⟨[], by simp_all, .nil⟩
    · contradiction
  | succ fuel ih =>
    simp only [lexWithFuel] at parsed ⊢
    split at parsed
    · have : tokens = [] := by simpa using parsed.symm
      subst tokens
      exact ⟨[], by simp_all, .nil⟩
    · rename_i nonempty
      rw [ite_eq_right nonempty]
      cases head : read (trim input) with
      | none => simp [head] at parsed
      | some pair =>
        obtain ⟨token, rest⟩ := pair
        obtain ⟨rfcHead, wireHead, decoded⟩ := reads _ _ _ head
        cases tail : lexWithFuel trim read fuel rest with
        | none => simp [head, tail] at parsed
        | some suffix =>
          obtain ⟨rfcTail, wireTail, related⟩ := ih tail
          simp [head, tail] at parsed
          subst tokens
          exact ⟨rfcHead :: rfcTail, by simp [wireHead, wireTail], .cons decoded related⟩

private theorem hex_bound (parsed : generalHex c = some digit) : digit < 16 := by
  have decimal : decimalDigit c = true → c.toNat - '0'.toNat < 16 := by
    intro digit
    have range : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
      have h : '0' ≤ c ∧ c ≤ '9' := by
        simpa only [decimalDigit, Bool.and_eq_true, decide_eq_true_eq] using digit
      exact h
    change c.toNat - 48 < 16
    omega
  unfold generalHex lowerHex at parsed
  split at parsed
  · rename_i upper
    have range : 65 ≤ c.toNat ∧ c.toNat ≤ 70 := by
      have h : 'A' ≤ c ∧ c ≤ 'F' := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using upper
      exact h
    cases parsed
    change c.toNat - 65 + 10 < 16
    omega
  · split at parsed
    · rename_i isDigit
      cases parsed
      exact decimal isDigit
    · split at parsed
      · rename_i lower
        have range : 97 ≤ c.toNat ∧ c.toNat ≤ 102 := by
          have h : 'a' ≤ c ∧ c ≤ 'f' := by
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using lower
          exact h
        cases parsed
        change c.toNat - 97 + 10 < 16
        omega
      · contradiction

private theorem codeUnit_bound (parsed : codeUnit chars = some (unit, tail)) :
    unit < 0x10000 := by
  unfold codeUnit at parsed
  split at parsed
  · rename_i a b c d rest
    cases ha : generalHex a <;> cases hb : generalHex b <;>
      cases hc : generalHex c <;> cases hd : generalHex d <;>
      simp [ha, hb, hc, hd] at parsed
    obtain ⟨rfl, _⟩ := parsed
    have := hex_bound ha
    have := hex_bound hb
    have := hex_bound hc
    have := hex_bound hd
    omega
  · contradiction

private theorem codeUnit_length (parsed : codeUnit chars = some (unit, tail)) :
    tail.length + 4 = chars.length := by
  unfold codeUnit at parsed
  split at parsed
  · rename_i a b c d rest
    cases ha : generalHex a <;> cases hb : generalHex b <;>
      cases hc : generalHex c <;> cases hd : generalHex d <;>
      simp [ha, hb, hc, hd] at parsed
    obtain ⟨_, rfl⟩ := parsed
    simp
  · contradiction

private theorem quoted_general_refines
    (fuelEnough : input.length ≤ rfcFuel)
    (parsed : quoted false fuel input = some (value, rest)) :
    ∃ atoms, rfcQuoted rfcFuel input = some (atoms, rest) ∧
      Rfc.decodeAtoms atoms = some value := by
  induction fuel generalizing input rfcFuel value rest with
  | zero => contradiction
  | succ fuel ih =>
    cases rfcFuel with
    | zero =>
      have : input = [] := List.length_eq_zero_iff.mp (by omega)
      subst input
      contradiction
    | succ rfcFuel =>
      unfold quoted at parsed
      split at parsed <;> (try contradiction) <;>
        simp_all only [Nat.succ_eq_add_one, Nat.add_right_cancel_iff]
      · cases parsed
        exact ⟨[], rfl, rfl⟩
      · rename_i nextFuel chars _
        subst nextFuel
        simp only [Bool.false_eq_true, ↓reduceIte] at parsed
        unfold unicodeEscape at parsed
        cases first : codeUnit chars with
        | none => simp [first] at parsed
        | some pair =>
          obtain ⟨unit, tail⟩ := pair
          have firstLen := codeUnit_length first
          have unitBound := codeUnit_bound first
          by_cases basic : unit < 0xd800 ∨ unit ≥ 0xe000
          · try simp [first, basic] at parsed
            cases decoded : quoted false fuel tail with
            | none => simp [decoded] at parsed
            | some result =>
              obtain ⟨suffix, remainder⟩ := result
              obtain ⟨atoms, wire, interpreted⟩ :=
                ih (rfcFuel := rfcFuel) (by simp only [List.length_cons] at fuelEnough; omega) decoded
              simp [decoded] at parsed
              obtain ⟨rfl, rfl⟩ := parsed
              have rfcBasic : (decide (unit < 0xd800) ||
                  (decide (0xe000 ≤ unit) && decide (unit < 0x10000))) = true := by
                simpa [unitBound] using basic
              refine ⟨.codeUnit unit :: atoms, by simp [rfcQuoted, first, wire], ?_⟩
              unfold Rfc.decodeAtoms
              simp [rfcBasic, interpreted]
          · try simp [first, basic] at parsed
            split at parsed
            · contradiction
            · rename_i high
              split at parsed
              · rename_i second
                cases low : codeUnit second with
                | none => simp [low] at parsed
                | some pair =>
                  obtain ⟨lowUnit, suffixInput⟩ := pair
                  have lowLen := codeUnit_length low
                  simp only [low, Option.bind_some] at parsed
                  split at parsed
                  · contradiction
                  · rename_i lowRange
                    cases rfcFuel with
                    | zero =>
                      simp only [List.length_cons] at fuelEnough firstLen
                      omega
                    | succ rfcFuel =>
                      cases decoded : quoted false fuel suffixInput with
                      | none => simp [decoded] at parsed
                      | some result =>
                        obtain ⟨suffix, remainder⟩ := result
                        obtain ⟨atoms, wire, interpreted⟩ :=
                          ih (rfcFuel := rfcFuel)
                            (by simp only [List.length_cons] at fuelEnough firstLen; omega) decoded
                        simp [decoded] at parsed
                        obtain ⟨rfl, rfl⟩ := parsed
                        have rfcBasic : (decide (unit < 0xd800) ||
                            (decide (0xe000 ≤ unit) && decide (unit < 0x10000))) = false := by
                          simpa [unitBound] using basic
                        have rfcHigh : unit < 0xdc00 := by omega
                        have rfcLow : (decide (0xdc00 ≤ lowUnit) &&
                            decide (lowUnit < 0xe000)) = true := by
                          simp at lowRange ⊢
                          omega
                        exact ⟨.codeUnit unit :: .codeUnit lowUnit :: atoms,
                          by simp [rfcQuoted, first, low, wire],
                          by simp [Rfc.decodeAtoms, rfcBasic, rfcHigh, rfcLow, interpreted]⟩
              · contradiction
      · rename_i nextFuel escape tail notUnicode _
        subst nextFuel
        have parsedEscape : ((if escape = '/' then some '/' else shortEscape escape) >>= fun scalar =>
          quoted false fuel tail >>= fun pair => some (scalar :: pair.1, pair.2)) =
            some (value, rest) := by
          by_cases slash : escape = '/' <;> simpa [slash] using parsed
        cases scalar : (if escape = '/' then some '/' else shortEscape escape) with
        | none => simp [scalar] at parsedEscape
        | some scalarValue =>
          cases decoded : quoted false fuel tail with
          | none => simp [scalar, decoded] at parsedEscape
          | some result =>
            obtain ⟨suffix, remainder⟩ := result
            obtain ⟨atoms, wire, interpreted⟩ :=
              ih (rfcFuel := rfcFuel) (by simp at fuelEnough; omega) decoded
            simp [scalar, decoded] at parsedEscape
            obtain ⟨rfl, rfl⟩ := parsedEscape
            refine ⟨.scalar scalarValue :: atoms, ?_, by simp [Rfc.decodeAtoms, interpreted]⟩
            by_cases slash : escape = '/' <;> simp_all [rfcQuoted] <;> assumption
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
          cases decoded : quoted false fuel tail with
          | none => simp [decoded] at parsed
          | some result =>
            obtain ⟨suffix, remainder⟩ := result
            obtain ⟨atoms, wire, interpreted⟩ :=
              ih (rfcFuel := rfcFuel) (by simp at fuelEnough; omega) decoded
            simp [decoded] at parsed
            obtain ⟨rfl, rfl⟩ := parsed
            refine ⟨.scalar scalar :: atoms, ?_, by simp [Rfc.decodeAtoms, interpreted]⟩
            simp [rfcQuoted, notControl, wire]

theorem generalTokens_refines_rfc (parsed : generalTokens chars = some tokens) :
    ∃ rfc, rfcTokens chars = some rfc ∧ RfcTokens rfc tokens := by
  unfold generalTokens rfcTokens at *
  apply lexWithFuel_refines _ parsed
  intro input token rest read
  exact readToken_refines (fun _ _ _ => quoted_general_refines (Nat.le_refl _))
    (fun _ _ => generalNumber_refines_rfc) read

end JsonProtoSpec
