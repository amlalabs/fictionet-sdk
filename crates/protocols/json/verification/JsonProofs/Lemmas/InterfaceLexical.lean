module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProtoSpec.Lexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

/-- The exact magnitude lies between the least positive subnormal and the
greatest finite binary64 value. The decimal's precision is not rounded. -/
def Decimal.interoperable : Decimal → Bool
  | .zero => true
  | .nonzero _ coefficient scale =>
      let numerator := coefficient * 10 ^ scale.toNat
      let denominator := 10 ^ (-scale).toNat
      denominator ≤ numerator * 2 ^ 1074 &&
        numerator ≤ denominator * ((2 ^ 53 - 1) * 2 ^ 971)

private def exponent : List Char → Option Int
  | [] => some 0
  | 'e' :: chars =>
      let (negative, digits) := sign chars
      match digits with
      | [] | '0' :: _ => none
      | _ =>
          if digits.all decimalDigit then
            let magnitude : Int := digitsValue digits
            some (if negative then -magnitude else magnitude)
          else none
  | _ => none

/-- A complete number lexeme in canonical scientific notation. -/
def canonicalNumber (chars : List Char) : Option Decimal := do
  if chars = ['0'] then return .zero
  let (negative, chars) := sign chars
  let first :: tail := chars | none
  if !decimalDigit first || first = '0' then failure
  let (digits, suffix) ← fraction tail
  if digits.getLast? = some '0' then failure
  let scientificExponent ← exponent suffix
  if scientificExponent < -324 || scientificExponent > 308 then failure
  let number := Decimal.nonzero negative (digitsValue (first :: digits))
    (scientificExponent - digits.length)
  if number.interoperable then some number else none

/-- The interface applies its magnitude policy after RFC number recognition. -/
def generalNumber (chars : List Char) : Option Decimal := do
  let (number, adjustedExponent) ← numberParts chars
  if adjustedExponent < -324 || adjustedExponent > 308 then failure
  if number.interoperable then some number else none

theorem generalNumber_refines_rfc (parsed : generalNumber chars = some number) :
    rfcNumber chars = some number := by
  unfold generalNumber rfcNumber at *
  cases parts : numberParts chars with
  | none => simp [parts] at parsed
  | some part =>
    rcases part with ⟨value, adjustedExponent⟩
    rw [parts] at parsed
    change (if (decide (adjustedExponent < -324) || decide (adjustedExponent > 308))
      then none else if value.interoperable then some value else none) = some number at parsed
    split at parsed
    · contradiction
    · split at parsed
      · exact parsed
      · contradiction

private def unicodeEscape (chars : List Char) : Option (Char × List Char) := do
  let (first, tail) ← codeUnit chars
  if first < 0xd800 || first ≥ 0xe000 then return (Char.ofNat first, tail)
  if first ≥ 0xdc00 then failure
  let '\\' :: 'u' :: second := tail | none
  let (second, rest) ← codeUnit second
  if second < 0xdc00 || second ≥ 0xe000 then failure
  return (Char.ofNat (0x10000 + (first - 0xd800) * 1024 + (second - 0xdc00)), rest)

private def canonicalUnicodeEscape : List Char → Option (Char × List Char)
  | '0' :: '0' :: hi :: lo :: tail => do
      let hi ← lowerHex hi
      let lo ← lowerHex lo
      let scalar := 16 * hi + lo
      if scalar ≥ 32 || [8, 9, 10, 12, 13].contains scalar then failure
      return (Char.ofNat scalar, tail)
  | _ => none

/-- Decode a string after the opening quote. Fuel bounds consumption by the
length of the source character sequence. -/
private def quoted (canonical : Bool) : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: tail => some ([], tail)
  | fuel + 1, '\\' :: 'u' :: chars => do
      let (scalar, tail) ←
        if canonical then canonicalUnicodeEscape chars else unicodeEscape chars
      let (suffix, rest) ← quoted canonical fuel tail
      return (scalar :: suffix, rest)
  | fuel + 1, '\\' :: escape :: tail => do
      let scalar ← if !canonical && escape = '/' then some '/' else shortEscape escape
      let (suffix, rest) ← quoted canonical fuel tail
      return (scalar :: suffix, rest)
  | _, ['\\'] => none
  | fuel + 1, scalar :: tail => do
      if scalar.toNat < 32 then failure
      let (suffix, rest) ← quoted canonical fuel tail
      return (scalar :: suffix, rest)

private def canonicalToken :=
  readToken (fun chars => quoted true chars.length chars) canonicalNumber

private def generalToken :=
  readToken (fun chars => quoted false chars.length chars) generalNumber

def canonicalTokens (chars : List Char) : Option (List Token) :=
  lexWithFuel id canonicalToken chars.length chars

def generalTokens (chars : List Char) : Option (List Token) :=
  lexWithFuel (·.dropWhile whitespace) generalToken chars.length chars

end JsonProtoSpec
