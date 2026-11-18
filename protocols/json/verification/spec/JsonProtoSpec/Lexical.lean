module

public import JsonProtoSpec.Grammar

public section

namespace JsonProtoSpec

private def decimalDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def digitValue (c : Char) : Nat :=
  c.toNat - '0'.toNat

private def digitsValue (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + digitValue c) 0

/-- The exact magnitude lies between the least positive subnormal and the
greatest finite binary64 value. The decimal's precision is not rounded. -/
def Decimal.interoperable : Decimal → Bool
  | .zero => true
  | .nonzero _ coefficient scale =>
      let numerator := coefficient * 10 ^ scale.toNat
      let denominator := 10 ^ (-scale).toNat
      denominator ≤ numerator * 2 ^ 1074 &&
        numerator ≤ denominator * ((2 ^ 53 - 1) * 2 ^ 971)

private def sign : List Char → Bool × List Char
  | '-' :: tail => (true, tail)
  | chars => (false, chars)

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

private def fraction : List Char → Option (List Char × List Char)
  | '.' :: chars =>
      let digits := chars.takeWhile decimalDigit
      if digits.isEmpty then none else some (digits, chars.drop digits.length)
  | chars => some ([], chars)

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

private def generalExponent : List Char → Option Int
  | [] => some 0
  | marker :: chars => do
      if marker ≠ 'e' && marker ≠ 'E' then failure
      let (negative, digits) := match chars with
        | '+' :: tail => (false, tail)
        | _ => sign chars
      if digits.isEmpty || !(digits.all decimalDigit) then failure
      let magnitude : Int := digitsValue digits
      return if negative then -magnitude else magnitude

/-- RFC 8259 number syntax, with exact decimal normalization and the same
magnitude policy as the canonical format. -/
def generalNumber (chars : List Char) : Option Decimal := do
  let (negative, chars) := sign chars
  let integer := chars.takeWhile decimalDigit
  if integer.isEmpty || (integer.head? = some '0' && integer.length > 1) then failure
  let (digits, suffix) ← fraction (chars.drop integer.length)
  let exponent ← generalExponent suffix
  let significant := (integer ++ digits).dropWhile (· == '0')
  if significant.isEmpty then return .zero
  let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
  let scale := exponent - digits.length + (significant.length - coefficient.length : Nat)
  let scientificExponent := scale + (coefficient.length - 1 : Nat)
  if scientificExponent < -324 || scientificExponent > 308 then failure
  let number := Decimal.nonzero negative (digitsValue coefficient) scale
  if number.interoperable then some number else none

private def lowerHex (c : Char) : Option Nat :=
  if decimalDigit c then some (digitValue c)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def generalHex (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else lowerHex c

private def codeUnit : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: tail => do
      let a ← generalHex a
      let b ← generalHex b
      let c ← generalHex c
      let d ← generalHex d
      return (a * 4096 + b * 256 + c * 16 + d, tail)
  | _ => none

private def unicodeEscape (chars : List Char) : Option (Char × List Char) := do
  let (first, tail) ← codeUnit chars
  if first < 0xd800 || first ≥ 0xe000 then return (Char.ofNat first, tail)
  if first ≥ 0xdc00 then failure
  let '\\' :: 'u' :: second := tail | none
  let (second, rest) ← codeUnit second
  if second < 0xdc00 || second ≥ 0xe000 then failure
  return (Char.ofNat (0x10000 + (first - 0xd800) * 1024 + (second - 0xdc00)), rest)

private def shortEscape (c : Char) : Option Char :=
  match c with
  | '"' => some '"'
  | '\\' => some '\\'
  | 'b' => some (Char.ofNat 8)
  | 't' => some (Char.ofNat 9)
  | 'n' => some (Char.ofNat 10)
  | 'f' => some (Char.ofNat 12)
  | 'r' => some (Char.ofNat 13)
  | _ => none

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

private def numberChar (c : Char) : Bool :=
  decimalDigit c || c = '-' || c = '.' || c = 'e' || c = '+' || c = 'E'

/-- Recognize one token at the start of a sequence of Unicode scalar values. -/
private def readToken (canonical : Bool) : List Char → Option (Token × List Char)
  | [] => none
  | 'n' :: 'u' :: 'l' :: 'l' :: tail => some (.null, tail)
  | 't' :: 'r' :: 'u' :: 'e' :: tail => some (.boolean true, tail)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: tail => some (.boolean false, tail)
  | '[' :: tail => some (.leftBracket, tail)
  | ']' :: tail => some (.rightBracket, tail)
  | '{' :: tail => some (.leftBrace, tail)
  | '}' :: tail => some (.rightBrace, tail)
  | ',' :: tail => some (.comma, tail)
  | ':' :: tail => some (.colon, tail)
  | '"' :: tail => do
      let (value, rest) ← quoted canonical tail.length tail
      return (.string value, rest)
  | chars => do
      let lexeme := chars.takeWhile numberChar
      let value ← if canonical then canonicalNumber lexeme else generalNumber lexeme
      return (.number value, chars.drop lexeme.length)

def canonicalToken := readToken true

private def whitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\r' || c = '\n'

private def lexWithFuel (canonical : Bool) : Nat → List Char → Option (List Token)
  | 0, chars =>
      let chars := if canonical then chars else chars.dropWhile whitespace
      if chars.isEmpty then some [] else none
  | fuel + 1, input =>
      let chars := if canonical then input else input.dropWhile whitespace
      if chars.isEmpty then some [] else do
        let (token, rest) ← readToken canonical chars
        let suffix ← lexWithFuel canonical fuel rest
        return token :: suffix

def canonicalTokens (chars : List Char) : Option (List Token) :=
  lexWithFuel true chars.length chars

def generalTokens (chars : List Char) : Option (List Token) :=
  lexWithFuel false chars.length chars

end JsonProtoSpec
