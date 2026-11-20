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

private def sign : List Char → Bool × List Char
  | '-' :: tail => (true, tail)
  | chars => (false, chars)

private def fraction : List Char → Option (List Char × List Char)
  | '.' :: chars =>
      let digits := chars.takeWhile decimalDigit
      if digits.isEmpty then none else some (digits, chars.drop digits.length)
  | chars => some ([], chars)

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

private def numberParts (chars : List Char) : Option (Decimal × Int) := do
  let (negative, chars) := sign chars
  let integer := chars.takeWhile decimalDigit
  if integer.isEmpty || (integer.head? = some '0' && integer.length > 1) then failure
  let (digits, suffix) ← fraction (chars.drop integer.length)
  let exponent ← generalExponent suffix
  let significant := (integer ++ digits).dropWhile (· == '0')
  if significant.isEmpty then return (.zero, 0)
  let coefficient := (significant.reverse.dropWhile (· == '0')).reverse
  let scale := exponent - digits.length + (significant.length - coefficient.length : Nat)
  return (.nonzero negative (digitsValue coefficient) scale,
    scale + (coefficient.length - 1 : Nat))

/-- RFC 8259 §6, with exact decimal semantics and no magnitude limit. -/
def rfcNumber (chars : List Char) : Option Decimal :=
  (numberParts chars).map Prod.fst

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

private def numberChar (c : Char) : Bool :=
  decimalDigit c || c = '-' || c = '.' || c = 'e' || c = '+' || c = 'E'

/-- Recognize one token at the start of a sequence of Unicode scalar values. -/
private def readToken
    (readString : List Char → Option (Text × List Char))
    (readNumber : List Char → Option Number) : List Char → Option (TokenOf Text Number × List Char)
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
      let (value, rest) ← readString tail
      return (.string value, rest)
  | chars => do
      let lexeme := chars.takeWhile numberChar
      let value ← readNumber lexeme
      return (.number value, chars.drop lexeme.length)

private def whitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\r' || c = '\n'

private def lexWithFuel (trim : List Char → List Char)
    (read : List Char → Option (TokenOf Text Number × List Char)) :
    Nat → List Char → Option (List (TokenOf Text Number))
  | 0, chars =>
      let chars := trim chars
      if chars.isEmpty then some [] else none
  | fuel + 1, input =>
      let chars := trim input
      if chars.isEmpty then some [] else do
        let (token, rest) ← read chars
        let suffix ← lexWithFuel trim read fuel rest
        return token :: suffix

/-- The §7 wire grammar admits a four-hex-digit escape for any UTF-16 code
unit. Keep that unit even when it does not occur in a surrogate pair. -/
inductive StringAtom where
  | scalar (value : Char)
  | codeUnit (value : Nat)
  deriving Repr, DecidableEq

abbrev RfcToken := TokenOf (List StringAtom) Decimal
abbrev RfcValue := ValueOf (List StringAtom) Decimal

private def rfcQuoted : Nat → List Char → Option (List StringAtom × List Char)
  | 0, _ | _ + 1, [] => none
  | _ + 1, '"' :: tail => some ([], tail)
  | fuel + 1, '\\' :: 'u' :: chars => do
      let (unit, tail) ← codeUnit chars
      let (suffix, rest) ← rfcQuoted fuel tail
      return (.codeUnit unit :: suffix, rest)
  | fuel + 1, '\\' :: escape :: tail => do
      let scalar ← if escape = '/' then some '/' else shortEscape escape
      let (suffix, rest) ← rfcQuoted fuel tail
      return (.scalar scalar :: suffix, rest)
  | _, ['\\'] => none
  | fuel + 1, scalar :: tail => do
      if scalar.toNat < 32 then failure
      let (suffix, rest) ← rfcQuoted fuel tail
      return (.scalar scalar :: suffix, rest)

/-- The RFC 8259 §§2–7 lexical grammar, including permitted whitespace. -/
def rfcTokens (chars : List Char) : Option (List RfcToken) :=
  let token := readToken (fun rest => rfcQuoted rest.length rest) rfcNumber
  lexWithFuel (·.dropWhile whitespace) token chars.length chars

end JsonProtoSpec
