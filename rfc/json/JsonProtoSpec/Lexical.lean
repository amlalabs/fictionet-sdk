module

public import JsonProtoSpec.Grammar

public section

namespace JsonProtoSpec

/- RFC text (verbatim):
RFC 5234 B.1:
           DIGIT          =  %x30-39
-/
private def decimalDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/- States no RFC rule: the value of one decimal digit. -/
private def digitValue (c : Char) : Nat :=
  c.toNat - '0'.toNat

/- States no RFC rule: the value of a run of decimal digits. -/
private def digitsValue (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10 * n + digitValue c) 0

/- RFC text (verbatim):
RFC 8259 6:
        number = [ minus ] int [ frac ] [ exp ]

RFC 8259 6:
        minus = %x2D               ; -
-/
private def sign : List Char → Bool × List Char
  | '-' :: tail => (true, tail)
  | chars => (false, chars)

/- RFC text (verbatim):
RFC 8259 6:
     A fraction part is a decimal point followed by one or more digits.

RFC 8259 6:
        frac = decimal-point 1*DIGIT
-/
private def fraction : List Char → Option (List Char × List Char)
  | '.' :: chars =>
      let digits := chars.takeWhile decimalDigit
      if digits.isEmpty then none else some (digits, chars.drop digits.length)
  | chars => some ([], chars)

/- RFC text (verbatim):
RFC 8259 6:
     An exponent part begins with the letter E in uppercase or lowercase,
     which may be followed by a plus or minus sign.  The E and optional
     sign are followed by one or more digits.

RFC 8259 6:
        e = %x65 / %x45            ; e E

        exp = e [ minus / plus ] 1*DIGIT
-/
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

/- RFC text (verbatim):
RFC 8259 6:
     The representation of numbers is similar to that used in most
     programming languages.  A number is represented in base 10 using
     decimal digits.  It contains an integer component that may be
     prefixed with an optional minus sign, which may be followed by a
     fraction part and/or an exponent part.  Leading zeros are not
     allowed.

     A fraction part is a decimal point followed by one or more digits.

     An exponent part begins with the letter E in uppercase or lowercase,
     which may be followed by a plus or minus sign.  The E and optional
     sign are followed by one or more digits.

     Numeric values that cannot be represented in the grammar below (such
     as Infinity and NaN) are not permitted.

        number = [ minus ] int [ frac ] [ exp ]

        decimal-point = %x2E       ; .

        digit1-9 = %x31-39         ; 1-9

        e = %x65 / %x45            ; e E

        exp = e [ minus / plus ] 1*DIGIT

        frac = decimal-point 1*DIGIT

        int = zero / ( digit1-9 *DIGIT )

        minus = %x2D               ; -

        plus = %x2B                ; +

        zero = %x30                ; 0
-/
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

/- RFC text (verbatim):
RFC 8259 6:
  6.  Numbers

     The representation of numbers is similar to that used in most
     programming languages.  A number is represented in base 10 using
     decimal digits.  It contains an integer component that may be
     prefixed with an optional minus sign, which may be followed by a
     fraction part and/or an exponent part.  Leading zeros are not
     allowed.

     A fraction part is a decimal point followed by one or more digits.

     An exponent part begins with the letter E in uppercase or lowercase,
     which may be followed by a plus or minus sign.  The E and optional
     sign are followed by one or more digits.

     Numeric values that cannot be represented in the grammar below (such
     as Infinity and NaN) are not permitted.

        number = [ minus ] int [ frac ] [ exp ]

        decimal-point = %x2E       ; .

        digit1-9 = %x31-39         ; 1-9

        e = %x65 / %x45            ; e E

        exp = e [ minus / plus ] 1*DIGIT

        frac = decimal-point 1*DIGIT

        int = zero / ( digit1-9 *DIGIT )

        minus = %x2D               ; -

        plus = %x2B                ; +

        zero = %x30                ; 0

RFC 8259 9:
     An implementation may set limits on the size of texts that it
     accepts.  An implementation may set limits on the maximum depth of
     nesting.  An implementation may set limits on the range and precision
     of numbers.  An implementation may set limits on the length and
     character contents of strings.
-/
/-- RFC 8259 §6, with exact decimal semantics and no magnitude limit. -/
def rfcNumber (chars : List Char) : Option Decimal :=
  (numberParts chars).map Prod.fst

/- RFC text (verbatim):
RFC 8259 7:
     Any character may be escaped.  If the character is in the Basic
     Multilingual Plane (U+0000 through U+FFFF), then it may be
     represented as a six-character sequence: a reverse solidus, followed
     by the lowercase letter u, followed by four hexadecimal digits that
     encode the character's code point.  The hexadecimal letters A through
     F can be uppercase or lowercase.  So, for example, a string
     containing only a single reverse solidus character may be represented
     as "\u005C".
-/
private def lowerHex (c : Char) : Option Nat :=
  if decimalDigit c then some (digitValue c)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/- RFC text (verbatim):
RFC 8259 7:
     Any character may be escaped.  If the character is in the Basic
     Multilingual Plane (U+0000 through U+FFFF), then it may be
     represented as a six-character sequence: a reverse solidus, followed
     by the lowercase letter u, followed by four hexadecimal digits that
     encode the character's code point.  The hexadecimal letters A through
     F can be uppercase or lowercase.  So, for example, a string
     containing only a single reverse solidus character may be represented
     as "\u005C".

RFC 5234 B.1:
           HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
-/
private def generalHex (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else lowerHex c

/- RFC text (verbatim):
RFC 8259 7:
     Any character may be escaped.  If the character is in the Basic
     Multilingual Plane (U+0000 through U+FFFF), then it may be
     represented as a six-character sequence: a reverse solidus, followed
     by the lowercase letter u, followed by four hexadecimal digits that
     encode the character's code point.  The hexadecimal letters A through
     F can be uppercase or lowercase.  So, for example, a string
     containing only a single reverse solidus character may be represented
     as "\u005C".

RFC 8259 7:
                %x75 4HEXDIG )  ; uXXXX                U+XXXX
-/
private def codeUnit : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: tail => do
      let a ← generalHex a
      let b ← generalHex b
      let c ← generalHex c
      let d ← generalHex d
      return (a * 4096 + b * 256 + c * 16 + d, tail)
  | _ => none

/- RFC text (verbatim):
RFC 8259 7:
     Alternatively, there are two-character sequence escape
     representations of some popular characters.  So, for example, a
     string containing only a single reverse solidus character may be
     represented more compactly as "\\".

RFC 8259 7:
        char = unescaped /
            escape (
                %x22 /          ; "    quotation mark  U+0022
                %x5C /          ; \    reverse solidus U+005C
                %x2F /          ; /    solidus         U+002F
                %x62 /          ; b    backspace       U+0008
                %x66 /          ; f    form feed       U+000C
                %x6E /          ; n    line feed       U+000A
                %x72 /          ; r    carriage return U+000D
                %x74 /          ; t    tab             U+0009
                %x75 4HEXDIG )  ; uXXXX                U+XXXX

        escape = %x5C              ; \
-/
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

/- States no RFC rule: the characters that can continue a number lexeme; the number itself is checked by rfcNumber. -/
private def numberChar (c : Char) : Bool :=
  decimalDigit c || c = '-' || c = '.' || c = 'e' || c = '+' || c = 'E'

/- RFC text (verbatim):
RFC 8259 2:
     A JSON text is a sequence of tokens.  The set of tokens includes six
     structural characters, strings, numbers, and three literal names.

RFC 8259 3:
     The literal names MUST be lowercase.  No other literal names are
     allowed.

        value = false / null / true / object / array / number / string

        false = %x66.61.6c.73.65   ; false

        null  = %x6e.75.6c.6c      ; null

        true  = %x74.72.75.65      ; true
-/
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

/- RFC text (verbatim):
RFC 8259 2:
     Insignificant whitespace is allowed before or after any of the six
     structural characters.

        ws = *(
                %x20 /              ; Space
                %x09 /              ; Horizontal tab
                %x0A /              ; Line feed or New line
                %x0D )              ; Carriage return
-/
private def whitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\r' || c = '\n'

/- RFC text (verbatim):
RFC 8259 2:
        JSON-text = ws value ws

RFC 8259 2:
     Insignificant whitespace is allowed before or after any of the six
     structural characters.
-/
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

/- RFC text (verbatim):
RFC 8259 7:
     Any character may be escaped.  If the character is in the Basic
     Multilingual Plane (U+0000 through U+FFFF), then it may be
     represented as a six-character sequence: a reverse solidus, followed
     by the lowercase letter u, followed by four hexadecimal digits that
     encode the character's code point.  The hexadecimal letters A through
     F can be uppercase or lowercase.  So, for example, a string
     containing only a single reverse solidus character may be represented
     as "\u005C".

RFC 8259 8.2:
     However, the ABNF in this specification allows member names and
     string values to contain bit sequences that cannot encode Unicode
     characters; for example, "\uDEAD" (a single unpaired UTF-16
     surrogate).  Instances of this have been observed, for example, when
-/
/-- The §7 wire grammar admits a four-hex-digit escape for any UTF-16 code
unit. Keep that unit even when it does not occur in a surrogate pair. -/
inductive StringAtom where
  | scalar (value : Char)
  | codeUnit (value : Nat)
  deriving Repr, DecidableEq

/- States no RFC rule: a token with its string contents as written. -/
abbrev RfcToken := TokenOf (List StringAtom) Decimal
/- States no RFC rule: a value with its string contents as written. -/
abbrev RfcValue := ValueOf (List StringAtom) Decimal

/- RFC text (verbatim):
RFC 8259 7:
     The representation of strings is similar to conventions used in the C
     family of programming languages.  A string begins and ends with
     quotation marks.  All Unicode characters may be placed within the
     quotation marks, except for the characters that MUST be escaped:
     quotation mark, reverse solidus, and the control characters (U+0000
     through U+001F).

     Any character may be escaped.  If the character is in the Basic
     Multilingual Plane (U+0000 through U+FFFF), then it may be
     represented as a six-character sequence: a reverse solidus, followed
     by the lowercase letter u, followed by four hexadecimal digits that
     encode the character's code point.  The hexadecimal letters A through
     F can be uppercase or lowercase.  So, for example, a string
     containing only a single reverse solidus character may be represented
     as "\u005C".

     Alternatively, there are two-character sequence escape
     representations of some popular characters.  So, for example, a
     string containing only a single reverse solidus character may be
     represented more compactly as "\\".

     To escape an extended character that is not in the Basic Multilingual
     Plane, the character is represented as a 12-character sequence,
     encoding the UTF-16 surrogate pair.  So, for example, a string
     containing only the G clef character (U+1D11E) may be represented as
     "\uD834\uDD1E".

        string = quotation-mark *char quotation-mark

        char = unescaped /
            escape (
                %x22 /          ; "    quotation mark  U+0022
                %x5C /          ; \    reverse solidus U+005C
                %x2F /          ; /    solidus         U+002F
                %x62 /          ; b    backspace       U+0008
                %x66 /          ; f    form feed       U+000C
                %x6E /          ; n    line feed       U+000A
                %x72 /          ; r    carriage return U+000D
                %x74 /          ; t    tab             U+0009
                %x75 4HEXDIG )  ; uXXXX                U+XXXX

        escape = %x5C              ; \

        quotation-mark = %x22      ; "

        unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
-/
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

/- RFC text (verbatim):
RFC 8259 2:
  2.  JSON Grammar

     A JSON text is a sequence of tokens.  The set of tokens includes six
     structural characters, strings, numbers, and three literal names.

     A JSON text is a serialized value.  Note that certain previous
     specifications of JSON constrained a JSON text to be an object or an
     array.  Implementations that generate only objects or arrays where a
     JSON text is called for will be interoperable in the sense that all
     implementations will accept these as conforming JSON texts.

        JSON-text = ws value ws

     These are the six structural characters:

        begin-array     = ws %x5B ws  ; [ left square bracket

        begin-object    = ws %x7B ws  ; { left curly bracket

        end-array       = ws %x5D ws  ; ] right square bracket

        end-object      = ws %x7D ws  ; } right curly bracket

        name-separator  = ws %x3A ws  ; : colon

        value-separator = ws %x2C ws  ; , comma

     Insignificant whitespace is allowed before or after any of the six
     structural characters.

        ws = *(
                %x20 /              ; Space
                %x09 /              ; Horizontal tab
                %x0A /              ; Line feed or New line
                %x0D )              ; Carriage return

RFC 8259 3:
     The literal names MUST be lowercase.  No other literal names are
     allowed.

        value = false / null / true / object / array / number / string

        false = %x66.61.6c.73.65   ; false

        null  = %x6e.75.6c.6c      ; null

        true  = %x74.72.75.65      ; true

RFC 8259 7:
        string = quotation-mark *char quotation-mark

        char = unescaped /
            escape (
                %x22 /          ; "    quotation mark  U+0022
                %x5C /          ; \    reverse solidus U+005C
                %x2F /          ; /    solidus         U+002F
                %x62 /          ; b    backspace       U+0008
                %x66 /          ; f    form feed       U+000C
                %x6E /          ; n    line feed       U+000A
                %x72 /          ; r    carriage return U+000D
                %x74 /          ; t    tab             U+0009
                %x75 4HEXDIG )  ; uXXXX                U+XXXX

        escape = %x5C              ; \

        quotation-mark = %x22      ; "

        unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
-/
/-- The RFC 8259 §§2–7 lexical grammar, including permitted whitespace. -/
def rfcTokens (chars : List Char) : Option (List RfcToken) :=
  let token := readToken (fun rest => rfcQuoted rest.length rest) rfcNumber
  lexWithFuel (·.dropWhile whitespace) token chars.length chars

end JsonProtoSpec
