module

public import StructuredFields

@[expose] public section

namespace SignatureBase

/- RFC text (verbatim):
RFC 9421 2.2.8:
     1.  Parse the nameString or valueString of the named query parameter
         defined by Section 5.1 ("application/x-www-form-urlencoded
         parsing") of [HTMLURL]; this is the value after percent-encoded
         octets are decoded.

WHATWG URL Standard 5.1 (current text; RFC 9421 cites the January 2024 edition):
     Otherwise, let name have the value of bytes
     and let value be the empty byte sequence.

     *

     Replace any 0x2B (+) in name and value with 0x20 (SP).

     *

     Let nameString and valueString be the result of running UTF-8
     decode without BOM on the percent-decoding of
     name and value, respectively.

WHATWG URL Standard 1.3 percent-decode:
     To percent-decode a
     byte sequence input, run these steps:

     Using anything but UTF-8 decode without BOM when input contains
     bytes that are not ASCII bytes might be insecure and is not
     recommended.

     *

     Let output be an empty byte sequence.

     *

     For each byte byte in input:

     *

     If byte is not 0x25 (%), then append byte to output.

     *

     Otherwise, if byte is 0x25 (%) and the next two bytes after
     byte in input are not in the ranges 0x30 (0) to 0x39 (9),
     0x41 (A) to 0x46 (F), and 0x61 (a) to 0x66 (f), all inclusive, append
     byte to
     output.

     *

     Otherwise:

     *

     Let bytePoint be the two bytes after byte in input,
     decoded, and then interpreted as a hexadecimal number.

     *

     Append a byte whose value is bytePoint to
     output.

     *

     Skip the next two bytes in input.

     *

     Return output.
-/
/-- The form parser treats a literal plus as space before percent-decoding.
    An invalid or incomplete percent escape leaves the percent octet literal. -/
def decodeFormOctets : List UInt8 → List UInt8
  | [] => []
  | 43 :: rest => 32 :: decodeFormOctets rest
  | 37 :: high :: low :: rest =>
    match hex high, hex low with
    | some a, some b => UInt8.ofNat (16 * a + b) :: decodeFormOctets rest
    | _, _ => 37 :: decodeFormOctets (high :: low :: rest)
  | c :: rest => c :: decodeFormOctets rest
where
  hex (c : UInt8) : Option Nat :=
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 65 + 10)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 97 + 10)
    else none

/- RFC text (verbatim):
WHATWG URL Standard 5.1 (UTF-8 decode without BOM is defined by the WHATWG Encoding Standard, not on disk):
     Let nameString and valueString be the result of running UTF-8
     decode without BOM on the percent-decoding of
     name and value, respectively.

RFC 3629 4:
  4.  Syntax of UTF-8 Byte Sequences

     For the convenience of implementors using ABNF, a definition of UTF-8
     in ABNF syntax is given here.

     A UTF-8 string is a sequence of octets representing a sequence of UCS
     characters.  An octet sequence is valid UTF-8 only if it matches the
     following syntax, which is derived from the rules for encoding UTF-8
     and is expressed in the ABNF of [RFC2234].

     UTF8-octets = *( UTF8-char )
     UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
     UTF8-1      = %x00-7F
     UTF8-2      = %xC2-DF UTF8-tail

     UTF8-3      = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                   %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
     UTF8-4      = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                   %xF4 %x80-8F 2( UTF8-tail )
     UTF8-tail   = %x80-BF

     NOTE -- The authoritative definition of UTF-8 is in [UNICODE].  This
     grammar is believed to describe the same thing Unicode describes, but
     does not claim to be authoritative.  Implementors are urged to rely
     on the authoritative source, rather than on this ABNF.
-/
inductive Utf8State where
  | initial
  | continuation (remaining value lower upper : Nat)

/- RFC text (verbatim):
RFC 3629 4:
  4.  Syntax of UTF-8 Byte Sequences

     For the convenience of implementors using ABNF, a definition of UTF-8
     in ABNF syntax is given here.

     A UTF-8 string is a sequence of octets representing a sequence of UCS
     characters.  An octet sequence is valid UTF-8 only if it matches the
     following syntax, which is derived from the rules for encoding UTF-8
     and is expressed in the ABNF of [RFC2234].

     UTF8-octets = *( UTF8-char )
     UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
     UTF8-1      = %x00-7F
     UTF8-2      = %xC2-DF UTF8-tail

     UTF8-3      = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                   %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
     UTF8-4      = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                   %xF4 %x80-8F 2( UTF8-tail )
     UTF8-tail   = %x80-BF

     NOTE -- The authoritative definition of UTF-8 is in [UNICODE].  This
     grammar is believed to describe the same thing Unicode describes, but
     does not claim to be authoritative.  Implementors are urged to rely
     on the authoritative source, rather than on this ABNF.
-/
def utf8ContinuationBounds (first : Nat) : Nat × Nat :=
  match first with
  | 224 => (160, 191)
  | 237 => (128, 159)
  | 240 => (144, 191)
  | 244 => (128, 143)
  | _ => (128, 191)

/- RFC text (verbatim):
RFC 3629 4:
  4.  Syntax of UTF-8 Byte Sequences

     For the convenience of implementors using ABNF, a definition of UTF-8
     in ABNF syntax is given here.

     A UTF-8 string is a sequence of octets representing a sequence of UCS
     characters.  An octet sequence is valid UTF-8 only if it matches the
     following syntax, which is derived from the rules for encoding UTF-8
     and is expressed in the ABNF of [RFC2234].

     UTF8-octets = *( UTF8-char )
     UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
     UTF8-1      = %x00-7F
     UTF8-2      = %xC2-DF UTF8-tail

     UTF8-3      = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                   %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
     UTF8-4      = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                   %xF4 %x80-8F 2( UTF8-tail )
     UTF8-tail   = %x80-BF

     NOTE -- The authoritative definition of UTF-8 is in [UNICODE].  This
     grammar is believed to describe the same thing Unicode describes, but
     does not claim to be authoritative.  Implementors are urged to rely
     on the authoritative source, rather than on this ABNF.
-/
def utf8Lead (byte : Nat) : Option Char × Utf8State :=
  let (lower, upper) := utf8ContinuationBounds byte
  if byte < 128 then (some (Char.ofNat byte), .initial)
  else if 194 ≤ byte ∧ byte ≤ 223 then (none, .continuation 1 (byte - 192) lower upper)
  else if 224 ≤ byte ∧ byte ≤ 239 then
    (none, .continuation 2 (byte - 224) lower upper)
  else if 240 ≤ byte ∧ byte ≤ 244 then
    (none, .continuation 3 (byte - 240) lower upper)
  else (some '�', .initial)

/- RFC text (verbatim):
WHATWG URL Standard 5.1 (UTF-8 decode without BOM is defined by the WHATWG Encoding Standard, not on disk):
     Let nameString and valueString be the result of running UTF-8
     decode without BOM on the percent-decoding of
     name and value, respectively.

RFC 3629 4:
  4.  Syntax of UTF-8 Byte Sequences

     For the convenience of implementors using ABNF, a definition of UTF-8
     in ABNF syntax is given here.

     A UTF-8 string is a sequence of octets representing a sequence of UCS
     characters.  An octet sequence is valid UTF-8 only if it matches the
     following syntax, which is derived from the rules for encoding UTF-8
     and is expressed in the ABNF of [RFC2234].

     UTF8-octets = *( UTF8-char )
     UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
     UTF8-1      = %x00-7F
     UTF8-2      = %xC2-DF UTF8-tail

     UTF8-3      = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                   %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
     UTF8-4      = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                   %xF4 %x80-8F 2( UTF8-tail )
     UTF8-tail   = %x80-BF

     NOTE -- The authoritative definition of UTF-8 is in [UNICODE].  This
     grammar is believed to describe the same thing Unicode describes, but
     does not claim to be authoritative.  Implementors are urged to rely
     on the authoritative source, rather than on this ABNF.
-/
def decodeUtf8 : List UInt8 → Utf8State → List Char
  | [], .initial => []
  | [], .continuation _ _ _ _ => ['�']
  | byte :: rest, .initial =>
    let (char, next) := utf8Lead byte.toNat
    char.toList ++ decodeUtf8 rest next
  | byte :: rest, .continuation remaining value lower upper =>
    if lower ≤ byte.toNat ∧ byte.toNat ≤ upper then
      let value := value * 64 + (byte.toNat - 128)
      if remaining = 1 then Char.ofNat value :: decodeUtf8 rest .initial
      else decodeUtf8 rest (.continuation (remaining - 1) value 128 191)
    else
      let (char, next) := utf8Lead byte.toNat
      '�' :: (char.toList ++ decodeUtf8 rest next)

/- RFC text (verbatim):
RFC 9421 2.2.8:
     1.  Parse the nameString or valueString of the named query parameter
         defined by Section 5.1 ("application/x-www-form-urlencoded
         parsing") of [HTMLURL]; this is the value after percent-encoded
         octets are decoded.

WHATWG URL Standard 5.1:
     Replace any 0x2B (+) in name and value with 0x20 (SP).

     *

     Let nameString and valueString be the result of running UTF-8
     decode without BOM on the percent-decoding of
     name and value, respectively.
-/
/-- WHATWG UTF-8 decode without BOM, with U+FFFD replacement. A continuation
    failure restores the offending byte to the initial state. -/
def decodeFormText (wire : List UInt8) : List Char := decodeUtf8 (decodeFormOctets wire) .initial

/- States no RFC rule: proof helper: whether a UTF-8 unit decodes to a scalar or to a replacement. -/
inductive Utf8UnitStatus where
  | scalar | replacement

/- RFC text (verbatim):
RFC 3629 4:
  4.  Syntax of UTF-8 Byte Sequences

     For the convenience of implementors using ABNF, a definition of UTF-8
     in ABNF syntax is given here.

     A UTF-8 string is a sequence of octets representing a sequence of UCS
     characters.  An octet sequence is valid UTF-8 only if it matches the
     following syntax, which is derived from the rules for encoding UTF-8
     and is expressed in the ABNF of [RFC2234].

     UTF8-octets = *( UTF8-char )
     UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
     UTF8-1      = %x00-7F
     UTF8-2      = %xC2-DF UTF8-tail

     UTF8-3      = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                   %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
     UTF8-4      = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                   %xF4 %x80-8F 2( UTF8-tail )
     UTF8-tail   = %x80-BF

     NOTE -- The authoritative definition of UTF-8 is in [UNICODE].  This
     grammar is believed to describe the same thing Unicode describes, but
     does not claim to be authoritative.  Implementors are urged to rely
     on the authoritative source, rather than on this ABNF.
-/
def utf8Continuation (first position byte : Nat) : Bool :=
  let (lower, upper) := if position = 1 then utf8ContinuationBounds first else (128, 191)
  lower ≤ byte && byte ≤ upper

/- States no RFC rule: proof helper: the length of one UTF-8 unit or ill-formed subsequence. -/
/-- Extent of an initial scalar or of one ill-formed subsequence. An
    invalid continuation is left for the next unit. -/
def utf8TailExtent (first position : Nat) : Nat → List UInt8 → Nat × Utf8UnitStatus
  | 0, _ => (position, .scalar)
  | _ + 1, [] => (position, .replacement)
  | rem + 1, byte :: rest =>
    if utf8Continuation first position byte.toNat then
      utf8TailExtent first (position + 1) rem rest
    else (position, .replacement)

/- States no RFC rule: proof helper: the length of one UTF-8 unit or ill-formed subsequence. -/
def utf8UnitExtent (first : UInt8) (rest : List UInt8) : Nat × Utf8UnitStatus :=
  if first.toNat < 128 then (1, .scalar)
  else if 194 ≤ first.toNat ∧ first.toNat ≤ 223 then utf8TailExtent first.toNat 1 1 rest
  else if 224 ≤ first.toNat ∧ first.toNat ≤ 239 then utf8TailExtent first.toNat 1 2 rest
  else if 240 ≤ first.toNat ∧ first.toNat ≤ 244 then utf8TailExtent first.toNat 1 3 rest
  else (1, .replacement)

/- RFC text (verbatim):
WHATWG URL Standard 1.3:
     The application/x-www-form-urlencoded percent-encode set is a
     percent-encode set consisting of the component percent-encode set and
     U+0021 (!),
     U+0027 (') to U+0029 RIGHT PARENTHESIS, inclusive, and U+007E (~).

     The application/x-www-form-urlencoded percent-encode set contains
     all code points, except the ASCII alphanumeric, U+002A (*), U+002D
     (-), U+002E (.), and
     U+005F (_).
-/
def formUnescaped (byte : UInt8) : Bool :=
  let n := byte.toNat
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
    ([42, 45, 46, 95] : List Nat).contains n

/- RFC text (verbatim):
WHATWG URL Standard 1.3 percent-encode:
     To percent-encode a byte byte,
     return a string consisting of U+0025 (%), followed by two ASCII upper
     hex digits
     representing byte.
-/
def upperHexValue (n : Nat) : Nat := if n < 10 then 48 + n else 65 + (n - 10)

/- RFC text (verbatim):
WHATWG URL Standard 1.3 percent-encode:
     To percent-encode a byte byte,
     return a string consisting of U+0025 (%), followed by two ASCII upper
     hex digits
     representing byte.

WHATWG URL Standard 1.3:
     The application/x-www-form-urlencoded percent-encode set is a
     percent-encode set consisting of the component percent-encode set and
     U+0021 (!),
     U+0027 (') to U+0029 RIGHT PARENTHESIS, inclusive, and U+007E (~).

     The application/x-www-form-urlencoded percent-encode set contains
     all code points, except the ASCII alphanumeric, U+002A (*), U+002D
     (-), U+002E (.), and
     U+005F (_).
-/
def encodeFormByte (byte : UInt8) : List UInt8 :=
  if formUnescaped byte then [byte]
  else [37, UInt8.ofNat (upperHexValue (byte.toNat / 16)), UInt8.ofNat (upperHexValue (byte.toNat % 16))]

/- RFC text (verbatim):
RFC 9421 2.2.8:
     2.  Encode the nameString or valueString using the "percent-encode
         after encoding" process defined by Section 5.2 ("application/
         x-www-form-urlencoded serializing") of [HTMLURL]; this results in
         an ASCII string [ASCII].

RFC 9421 2.2.8:
     The encoding process allows query parameters that include newlines or
     other problematic characters in their values, or with alternative
     encodings such as using the plus (+) character to represent spaces.
     For the query parameters in this message:

     NOTE: '\' line wrapping per RFC 8792

     GET /parameters?var=this%20is%20a%20big%0Amultiline%20value&\
       bar=with+plus+whitespace&fa%C3%A7ade%22%3A%20=something HTTP/1.1
     Host: www.example.com
     Date: Tue, 20 Apr 2021 02:07:56 GMT

     The resulting values are encoded as follows:

     "@query-param";name="var": this%20is%20a%20big%0Amultiline%20value
     "@query-param";name="bar": with%20plus%20whitespace
     "@query-param";name="fa%C3%A7ade%22%3A%20": something

WHATWG URL Standard 1.3 percent-encode after encoding (current text; it now writes a space as "+" for this set, while RFC 9421's January 2024 reference and its examples above write "%20"):
     To percent-encode after encoding, given an encoding
     encoding, scalar value string input, and a
     percent-encode set percentEncodeSet:

     *

     Assert: encoding is UTF-8 or
     percentEncodeSet is special-query percent-encode set or
     application/x-www-form-urlencoded percent-encode set.

     *

     Let spaceAsPlus be true if percentEncodeSet is
     application/x-www-form-urlencoded percent-encode set; otherwise false.

     *

     Let encoder be the result of getting an encoder from encoding.

     *

     Let inputQueue be input converted to an I/O queue.

     *

     Let output be the empty string.

     *

     Let potentialError be 0.

     This needs to be a non-null value to initiate the subsequent while
     loop.

     *

     While potentialError is non-null:

     *

     Let encodeOutput be an empty I/O queue.

     *

     Set potentialError to the result of running encode or fail with
     inputQueue, encoder, and encodeOutput.

     *

     For each byte of encodeOutput converted to a byte sequence:

     *

     If spaceAsPlus is true and byte is 0x20 (SP), then append
     U+002B (+) to output and continue.

     *

     Let isomorph be a code point whose value
     is byte’s value.

     *

     Assert: percentEncodeSet includes all non-ASCII code points.

     *

     If isomorph is not in percentEncodeSet, then append
     isomorph to output.

     *

     Otherwise, percent-encode byte and append the result to
     output.

     *

     If potentialError is non-null, then append "%26%23", followed by the
     shortest sequence of ASCII digits representing potentialError in base
     ten, followed by "%3B", to output.

     This can happen when encoding is not UTF-8.

     *

     Return output.
-/
/-- RFC 9421 §2.2.8 applies the form percent-encode set to a UTF-8 name or
    value. The referenced 2024 operation defaults to percent-encoding spaces. -/
def encodeFormText (text : List Char) : String :=
  String.ofList (((String.ofList text).toUTF8.toList.flatMap encodeFormByte).map fun byte => Char.ofNat byte.toNat)

/- RFC text (verbatim):
RFC 9421 2.2.8:
     If the query portion of a request target URI uses HTML form
     parameters in the format defined in Section 5 ("application/
     x-www-form-urlencoded") of [HTMLURL], the @query-param derived
     component allows addressing of these individual query parameters.
     The query parameters MUST be parsed according to Section 5.1
     ("application/x-www-form-urlencoded parsing") of [HTMLURL], resulting
     in a list of (nameString, valueString) tuples.  The REQUIRED name
     parameter of each component identifier contains the encoded
     nameString of a single query parameter as a String value.  The
     component value of a single named parameter is the encoded
     valueString of that single query parameter.  Several different named
     query parameters MAY be included in the covered components.  Single
     named parameters MAY occur in any order in the covered components,
     regardless of the order they occur in the query string.

     The value of the name parameter and the component value of a single
     named parameter are calculated via the following process:

     1.  Parse the nameString or valueString of the named query parameter
         defined by Section 5.1 ("application/x-www-form-urlencoded
         parsing") of [HTMLURL]; this is the value after percent-encoded
         octets are decoded.

     2.  Encode the nameString or valueString using the "percent-encode
         after encoding" process defined by Section 5.2 ("application/
         x-www-form-urlencoded serializing") of [HTMLURL]; this results in
         an ASCII string [ASCII].

     3.  Output the ASCII string.

     Note that the component value does not include any leading question
     mark (?) characters, equals sign (=) characters, or separating
     ampersand (&) characters.  Named query parameters with an empty
     valueString have an empty string as the component value.  Note that
     due to inconsistencies in implementations, some query parameter
     parsing libraries drop such empty values.

     If a query parameter is named as a covered component but it does not
     occur in the query parameters, this MUST cause an error in the
     signature base generation.

WHATWG URL Standard 5.1:
     The
     application/x-www-form-urlencoded parser
     takes a byte sequence input, and then runs these steps:

     *

     Let sequences be the result of splitting input on
     0x26 (&).

     *

     Let output be an initially empty list of name-value tuples where
     both name and value hold a string.

     *

     For each byte sequence bytes in sequences:

     *

     If bytes is the empty byte sequence, then continue.

     *

     If bytes contains a 0x3D (=), then let
     name be the bytes from the start of bytes up to but
     excluding its first 0x3D (=), and let value be the
     bytes, if any, after the first 0x3D (=) up to the end of
     bytes. If 0x3D (=) is the first byte, then
     name will be the empty byte sequence. If it is the last, then
     value will be the empty byte sequence.

     *

     Otherwise, let name have the value of bytes
     and let value be the empty byte sequence.

     *

     Replace any 0x2B (+) in name and value with 0x20 (SP).

     *

     Let nameString and valueString be the result of running UTF-8
     decode without BOM on the percent-decoding of
     name and value, respectively.

     *

     Append (nameString, valueString) to
     output.

     *

     Return output.
-/
/-- Parse the raw query octets in wire order. Empty chunks are discarded,
    and the first equals sign separates a name from its possibly empty value. -/
def encodedFormPairs (query : List UInt8) : List (String × String) :=
  (formChunks [] query).filterMap fun chunk =>
    if chunk.isEmpty then none
    else
      let name := chunk.takeWhile (· != 61)
      let value := chunk.drop (name.length + 1)
      some (encodeFormText (decodeFormText name), encodeFormText (decodeFormText value))
where
  formChunks (pending : List UInt8) : List UInt8 → List (List UInt8)
    | [] => [pending.reverse]
    | 38 :: rest => pending.reverse :: formChunks [] rest
    | c :: rest => formChunks (c :: pending) rest

end SignatureBase
