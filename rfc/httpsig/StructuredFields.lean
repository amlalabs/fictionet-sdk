module

public import Std

@[expose] public section

/-! RFC 9651. See `../../RFC9651.md` for the requirements and implementation obligations.

The grammar operates on ASCII characters after the conversion required by §4.2.
Decimal values in the data model are expressed in thousandths. Ordered maps
are represented by association lists in first-insertion order. -/

namespace StructuredFields

/- RFC text (verbatim):
RFC 9651 3.3:
  3.3.  Items

     An Item can be an Integer (Section 3.3.1), a Decimal (Section 3.3.2),
     a String (Section 3.3.3), a Token (Section 3.3.4), a Byte Sequence
     (Section 3.3.5), a Boolean (Section 3.3.6), or a Date
     (Section 3.3.7).  It can have associated parameters (Section 3.1.2).

RFC 9651 3.3.1:
     Integers have a range of -999,999,999,999,999 to 999,999,999,999,999
     inclusive (i.e., up to fifteen digits, signed), for IEEE 754
     compatibility [IEEE754].

RFC 9651 3.3.2:
     Decimals are numbers with an integer and a fractional component.  The
     integer component has at most 12 digits; the fractional component has
     at most three digits.

RFC 9651 3.3.3:
     Strings are zero or more printable ASCII [RFC0020] characters (i.e.,
     the range %x20 to %x7E).  Note that this excludes tabs, newlines,
     carriage returns, etc.

RFC 9651 3.3.4:
     Tokens are short textual words that begin with an alphabetic
     character or "*", followed by zero to many token characters, which
     are the same as those allowed by the "token" ABNF rule defined in
     [HTTP] plus the ":" and "/" characters.

RFC 9651 3.3.5:
     Byte Sequences can be conveyed in Structured Fields.

     When serialized in a textual HTTP field, a Byte Sequence is delimited
     with colons and encoded using base64 ([RFC4648], Section 4).  For

RFC 9651 3.3.6:
     Boolean values can be conveyed in Structured Fields.

     When serialized in a textual HTTP field, a Boolean is indicated with
     a leading "?" character followed by a "1" for a true value or "0" for
     false.  For example:

RFC 9651 3.3.7:
     Dates have a data model that is similar to Integers, representing a
     (possibly negative) delta in seconds from 1970-01-01T00:00:00Z,
     excluding leap seconds.  Accordingly, their serialization in textual
     HTTP fields is similar to that of Integers, distinguished from them
     with a leading "@".

RFC 9651 3.3.8:
     Display Strings are similar to Strings, in that they consist of zero
     or more characters, but they allow Unicode scalar values (i.e., all
     Unicode code points except for surrogates), unlike Strings.
-/
inductive Bare where
  | integer (value : Int)
  | decimal (thousandths : Int)
  | string (value : List Char)
  | token (value : List Char)
  | bytes (value : List UInt8)
  | boolean (value : Bool)
  | date (seconds : Int)
  | display (value : String)
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Note that parameters are ordered, and parameter keys cannot contain
     uppercase letters.

RFC 9651 3.2:
     When serialized as a textual HTTP field, members are ordered as
     serialized and separated by a comma with optional whitespace.  Member
     keys cannot contain uppercase characters.  Keys and values are
     separated by "=" (without whitespace).  For example:
-/
abbrev Key := List Char
/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parameters are an ordered map of key-value pairs that are associated
     with an Item (Section 3.3) or Inner List (Section 3.1.1).  The keys
     are unique within the scope of the Parameters they occur within, and
     the values are bare items (i.e., they themselves cannot be
     parameterized; see Section 3.3).

     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

RFC 9651 3.2:
     Dictionaries are ordered maps of key-value pairs, where the keys are
     short textual strings and the values are Items (Section 3.3) or
     arrays of Items, both of which can be Parameterized (Section 3.1.2).
     There can be zero or more members, and their keys are unique in the
     scope of the Dictionary they occur within.

     Implementations MUST provide access to Dictionaries both by index and
     by key.  Specifications MAY use either means of accessing the
     members.
-/
abbrev OrderedMap (α : Type) := List (Key × α)
/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parameters are an ordered map of key-value pairs that are associated
     with an Item (Section 3.3) or Inner List (Section 3.1.1).  The keys
     are unique within the scope of the Parameters they occur within, and
     the values are bare items (i.e., they themselves cannot be
     parameterized; see Section 3.3).

     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

     Note that parameters are ordered, and parameter keys cannot contain
     uppercase letters.
-/
abbrev Parameters := OrderedMap Bare

/- RFC text (verbatim):
RFC 9651 3.3:
  3.3.  Items

     An Item can be an Integer (Section 3.3.1), a Decimal (Section 3.3.2),
     a String (Section 3.3.3), a Token (Section 3.3.4), a Byte Sequence
     (Section 3.3.5), a Boolean (Section 3.3.6), or a Date
     (Section 3.3.7).  It can have associated parameters (Section 3.1.2).
-/
structure Item where
  bare : Bare
  parameters : Parameters
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9651 3.1:
     Lists are arrays of zero or more members, each of which can be an
     Item (Section 3.3) or an Inner List (Section 3.1.1), both of which
     can be Parameterized (Section 3.1.2).

RFC 9651 3.1.1:
     An Inner List is an array of zero or more Items (Section 3.3).  Both
     the individual Items and the Inner List itself can be Parameterized
     (Section 3.1.2).
-/
inductive Member where
  | item (value : Item)
  | inner (values : List Item) (parameters : Parameters)
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9651 3:
     In summary:

     *  There are three top-level types that an HTTP field can be defined
        as: Lists, Dictionaries, and Items.

RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.
-/
inductive Kind where
  | item | list | dictionary
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9651 3:
     In summary:

     *  There are three top-level types that an HTTP field can be defined
        as: Lists, Dictionaries, and Items.

     *  Lists and Dictionaries are containers; their members can be Items
        or Inner Lists (which are themselves arrays of Items).

     *  Both Items and Inner Lists can be Parameterized with key/value
        pairs.
-/
inductive Field where
  | item (value : Item)
  | list (values : List Member)
  | dictionary (values : OrderedMap Member)
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

RFC 9651 3.2:
     Implementations MUST provide access to Dictionaries both by index and
     by key.  Specifications MAY use either means of accessing the
     members.
-/
def byIndex (entries : OrderedMap α) (i : Nat) : Option (Key × α) := entries[i]?

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

RFC 9651 3.2:
     Implementations MUST provide access to Dictionaries both by index and
     by key.  Specifications MAY use either means of accessing the
     members.
-/
def byKey : OrderedMap α → Key → Option α
  | [], _ => none
  | (name, value) :: more, key => if name = key then some value else byKey more key

/- RFC text (verbatim):
RFC 9651 3.2:
     Typically, a field specification will define the semantics of
     Dictionaries by specifying the allowed type(s) for individual members
     by their keys, as well as whether their presence is required or
     optional.  Recipients MUST ignore members whose keys are undefined or
     unknown, unless the field's specification specifically disallows
     them.
-/
/-- Projection for a Dictionary consumer whose field definition ignores unknown keys. -/
def knownMembers (known : Key → Bool) (entries : OrderedMap α) : OrderedMap α :=
  entries.filter (fun entry => known entry.1)

/- RFC text (verbatim):
RFC 9651 4.2.2:
         4.   If dictionary already contains a key this_key (comparing
              character for character), overwrite its value with member.

         5.   Otherwise, append key this_key with value member to
              dictionary.

RFC 9651 4.2.3.2:
         7.  If parameters already contains a key param_key (comparing
             character for character), overwrite its value with
             param_value.

         8.  Otherwise, append key param_key with value param_value to
             parameters.
-/
def put (key : Key) (value : α) : OrderedMap α → OrderedMap α
  | [] => [(key, value)]
  | entry :: more =>
    if entry.1 = key then (key, value) :: more else entry :: put key value more

/- RFC text (verbatim):
RFC 5234 B.1:
           DIGIT          =  %x30-39
-/
def digits (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/- RFC text (verbatim):
RFC 9651 Appendix C:
     lcalpha       = %x61-7A ; a-z
-/
def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
/- RFC text (verbatim):
RFC 5234 B.1:
           ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def alpha (c : Char) : Bool := lower c || ('A' ≤ c && c ≤ 'Z')
/- RFC text (verbatim):
RFC 9651 4.2.3.3:
     1.  If the first character of input_string is not lcalpha or "*",
         fail parsing.
-/
def keyStart (c : Char) : Bool := lower c || c == '*'
/- RFC text (verbatim):
RFC 9651 4.2.3.3:
         1.  If the first character of input_string is not one of lcalpha,
             DIGIT, "_", "-", ".", or "*", return output_string.
-/
def keyChar (c : Char) : Bool := keyStart c || digits c || ['_', '-', '.'].contains c
/- RFC text (verbatim):
RFC 9651 4.2.6:
     1.  If the first character of input_string is not ALPHA or "*", fail
         parsing.
-/
def tokenStart (c : Char) : Bool := alpha c || c == '*'
/- RFC text (verbatim):
RFC 9651 4.2.6:
         1.  If the first character of input_string is not in tchar, ":",
             or "/", return output_string.

RFC 9110 5.6.2:
       token          = 1*tchar

       tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                      / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                      / DIGIT / ALPHA
                      ; any VCHAR, except delimiters
-/
def tokenChar (c : Char) : Bool := alpha c || digits c || "!#$%&'*+-.^_`|~:/".toList.contains c
/- RFC text (verbatim):
RFC 9651 4.2.5:
         4.  Else, if char is in the range %x00-1f or %x7f-ff (i.e., it is
             not in VCHAR or SP), fail parsing.

RFC 9651 3.3.3:
     Strings are zero or more printable ASCII [RFC0020] characters (i.e.,
     the range %x20 to %x7E).  Note that this excludes tabs, newlines,
     carriage returns, etc.
-/
def visible (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126
/- RFC text (verbatim):
RFC 9651 4.2:
     2.  Discard any leading SP characters from input_string.
-/
def sp (c : Char) : Bool := c == ' '
/- RFC text (verbatim):
RFC 9110 5.6.3:
       OWS            = *( SP / HTAB )
                      ; optional whitespace
-/
def ows (c : Char) : Bool := sp c || c == '\t'

/- States no RFC rule: the type of a parse step that consumes a prefix of input_string. -/
abbrev Parser (α : Type) := List Char → Option (α × List Char)

/- States no RFC rule: splits off the longest prefix whose characters pass a test. -/
def takeWhile (test : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if test c then
      let (matched, suffix) := takeWhile test rest
      (c :: matched, suffix)
    else ([], c :: rest)

/- States no RFC rule: a first character from one class followed by characters from another; key and token state the classes. -/
def word (start rest : Char → Bool) : Parser (List Char)
  | c :: more => if start c then
      let (body, suffix) := takeWhile rest more
      some (c :: body, suffix)
    else none
  | [] => none

/- RFC text (verbatim):
RFC 9651 4.2.3.3:
  4.2.3.3.  Parsing a Key

     Given an ASCII string as input_string, return a key. input_string is
     modified to remove the parsed value.

     1.  If the first character of input_string is not lcalpha or "*",
         fail parsing.

     2.  Let output_string be an empty string.

     3.  While input_string is not empty:

         1.  If the first character of input_string is not one of lcalpha,
             DIGIT, "_", "-", ".", or "*", return output_string.

         2.  Let char be the result of consuming the first character of
             input_string.

         3.  Append char to output_string.

     4.  Return output_string.
-/
def key : Parser Key := word keyStart keyChar
/- RFC text (verbatim):
RFC 9651 4.2.6:
  4.2.6.  Parsing a Token

     Given an ASCII string as input_string, return a Token. input_string
     is modified to remove the parsed value.

     1.  If the first character of input_string is not ALPHA or "*", fail
         parsing.

     2.  Let output_string be an empty string.

     3.  While input_string is not empty:

         1.  If the first character of input_string is not in tchar, ":",
             or "/", return output_string.

         2.  Let char be the result of consuming the first character of
             input_string.

         3.  Append char to output_string.

     4.  Return output_string.
-/
def token : Parser (List Char) := word tokenStart tokenChar

/- States no RFC rule: the value of a run of decimal digits. -/
def numberValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/- RFC text (verbatim):
RFC 9651 4.2.4:
     10.  Let output_number be the product of output_number and sign.
-/
def signed (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(Int.ofNat magnitude) else Int.ofNat magnitude

/- RFC text (verbatim):
RFC 9651 3.3.1:
     Integers have a range of -999,999,999,999,999 to 999,999,999,999,999
     inclusive (i.e., up to fifteen digits, signed), for IEEE 754
     compatibility [IEEE754].
-/
def maxInteger : Nat := 999999999999999
/- RFC text (verbatim):
RFC 9651 3.3.2:
     Decimals are numbers with an integer and a fractional component.  The
     integer component has at most 12 digits; the fractional component has
     at most three digits.
-/
def maxDecimal : Nat := 999999999999999

/- RFC text (verbatim):
RFC 9651 4.2.4:
     1.   Let type be "integer".

     2.   Let sign be 1.

     3.   Let input_number be an empty string.

     4.   If the first character of input_string is "-", consume it and
          set sign to -1.
-/
def numberSign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | input => (false, input)

/- RFC text (verbatim):
RFC 9651 4.2.4:
     7.   While input_string is not empty:

          1.  Let char be the result of consuming the first character of
              input_string.

          2.  If char is a DIGIT, append it to input_number.

          3.  Else, if type is "integer" and char is ".":

              1.  If input_number contains more than 12 characters, fail
                  parsing.

              2.  Otherwise, append char to input_number and set type to
                  "decimal".

          4.  Otherwise, prepend char to input_string, and exit the loop.

          5.  If type is "integer" and input_number contains more than 15
              characters, fail parsing.

          6.  If type is "decimal" and input_number contains more than 16
              characters, fail parsing.

     8.   If type is "integer":

          1.  Let output_number be an Integer that is the result of
              parsing input_number as an integer.

     9.   Otherwise:

          1.  If the final character of input_number is ".", fail parsing.

          2.  If the number of characters after "." in input_number is
              greater than three, fail parsing.

          3.  Let output_number be a Decimal that is the result of parsing
              input_number as a decimal number.
-/
def numberTail (negative : Bool) (whole : List Char) : Parser Bare
  | '.' :: tail =>
    let (fraction, rest) := takeWhile digits tail
    let length := fraction.length
    let magnitude := 1000 * numberValue whole + 10 ^ (3 - length) * numberValue fraction
    if whole.length ≤ 12 && 1 ≤ length && length ≤ 3 && magnitude ≤ maxDecimal then
      some (.decimal (signed negative magnitude), rest)
    else none
  | suffix =>
    let magnitude := numberValue whole
    if whole.length ≤ 15 && magnitude ≤ maxInteger then
      some (.integer (signed negative magnitude), suffix)
    else none

/- RFC text (verbatim):
RFC 9651 4.2.4:
  4.2.4.  Parsing an Integer or Decimal

     Given an ASCII string as input_string, return an Integer or Decimal.
     input_string is modified to remove the parsed value.

     NOTE: This algorithm parses both Integers (Section 3.3.1) and
     Decimals (Section 3.3.2), and returns the corresponding structure.

     1.   Let type be "integer".

     2.   Let sign be 1.

     3.   Let input_number be an empty string.

     4.   If the first character of input_string is "-", consume it and
          set sign to -1.

     5.   If input_string is empty, there is an empty integer; fail
          parsing.

     6.   If the first character of input_string is not a DIGIT, fail
          parsing.

     7.   While input_string is not empty:

          1.  Let char be the result of consuming the first character of
              input_string.

          2.  If char is a DIGIT, append it to input_number.

          3.  Else, if type is "integer" and char is ".":

              1.  If input_number contains more than 12 characters, fail
                  parsing.

              2.  Otherwise, append char to input_number and set type to
                  "decimal".

          4.  Otherwise, prepend char to input_string, and exit the loop.

          5.  If type is "integer" and input_number contains more than 15
              characters, fail parsing.

          6.  If type is "decimal" and input_number contains more than 16
              characters, fail parsing.

     8.   If type is "integer":

          1.  Let output_number be an Integer that is the result of
              parsing input_number as an integer.

     9.   Otherwise:

          1.  If the final character of input_number is ".", fail parsing.

          2.  If the number of characters after "." in input_number is
              greater than three, fail parsing.

          3.  Let output_number be a Decimal that is the result of parsing
              input_number as a decimal number.

     10.  Let output_number be the product of output_number and sign.

     11.  Return output_number.
-/
def number : Parser Bare := fun input =>
  let (negative, core) := numberSign input
  let (whole, suffix) := takeWhile digits core
  if whole.isEmpty then none else numberTail negative whole suffix

/- RFC text (verbatim):
RFC 9651 4.2.5:
  4.2.5.  Parsing a String

     Given an ASCII string as input_string, return an unquoted String.
     input_string is modified to remove the parsed value.

     1.  Let output_string be an empty string.

     2.  If the first character of input_string is not DQUOTE, fail
         parsing.

     3.  Discard the first character of input_string.

     4.  While input_string is not empty:

         1.  Let char be the result of consuming the first character of
             input_string.

         2.  If char is a backslash ("\"):

             1.  If input_string is now empty, fail parsing.

             2.  Let next_char be the result of consuming the first
                 character of input_string.

             3.  If next_char is not DQUOTE or "\", fail parsing.

             4.  Append next_char to output_string.

         3.  Else, if char is DQUOTE, return output_string.

         4.  Else, if char is in the range %x00-1f or %x7f-ff (i.e., it is
             not in VCHAR or SP), fail parsing.

         5.  Else, append char to output_string.

     5.  Reached the end of input_string without finding a closing DQUOTE;
         fail parsing.
-/
def parseString : Parser (List Char)
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest => do
    if c != '"' && c != '\\' then none else
      let (body, suffix) ← parseString rest
      some (c :: body, suffix)
  | '\\' :: [] => none
  | c :: rest => do
    if !visible c then none else
      let (body, suffix) ← parseString rest
      some (c :: body, suffix)
  | [] => none

/- RFC text (verbatim):
RFC 9651 4.2.10:
             2.  If octet_hex contains characters outside the range
                 %x30-39 or %x61-66 (i.e., it is not in 0-9 or lowercase
                 a-f), fail parsing.

             3.  Let octet be the result of hex decoding octet_hex
                 (Section 8 of [RFC4648]).
-/
def hex (c : Char) : Option Nat :=
  if digits c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

/- RFC text (verbatim):
RFC 9651 4.2.10:
  4.2.10.  Parsing a Display String

     Given an ASCII string as input_string, return a sequence of Unicode
     code points. input_string is modified to remove the parsed value.

     1.  If the first two characters of input_string are not "%" followed
         by DQUOTE, fail parsing.

     2.  Discard the first two characters of input_string.

     3.  Let byte_array be an empty byte array.

     4.  While input_string is not empty:

         1.  Let char be the result of consuming the first character of
             input_string.

         2.  If char is in the range %x00-1f or %x7f-ff (i.e., it is not
             in VCHAR or SP), fail parsing.

         3.  If char is "%":

             1.  Let octet_hex be the result of consuming two characters
                 from input_string.  If there are not two characters, fail
                 parsing.

             2.  If octet_hex contains characters outside the range
                 %x30-39 or %x61-66 (i.e., it is not in 0-9 or lowercase
                 a-f), fail parsing.

             3.  Let octet be the result of hex decoding octet_hex
                 (Section 8 of [RFC4648]).

             4.  Append octet to byte_array.

         4.  If char is DQUOTE:

             1.  Let unicode_sequence be the result of decoding byte_array
                 as a UTF-8 string (Section 3 of [UTF8]).  Fail parsing if
                 decoding fails.

             2.  Return unicode_sequence.

         5.  Otherwise, if char is not "%" or DQUOTE:

             1.  Let byte be the result of applying ASCII encoding to
                 char.

             2.  Append byte to byte_array.

     5.  Reached the end of input_string without finding a closing DQUOTE;
         fail parsing.
-/
def parseDisplay : Parser (List UInt8)
  | '"' :: rest => some ([], rest)
  | '%' :: a :: b :: rest => do
    let x ← hex a
    let y ← hex b
    let (body, suffix) ← parseDisplay rest
    some (UInt8.ofNat (16 * x + y) :: body, suffix)
  | '%' :: _ => none
  | c :: rest => do
    if !visible c then none else
      let (body, suffix) ← parseDisplay rest
      some (UInt8.ofNat c.toNat :: body, suffix)
  | [] => none

/- RFC text (verbatim):
RFC 9651 4.2.7:
     6.  If b64_content contains a character not included in ALPHA, DIGIT,
         "+", "/", and "=", fail parsing.

     7.  Let binary_content be the result of base64-decoding [RFC4648]
         b64_content, synthesizing padding if necessary (note the
         requirements about recipient behavior below).  If base64 decoding
         fails, parsing fails.

RFC 4648 4:
     Each 6-bit group is used as an index into an array of 64 printable
     characters.  The character referenced by the index is placed in the
     output string.

                        Table 1: The Base 64 Alphabet

       Value Encoding  Value Encoding  Value Encoding  Value Encoding
           0 A            17 R            34 i            51 z
           1 B            18 S            35 j            52 0
           2 C            19 T            36 k            53 1
           3 D            20 U            37 l            54 2
           4 E            21 V            38 m            55 3
           5 F            22 W            39 n            56 4
           6 G            23 X            40 o            57 5
           7 H            24 Y            41 p            58 6
           8 I            25 Z            42 q            59 7
           9 J            26 a            43 r            60 8
          10 K            27 b            44 s            61 9
          11 L            28 c            45 t            62 +
          12 M            29 d            46 u            63 /
          13 N            30 e            47 v
          14 O            31 f            48 w         (pad) =
          15 P            32 g            49 x
          16 Q            33 h            50 y
-/
def sextet (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if lower c then some (26 + c.toNat - 'a'.toNat)
  else if digits c then some (52 + c.toNat - '0'.toNat)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/- RFC text (verbatim):
RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.
-/
def byte1 (a b : Nat) : UInt8 := UInt8.ofNat (a * 4 + b / 16)
/- RFC text (verbatim):
RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.
-/
def byte2 (b c : Nat) : UInt8 := UInt8.ofNat (b % 16 * 16 + c / 4)
/- RFC text (verbatim):
RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.
-/
def byte3 (c d : Nat) : UInt8 := UInt8.ofNat (c % 4 * 64 + d)

/- RFC text (verbatim):
RFC 9651 4.2.7:
  4.2.7.  Parsing a Byte Sequence

     Given an ASCII string as input_string, return a Byte Sequence.
     input_string is modified to remove the parsed value.

     1.  If the first character of input_string is not ":", fail parsing.

     2.  Discard the first character of input_string.

     3.  If there is not a ":" character before the end of input_string,
         fail parsing.

     4.  Let b64_content be the result of consuming content of
         input_string up to but not including the first instance of the
         character ":".

     5.  Consume the ":" character at the beginning of input_string.

     6.  If b64_content contains a character not included in ALPHA, DIGIT,
         "+", "/", and "=", fail parsing.

     7.  Let binary_content be the result of base64-decoding [RFC4648]
         b64_content, synthesizing padding if necessary (note the
         requirements about recipient behavior below).  If base64 decoding
         fails, parsing fails.

     8.  Return binary_content.

     Because some implementations of base64 do not allow rejection of
     encoded data that is not properly "=" padded (see [RFC4648],
     Section 3.2), parsers SHOULD NOT fail when "=" padding is not
     present, unless they cannot be configured to do so.

     Because some implementations of base64 do not allow rejection of
     encoded data that has non-zero pad bits (see [RFC4648], Section 3.5),
     parsers SHOULD NOT fail when non-zero pad bits are present, unless
     they cannot be configured to do so.

     This specification does not relax the requirements in Sections 3.1
     and 3.3 of [RFC4648]; therefore, parsers MUST fail on characters
     outside the base64 alphabet and on line feeds in encoded data.
-/
def decode64 : List Char → Option (List UInt8)
  | [] => some []
  | [a, b] | [a, b, '='] | [a, b, '=', '='] => do
    let x ← sextet a
    let y ← sextet b
    some [byte1 x y]
  | [a, b, c] | [a, b, c, '='] => do
    let x ← sextet a
    let y ← sextet b
    let z ← sextet c
    some [byte1 x y, byte2 y z]
  | a :: b :: c :: d :: rest => do
    let x ← sextet a
    let y ← sextet b
    let z ← sextet c
    let w ← sextet d
    let more ← decode64 rest
    some (byte1 x y :: byte2 y z :: byte3 z w :: more)
  | _ => none

/- RFC text (verbatim):
RFC 9651 4.2.3.1:
  4.2.3.1.  Parsing a Bare Item

     Given an ASCII string as input_string, return a bare Item.
     input_string is modified to remove the parsed value.

     1.  If the first character of input_string is a "-" or a DIGIT,
         return the result of running Parsing an Integer or Decimal
         (Section 4.2.4) with input_string.

     2.  If the first character of input_string is a DQUOTE, return the
         result of running Parsing a String (Section 4.2.5) with
         input_string.

     3.  If the first character of input_string is an ALPHA or "*", return
         the result of running Parsing a Token (Section 4.2.6) with
         input_string.

     4.  If the first character of input_string is ":", return the result
         of running Parsing a Byte Sequence (Section 4.2.7) with
         input_string.

     5.  If the first character of input_string is "?", return the result
         of running Parsing a Boolean (Section 4.2.8) with input_string.

     6.  If the first character of input_string is "@", return the result
         of running Parsing a Date (Section 4.2.9) with input_string.

     7.  If the first character of input_string is "%", return the result
         of running Parsing a Display String (Section 4.2.10) with
         input_string.

     8.  Otherwise, the item type is unrecognized; fail parsing.

RFC 9651 4.2.8:
  4.2.8.  Parsing a Boolean

     Given an ASCII string as input_string, return a Boolean. input_string
     is modified to remove the parsed value.

     1.  If the first character of input_string is not "?", fail parsing.

     2.  Discard the first character of input_string.

     3.  If the first character of input_string matches "1", discard the
         first character, and return true.

     4.  If the first character of input_string matches "0", discard the
         first character, and return false.

     5.  No value has matched; fail parsing.

RFC 9651 4.2.9:
  4.2.9.  Parsing a Date

     Given an ASCII string as input_string, return a Date. input_string is
     modified to remove the parsed value.

     1.  If the first character of input_string is not "@", fail parsing.

     2.  Discard the first character of input_string.

     3.  Let output_date be the result of running Parsing an Integer or
         Decimal (Section 4.2.4) with input_string.

     4.  If output_date is a Decimal, fail parsing.

     5.  Return output_date.
-/
def bare : Parser Bare
  | '"' :: rest => do
    let (value, suffix) ← parseString rest
    some (.string value, suffix)
  | '%' :: '"' :: rest => do
    let (value, suffix) ← parseDisplay rest
    let decoded ← String.fromUTF8? ⟨value.toArray⟩
    some (.display decoded, suffix)
  | ':' :: rest => do
    let (encoded, ':' :: suffix) := takeWhile (· != ':') rest | none
    let value ← decode64 encoded
    some (.bytes value, suffix)
  | '?' :: '0' :: rest => some (.boolean false, rest)
  | '?' :: '1' :: rest => some (.boolean true, rest)
  | '@' :: rest => do
    let (.integer value, suffix) ← number rest | none
    some (.date value, suffix)
  | c :: rest =>
    if c == '-' || digits c then number (c :: rest)
    else do
      let (value, suffix) ← token (c :: rest)
      some (.token value, suffix)
  | [] => none

/- RFC text (verbatim):
RFC 9651 4.2.3.2:
         5.  Let param_value be Boolean true.

         6.  If the first character of input_string is "=":

             1.  Consume the "=" character at the beginning of
                 input_string.

             2.  Let param_value be the result of running Parsing a Bare
                 Item (Section 4.2.3.1) with input_string.
-/
def parameterValue : Parser Bare
  | '=' :: rest => bare rest
  | input => some (.boolean true, input)

/- RFC text (verbatim):
RFC 9651 4.2.3.2:
  4.2.3.2.  Parsing Parameters

     Given an ASCII string as input_string, return an ordered map whose
     values are bare Items. input_string is modified to remove the parsed
     value.

     1.  Let parameters be an empty, ordered map.

     2.  While input_string is not empty:

         1.  If the first character of input_string is not ";", exit the
             loop.

         2.  Consume the ";" character from the beginning of input_string.

         3.  Discard any leading SP characters from input_string.

         4.  Let param_key be the result of running Parsing a Key
             (Section 4.2.3.3) with input_string.

         5.  Let param_value be Boolean true.

         6.  If the first character of input_string is "=":

             1.  Consume the "=" character at the beginning of
                 input_string.

             2.  Let param_value be the result of running Parsing a Bare
                 Item (Section 4.2.3.1) with input_string.

         7.  If parameters already contains a key param_key (comparing
             character for character), overwrite its value with
             param_value.

         8.  Otherwise, append key param_key with value param_value to
             parameters.

     3.  Return parameters.

     Note that when duplicate parameter keys are encountered, all but the
     last instance are ignored.
-/
def parameters : Nat → Parameters → Parser Parameters
  | 0, _, _ => none
  | fuel + 1, entries, ';' :: rest => do
    let (name, suffix) ← key (rest.dropWhile sp)
    let (value, tail) ← parameterValue suffix
    parameters fuel (put name value entries) tail
  | _ + 1, entries, input => some (entries, input)

/- RFC text (verbatim):
RFC 9651 4.2.3:
  4.2.3.  Parsing an Item

     Given an ASCII string as input_string, return a (bare_item,
     parameters) tuple. input_string is modified to remove the parsed
     value.

     1.  Let bare_item be the result of running Parsing a Bare Item
         (Section 4.2.3.1) with input_string.

     2.  Let parameters be the result of running Parsing Parameters
         (Section 4.2.3.2) with input_string.

     3.  Return the tuple (bare_item, parameters).
-/
def item : Parser Item := fun input => do
  let (value, rest) ← bare input
  let (params, suffix) ← parameters (rest.length + 1) [] rest
  some (⟨value, params⟩, suffix)

/- RFC text (verbatim):
RFC 9651 4.2.1.2:
  4.2.1.2.  Parsing an Inner List

     Given an ASCII string as input_string, return the tuple (inner_list,
     parameters), where inner_list is an array of (bare_item, parameters)
     tuples. input_string is modified to remove the parsed value.

     1.  Consume the first character of input_string; if it is not "(",
         fail parsing.

     2.  Let inner_list be an empty array.

     3.  While input_string is not empty:

         1.  Discard any leading SP characters from input_string.

         2.  If the first character of input_string is ")":

             1.  Consume the first character of input_string.

             2.  Let parameters be the result of running Parsing
                 Parameters (Section 4.2.3.2) with input_string.

             3.  Return the tuple (inner_list, parameters).

         3.  Let item be the result of running Parsing an Item
             (Section 4.2.3) with input_string.

         4.  Append item to inner_list.

         5.  If the first character of input_string is not SP or ")", fail
             parsing.

     4.  The end of the Inner List was not found; fail parsing.
-/
def inner : Nat → List Item → Parser (List Item × Parameters)
  | 0, _, _ => none
  | fuel + 1, entries, input =>
    match input.dropWhile sp with
    | ')' :: rest => do
      let (params, suffix) ← parameters (rest.length + 1) [] rest
      some ((entries.reverse, params), suffix)
    | body => do
      let (value, rest) ← item body
      match rest with
      | ' ' :: _ | ')' :: _ => inner fuel (value :: entries) rest
      | _ => none

/- RFC text (verbatim):
RFC 9651 4.2.1.1:
  4.2.1.1.  Parsing an Item or Inner List

     Given an ASCII string as input_string, return the tuple
     (item_or_inner_list, parameters), where item_or_inner_list can be
     either a single bare item or an array of (bare_item, parameters)
     tuples. input_string is modified to remove the parsed value.

     1.  If the first character of input_string is "(", return the result
         of running Parsing an Inner List (Section 4.2.1.2) with
         input_string.

     2.  Return the result of running Parsing an Item (Section 4.2.3) with
         input_string.
-/
def member : Parser Member
  | '(' :: rest => do
    let ((values, params), suffix) ← inner (rest.length + 1) [] rest
    some (.inner values params, suffix)
  | input => do
    let (value, suffix) ← item input
    some (.item value, suffix)

/- RFC text (verbatim):
RFC 9651 4.2.2:
     1.  Let dictionary be an empty, ordered map.

     2.  While input_string is not empty:

         1.   Let this_key be the result of running Parsing a Key
              (Section 4.2.3.3) with input_string.

         2.   If the first character of input_string is "=":

              1.  Consume the first character of input_string.

              2.  Let member be the result of running Parsing an Item or
                  Inner List (Section 4.2.1.1) with input_string.

         3.   Otherwise:

              1.  Let value be Boolean true.

              2.  Let parameters be the result of running Parsing
                  Parameters (Section 4.2.3.2) with input_string.

              3.  Let member be the tuple (value, parameters).

         4.   If dictionary already contains a key this_key (comparing
              character for character), overwrite its value with member.

         5.   Otherwise, append key this_key with value member to
              dictionary.
-/
def entry : Parser (Key × Member) := fun input => do
  let (name, suffix) ← key input
  match suffix with
  | '=' :: rest => do
    let (value, tail) ← member rest
    some ((name, value), tail)
  | _ => do
    let (params, tail) ← parameters (suffix.length + 1) [] suffix
    some ((name, .item ⟨.boolean true, params⟩), tail)

/- RFC text (verbatim):
RFC 9651 4.2.1:
  4.2.1.  Parsing a List

     Given an ASCII string as input_string, return an array of
     (item_or_inner_list, parameters) tuples. input_string is modified to
     remove the parsed value.

     1.  Let members be an empty array.

     2.  While input_string is not empty:

         1.  Append the result of running Parsing an Item or Inner List
             (Section 4.2.1.1) with input_string to members.

         2.  Discard any leading OWS characters from input_string.

         3.  If input_string is empty, return members.

         4.  Consume the first character of input_string; if it is not
             ",", fail parsing.

         5.  Discard any leading OWS characters from input_string.

         6.  If input_string is empty, there is a trailing comma; fail
             parsing.

     3.  No structured data has been found; return members (which is
         empty).

RFC 9651 4.2.2:
         6.   Discard any leading OWS characters from input_string.

         7.   If input_string is empty, return dictionary.

         8.   Consume the first character of input_string; if it is not
              ",", fail parsing.

         9.   Discard any leading OWS characters from input_string.

         10.  If input_string is empty, there is a trailing comma; fail
              parsing.

     3.  No structured data has been found; return dictionary (which is
         empty).

     Note that when duplicate Dictionary keys are encountered, all but the
     last instance are ignored.
-/
def commaSeparated (read : Parser α) (insert : σ → α → σ) :
    Nat → σ → List Char → Option σ
  | 0, _, _ => none
  | fuel + 1, entries, input => do
    let (value, suffix) ← read input
    let entries := insert entries value
    match suffix.dropWhile ows with
    | [] => some entries
    | ',' :: rest => commaSeparated read insert fuel entries (rest.dropWhile ows)
    | _ => none

/- RFC text (verbatim):
RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.

     1.  Convert input_bytes into an ASCII string input_string; if
         conversion fails, fail parsing.

     2.  Discard any leading SP characters from input_string.

     3.  If field_type is "list", let output be the result of running
         Parsing a List (Section 4.2.1) with input_string.

     4.  If field_type is "dictionary", let output be the result of
         running Parsing a Dictionary (Section 4.2.2) with input_string.

     5.  If field_type is "item", let output be the result of running
         Parsing an Item (Section 4.2.3) with input_string.

     6.  Discard any leading SP characters from input_string.

     7.  If input_string is not empty, fail parsing.

     8.  Otherwise, return output.
-/
def parse (kind : Kind) (input : List Char) : Option Field := do
  if !(input.all (fun c => c.toNat < 128)) then none else
    let input := input.dropWhile sp
    match kind, input with
    | .item, _ => do
      let (value, suffix) ← item input
      if (suffix.dropWhile sp).isEmpty then some (.item value) else none
    | .list, [] => some (.list [])
    | .dictionary, [] => some (.dictionary [])
    | .list, _ =>
      .list <$> (List.reverse <$> commaSeparated member (fun acc value => value :: acc)
        (input.length + 1) [] input)
    | .dictionary, _ =>
      .dictionary <$> commaSeparated entry (fun acc value => put value.1 value.2 acc)
        (input.length + 1) [] input

/- RFC text (verbatim):
RFC 9651 4.2:
     1.  Convert input_bytes into an ASCII string input_string; if
         conversion fails, fail parsing.
-/
def parseBytes (kind : Kind) (input : List UInt8) : Option Field :=
  parse kind (input.map (fun b => Char.ofNat b.toNat))

/- RFC text (verbatim):
RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.
-/
def Parses (kind : Kind) (input : List UInt8) (value : Field) : Prop :=
  parseBytes kind input = some value

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.
-/
inductive Section where
  | header | trailer
  deriving DecidableEq

/- RFC text (verbatim):
RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/
structure FieldLine where
  location : Section
  name : List Char
  value : List UInt8

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.
-/
def lowerASCII (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.

     For Lists and Dictionaries, this has the effect of correctly
     concatenating all of the field's lines, as long as individual members
     of the top-level data structure are not split across multiple field
     instances.  The parsing algorithms for both types allow tab
     characters, since these might be used to combine field lines by some
     implementations.

RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/
def fieldValues (location : Section) (name : List Char) (lines : List FieldLine) : List (List UInt8) :=
  (lines.filter fun line =>
    line.location == location && line.name.map lowerASCII == name.map lowerASCII).map FieldLine.value

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.

     For Lists and Dictionaries, this has the effect of correctly
     concatenating all of the field's lines, as long as individual members
     of the top-level data structure are not split across multiple field
     instances.  The parsing algorithms for both types allow tab
     characters, since these might be used to combine field lines by some
     implementations.

RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/
def combine (location : Section) (name : List Char) (lines : List FieldLine) : List UInt8 :=
  List.intercalate [44, 32] (fieldValues location name lines)

/- RFC text (verbatim):
RFC 9651 4.2:
     If parsing fails, either the entire field value MUST be ignored
     (i.e., treated as if the field were not present in the section), or
     alternatively the complete HTTP message MUST be treated as malformed.
     This is intentionally strict to improve interoperability and safety,
     and field specifications that use Structured Fields are not allowed
     to loosen this requirement.

     Note that this requirement does not apply to an implementation that
     is not parsing the field; for example, an intermediary is not
     required to strip a failing field from a message before forwarding
     it.
-/
inductive Disposition where
  | accepted (value : Field)
  | ignored
  | malformedMessage
  deriving DecidableEq

/- RFC text (verbatim):
RFC 9651 4.2:
     Parsers MAY fail when processing a field value spread across multiple
     field lines, when one of those lines does not parse as that field.
     For example, a parsing handling an Example-String field that's
     defined as an sf-string is allowed to fail when processing this field
     section:

     Example-String: "foo
     Example-String: bar"

     If parsing fails, either the entire field value MUST be ignored
     (i.e., treated as if the field were not present in the section), or
     alternatively the complete HTTP message MUST be treated as malformed.
     This is intentionally strict to improve interoperability and safety,
     and field specifications that use Structured Fields are not allowed
     to loosen this requirement.

     Note that this requirement does not apply to an implementation that
     is not parsing the field; for example, an intermediary is not
     required to strip a failing field from a message before forwarding
     it.
-/
/-- RFC 9651 §4.2 permits early failure for a multiline field when at least
    one matching line fails on its own. -/
inductive ReceiveFailure (kind : Kind) (location : Section) (name : List Char)
    (lines : List FieldLine) : Prop where
  | combined : parseBytes kind (combine location name lines) = none →
      ReceiveFailure kind location name lines
  | perLine : 2 ≤ (fieldValues location name lines).length →
      (∃ line ∈ fieldValues location name lines, parseBytes kind line = none) →
      ReceiveFailure kind location name lines

/- RFC text (verbatim):
RFC 9651 4.2:
     Parsers MAY fail when processing a field value spread across multiple
     field lines, when one of those lines does not parse as that field.
     For example, a parsing handling an Example-String field that's
     defined as an sf-string is allowed to fail when processing this field
     section:

     Example-String: "foo
     Example-String: bar"

     If parsing fails, either the entire field value MUST be ignored
     (i.e., treated as if the field were not present in the section), or
     alternatively the complete HTTP message MUST be treated as malformed.
     This is intentionally strict to improve interoperability and safety,
     and field specifications that use Structured Fields are not allowed
     to loosen this requirement.

     Note that this requirement does not apply to an implementation that
     is not parsing the field; for example, an intermediary is not
     required to strip a failing field from a message before forwarding
     it.
-/
inductive Receiving (kind : Kind) (location : Section) (name : List Char)
    (lines : List FieldLine) : Disposition → Prop where
  | accepted : Parses kind (combine location name lines) value →
      Receiving kind location name lines (.accepted value)
  | ignored : ReceiveFailure kind location name lines →
      Receiving kind location name lines .ignored
  | malformed : ReceiveFailure kind location name lines →
      Receiving kind location name lines .malformedMessage

/- RFC text (verbatim):
RFC 9651 4.1.4:
  4.1.4.  Serializing an Integer

     Given an Integer as input_integer, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_integer is not an integer in the range of
         -999,999,999,999,999 to 999,999,999,999,999 inclusive, fail
         serialization.

     2.  Let output be an empty string.

     3.  If input_integer is less than (but not equal to) 0, append "-" to
         output.

     4.  Append input_integer's numeric value represented in base 10 using
         only decimal digits to output.

     5.  Return output.

RFC 9651 4.1.5:
  4.1.5.  Serializing a Decimal

     Given a decimal number as input_decimal, return an ASCII string
     suitable for use in an HTTP field value.

     1.   If input_decimal is not a decimal number, fail serialization.

     2.   If input_decimal has more than three significant digits to the
          right of the decimal point, round it to three decimal places,
          rounding the final digit to the nearest value, or to the even
          value if it is equidistant.

     3.   If input_decimal has more than 12 significant digits to the left
          of the decimal point after rounding, fail serialization.

     4.   Let output be an empty string.

     5.   If input_decimal is less than (but not equal to) 0, append "-"
          to output.

     6.   Append input_decimal's integer component represented in base 10
          (using only decimal digits) to output; if it is zero, append
          "0".

     7.   Append "." to output.

     8.   If input_decimal's fractional component is zero, append "0" to
          output.

     9.   Otherwise, append the significant digits of input_decimal's
          fractional component represented in base 10 (using only decimal
          digits) to output.

     10.  Return output.
-/
def sign : Int → List Char
  | .ofNat _ => []
  | .negSucc _ => ['-']

/- States no RFC rule: the decimal digits of a natural number. -/
def decimalDigits : Nat → Nat → List Char → List Char
  | 0, _, digits => digits
  | fuel + 1, n, digits =>
    let digits := Char.ofNat (48 + n % 10) :: digits
    if n < 10 then digits else decimalDigits fuel (n / 10) digits

/- States no RFC rule: the decimal digits of a natural number below 10^15. -/
def natDigits (n : Nat) : List Char := decimalDigits 15 n []

/- RFC text (verbatim):
RFC 9651 4.1.4:
  4.1.4.  Serializing an Integer

     Given an Integer as input_integer, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_integer is not an integer in the range of
         -999,999,999,999,999 to 999,999,999,999,999 inclusive, fail
         serialization.

     2.  Let output be an empty string.

     3.  If input_integer is less than (but not equal to) 0, append "-" to
         output.

     4.  Append input_integer's numeric value represented in base 10 using
         only decimal digits to output.

     5.  Return output.
-/
def serializeInteger (n : Int) : Option (List Char) :=
  if n.natAbs ≤ maxInteger then some (sign n ++ natDigits n.natAbs) else none

/- RFC text (verbatim):
RFC 9651 4.1.5:
  4.1.5.  Serializing a Decimal

     Given a decimal number as input_decimal, return an ASCII string
     suitable for use in an HTTP field value.

     1.   If input_decimal is not a decimal number, fail serialization.

     2.   If input_decimal has more than three significant digits to the
          right of the decimal point, round it to three decimal places,
          rounding the final digit to the nearest value, or to the even
          value if it is equidistant.

     3.   If input_decimal has more than 12 significant digits to the left
          of the decimal point after rounding, fail serialization.

     4.   Let output be an empty string.

     5.   If input_decimal is less than (but not equal to) 0, append "-"
          to output.

     6.   Append input_decimal's integer component represented in base 10
          (using only decimal digits) to output; if it is zero, append
          "0".

     7.   Append "." to output.

     8.   If input_decimal's fractional component is zero, append "0" to
          output.

     9.   Otherwise, append the significant digits of input_decimal's
          fractional component represented in base 10 (using only decimal
          digits) to output.

     10.  Return output.
-/
def decimalFraction (magnitude : Nat) : List Char :=
  let fractional := magnitude % 1000
  let digit := fun n => Char.ofNat (48 + n)
  let hundreds := digit (fractional / 100)
  let tens := digit (fractional / 10 % 10)
  let units := digit (fractional % 10)
  if fractional % 100 = 0 then [hundreds]
  else if fractional % 10 = 0 then [hundreds, tens]
  else [hundreds, tens, units]

/- RFC text (verbatim):
RFC 9651 4.1.5:
  4.1.5.  Serializing a Decimal

     Given a decimal number as input_decimal, return an ASCII string
     suitable for use in an HTTP field value.

     1.   If input_decimal is not a decimal number, fail serialization.

     2.   If input_decimal has more than three significant digits to the
          right of the decimal point, round it to three decimal places,
          rounding the final digit to the nearest value, or to the even
          value if it is equidistant.

     3.   If input_decimal has more than 12 significant digits to the left
          of the decimal point after rounding, fail serialization.

     4.   Let output be an empty string.

     5.   If input_decimal is less than (but not equal to) 0, append "-"
          to output.

     6.   Append input_decimal's integer component represented in base 10
          (using only decimal digits) to output; if it is zero, append
          "0".

     7.   Append "." to output.

     8.   If input_decimal's fractional component is zero, append "0" to
          output.

     9.   Otherwise, append the significant digits of input_decimal's
          fractional component represented in base 10 (using only decimal
          digits) to output.

     10.  Return output.
-/
def serializeDecimal (n : Int) : Option (List Char) :=
  if n.natAbs ≤ maxDecimal then
    some (sign n ++ natDigits (n.natAbs / 1000) ++ ['.'] ++ decimalFraction n.natAbs)
  else none

/- RFC text (verbatim):
RFC 9651 4.1.5:
  4.1.5.  Serializing a Decimal

     Given a decimal number as input_decimal, return an ASCII string
     suitable for use in an HTTP field value.

     1.   If input_decimal is not a decimal number, fail serialization.

     2.   If input_decimal has more than three significant digits to the
          right of the decimal point, round it to three decimal places,
          rounding the final digit to the nearest value, or to the even
          value if it is equidistant.

     3.   If input_decimal has more than 12 significant digits to the left
          of the decimal point after rounding, fail serialization.

     4.   Let output be an empty string.

     5.   If input_decimal is less than (but not equal to) 0, append "-"
          to output.

     6.   Append input_decimal's integer component represented in base 10
          (using only decimal digits) to output; if it is zero, append
          "0".

     7.   Append "." to output.

     8.   If input_decimal's fractional component is zero, append "0" to
          output.

     9.   Otherwise, append the significant digits of input_decimal's
          fractional component represented in base 10 (using only decimal
          digits) to output.

     10.  Return output.

RFC 9651 3.3.2:
     Note that the serialization algorithm (Section 4.1.5) rounds input
     with more than three digits of precision in the fractional component.
     If an alternative rounding strategy is desired, this should be
     specified by the field definition to occur before serialization.
-/
/-- Convert a signed coefficient with `places` fractional digits to thousandths.
    The halfway case rounds to an even coefficient, before the magnitude check. -/
def roundDecimal (coefficient : Int) (places : Nat) : Int :=
  if places ≤ 3 then coefficient * Int.ofNat (10 ^ (3 - places)) else
    let divisor := 10 ^ (places - 3)
    let quotient := coefficient.natAbs / divisor
    let twiceRemainder := 2 * (coefficient.natAbs % divisor)
    let rounded := if twiceRemainder > divisor ||
        (twiceRemainder == divisor && quotient % 2 == 1) then quotient + 1 else quotient
    signed (coefficient < 0) rounded

/- RFC text (verbatim):
RFC 9651 4.1.6:
  4.1.6.  Serializing a String

     Given a String as input_string, return an ASCII string suitable for
     use in an HTTP field value.

     1.  Convert input_string into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If input_string contains characters in the range %x00-1f or %x7f-
         ff (i.e., not in VCHAR or SP), fail serialization.

     3.  Let output be the string DQUOTE.

     4.  For each character char in input_string:

         1.  If char is "\" or DQUOTE:

             1.  Append "\" to output.

         2.  Append char to output.

     5.  Append DQUOTE to output.

     6.  Return output.
-/
def stringEscape (c : Char) : List Char := if c == '"' || c == '\\' then ['\\', c] else [c]

/- RFC text (verbatim):
RFC 4648 4:
     Each 6-bit group is used as an index into an array of 64 printable
     characters.  The character referenced by the index is placed in the
     output string.

                        Table 1: The Base 64 Alphabet

       Value Encoding  Value Encoding  Value Encoding  Value Encoding
           0 A            17 R            34 i            51 z
           1 B            18 S            35 j            52 0
           2 C            19 T            36 k            53 1
           3 D            20 U            37 l            54 2
           4 E            21 V            38 m            55 3
           5 F            22 W            39 n            56 4
           6 G            23 X            40 o            57 5
           7 H            24 Y            41 p            58 6
           8 I            25 Z            42 q            59 7
           9 J            26 a            43 r            60 8
          10 K            27 b            44 s            61 9
          11 L            28 c            45 t            62 +
          12 M            29 d            46 u            63 /
          13 N            30 e            47 v
          14 O            31 f            48 w         (pad) =
          15 P            32 g            49 x
          16 Q            33 h            50 y
-/
def base64Char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (97 + (n - 26))
  else if n < 62 then Char.ofNat (48 + (n - 52))
  else if n == 62 then '+' else '/'

/- RFC text (verbatim):
RFC 9651 4.1.8:
  4.1.8.  Serializing a Byte Sequence

     Given a Byte Sequence as input_bytes, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_bytes is not a sequence of bytes, fail serialization.

     2.  Let output be an empty string.

     3.  Append ":" to output.

     4.  Append the result of base64-encoding input_bytes as per
         [RFC4648], Section 4, taking account of the requirements below.

     5.  Append ":" to output.

     6.  Return output.

     The encoded data is required to be padded with "=", as per [RFC4648],
     Section 3.2.

     Likewise, encoded data SHOULD have pad bits set to zero, as per
     [RFC4648], Section 3.5, unless it is not possible to do so due to
     implementation constraints.

RFC 4648 4:
     Special processing is performed if fewer than 24 bits are available
     at the end of the data being encoded.  A full encoding quantum is
     always completed at the end of a quantity.  When fewer than 24 input
     bits are available in an input group, bits with value zero are added
     (on the right) to form an integral number of 6-bit groups.  Padding
     at the end of the data is performed using the '=' character.  Since
     all base 64 input is an integral number of octets, only the following
     cases can arise:

     (1) The final quantum of encoding input is an integral multiple of 24
         bits; here, the final unit of encoded output will be an integral
         multiple of 4 characters with no "=" padding.

     (2) The final quantum of encoding input is exactly 8 bits; here, the
         final unit of encoded output will be two characters followed by
         two "=" padding characters.

     (3) The final quantum of encoding input is exactly 16 bits; here, the
         final unit of encoded output will be three characters followed by
         one "=" padding character.
-/
def encode64 : List UInt8 → List Char
  | [] => []
  | [a] => [base64Char (a.toNat / 4), base64Char (a.toNat % 4 * 16), '=', '=']
  | [a, b] => [base64Char (a.toNat / 4), base64Char (a.toNat % 4 * 16 + b.toNat / 16),
      base64Char (b.toNat % 16 * 4), '=']
  | a :: b :: c :: rest => base64Char (a.toNat / 4) ::
      base64Char (a.toNat % 4 * 16 + b.toNat / 16) ::
      base64Char (b.toNat % 16 * 4 + c.toNat / 64) :: base64Char (c.toNat % 64) :: encode64 rest

/- RFC text (verbatim):
RFC 9651 4.1.11:
  4.1.11.  Serializing a Display String

     Given a sequence of Unicode code points as input_sequence, return an
     ASCII string suitable for use in an HTTP field value.

     1.  If input_sequence is not a sequence of Unicode code points, fail
         serialization.

     2.  Let byte_array be the result of applying UTF-8 encoding
         (Section 3 of [UTF8]) to input_sequence.  If encoding fails, fail
         serialization.

     3.  Let encoded_string be a string containing "%" followed by DQUOTE.

     4.  For each byte in byte_array:

         1.  If byte is %x25 ("%"), %x22 (DQUOTE), or in the ranges
             %x00-1f or %x7f-ff:

             1.  Append "%" to encoded_string.

             2.  Let encoded_byte be the result of applying base16
                 encoding (Section 8 of [RFC4648]) to byte, with any
                 alphabetic characters converted to lowercase.

             3.  Append encoded_byte to encoded_string.

         2.  Otherwise, decode byte as an ASCII character and append the
             result to encoded_string.

     5.  Append DQUOTE to encoded_string.

     6.  Return encoded_string.

     Note that [UTF8] prohibits the encoding of code points between U+D800
     and U+DFFF (surrogates); if they occur in input_sequence,
     serialization will fail.
-/
def hexChar (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 97 + (n - 10))

/- RFC text (verbatim):
RFC 9651 4.1.11:
  4.1.11.  Serializing a Display String

     Given a sequence of Unicode code points as input_sequence, return an
     ASCII string suitable for use in an HTTP field value.

     1.  If input_sequence is not a sequence of Unicode code points, fail
         serialization.

     2.  Let byte_array be the result of applying UTF-8 encoding
         (Section 3 of [UTF8]) to input_sequence.  If encoding fails, fail
         serialization.

     3.  Let encoded_string be a string containing "%" followed by DQUOTE.

     4.  For each byte in byte_array:

         1.  If byte is %x25 ("%"), %x22 (DQUOTE), or in the ranges
             %x00-1f or %x7f-ff:

             1.  Append "%" to encoded_string.

             2.  Let encoded_byte be the result of applying base16
                 encoding (Section 8 of [RFC4648]) to byte, with any
                 alphabetic characters converted to lowercase.

             3.  Append encoded_byte to encoded_string.

         2.  Otherwise, decode byte as an ASCII character and append the
             result to encoded_string.

     5.  Append DQUOTE to encoded_string.

     6.  Return encoded_string.

     Note that [UTF8] prohibits the encoding of code points between U+D800
     and U+DFFF (surrogates); if they occur in input_sequence,
     serialization will fail.
-/
def displayEscape (b : UInt8) : List Char :=
  let c := Char.ofNat b.toNat
  if c == '%' || c == '"' || !visible c then ['%', hexChar (b.toNat / 16), hexChar (b.toNat % 16)]
  else [c]

/- RFC text (verbatim):
RFC 9651 4.1.3.1:
  4.1.3.1.  Serializing a Bare Item

     Given an Item as input_item, return an ASCII string suitable for use
     in an HTTP field value.

     1.  If input_item is an Integer, return the result of running
         Serializing an Integer (Section 4.1.4) with input_item.

     2.  If input_item is a Decimal, return the result of running
         Serializing a Decimal (Section 4.1.5) with input_item.

     3.  If input_item is a String, return the result of running
         Serializing a String (Section 4.1.6) with input_item.

     4.  If input_item is a Token, return the result of running
         Serializing a Token (Section 4.1.7) with input_item.

     5.  If input_item is a Byte Sequence, return the result of running
         Serializing a Byte Sequence (Section 4.1.8) with input_item.

     6.  If input_item is a Boolean, return the result of running
         Serializing a Boolean (Section 4.1.9) with input_item.

     7.  If input_item is a Date, return the result of running Serializing
         a Date (Section 4.1.10) with input_item.

     8.  If input_item is a Display String, return the result of running
         Serializing a Display String (Section 4.1.11) with input_item.

     9.  Otherwise, fail serialization.

RFC 9651 4.1.7:
  4.1.7.  Serializing a Token

     Given a Token as input_token, return an ASCII string suitable for use
     in an HTTP field value.

     1.  Convert input_token into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If the first character of input_token is not ALPHA or "*", or the
         remaining portion contains a character not in tchar, ":", or "/",
         fail serialization.

     3.  Let output be an empty string.

     4.  Append input_token to output.

     5.  Return output.

RFC 9651 4.1.9:
  4.1.9.  Serializing a Boolean

     Given a Boolean as input_boolean, return an ASCII string suitable for
     use in an HTTP field value.

     1.  If input_boolean is not a boolean, fail serialization.

     2.  Let output be an empty string.

     3.  Append "?" to output.

     4.  If input_boolean is true, append "1" to output.

     5.  If input_boolean is false, append "0" to output.

     6.  Return output.

RFC 9651 4.1.10:
  4.1.10.  Serializing a Date

     Given a Date as input_date, return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be "@".

     2.  Append to output the result of running Serializing an Integer
         with input_date (Section 4.1.4).

     3.  Return output.
-/
def serializeBare : Bare → Option (List Char)
  | .integer n => serializeInteger n
  | .decimal n => serializeDecimal n
  | .string value =>
    if value.all visible then some ('"' :: value.flatMap stringEscape ++ ['"']) else none
  | .token (c :: rest) => if tokenStart c && rest.all tokenChar then some (c :: rest) else none
  | .token [] => none
  | .bytes value => some (':' :: encode64 value ++ [':'])
  | .boolean value => some ['?', if value then '1' else '0']
  | .date n => ('@' :: ·) <$> serializeInteger n
  | .display value => some ('%' :: '"' :: value.toUTF8.data.toList.flatMap displayEscape ++ ['"'])

/- RFC text (verbatim):
RFC 9651 4.1.1.3:
  4.1.1.3.  Serializing a Key

     Given a key as input_key, return an ASCII string suitable for use in
     an HTTP field value.

     1.  Convert input_key into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If input_key contains characters not in lcalpha, DIGIT, "_", "-",
         ".", or "*", fail serialization.

     3.  If the first character of input_key is not lcalpha or "*", fail
         serialization.

     4.  Let output be an empty string.

     5.  Append input_key to output.

     6.  Return output.
-/
def serializeKey : Key → Option (List Char)
  | [] => none
  | c :: rest => if keyStart c && rest.all keyChar then some (c :: rest) else none

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parameters are an ordered map of key-value pairs that are associated
     with an Item (Section 3.3) or Inner List (Section 3.1.1).  The keys
     are unique within the scope of the Parameters they occur within, and
     the values are bare items (i.e., they themselves cannot be
     parameterized; see Section 3.3).

RFC 9651 3.2:
     Dictionaries are ordered maps of key-value pairs, where the keys are
     short textual strings and the values are Items (Section 3.3) or
     arrays of Items, both of which can be Parameterized (Section 3.1.2).
     There can be zero or more members, and their keys are unique in the
     scope of the Dictionary they occur within.
-/
def uniqueKeys (entries : OrderedMap α) : Bool :=
  decide (entries.map Prod.fst).Nodup

/- RFC text (verbatim):
RFC 9651 4.1.1.2:
  4.1.1.2.  Serializing Parameters

     Given an ordered Dictionary as input_parameters (each member having a
     param_key and a param_value), return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each param_key with a value of param_value in
         input_parameters:

         1.  Append ";" to output.

         2.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with param_key to output.

         3.  If param_value is not Boolean true:

             1.  Append "=" to output.

             2.  Append the result of running Serializing a bare Item
                 (Section 4.1.3.1) with param_value to output.

     3.  Return output.

RFC 9651 3.1.2:
     Parameters whose value is Boolean (see Section 3.3.6) true MUST omit
     that value when serialized.  For example, the "a" parameter here is
     true, while the "b" parameter is false:
-/
def serializeParameter (entry : Key × Bare) : Option (List Char) := do
  let name ← serializeKey entry.1
  match entry.2 with
  | .boolean true => some (';' :: name)
  | value => do
    let value ← serializeBare value
    some (';' :: name ++ '=' :: value)

/- RFC text (verbatim):
RFC 9651 4.1.1.2:
  4.1.1.2.  Serializing Parameters

     Given an ordered Dictionary as input_parameters (each member having a
     param_key and a param_value), return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each param_key with a value of param_value in
         input_parameters:

         1.  Append ";" to output.

         2.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with param_key to output.

         3.  If param_value is not Boolean true:

             1.  Append "=" to output.

             2.  Append the result of running Serializing a bare Item
                 (Section 4.1.3.1) with param_value to output.

     3.  Return output.
-/
def serializeParameters (entries : Parameters) : Option (List Char) := do
  if uniqueKeys entries then List.flatten <$> entries.mapM serializeParameter else none

/- RFC text (verbatim):
RFC 9651 4.1.3:
  4.1.3.  Serializing an Item

     Given an Item as bare_item and Parameters as item_parameters, return
     an ASCII string suitable for use in an HTTP field value.

     1.  Let output be an empty string.

     2.  Append the result of running Serializing a Bare Item
         (Section 4.1.3.1) with bare_item to output.

     3.  Append the result of running Serializing Parameters
         (Section 4.1.1.2) with item_parameters to output.

     4.  Return output.
-/
def serializeItem (value : Item) : Option (List Char) := do
  let bare ← serializeBare value.bare
  let params ← serializeParameters value.parameters
  some (bare ++ params)

/- RFC text (verbatim):
RFC 9651 4.1.1.1:
  4.1.1.1.  Serializing an Inner List

     Given an array of (member_value, parameters) tuples as inner_list,
     and parameters as list_parameters, return an ASCII string suitable
     for use in an HTTP field value.

     1.  Let output be the string "(".

     2.  For each (member_value, parameters) of inner_list:

         1.  Append the result of running Serializing an Item
             (Section 4.1.3) with (member_value, parameters) to output.

         2.  If more values remain in inner_list, append a single SP to
             output.

     3.  Append ")" to output.

     4.  Append the result of running Serializing Parameters
         (Section 4.1.1.2) with list_parameters to output.

     5.  Return output.

RFC 9651 4.1.1:
  4.1.1.  Serializing a List

     Given an array of (member_value, parameters) tuples as input_list,
     return an ASCII string suitable for use in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each (member_value, parameters) of input_list:

         1.  If member_value is an array, append the result of running
             Serializing an Inner List (Section 4.1.1.1) with
             (member_value, parameters) to output.

         2.  Otherwise, append the result of running Serializing an Item
             (Section 4.1.3) with (member_value, parameters) to output.

         3.  If more member_values remain in input_list:

             1.  Append "," to output.

             2.  Append a single SP to output.

     3.  Return output.
-/
def serializeMember : Member → Option (List Char)
  | .item value => serializeItem value
  | .inner values parameters => do
    let values ← values.mapM serializeItem
    let params ← serializeParameters parameters
    some ('(' :: List.intercalate [' '] values ++ ')' :: params)

/- RFC text (verbatim):
RFC 9651 4.1.2:
  4.1.2.  Serializing a Dictionary

     Given an ordered Dictionary as input_dictionary (each member having a
     member_key and a tuple value of (member_value, parameters)), return
     an ASCII string suitable for use in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each member_key with a value of (member_value, parameters) in
         input_dictionary:

         1.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with member's member_key to output.

         2.  If member_value is Boolean true:

             1.  Append the result of running Serializing Parameters
                 (Section 4.1.1.2) with parameters to output.

         3.  Otherwise:

             1.  Append "=" to output.

             2.  If member_value is an array, append the result of running
                 Serializing an Inner List (Section 4.1.1.1) with
                 (member_value, parameters) to output.

             3.  Otherwise, append the result of running Serializing an
                 Item (Section 4.1.3) with (member_value, parameters) to
                 output.

         4.  If more members remain in input_dictionary:

             1.  Append "," to output.

             2.  Append a single SP to output.

     3.  Return output.
-/
def serializeEntry (entry : Key × Member) : Option (List Char) := do
  let key ← serializeKey entry.1
  match entry.2 with
  | .item ⟨.boolean true, parameters⟩ => do
    let params ← serializeParameters parameters
    some (key ++ params)
  | value => do
    let value ← serializeMember value
    some (key ++ '=' :: value)

/- RFC text (verbatim):
RFC 9651 4.1:
  4.1.  Serializing Structured Fields

     Given a structure defined in this specification, return an ASCII
     string suitable for use in an HTTP field value.

     1.  If the structure is a Dictionary or List and its value is empty
         (i.e., it has no members), do not serialize the field at all
         (i.e., omit both the field-name and field-value).

     2.  If the structure is a List, let output_string be the result of
         running Serializing a List (Section 4.1.1) with the structure.

     3.  Else, if the structure is a Dictionary, let output_string be the
         result of running Serializing a Dictionary (Section 4.1.2) with
         the structure.

     4.  Else, if the structure is an Item, let output_string be the
         result of running Serializing an Item (Section 4.1.3) with the
         structure.

     5.  Else, fail serialization.

     6.  Return output_string converted into an array of bytes, using
         ASCII encoding [RFC0020].
-/
def serialize : Field → Option (List Char)
  | .item value => serializeItem value
  | .list values => List.intercalate [',', ' '] <$> values.mapM serializeMember
  | .dictionary entries =>
    if uniqueKeys entries then List.intercalate [',', ' '] <$> entries.mapM serializeEntry else none

/- RFC text (verbatim):
RFC 9651 4.1:
     6.  Return output_string converted into an array of bytes, using
         ASCII encoding [RFC0020].
-/
def serializeBytes (value : Field) : Option (List UInt8) :=
  (List.map fun c => UInt8.ofNat c.toNat) <$> serialize value

/- States no RFC rule: the type of a parsed field value. -/
def Kind.ofField : Field → Kind
  | .item _ => .item
  | .list _ => .list
  | .dictionary _ => .dictionary

/- RFC text (verbatim):
RFC 9651 4.1:
  4.1.  Serializing Structured Fields

     Given a structure defined in this specification, return an ASCII
     string suitable for use in an HTTP field value.

     1.  If the structure is a Dictionary or List and its value is empty
         (i.e., it has no members), do not serialize the field at all
         (i.e., omit both the field-name and field-value).

     2.  If the structure is a List, let output_string be the result of
         running Serializing a List (Section 4.1.1) with the structure.

     3.  Else, if the structure is a Dictionary, let output_string be the
         result of running Serializing a Dictionary (Section 4.1.2) with
         the structure.

     4.  Else, if the structure is an Item, let output_string be the
         result of running Serializing an Item (Section 4.1.3) with the
         structure.

     5.  Else, fail serialization.

     6.  Return output_string converted into an array of bytes, using
         ASCII encoding [RFC0020].
-/
def Serializes (value : Field) (output : List UInt8) : Prop :=
  serializeBytes value = some output

/- States no RFC rule: proof-only relation describing takeWhile. -/
inductive Scan (test : Char → Bool) : List Char → List Char → List Char → Prop where
  | endOfInput : Scan test [] [] []
  | stop : test c = false → Scan test (c :: more) [] (c :: more)
  | next : test c = true → Scan test more matched suffix →
      Scan test (c :: more) (c :: matched) suffix

theorem takeWhile_sound (test : Char → Bool) (input : List Char) :
    Scan test input (takeWhile test input).1 (takeWhile test input).2 := by
  induction input with
  | nil => exact .endOfInput
  | cons c more ih =>
    cases h : test c with
    | false => simpa [takeWhile, h] using Scan.stop (more := more) h
    | true => simpa [takeWhile, h] using Scan.next h ih

theorem takeWhile_complete (proof : Scan test input matched suffix) :
    takeWhile test input = (matched, suffix) := by
  induction proof with
  | endOfInput => rfl
  | stop h => simp [takeWhile, h]
  | next h _ ih => simp [takeWhile, h, ih]

theorem scan_reconstruct (proof : Scan test input matched suffix) : input = matched ++ suffix := by
  induction proof with
  | endOfInput => rfl
  | stop => rfl
  | next _ _ ih => simp [ih]

theorem word_progress (h : word start rest input = some (value, suffix)) :
    suffix.length < input.length := by
  cases input with
  | nil => simp [word] at h
  | cons c more =>
    cases hs : start c with
    | false => simp [word, hs] at h
    | true =>
      have hScan := scan_reconstruct (takeWhile_sound rest more)
      have hm := congrArg List.length hScan
      simp [word, hs] at h
      simp only [← h.2, List.length_cons, List.length_append] at *
      omega

theorem signed_magnitude (negative : Bool) (magnitude : Nat) :
    (signed negative magnitude).natAbs = magnitude := by
  cases negative <;> simp [signed]

theorem integer_parse_bound (h : number input = some (.integer n, suffix)) :
    n.natAbs ≤ maxInteger := by
  unfold number at h
  split at h
  split at h
  split at h
  · contradiction
  unfold numberTail at h
  all_goals split at h <;> dsimp at h <;> split at h <;> simp_all
  all_goals rw [← h.1, signed_magnitude]; exact And.right (by assumption)

theorem decimal_parse_bound (h : number input = some (.decimal n, suffix)) :
    n.natAbs ≤ maxDecimal := by
  unfold number at h
  split at h
  split at h
  split at h
  · contradiction
  unfold numberTail at h
  all_goals split at h <;> dsimp at h <;> split at h <;> simp_all
  all_goals rw [← h.1, signed_magnitude]; exact And.right (by assumption)

theorem parseString_size (h : parseString input = some (value, suffix)) :
    value.length + suffix.length + 1 ≤ input.length := by
  fun_induction parseString input generalizing value suffix <;> simp_all [Option.bind_eq_some_iff]
  case case3 c rest _ ih =>
    obtain ⟨a, parsed, rfl⟩ := h
    have := ih parsed
    simp [List.length_cons]
    omega
  case case6 c rest _ _ _ _ ih =>
    obtain ⟨a, parsed, rfl⟩ := h
    have := ih parsed
    simp [List.length_cons]
    omega

theorem decode64_size (h : decode64 input = some value) : value.length ≤ input.length := by
  fun_induction decode64 input generalizing value <;> simp_all [Option.bind_eq_some_iff]
  case case7 a b c d rest _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, more, parsed, rfl⟩ := h
    have := ih parsed
    simp [List.length_cons]
    omega
  all_goals obtain ⟨_, _, _, _, h⟩ := h
  all_goals try (subst value; simp)
  all_goals try (obtain ⟨_, _, rfl⟩ := h; simp)

theorem put_keys (key : Key) (value : α) (entries : OrderedMap α) :
    (put key value entries).map Prod.fst =
      if key ∈ entries.map Prod.fst then entries.map Prod.fst else entries.map Prod.fst ++ [key] := by
  induction entries with
  | nil => simp [put]
  | cons entry more ih =>
    rcases entry with ⟨name, old⟩
    by_cases h : name = key
    · subst name
      simp [put]
    · have h' : key ≠ name := Ne.symm h
      by_cases hm : key ∈ more.map Prod.fst <;> simp [put, h, h', hm, ih]

theorem put_lookup (key : Key) (value : α) (entries : OrderedMap α) :
    byKey (put key value entries) key = some value := by
  induction entries with
  | nil => simp [put, byKey]
  | cons entry more ih =>
    rcases entry with ⟨name, old⟩
    by_cases h : name = key <;> simp [put, byKey, h, ih]

theorem put_length_le (key : Key) (value : α) (entries : OrderedMap α) :
    (put key value entries).length ≤ entries.length + 1 := by
  have h := congrArg List.length (put_keys key value entries)
  split at h <;> simp_all

/- States no RFC rule: work count of a key comparison. -/
/-- Count one step for each comparison or end check in the key walk. -/
def compareKey : Key → Key → Bool × Nat
  | [], [] => (true, 1)
  | a :: as, b :: bs =>
    if a = b then
      let compared := compareKey as bs
      (compared.1, compared.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

theorem compareKey_cost (key candidate : Key) :
    (compareKey key candidate).1 = decide (key = candidate) ∧
      (compareKey key candidate).2 ≤ key.length + 1 := by
  induction key generalizing candidate with
  | nil => cases candidate <;> simp [compareKey]
  | cons c rest ih =>
    cases candidate with
    | nil => simp [compareKey]
    | cons d more =>
      by_cases same : c = d
      · subst d
        obtain ⟨agrees, bounded⟩ := ih more
        simpa [compareKey, agrees] using bounded
      · simp [compareKey, same]

/- States no RFC rule: work count of an ordered-map insertion. -/
/-- Count ordered-map insertion using measured key comparisons and one step per
entry visit or append. -/
def putWithWork (key : Key) (value : α) : OrderedMap α → OrderedMap α × Nat
  | [] => ([(key, value)], 1)
  | entry :: more =>
    let compared := compareKey key entry.1
    if compared.1 then ((key, value) :: more, compared.2 + 1)
    else
      let updated := putWithWork key value more
      (entry :: updated.1, compared.2 + 1 + updated.2)

theorem putWithWork_bound (key : Key) (value : α) (entries : OrderedMap α) :
    (putWithWork key value entries).1 = put key value entries ∧
      (putWithWork key value entries).2 ≤ (key.length + 2) * (entries.length + 1) := by
  induction entries with
  | nil => simp [putWithWork, put]
  | cons entry more ih =>
    obtain ⟨compares, compareBound⟩ := compareKey_cost key entry.1
    obtain ⟨refines, workBound⟩ := ih
    by_cases same : key = entry.1
    · have back : entry.1 = key := same.symm
      simp only [same, decide_true] at compares
      have selfCompare : (compareKey key key).1 = true := by simpa only [back] using compares
      have selfBound : (compareKey key key).2 ≤ key.length + 1 := by
        simpa only [back] using compareBound
      simp [putWithWork, selfCompare, put, back]
      rw [Nat.mul_succ]
      omega
    · have back : entry.1 ≠ key := Ne.symm same
      simp only [same, decide_false] at compares
      simp [putWithWork, compares, put, back, refines]
      rw [Nat.mul_succ]
      omega

theorem parameters_count (h : parameters fuel entries input = some (value, suffix)) :
    value.length ≤ entries.length + fuel := by
  induction fuel generalizing entries input with
  | zero => simp [parameters] at h
  | succ fuel ih =>
    unfold parameters at h
    split at h
    · contradiction
    · rename_i nextFuel rest fuelEq
      have eq : fuel = nextFuel := Nat.succ.inj fuelEq
      subst nextFuel
      simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨name, _, _, paramValue, _, _, parsed⟩ := h
      have count := ih parsed
      refine Nat.le_trans count ?_
      apply Nat.le_trans (Nat.add_le_add_right (put_length_le name paramValue _) _)
      omega
    · simp_all

theorem unknown_member_ignored (key : Key) (h : known key = false) (entries : OrderedMap α) :
    byKey (knownMembers known entries) key = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    by_cases same : name = key
    · subst name
      simpa [knownMembers, h] using ih
    · cases hn : known name <;> simpa [knownMembers, hn, byKey, same] using ih

theorem integer_fitsSigned64 (h : number input = some (.integer n, suffix)) :
    n.natAbs < 2 ^ 63 := by
  have := integer_parse_bound h
  simp only [maxInteger] at this
  omega

theorem decimal_fitsSigned64 (h : number input = some (.decimal n, suffix)) :
    n.natAbs < 2 ^ 63 := by
  have := decimal_parse_bound h
  simp only [maxDecimal] at this
  omega

theorem parseString_roundTrip (value suffix : List Char) (h : value.all visible = true) :
    parseString (value.flatMap stringEscape ++ '"' :: suffix) = some (value, suffix) := by
  induction value with
  | nil => rfl
  | cons c more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    by_cases hq : c = '"'
    · subst c
      simp [stringEscape, parseString, ih]
    · by_cases hb : c = '\\'
      · subst c
        simp [stringEscape, parseString, ih]
      · simp [stringEscape, hq, hb, parseString, h.1, ih]

theorem ascii_octet_roundTrip (chars : List Char) (h : chars.all (·.toNat < 128) = true) :
    (chars.map (fun c => UInt8.ofNat c.toNat)).map (fun b => Char.ofNat b.toNat) = chars := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, List.map_cons, ih h.2, UInt8.toNat_ofNat_of_lt' (by
      change c.toNat < 256; omega), Char.ofNat_toNat]

theorem stringEscape_ascii (value : List Char) (h : value.all visible = true) :
    (value.flatMap stringEscape).all (·.toNat < 128) = true := by
  induction value with
  | nil => rfl
  | cons c more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have valid := h.1
    simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at valid
    have bound : c.toNat < 128 := by omega
    simp only [List.flatMap_cons, List.all_append, ih h.2, Bool.and_true, stringEscape]
    split <;> simp [bound]

theorem stringItem_roundTrip (value : List Char) (h : value.all visible = true) :
    let field := Field.item ⟨.string value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  have ascii : ('"' :: value.flatMap stringEscape ++ ['"']).all (·.toNat < 128) = true := by
    simp [List.all_append, stringEscape_ascii value h]
  simp only [serializeBytes, serialize, serializeItem, serializeBare, h]
  change parseBytes .item (List.map (fun c : Char => UInt8.ofNat c.toNat)
    (('"' :: value.flatMap stringEscape ++ ['"']) ++ [])) = some (.item ⟨.string value, []⟩)
  simp only [List.append_nil, parseBytes, ascii_octet_roundTrip _ ascii, parse, ascii]
  have quoted := parseString_roundTrip value [] h
  simp [List.dropWhile, sp, item, bare, quoted, parameters]

theorem booleanItem_roundTrip (value : Bool) :
    let field := Field.item ⟨.boolean value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  cases value <;> decide +kernel

theorem sextet_base64Char (n : Nat) (bound : n < 64) : sextet (base64Char n) = some n := by
  have checked : ∀ i : Fin 64, sextet (base64Char i.val) = some i.val := by decide +kernel
  exact checked ⟨n, bound⟩

theorem base64Char_ne_pad (n : Nat) (bound : n < 64) : base64Char n ≠ '=' := by
  intro eq
  have h := sextet_base64Char n bound
  rw [eq] at h
  change none = some n at h
  contradiction

theorem decode64_encode64 (input : List UInt8) : decode64 (encode64 input) = some input := by
  fun_induction encode64 input
  case case1 => rfl
  case case2 a =>
    have aBound : a.toNat < 256 := UInt8.toNat_lt a
    have first := sextet_base64Char (a.toNat / 4) (by omega)
    have second := sextet_base64Char (a.toNat % 4 * 16) (by omega)
    have recovered : byte1 (a.toNat / 4) (a.toNat % 4 * 16) = a := by
      simp only [← UInt8.toNat_inj, byte1, UInt8.toNat_ofNat']
      omega
    simp [decode64, first, second, recovered]
  case case3 a b =>
    have aBound : a.toNat < 256 := UInt8.toNat_lt a
    have bBound : b.toNat < 256 := UInt8.toNat_lt b
    have first := sextet_base64Char (a.toNat / 4) (by omega)
    have second := sextet_base64Char (a.toNat % 4 * 16 + b.toNat / 16) (by omega)
    have third := sextet_base64Char (b.toNat % 16 * 4) (by omega)
    have recovered1 : byte1 (a.toNat / 4) (a.toNat % 4 * 16 + b.toNat / 16) = a := by
      simp only [← UInt8.toNat_inj, byte1, UInt8.toNat_ofNat']
      omega
    have recovered2 : byte2 (a.toNat % 4 * 16 + b.toNat / 16) (b.toNat % 16 * 4) = b := by
      simp only [← UInt8.toNat_inj, byte2, UInt8.toNat_ofNat']
      omega
    have thirdNotPad := base64Char_ne_pad (b.toNat % 16 * 4) (by omega)
    simp (disch := assumption) [decode64, first, second, third, recovered1, recovered2]
  case case4 a b c rest ih =>
    have aBound : a.toNat < 256 := UInt8.toNat_lt a
    have bBound : b.toNat < 256 := UInt8.toNat_lt b
    have cBound : c.toNat < 256 := UInt8.toNat_lt c
    have first := sextet_base64Char (a.toNat / 4) (by omega)
    have second := sextet_base64Char (a.toNat % 4 * 16 + b.toNat / 16) (by omega)
    have third := sextet_base64Char (b.toNat % 16 * 4 + c.toNat / 64) (by omega)
    have last := sextet_base64Char (c.toNat % 64) (by omega)
    have fourthNotPad := base64Char_ne_pad (c.toNat % 64) (by omega)
    have recovered1 : byte1 (a.toNat / 4) (a.toNat % 4 * 16 + b.toNat / 16) = a := by
      simp only [← UInt8.toNat_inj, byte1, UInt8.toNat_ofNat']
      omega
    have recovered2 : byte2 (a.toNat % 4 * 16 + b.toNat / 16) (b.toNat % 16 * 4 + c.toNat / 64) = b := by
      simp only [← UInt8.toNat_inj, byte2, UInt8.toNat_ofNat']
      omega
    have recovered3 : byte3 (b.toNat % 16 * 4 + c.toNat / 64) (c.toNat % 64) = c := by
      simp only [← UInt8.toNat_inj, byte3, UInt8.toNat_ofNat']
      omega
    simp [decode64, first, second, third, last, fourthNotPad, ih, recovered1, recovered2, recovered3]

/- States no RFC rule: proof helper: the characters a byte sequence body can hold. -/
private def binChar (c : Char) : Bool := c.toNat < 128 && c != ':'

private theorem base64Char_binChar (n : Nat) (bound : n < 64) :
    binChar (base64Char n) = true := by
  have checked : ∀ i : Fin 64, binChar (base64Char i.val) = true := by decide +kernel
  exact checked ⟨n, bound⟩

private theorem encode64_binChar (input : List UInt8) : (encode64 input).all binChar = true := by
  fun_induction encode64 input
  case case1 => rfl
  case case2 a =>
    have aBound := UInt8.toNat_lt a
    simp [base64Char_binChar _ (by omega : a.toNat / 4 < 64),
      base64Char_binChar _ (by omega : a.toNat % 4 * 16 < 64), show binChar '=' = true from rfl]
  case case3 a b =>
    have aBound := UInt8.toNat_lt a
    have bBound := UInt8.toNat_lt b
    simp [base64Char_binChar _ (by omega : a.toNat / 4 < 64),
      base64Char_binChar _ (by omega : a.toNat % 4 * 16 + b.toNat / 16 < 64),
      base64Char_binChar _ (by omega : b.toNat % 16 * 4 < 64), show binChar '=' = true from rfl]
  case case4 a b c rest ih =>
    have aBound := UInt8.toNat_lt a
    have bBound := UInt8.toNat_lt b
    have cBound := UInt8.toNat_lt c
    simp [base64Char_binChar _ (by omega : a.toNat / 4 < 64),
      base64Char_binChar _ (by omega : a.toNat % 4 * 16 + b.toNat / 16 < 64),
      base64Char_binChar _ (by omega : b.toNat % 16 * 4 + c.toNat / 64 < 64),
      base64Char_binChar _ (by omega : c.toNat % 64 < 64), ih]

private theorem takeWhile_binary_close (body tail : List Char) (h : body.all binChar = true) :
    takeWhile (· != ':') (body ++ ':' :: tail) = (body, ':' :: tail) := by
  induction body with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, binChar] at h
    simp [takeWhile, h.1.2, ih h.2]

theorem bytes_prefix_roundTrip (value : List UInt8) (wire tail : List Char)
    (encoded : serializeBare (.bytes value) = some wire) :
    bare (wire ++ tail) = some (.bytes value, tail) := by
  simp [serializeBare] at encoded
  subst wire
  have closed := takeWhile_binary_close (encode64 value) tail (encode64_binChar value)
  simp [List.append_assoc, bare.eq_3, closed, decode64_encode64]

theorem encode64_ascii (value : List UInt8) : (encode64 value).all (·.toNat < 128) = true := by
  have valid := encode64_binChar value
  rw [List.all_eq_true] at valid ⊢
  intro c member
  have hc := valid c member
  simp only [binChar, Bool.and_eq_true] at hc
  exact hc.1

theorem bytesItem_roundTrip (value : List UInt8) :
    let field := Field.item ⟨.bytes value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  have valid := encode64_binChar value
  have ascii : (':' :: encode64 value ++ [':']).all (·.toNat < 128) = true := by
    simp [List.all_append, encode64_ascii]
  simp only [serializeBytes, serialize, serializeItem, serializeBare]
  change parseBytes .item (List.map (fun c : Char => UInt8.ofNat c.toNat)
    ((':' :: encode64 value ++ [':']) ++ [])) = some (.item ⟨.bytes value, []⟩)
  simp only [List.append_nil, parseBytes, ascii_octet_roundTrip _ ascii, parse, ascii]
  simp [List.dropWhile, sp, item, bare, takeWhile_binary_close _ [] valid,
    decode64_encode64, parameters]

theorem invalid_field_never_partially_accepted
    (h : parseBytes kind (combine location name lines) = none)
    (r : Receiving kind location name lines result) :
    result = .ignored ∨ result = .malformedMessage := by
  cases r with
  | accepted parsed => simp [Parses, h] at parsed
  | ignored => exact Or.inl rfl
  | malformed => exact Or.inr rfl

/- RFC text (verbatim):
RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.

RFC 9651 4.1:
  4.1.  Serializing Structured Fields

     Given a structure defined in this specification, return an ASCII
     string suitable for use in an HTTP field value.
-/
/-- The observable behavior of a codec providing the unrestricted RFC interface. -/
structure Conforms (read : Kind → List UInt8 → Option Field)
    (write : Field → Option (List UInt8)) : Prop where
  parseComplete : ∀ kind input result, Parses kind input result → read kind input = some result
  parseSound : ∀ kind input result, read kind input = some result → Parses kind input result
  serializeComplete : ∀ value output, Serializes value output → write value = some output
  serializeSound : ∀ value output, write value = some output → Serializes value output

end StructuredFields
