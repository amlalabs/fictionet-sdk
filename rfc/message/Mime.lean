/-! # MIME entities and header extensions -/
namespace Mime

/- RFC 2045 §1, verbatim:
   can include RFC 822 comments, which have no semantic content and
   should be ignored during MIME processing.
-/
/-- Removing comments preserves the meaning of a structured MIME field
to which the comment rule applies. -/
def Comments {α : Type} (meaning : String → α) (withComments withoutComments : String) : Prop :=
  meaning withComments = meaning withoutComments

/- RFC 2045 §4, verbatim:
   MIME-Version: 1.0
-/
/-- A MIME message has version 1.0. Comments have been removed. -/
def Version (values : List String) : Prop := values = ["1.0"]

/- RFC 2045 §5.2, verbatim:
   Content-type: text/plain; charset=us-ascii
-/
/-- Absent a type, use ASCII text, except in a digest. -/
def defaultType (digest : Bool) : String :=
  if digest then "message/rfc822" else "text/plain; charset=us-ascii"

/- RFC 2045 §2.8, verbatim:
   As with "7bit data" CR and LF octets only occur as part
   of CRLF line separation sequences and no NULs are allowed.
-/
/-- Each line of unencoded data must fit. Seven bit data has a smaller alphabet. -/
def Identity (seven : Bool) (lines : List (List UInt8)) : Prop :=
  ∀ line ∈ lines, line.length ≤ 998 ∧ ∀ c ∈ line,
    c ≠ 0 ∧ c ≠ 13 ∧ c ≠ 10 ∧ (seven = true → c < 128)

/- RFC 2045 §6.7, verbatim:
   Any TAB (HT) or SPACE characters
   on an encoded line MUST thus be followed on that line
   by a printable character.
-/
/-- Quoted printable cannot end a line with literal space or tab. -/
def PrintableLine (xs : List UInt8) : Prop :=
  xs.length ≤ 76 ∧ xs.getLast? ≠ some 32 ∧ xs.getLast? ≠ some 9

/- RFC 2045 §6.8, verbatim:
   The encoded output stream must be represented in lines of no more
   than 76 characters each.  All line breaks or other characters not
   found in Table 1 must be ignored by decoding software.
-/
/-- Keep just the alphabet and pad for decoding. The line limit is on output. -/
def Base64 (alphabet : UInt8 → Bool) (input digits : List UInt8)
    (output : List (List UInt8)) : Prop :=
  digits = input.filter alphabet ∧ ∀ line ∈ output, line.length ≤ 76

/- RFC 2046 §4.1.1, verbatim:
   The canonical form of any MIME "text" subtype MUST always represent a
   line break as a CRLF sequence.
-/
/-- Canonical text joins lines with CRLF, with no other CR or LF. -/
def Text (wire : List UInt8) : Prop :=
  ∃ lines : List (List UInt8), wire = List.intercalate [13,10] lines ∧
    ∀ line ∈ lines, 13 ∉ line ∧ 10 ∉ line

/- RFC 2046 §5.1, verbatim:
   delimiter MUST NOT appear inside any of the encapsulated parts, on a
   line by itself or as the prefix of any line.
-/
/-- Even a longer delimiter with this prefix would end an enclosing part. -/
def Boundary (token : String) (partLines : List String) : Prop :=
  1 ≤ token.length ∧ token.length ≤ 70 ∧ ¬token.endsWith " " ∧
  ∀ line ∈ partLines, ¬line.startsWith ("--" ++ token)

/- RFC 2046 §5.1.1, verbatim:
   the initial CRLF is considered to be attached
   to the boundary delimiter line rather than part of the preceding
   part.
-/
/-- A delimiter takes the preceding CRLF. The closing one has two extra hyphens. -/
def delimiter (token : String) (last : Bool) : String :=
  "\r\n--" ++ token ++ if last then "--" else ""

/- RFC 2046 §5.1.2, verbatim:
   implementations are therefore required to recognize outer level
   boundary markers at ANY level of inner nesting.
-/
/-- An outer boundary ends any still open descendants. -/
def Closes (stack closed : List String) (marker : String) : Prop :=
  ∃ inner outer, stack = inner ++ marker :: outer ∧ closed = inner ++ [marker]

/- RFC 2047 §2, verbatim:
   An 'encoded-word' may not be more than 75 characters long, including
   'charset', 'encoding', 'encoded-text', and delimiters.
-/
/-- Each word fits on a single line and contains no literal whitespace. -/
def Word (wire : List UInt8) (lineWidth : Nat) : Prop :=
  wire.length ≤ 75 ∧ lineWidth ≤ 76 ∧ ∀ c ∈ wire, 33 ≤ c ∧ c ≤ 126

/- RFC 2047 §5, verbatim:
   Each 'encoded-word' MUST represent an integral number of characters.
-/
/-- Each word decodes independently to whole characters. -/
def Whole (decode : String → Option String) (words : List String) : Prop :=
  ∀ word ∈ words, ∃ s, decode word = some s

/- RFC 2047 §5, verbatim:
   An 'encoded-word' MUST NOT appear in any portion of an 'addr-spec'.
-/
/-- Restrict encoded words to permitted positions. -/
def Position (unstructured phrase comment received quoted addrSpec parameter : Prop) : Prop :=
  (unstructured ∨ phrase ∨ comment) ∧ ¬received ∧ ¬quoted ∧ ¬addrSpec ∧ ¬parameter

/- RFC 2047 §6.2, verbatim:
   'encoded-word's, any 'linear-white-space' that separates a pair of
   adjacent 'encoded-word's is ignored.
-/
/-- Display adjacent decoded words without their intervening white space. -/
def display (words : List String) : String := String.join words

/- RFC 2183 §2, verbatim:
   Parameter values longer than 78
   characters, or which contain non-ASCII characters, MUST be encoded as
   specified in [RFC 2184].
-/
/-- Long and non-ASCII values use extended parameters. -/
def Parameter (s : String) (extended : Prop) : Prop :=
  (s.length > 78 ∨ s.utf8ByteSize ≠ s.length) → extended

/- RFC 2183 §2, verbatim:
   numeric timezones (+HHMM or -HHMM) MUST be used
-/
/-- Creation, modification and read times are quoted dates with numeric offsets. -/
def ParameterDate (dateWithOffset : String → Prop) (wire : String) : Prop :=
  ∃ date, dateWithOffset date ∧ wire = "\"" ++ date ++ "\""

/- RFC 2231 §3, verbatim:
   The count
   starts at 0 and increments by 1 for each subsequent section of the
   parameter value.  Decimal values are used and neither leading zeroes
   nor gaps in the sequence are allowed.
-/
/-- Wire order is irrelevant. Join the decoded segments in numeric order. -/
def Continuation (pieces : List (String × List UInt8)) (value : List UInt8) : Prop :=
  ∃ ordered : List (List UInt8), ordered ≠ [] ∧
    pieces.Perm (ordered.zipIdx.map fun (xs,i) => (toString i, xs)) ∧ value = ordered.flatten

/- RFC 2231 §4.1, verbatim:
   If the first segment of a continued parameter value is
   encoded the language and character set field delimiters
   MUST be present even when the fields are left blank.
-/
/-- A first encoded segment carries both delimiters, even for empty metadata. -/
def First (charset language data value : String) : Prop :=
  value = charset ++ "'" ++ language ++ "'" ++ data

/- RFC 2045 §6.4, verbatim:
   If an entity is
   of type "multipart" the Content-Transfer-Encoding is not permitted to
   have any value other than "7bit", "8bit" or "binary".
-/
/-- An entire multipart cannot be wrapped in a transfer transformation. -/
def MultipartEncoding (encoding : String) : Prop :=
  encoding ∈ ["7bit","8bit","binary"]

/- RFC 2045 §6.7, verbatim:
   transport-padding := *LWSP-char
-/
/-- Composers omit transport padding. Receivers tolerate added horizontal space. -/
def Padding (composing : Prop) (padding : List UInt8) : Prop :=
  (composing → padding = []) ∧ ∀ c ∈ padding, c = 32 ∨ c = 9

/- RFC 2047 §6.3, verbatim:
   MUST NOT prevent the display or handling of a message because an
   'encoded-word' is incorrectly formed.
-/
/-- Malformation alone does not make a message undisplayable. -/
def MalformedWord (otherwiseDisplayable canDisplay : Prop) : Prop :=
  otherwiseDisplayable → canDisplay

/- RFC 2183 §2.2, verbatim:
   their
   display should not be automatic, but contingent upon some further
   action of the user.
-/
/-- Recommended treatment of an attachment. -/
def Attachment (shown requested : Prop) : Prop := shown → requested

/- RFC 2183 §2.3, verbatim:
   The receiving MUA SHOULD NOT respect any directory path information
   that may seem to be present in the filename parameter.
-/
/-- The sender's path is not a directory selection. -/
def FileDestination (chosenDirectory savedDirectory : String) : Prop :=
  savedDirectory = chosenDirectory

end Mime
