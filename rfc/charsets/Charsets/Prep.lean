import Charsets.Normalize
import Charsets.Data.Ucs
import Charsets.Data.Stringprep

/-!
# String preparation for matching (RFC 4518)

RFC 4518 2: "The following six-step process SHALL be applied to each
presented and attribute value in preparation for character string matching
rule evaluation.

   1) Transcode
   2) Map
   3) Normalize
   4) Prohibit
   5) Check bidi
   6) Insignificant Character Handling

Failure in any step causes the assertion to evaluate to Undefined.

The character repertoire of this process is Unicode 3.2 [Unicode]."

`prepare` is steps 2 to 6 on a string of Unicode code points, and `Match` is
the comparison they exist for. Section numbers are those of RFC 4518; tables
A.1, B.2, C.3, C.4, C.5 and C.8 are those of RFC 3454, which RFC 4518 names.

## What each step is here

* Transcode (2.1) turns a value of an ASN.1 string type into code points.
  PrintableString "values are transcoded directly to Unicode";
  UniversalString, UTF8String and BMPString "need not be transcoded". Those
  are the identity on the characters of `Charsets.Repertoire`. For
  TeletexString "the mapping is left a local matter", so the caller supplies
  it. `prepare` starts from the transcoded string.
* Map (2.2): `map`. The lists of code points mapped to nothing and to SPACE
  are written out in 2.2 and copied here; case folding is Table B.2.
* Normalize (2.3): `nfkc`.
* Prohibit (2.4): `IsProhibited`.
* Check bidi (2.5): "Bidirectional characters are ignored." Nothing to do.
* Insignificant Character Handling (2.6): `insignificant`, for attribute
  values and non-substring assertion values; `substringSpaceHandling` and
  `prepareSubstring`, for substring assertion values.

## The substring example of 2.6.1

The four rules of 2.6.1 for substring assertion values change only the ends
of the string. Its example for an initial substring
(`foo<SPACE>bar<SPACE><SPACE>` gives `<SPACE>foo<SPACE><SPACE>bar<SPACE>`)
also doubles the inner space, which no rule does; its example for an any or
final substring (`foo<SPACE>bar<SPACE>`) agrees with the rules.
`substringSpaceHandling` states the rules, which are the normative text; the
example is introduced with "For instance".
-/

namespace Charsets

open Data

/-! ## Step 2: Map (2.2) -/

/- RFC text (verbatim):
RFC 4518 2.2:
     SOFT HYPHEN (U+00AD) and MONGOLIAN TODO SOFT HYPHEN (U+1806) code
     points are mapped to nothing.  COMBINING GRAPHEME JOINER (U+034F) and
     VARIATION SELECTORs (U+180B-180D, FF00-FE0F) code points are also
     mapped to nothing.  The OBJECT REPLACEMENT CHARACTER (U+FFFC) is
     mapped to nothing.

RFC 4518 2.2:
     All other control code (e.g., Cc) points or code points with a
     control function (e.g., Cf) are mapped to nothing.  The following is
     a complete list of these code points: U+0000-0008, 000E-001F, 007F-
     0084, 0086-009F, 06DD, 070F, 180E, 200C-200F, 202A-202E, 2060-2063,
     206A-206F, FEFF, FFF9-FFFB, 1D173-1D17A, E0001, E0020-E007F.

     ZERO WIDTH SPACE (U+200B) is mapped to nothing.  All other code
-/
/-- The code points 2.2 maps to nothing: SOFT HYPHEN and MONGOLIAN TODO SOFT
HYPHEN; COMBINING GRAPHEME JOINER and the VARIATION SELECTORs; OBJECT
REPLACEMENT CHARACTER; the control codes and code points with a control
function, in the "complete list" of 2.2; ZERO WIDTH SPACE.

RFC 4518 prints the second range of variation selectors as "FF00-FE0F". The
variation selectors are FE00 to FE0F, and Appendix A lists FE00-FE0F. -/
def mappedToNothing : Ranges :=
  [(0x00AD, 0x00AD), (0x1806, 0x1806), (0x034F, 0x034F), (0x180B, 0x180D), (0xFE00, 0xFE0F),
   (0xFFFC, 0xFFFC),
   (0x0000, 0x0008), (0x000E, 0x001F), (0x007F, 0x0084), (0x0086, 0x009F), (0x06DD, 0x06DD),
   (0x070F, 0x070F), (0x180E, 0x180E), (0x200C, 0x200F), (0x202A, 0x202E), (0x2060, 0x2063),
   (0x206A, 0x206F), (0xFEFF, 0xFEFF), (0xFFF9, 0xFFFB), (0x1D173, 0x1D17A), (0xE0001, 0xE0001),
   (0xE0020, 0xE007F),
   (0x200B, 0x200B)]

/- RFC text (verbatim):
RFC 4518 2.2:
     CHARACTER TABULATION (U+0009), LINE FEED (LF) (U+000A), LINE
     TABULATION (U+000B), FORM FEED (FF) (U+000C), CARRIAGE RETURN (CR)
     (U+000D), and NEXT LINE (NEL) (U+0085) are mapped to SPACE (U+0020).

RFC 4518 2.2:
     ZERO WIDTH SPACE (U+200B) is mapped to nothing.  All other code
     points with Separator (space, line, or paragraph) property (e.g., Zs,
     Zl, or Zp) are mapped to SPACE (U+0020).  The following is a complete
     list of these code points: U+0020, 00A0, 1680, 2000-200A, 2028-2029,
     202F, 205F, 3000.
-/
/-- The code points 2.2 maps to SPACE: CHARACTER TABULATION, LINE FEED, LINE
TABULATION, FORM FEED, CARRIAGE RETURN and NEXT LINE; and the code points
with a separator property, in the "complete list" of 2.2. -/
def mappedToSpace : Ranges :=
  [(0x0009, 0x000D), (0x0085, 0x0085),
   (0x0020, 0x0020), (0x00A0, 0x00A0), (0x1680, 0x1680), (0x2000, 0x200A), (0x2028, 0x2029),
   (0x202F, 0x202F), (0x205F, 0x205F), (0x3000, 0x3000)]

/- RFC text (verbatim):
RFC 4518 2.2:
  2.2.  Map

     SOFT HYPHEN (U+00AD) and MONGOLIAN TODO SOFT HYPHEN (U+1806) code
     points are mapped to nothing.  COMBINING GRAPHEME JOINER (U+034F) and
     VARIATION SELECTORs (U+180B-180D, FF00-FE0F) code points are also
     mapped to nothing.  The OBJECT REPLACEMENT CHARACTER (U+FFFC) is
     mapped to nothing.

     CHARACTER TABULATION (U+0009), LINE FEED (LF) (U+000A), LINE
     TABULATION (U+000B), FORM FEED (FF) (U+000C), CARRIAGE RETURN (CR)
     (U+000D), and NEXT LINE (NEL) (U+0085) are mapped to SPACE (U+0020).

     All other control code (e.g., Cc) points or code points with a
     control function (e.g., Cf) are mapped to nothing.  The following is
     a complete list of these code points: U+0000-0008, 000E-001F, 007F-
     0084, 0086-009F, 06DD, 070F, 180E, 200C-200F, 202A-202E, 2060-2063,
     206A-206F, FEFF, FFF9-FFFB, 1D173-1D17A, E0001, E0020-E007F.

     ZERO WIDTH SPACE (U+200B) is mapped to nothing.  All other code
     points with Separator (space, line, or paragraph) property (e.g., Zs,
     Zl, or Zp) are mapped to SPACE (U+0020).  The following is a complete
     list of these code points: U+0020, 00A0, 1680, 2000-200A, 2028-2029,
     202F, 205F, 3000.

     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

     The output is the mapped string.
-/
/-- What one code point maps to. `fold` says whether the matching rule folds
case: "For case ignore, numeric, and stored prefix string matching rules,
characters are case folded per B.2 of [RFC3454]." The three mappings never
meet on one code point (`map_tables_disjoint`), so their order is immaterial. -/
def mapChar (fold : Bool) (c : Nat) : List Nat :=
  if mappedToNothing.contains c then []
  else if mappedToSpace.contains c then [0x20]
  else if fold then (tableB2.find? c).getD [c]
  else [c]

/- RFC text (verbatim):
RFC 4518 2.2:
     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

     The output is the mapped string.
-/
/-- Step 2: "The output is the mapped string." -/
def map (fold : Bool) (s : List Nat) : List Nat := s.flatMap (mapChar fold)

/-! ## Step 4: Prohibit (2.4) -/

/- RFC text (verbatim):
RFC 4518 2.4:
  2.4.  Prohibit

     All Unassigned code points are prohibited.  Unassigned code points
     are listed in Table A.1 of [RFC3454].

     Characters that, per Section 5.8 of [RFC3454], change display
     properties or are deprecated are prohibited.  These characters are
     listed in Table C.8 of [RFC3454].

     Private Use code points are prohibited.  These characters are listed
     in Table C.3 of [RFC3454].

     All non-character code points are prohibited.  These code points are
     listed in Table C.4 of [RFC3454].

     Surrogate codes are prohibited.  These characters are listed in Table
     C.5 of [RFC3454].

     The REPLACEMENT CHARACTER (U+FFFD) code point is prohibited.

     The step fails if the input string contains any prohibited code
     point.  Otherwise, the output is the input string.
-/
/-- A prohibited code point: unassigned (Table A.1); changing display
properties or deprecated (C.8); private use (C.3); a non-character (C.4); a
surrogate code (C.5); or REPLACEMENT CHARACTER. A number above 10FFFF is not
a code point of the repertoire at all. -/
def IsProhibited (c : Nat) : Prop :=
  tableA1.Mem c ∨ tableC8.Mem c ∨ tableC3.Mem c ∨ tableC4.Mem c ∨ tableC5.Mem c ∨
  c = 0xFFFD ∨ 0x10FFFF < c

instance (c : Nat) : Decidable (IsProhibited c) := by unfold IsProhibited; infer_instance

/-! ## Step 6: Insignificant Character Handling (2.6) -/

/- RFC text (verbatim):
RFC 4518 2.6:
  2.6.  Insignificant Character Handling

     In this step, the string is modified to ensure proper handling of
     characters insignificant to the matching rule.  This modification
     differs from matching rule to matching rule.

     Section 2.6.1 applies to case ignore and exact string matching.
     Section 2.6.2 applies to numericString matching.
     Section 2.6.3 applies to telephoneNumber matching.
-/
/-- The three kinds of handling: 2.6.1 "applies to case ignore and exact
string matching", 2.6.2 "to numericString matching", 2.6.3 "to
telephoneNumber matching". -/
inductive Handling where
  | space
  | numeric
  | telephone
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4518 1.6:
     The term "combining mark", as used in this specification, refers to
     any Unicode [Unicode] code point that has a mark property (Mn, Mc,
     Me).  Appendix A provides a definitive list of combining marks.
-/
/-- A combining mark: "Appendix A provides a definitive list of combining
marks" (1.6). -/
def isCombiningMark (c : Nat) : Bool := combiningMarks.contains c

/- RFC text (verbatim):
RFC 4518 2.6.3:
     For the purposes of this section, a hyphen is defined to be a
     HYPHEN-MINUS (U+002D), ARMENIAN HYPHEN (U+058A), HYPHEN (U+2010),
     NON-BREAKING HYPHEN (U+2011), MINUS SIGN (U+2212), SMALL HYPHEN-MINUS
     (U+FE63), or FULLWIDTH HYPHEN-MINUS (U+FF0D) code point followed by

     no combining marks and a space is defined to be the SPACE (U+0020)
     code point followed by no combining marks.
-/
/-- A hyphen of 2.6.3: HYPHEN-MINUS, ARMENIAN HYPHEN, HYPHEN, NON-BREAKING
HYPHEN, MINUS SIGN, SMALL HYPHEN-MINUS or FULLWIDTH HYPHEN-MINUS. -/
def isHyphen (c : Nat) : Bool :=
  [0x002D, 0x058A, 0x2010, 0x2011, 0x2212, 0xFE63, 0xFF0D].contains c

/- RFC text (verbatim):
RFC 4518 2.6.1:
     For the purposes of this section, a space is defined to be the SPACE
     (U+0020) code point followed by no combining marks.

RFC 4518 2.6.2:
     For the purposes of this section, a space is defined to be the SPACE
     (U+0020) code point followed by no combining marks.

RFC 4518 2.6.3:
     For the purposes of this section, a hyphen is defined to be a
     HYPHEN-MINUS (U+002D), ARMENIAN HYPHEN (U+058A), HYPHEN (U+2010),
     NON-BREAKING HYPHEN (U+2011), MINUS SIGN (U+2212), SMALL HYPHEN-MINUS
     (U+FE63), or FULLWIDTH HYPHEN-MINUS (U+FF0D) code point followed by

     no combining marks and a space is defined to be the SPACE (U+0020)
     code point followed by no combining marks.
-/
/-- Each character with whether it is an insignificant one of the kind `p`:
"a space is defined to be the SPACE (U+0020) code point followed by no
combining marks" (2.6.1, 2.6.2), and the same for a hyphen (2.6.3). -/
def flagged (p : Nat → Bool) : List Nat → List (Nat × Bool)
  | [] => []
  | c :: rest => (c, p c && !(rest.head?.any isCombiningMark)) :: flagged p rest

/- RFC text (verbatim):
RFC 4518 2.6.2:
     All spaces are regarded as insignificant and are to be removed.

RFC 4518 2.6.3:
     All hyphens and spaces are considered insignificant and are to be
     removed.
-/
/-- The characters that are not flagged. -/
def unflagged (s : List (Nat × Bool)) : List Nat := (s.filter fun e => !e.2).map (·.1)

/- States no RFC rule: splits a string at flagged characters; used by words. -/
/-- The runs of characters between flagged ones; a run may be empty. -/
def runs : List (Nat × Bool) → List (List Nat)
  | [] => [[]]
  | (c, flag) :: rest =>
    if flag then [] :: runs rest
    else match runs rest with
      | run :: more => (c :: run) :: more
      | [] => [[c]]

/- RFC text (verbatim):
RFC 4518 2.6.1:
     For input strings that are attribute values or non-substring
     assertion values:  If the input string contains no non-space
     character, then the output is exactly two SPACEs.  Otherwise (the
     input string contains at least one non-space character), the string
     is modified such that the string starts with exactly one space
     character, ends with exactly one SPACE character, and any inner
     (non-empty) sequence of space characters is replaced with exactly two
     SPACE characters.  For instance, the input strings
     "foo<SPACE>bar<SPACE><SPACE>", result in the output
     "<SPACE>foo<SPACE><SPACE>bar<SPACE>".
-/
/-- The maximal runs of non-space characters of a string. -/
def words (s : List Nat) : List (List Nat) :=
  (runs (flagged (· == 0x20) s)).filter fun run => !run.isEmpty

/- RFC text (verbatim):
RFC 4518 2.6.1:
     For the purposes of this section, a space is defined to be the SPACE
     (U+0020) code point followed by no combining marks.

         NOTE - The previous steps ensure that the string cannot contain
                any code points in the separator class, other than SPACE
                (U+0020).

     For input strings that are attribute values or non-substring
     assertion values:  If the input string contains no non-space
     character, then the output is exactly two SPACEs.  Otherwise (the
     input string contains at least one non-space character), the string
     is modified such that the string starts with exactly one space
     character, ends with exactly one SPACE character, and any inner
     (non-empty) sequence of space characters is replaced with exactly two
     SPACE characters.  For instance, the input strings
     "foo<SPACE>bar<SPACE><SPACE>", result in the output
     "<SPACE>foo<SPACE><SPACE>bar<SPACE>".
-/
/-- 2.6.1, for attribute values and non-substring assertion values: "If the
input string contains no non-space character, then the output is exactly two
SPACEs. Otherwise (the input string contains at least one non-space
character), the string is modified such that the string starts with exactly
one space character, ends with exactly one SPACE character, and any inner
(non-empty) sequence of space characters is replaced with exactly two SPACE
characters." -/
def spaceHandling (s : List Nat) : List Nat :=
  match words s with
  | [] => [0x20, 0x20]
  | ws => 0x20 :: [0x20, 0x20].intercalate ws ++ [0x20]

/- RFC text (verbatim):
RFC 4517 3.3.30:
  3.3.30.  Substring Assertion

     A value of the Substring Assertion syntax is a sequence of zero, one,
     or more character substrings used as an argument for substring
     extensible matching of character string attribute values; i.e., as
     the matchValue of a MatchingRuleAssertion [RFC4511].  Each substring
     is a string of one or more arbitrary characters from the Universal
     Character Set (UCS) [UCS].  A zero-length substring is not permitted.

     The LDAP-specific encoding of a value of this syntax is defined by
     the following ABNF:

        SubstringAssertion = [ initial ] any [ final ]

        initial  = substring
        any      = ASTERISK *(substring ASTERISK)
        final    = substring
        ASTERISK = %x2A  ; asterisk ("*")

        substring           = 1*substring-character
        substring-character = %x00-29
                              / (%x5C "2A")  ; escaped "*"
                              / %x2B-5B
                              / (%x5C "5C")  ; escaped "\"
                              / %x5D-7F
                              / UTFMB

     Each <substring> of a Substring Assertion value is encoded as a UTF-8
     [RFC3629] string, except that "\" and "*" characters, if they occur
     in the substring, are escaped by a "\" character followed by the two
     hexadecimal digit code for the character.

     The Substring Assertion syntax is used only as the syntax of
     assertion values in the extensible match.  It is not used as an
     attribute syntax, or in the SubstringFilter [RFC4511].

     The LDAP definition for the Substring Assertion syntax is:

        ( 1.3.6.1.4.1.1466.115.121.1.58 DESC 'Substring Assertion' )

     This syntax corresponds to the SubstringAssertion ASN.1 type from
     [X.520].
-/
/-- Which part of a substring assertion a value is (RFC 4517 3.3.30:
`initial`, `any` and `final`). -/
inductive Substring where
  | initial
  | any
  | final
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4518 2.6.1:
     For input strings that are substring assertion values: If the string
     being prepared contains no non-space characters, then the output
     string is exactly one SPACE.  Otherwise, the following steps are
     taken:

     -  If the input string is an initial substring, it is modified to
        start with exactly one SPACE character;

     -  If the input string is an initial or an any substring that ends in
        one or more space characters, it is modified to end with exactly
        one SPACE character;

     -  If the input string is an any or a final substring that starts in
        one or more space characters, it is modified to start with exactly
        one SPACE character; and

     -  If the input string is a final substring, it is modified to end
        with exactly one SPACE character.

     For instance, for the input string "foo<SPACE>bar<SPACE><SPACE>" as
     an initial substring, the output would be
     "<SPACE>foo<SPACE><SPACE>bar<SPACE>".  As an any or final substring,
     the same input would result in "foo<SPACE>bar<SPACE>".

     Appendix B discusses the rationale for the behavior.
-/
/-- 2.6.1, for substring assertion values: "If the string being prepared
contains no non-space characters, then the output string is exactly one
SPACE. Otherwise, the following steps are taken:
- If the input string is an initial substring, it is modified to start with
  exactly one SPACE character;
- If the input string is an initial or an any substring that ends in one or
  more space characters, it is modified to end with exactly one SPACE
  character;
- If the input string is an any or a final substring that starts in one or
  more space characters, it is modified to start with exactly one SPACE
  character; and
- If the input string is a final substring, it is modified to end with
  exactly one SPACE character."
The spaces at each end are replaced; the characters between them are kept
as they are. -/
def substringSpaceHandling (kind : Substring) (s : List Nat) : List Nat :=
  let marked := flagged (· == 0x20) s
  if marked.all (·.2) then [0x20]
  else
    let leading := marked.takeWhile (·.2)
    let rest := marked.dropWhile (·.2)
    let trailing := rest.reverse.takeWhile (·.2)
    let middle := (rest.reverse.dropWhile (·.2)).reverse.map (·.1)
    let start := if kind = .initial || !leading.isEmpty then [0x20] else []
    let finish := if kind = .final || !trailing.isEmpty then [0x20] else []
    start ++ middle ++ finish

/- RFC text (verbatim):
RFC 4518 2.6:
  2.6.  Insignificant Character Handling

     In this step, the string is modified to ensure proper handling of
     characters insignificant to the matching rule.  This modification
     differs from matching rule to matching rule.

     Section 2.6.1 applies to case ignore and exact string matching.
     Section 2.6.2 applies to numericString matching.
     Section 2.6.3 applies to telephoneNumber matching.

RFC 4518 2.6.2:
  2.6.2.  numericString Insignificant Character Handling

     For the purposes of this section, a space is defined to be the SPACE
     (U+0020) code point followed by no combining marks.

     All spaces are regarded as insignificant and are to be removed.

     For example, removal of spaces from the Form KC string:
         "<SPACE><SPACE>123<SPACE><SPACE>456<SPACE><SPACE>"
     would result in the output string:
         "123456"
     and the Form KC string:
         "<SPACE><SPACE><SPACE>"
     would result in the output string:
         "" (an empty string).

RFC 4518 2.6.3:
  2.6.3.  telephoneNumber Insignificant Character Handling

     For the purposes of this section, a hyphen is defined to be a
     HYPHEN-MINUS (U+002D), ARMENIAN HYPHEN (U+058A), HYPHEN (U+2010),
     NON-BREAKING HYPHEN (U+2011), MINUS SIGN (U+2212), SMALL HYPHEN-MINUS
     (U+FE63), or FULLWIDTH HYPHEN-MINUS (U+FF0D) code point followed by

     no combining marks and a space is defined to be the SPACE (U+0020)
     code point followed by no combining marks.

     All hyphens and spaces are considered insignificant and are to be
     removed.

     For example, removal of hyphens and spaces from the Form KC string:
         "<SPACE><HYPHEN>123<SPACE><SPACE>456<SPACE><HYPHEN>"
     would result in the output string:
         "123456"
     and the Form KC string:
         "<HYPHEN><HYPHEN><HYPHEN>"
     would result in the (empty) output string:
         "".
-/
/-- Step 6. 2.6.2: "All spaces are regarded as insignificant and are to be
removed." 2.6.3: "All hyphens and spaces are considered insignificant and
are to be removed." -/
def insignificant : Handling → List Nat → List Nat
  | .space, s => spaceHandling s
  | .numeric, s => unflagged (flagged (· == 0x20) s)
  | .telephone, s => unflagged (flagged (fun c => c == 0x20 || isHyphen c) s)

/-! ## The whole preparation -/

/- RFC text (verbatim):
RFC 4518 2.2:
     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

RFC 4518 2.6:
  2.6.  Insignificant Character Handling

     In this step, the string is modified to ensure proper handling of
     characters insignificant to the matching rule.  This modification
     differs from matching rule to matching rule.

     Section 2.6.1 applies to case ignore and exact string matching.
     Section 2.6.2 applies to numericString matching.
     Section 2.6.3 applies to telephoneNumber matching.
-/
/-- What a matching rule fixes: whether Map folds case, and the handling of
insignificant characters. -/
structure Profile where
  fold : Bool
  handling : Handling
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4518 2.2:
     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

RFC 4518 2.6:
     Section 2.6.1 applies to case ignore and exact string matching.

RFC 5280 7.1:
  7.1.  Internationalized Names in Distinguished Names

     Representation of internationalized names in distinguished names is
     covered in Sections 4.1.2.4, Issuer Name, and 4.1.2.6, Subject Name.
     Standard naming attributes, such as common name, employ the
     DirectoryString type, which supports internationalized names through
     a variety of language encodings.  Conforming implementations MUST
     support UTF8String and PrintableString.  RFC 3280 required only
     binary comparison of attribute values encoded in UTF8String, however,
     this specification requires a more comprehensive handling of
     comparison.  Implementations may encounter certificates and CRLs with
     names encoded using TeletexString, BMPString, or UniversalString, but
     support for these is OPTIONAL.

     Conforming implementations MUST use the LDAP StringPrep profile
     (including insignificant space handling), as specified in [RFC4518],
     as the basis for comparison of distinguished name attributes encoded
     in either PrintableString or UTF8String.  Conforming implementations
     MUST support name comparisons using caseIgnoreMatch.  Support for
     attribute types that use other equality matching rules is optional.

     Before comparing names using the caseIgnoreMatch matching rule,
     conforming implementations MUST perform the six-step string
     preparation algorithm described in [RFC4518] for each attribute of
     type DirectoryString, with the following clarifications:

        *  In step 2, Map, the mapping shall include case folding as
           specified in Appendix B.2 of [RFC3454].

        *  In step 6, Insignificant Character Removal, perform white space
           compression as specified in Section 2.6.1, Insignificant Space
           Handling, of [RFC4518].

     When performing the string preparation algorithm, attributes MUST be
     treated as stored values.

     Comparisons of domainComponent attributes MUST be performed as
     specified in Section 7.3.

     Two naming attributes match if the attribute types are the same and
     the values of the attributes are an exact match after processing with
     the string preparation algorithm.  Two relative distinguished names
     RDN1 and RDN2 match if they have the same number of naming attributes
     and for each naming attribute in RDN1 there is a matching naming
     attribute in RDN2.  Two distinguished names DN1 and DN2 match if they
     have the same number of RDNs, for each RDN in DN1 there is a matching
     RDN in DN2, and the matching RDNs appear in the same order in both
     DNs.  A distinguished name DN1 is within the subtree defined by the

     distinguished name DN2 if DN1 contains at least as many RDNs as DN2,
     and DN1 and DN2 are a match when trailing RDNs in DN1 are ignored.
-/
/-- Case ignore matching: case folded (2.2), insignificant space handling
(2.6.1). This is the preparation RFC 5280 7.1 requires for caseIgnoreMatch:
"In step 2, Map, the mapping shall include case folding as specified in
Appendix B.2 of [RFC3454]"; and RFC 5280 7.1: "In step 6, Insignificant
Character Removal, perform white space compression as specified in Section
2.6.1, Insignificant Space Handling, of [RFC4518]". -/
def Profile.caseIgnore : Profile := ⟨true, .space⟩

/- RFC text (verbatim):
RFC 4518 2.2:
     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

RFC 4518 2.6:
     Section 2.6.1 applies to case ignore and exact string matching.
-/
/-- Exact string matching: not folded (2.2 folds only for "case ignore,
numeric, and stored prefix string matching rules"), insignificant space
handling (2.6.1). -/
def Profile.caseExact : Profile := ⟨false, .space⟩

/- RFC text (verbatim):
RFC 4518 2.2:
     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

RFC 4518 2.6:
     Section 2.6.2 applies to numericString matching.
-/
/-- numericString matching: case folded (2.2), spaces removed (2.6.2). -/
def Profile.numeric : Profile := ⟨true, .numeric⟩

/- RFC text (verbatim):
RFC 4518 2:
  2.  String Preparation

     The following six-step process SHALL be applied to each presented and
     attribute value in preparation for character string matching rule
     evaluation.

        1) Transcode
        2) Map
        3) Normalize
        4) Prohibit
        5) Check bidi
        6) Insignificant Character Handling

     Failure in any step causes the assertion to evaluate to Undefined.

     The character repertoire of this process is Unicode 3.2 [Unicode].

RFC 4518 2.3:
  2.3.  Normalize

     The input string is to be normalized to Unicode Form KC
     (compatibility composed) as described in [UAX15].  The output is the
     normalized string.

RFC 4518 2.4:
     The REPLACEMENT CHARACTER (U+FFFD) code point is prohibited.

     The step fails if the input string contains any prohibited code
     point.  Otherwise, the output is the input string.

RFC 4518 2.5:
  2.5.  Check bidi

     Bidirectional characters are ignored.
-/
/-- Steps 2 to 6 on a transcoded string: the prepared string, or `none` when
the Prohibit step fails. "The step fails if the input string contains any
prohibited code point. Otherwise, the output is the input string." (2.4). No
other step can fail. -/
def prepare (p : Profile) (s : List Nat) : Option (List Nat) :=
  if (nfkc (map p.fold s)).any fun c => decide (IsProhibited c) then none
  else some (insignificant p.handling (nfkc (map p.fold s)))

/- RFC text (verbatim):
RFC 4518 2:
  2.  String Preparation

     The following six-step process SHALL be applied to each presented and
     attribute value in preparation for character string matching rule
     evaluation.

        1) Transcode
        2) Map
        3) Normalize
        4) Prohibit
        5) Check bidi
        6) Insignificant Character Handling

     Failure in any step causes the assertion to evaluate to Undefined.

     The character repertoire of this process is Unicode 3.2 [Unicode].

RFC 4518 2.6.1:
     For input strings that are substring assertion values: If the string
     being prepared contains no non-space characters, then the output
     string is exactly one SPACE.  Otherwise, the following steps are
     taken:

     -  If the input string is an initial substring, it is modified to
        start with exactly one SPACE character;

     -  If the input string is an initial or an any substring that ends in
        one or more space characters, it is modified to end with exactly
        one SPACE character;

     -  If the input string is an any or a final substring that starts in
        one or more space characters, it is modified to start with exactly
        one SPACE character; and

     -  If the input string is a final substring, it is modified to end
        with exactly one SPACE character.

     For instance, for the input string "foo<SPACE>bar<SPACE><SPACE>" as
     an initial substring, the output would be
     "<SPACE>foo<SPACE><SPACE>bar<SPACE>".  As an any or final substring,
     the same input would result in "foo<SPACE>bar<SPACE>".

     Appendix B discusses the rationale for the behavior.
-/
/-- Steps 2 to 6 on a transcoded substring assertion value. Step 6 is the
substring form of 2.6.1 under insignificant space handling; 2.6.2 and 2.6.3
remove their characters from every value alike. -/
def prepareSubstring (p : Profile) (kind : Substring) (s : List Nat) : Option (List Nat) :=
  if (nfkc (map p.fold s)).any fun c => decide (IsProhibited c) then none
  else some (match p.handling with
    | .space => substringSpaceHandling kind (nfkc (map p.fold s))
    | handling => insignificant handling (nfkc (map p.fold s)))

/- RFC text (verbatim):
RFC 4518 2:
  2.  String Preparation

     The following six-step process SHALL be applied to each presented and
     attribute value in preparation for character string matching rule
     evaluation.

        1) Transcode
        2) Map
        3) Normalize
        4) Prohibit
        5) Check bidi
        6) Insignificant Character Handling

     Failure in any step causes the assertion to evaluate to Undefined.

     The character repertoire of this process is Unicode 3.2 [Unicode].

     Note that this six-step process specification is intended to describe
     expected matching behavior.  Implementations are free to use
     alternative processes so long as the matching rule evaluation
     behavior provided is consistent with the behavior described by this
     specification.
-/
/-- Two transcoded values match: both prepare, to the same string. -/
def Match (p : Profile) (a b : List Nat) : Prop :=
  ∃ x, prepare p a = some x ∧ prepare p b = some x

/- RFC text (verbatim):
RFC 4518 2:
     Failure in any step causes the assertion to evaluate to Undefined.
-/
/-- The value of an assertion (RFC 4518 2: "Failure in any step causes the
assertion to evaluate to Undefined"). -/
inductive Outcome where
  | isTrue
  | isFalse
  | undefined
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4518 2:
  2.  String Preparation

     The following six-step process SHALL be applied to each presented and
     attribute value in preparation for character string matching rule
     evaluation.

        1) Transcode
        2) Map
        3) Normalize
        4) Prohibit
        5) Check bidi
        6) Insignificant Character Handling

     Failure in any step causes the assertion to evaluate to Undefined.

     The character repertoire of this process is Unicode 3.2 [Unicode].
-/
/-- The assertion that `a` equals `b` under the rule. -/
def evaluate (p : Profile) (a b : List Nat) : Outcome :=
  match prepare p a, prepare p b with
  | some x, some y => if x = y then .isTrue else .isFalse
  | _, _ => .undefined

end Charsets
