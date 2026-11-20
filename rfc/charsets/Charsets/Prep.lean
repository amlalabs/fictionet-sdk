import Charsets.Normalize
import Charsets.Data.Ucs
import Charsets.Data.Stringprep

/-!
# String preparation for matching (RFC 4518)

RFC 4518 2: "The following six-step process SHALL be applied to each
presented and attribute value in preparation for character string matching
rule evaluation. 1) Transcode 2) Map 3) Normalize 4) Prohibit 5) Check bidi
6) Insignificant Character Handling. Failure in any step causes the assertion
to evaluate to Undefined. The character repertoire of this process is
Unicode 3.2."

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

/-- The code points 2.2 maps to SPACE: CHARACTER TABULATION, LINE FEED, LINE
TABULATION, FORM FEED, CARRIAGE RETURN and NEXT LINE; and the code points
with a separator property, in the "complete list" of 2.2. -/
def mappedToSpace : Ranges :=
  [(0x0009, 0x000D), (0x0085, 0x0085),
   (0x0020, 0x0020), (0x00A0, 0x00A0), (0x1680, 0x1680), (0x2000, 0x200A), (0x2028, 0x2029),
   (0x202F, 0x202F), (0x205F, 0x205F), (0x3000, 0x3000)]

/-- What one code point maps to. `fold` says whether the matching rule folds
case: "For case ignore, numeric, and stored prefix string matching rules,
characters are case folded per B.2 of [RFC3454]." The three mappings never
meet on one code point (`map_tables_disjoint`), so their order is immaterial. -/
def mapChar (fold : Bool) (c : Nat) : List Nat :=
  if mappedToNothing.contains c then []
  else if mappedToSpace.contains c then [0x20]
  else if fold then (tableB2.find? c).getD [c]
  else [c]

/-- Step 2: "The output is the mapped string." -/
def map (fold : Bool) (s : List Nat) : List Nat := s.flatMap (mapChar fold)

/-! ## Step 4: Prohibit (2.4) -/

/-- A prohibited code point: unassigned (Table A.1); changing display
properties or deprecated (C.8); private use (C.3); a non-character (C.4); a
surrogate code (C.5); or REPLACEMENT CHARACTER. A number above 10FFFF is not
a code point of the repertoire at all. -/
def IsProhibited (c : Nat) : Prop :=
  tableA1.Mem c ∨ tableC8.Mem c ∨ tableC3.Mem c ∨ tableC4.Mem c ∨ tableC5.Mem c ∨
  c = 0xFFFD ∨ 0x10FFFF < c

instance (c : Nat) : Decidable (IsProhibited c) := by unfold IsProhibited; infer_instance

/-! ## Step 6: Insignificant Character Handling (2.6) -/

/-- The three kinds of handling: 2.6.1 "applies to case ignore and exact
string matching", 2.6.2 "to numericString matching", 2.6.3 "to
telephoneNumber matching". -/
inductive Handling where
  | space
  | numeric
  | telephone
  deriving DecidableEq, Repr

/-- A combining mark: "Appendix A provides a definitive list of combining
marks" (1.6). -/
def isCombiningMark (c : Nat) : Bool := combiningMarks.contains c

/-- A hyphen of 2.6.3: HYPHEN-MINUS, ARMENIAN HYPHEN, HYPHEN, NON-BREAKING
HYPHEN, MINUS SIGN, SMALL HYPHEN-MINUS or FULLWIDTH HYPHEN-MINUS. -/
def isHyphen (c : Nat) : Bool :=
  [0x002D, 0x058A, 0x2010, 0x2011, 0x2212, 0xFE63, 0xFF0D].contains c

/-- Each character with whether it is an insignificant one of the kind `p`:
"a space is defined to be the SPACE (U+0020) code point followed by no
combining marks" (2.6.1, 2.6.2), and the same for a hyphen (2.6.3). -/
def flagged (p : Nat → Bool) : List Nat → List (Nat × Bool)
  | [] => []
  | c :: rest => (c, p c && !(rest.head?.any isCombiningMark)) :: flagged p rest

/-- The characters that are not flagged. -/
def unflagged (s : List (Nat × Bool)) : List Nat := (s.filter fun e => !e.2).map (·.1)

/-- The runs of characters between flagged ones; a run may be empty. -/
def runs : List (Nat × Bool) → List (List Nat)
  | [] => [[]]
  | (c, flag) :: rest =>
    if flag then [] :: runs rest
    else match runs rest with
      | run :: more => (c :: run) :: more
      | [] => [[c]]

/-- The maximal runs of non-space characters of a string. -/
def words (s : List Nat) : List (List Nat) :=
  (runs (flagged (· == 0x20) s)).filter fun run => !run.isEmpty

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

/-- Which part of a substring assertion a value is (RFC 4517 3.3.30:
`initial`, `any` and `final`). -/
inductive Substring where
  | initial
  | any
  | final
  deriving DecidableEq, Repr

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

/-- Step 6. 2.6.2: "All spaces are regarded as insignificant and are to be
removed." 2.6.3: "All hyphens and spaces are considered insignificant and
are to be removed." -/
def insignificant : Handling → List Nat → List Nat
  | .space, s => spaceHandling s
  | .numeric, s => unflagged (flagged (· == 0x20) s)
  | .telephone, s => unflagged (flagged (fun c => c == 0x20 || isHyphen c) s)

/-! ## The whole preparation -/

/-- What a matching rule fixes: whether Map folds case, and the handling of
insignificant characters. -/
structure Profile where
  fold : Bool
  handling : Handling
  deriving DecidableEq, Repr

/-- Case ignore matching: case folded (2.2), insignificant space handling
(2.6.1). This is the preparation RFC 5280 7.1 requires for caseIgnoreMatch:
"In step 2, Map, the mapping shall include case folding as specified in
Appendix B.2 of [RFC3454]. In step 6 ... perform white space compression as
specified in Section 2.6.1". -/
def Profile.caseIgnore : Profile := ⟨true, .space⟩

/-- Exact string matching: not folded (2.2 folds only for "case ignore,
numeric, and stored prefix string matching rules"), insignificant space
handling (2.6.1). -/
def Profile.caseExact : Profile := ⟨false, .space⟩

/-- numericString matching: case folded (2.2), spaces removed (2.6.2). -/
def Profile.numeric : Profile := ⟨true, .numeric⟩

/-- Steps 2 to 6 on a transcoded string: the prepared string, or `none` when
the Prohibit step fails. "The step fails if the input string contains any
prohibited code point. Otherwise, the output is the input string." (2.4). No
other step can fail. -/
def prepare (p : Profile) (s : List Nat) : Option (List Nat) :=
  if (nfkc (map p.fold s)).any fun c => decide (IsProhibited c) then none
  else some (insignificant p.handling (nfkc (map p.fold s)))

/-- Steps 2 to 6 on a transcoded substring assertion value. Step 6 is the
substring form of 2.6.1 under insignificant space handling; 2.6.2 and 2.6.3
remove their characters from every value alike. -/
def prepareSubstring (p : Profile) (kind : Substring) (s : List Nat) : Option (List Nat) :=
  if (nfkc (map p.fold s)).any fun c => decide (IsProhibited c) then none
  else some (match p.handling with
    | .space => substringSpaceHandling kind (nfkc (map p.fold s))
    | handling => insignificant handling (nfkc (map p.fold s)))

/-- Two transcoded values match: both prepare, to the same string. -/
def Match (p : Profile) (a b : List Nat) : Prop :=
  ∃ x, prepare p a = some x ∧ prepare p b = some x

/-- The value of an assertion (RFC 4518 2: "Failure in any step causes the
assertion to evaluate to Undefined"). -/
inductive Outcome where
  | isTrue
  | isFalse
  | undefined
  deriving DecidableEq, Repr

/-- The assertion that `a` equals `b` under the rule. -/
def evaluate (p : Profile) (a b : List Nat) : Outcome :=
  match prepare p a, prepare p b with
  | some x, some y => if x = y then .isTrue else .isFalse
  | _, _ => .undefined

end Charsets
