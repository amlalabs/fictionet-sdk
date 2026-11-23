import Charsets.Punycode

/-!
# IDNA2008 labels (RFC 5890, RFC 5891, RFC 5892, RFC 5893)

RFC 9549 obsoletes RFC 8399 and updates RFC 5280 section 7. Its purpose,
in RFC 9549 1: "to provide alignment with the 2008 specification for
Internationalized Domain Names (IDNs)". RFC 9549 1 goes on: "An IDN in
Unicode (native character) form contains at least one U-label [RFC5890].
IDNs are carried in certificates in ACE-encoded form. That is, all
U-labels within an IDN are converted to A-labels. Conversion of a U-label
to an A-label is described in [RFC5891]." This file states the
terms that sentence uses: LDH, NR-LDH and XN-labels (RFC 5890 2.3.1), the
derived property of each code point (RFC 5892 2 and 3), the contextual
rules (RFC 5892 Appendix A), the Bidi rule (RFC 5893 2), the U-label (RFC
5890 2.3.2.1, RFC 5891 4.1 to 4.2.4) and the A-label with its conversion
(RFC 5890 2.3.2.1, RFC 5891 4.4).

| Source | Rule | Stated by |
| --- | --- | --- |
| RFC 5890 2.3.1 | LDH label, R-LDH, XN-label, NR-LDH | `IsLdhLabel`, `IsRldhLabel`, `IsXnLabel`, `IsNrLdhLabel` |
| RFC 5892 2.1 to 2.10 | categories A to J | `Ucd.LetterDigits`, `Ucd.Unstable`, `Ucd.IgnorableProperties`, `Ucd.IgnorableBlocks`, `IsLdhCodePoint`, `exceptions`, `backwardCompatible`, `Ucd.JoinControl`, `Ucd.OldHangulJamo`, `Ucd.Unassigned` |
| RFC 5892 3 | the derived property value | `Ucd.derived` |
| RFC 5892 Appendix A | contextual rules, Undefined before the first or after the last character | `Ucd.ContextRule`, `Ucd.HasContextRule` |
| RFC 5893 2 | the six conditions of the Bidi rule | `Ucd.BidiRule` |
| RFC 5893 1.4 | RTL label, Bidi domain name | `Ucd.IsRtlLabel`, `Ucd.IsBidiDomainName` |
| RFC 5891 4.1 | input in NFC | `Ucd.ULabel` |
| RFC 5891 4.2.2 | no DISALLOWED or UNASSIGNED code point | `Ucd.ULabel` |
| RFC 5891 4.2.3.1 | no "--" in positions 3 and 4, no leading or trailing hyphen | `Ucd.HyphenOk` |
| RFC 5891 4.2.3.2 | no leading combining mark | `Ucd.LeadingCombiningMark` |
| RFC 5891 4.2.3.3 | each CONTEXTJ or CONTEXTO code point has a rule, and the rule gives True | `Ucd.ContextOk` |
| RFC 5891 4.2.3.4 | a label with right-to-left characters meets the Bidi rule | `Ucd.ULabel` |
| RFC 5891 4.2.4; RFC 5890 2.3.2.1 | U-label: non-ASCII, the tests above, at most 63 characters as ACE, symmetric | `Ucd.ULabel` |
| RFC 5891 4.4; RFC 5890 2.3.2.1 | A-label: "xn--" and the Punycode encoding of a U-label | `ace`, `Ucd.ALabelOf`, `Ucd.ALabel` |
| RFC 5893 2 (labels in Bidi domain names) | every label of a Bidi domain name meets the Bidi rule | `Ucd.BidiDomainOk` |

## The Unicode version is a parameter

RFC 5892 1: the document "defines an algorithm for determining a derived
property value. It specifies a procedure, and not a table, of code points so
that the algorithm can be used to determine code point sets independent of
the version of Unicode that is in use". RFC 5892 4: "The list of code points
that can be found in Appendix B is non-normative. Sections 2 and 3 are
normative". RFC 5891 5.4 adds that "the application must use a list of
unassigned characters that is matched to the version of Unicode that is being
used for the other requirements in this section".

So every rule here is stated over `Ucd`: the Unicode Character Database of
the one version an implementation uses, with the properties and operations
these RFCs name (General_Category, Default_Ignorable_Code_Point, White_Space,
Noncharacter_Code_Point, Join_Control, Block, Hangul_Syllable_Type,
Canonical_Combining_Class, Script, Joining_Type, Bidi_Class, toNFKC,
toCaseFold, and NFC). The data of a particular version are not in this
package: `Charsets.Data` holds Unicode 3.2 normalization data only, and
IDNA2008 starts at Unicode 5.2. RFC 5892 2.7 BackwardCompatible is empty;
RFC 6452 (Unicode 6.0) left it empty, and RFC 8753 and RFC 9233 change the
review process and report later versions without adding entries.

Lookup (RFC 5891 5) is not stated: certificates store names (RFC 5280 7,
as updated by RFC 9549), which is registration-side conversion, RFC 5891 4.
-/

namespace Charsets.Idna

open Charsets.Punycode

/-! ## Unicode properties the rules use -/

/- RFC text (verbatim):
RFC 5892 2.1:
   A: General_Category(cp) is in {Ll, Lu, Lo, Nd, Lm, Mn, Mc}

RFC 5892 2.10:
   J: General_Category(cp) is in {Cn} and
      Noncharacter_Code_Point(cp) = False
-/
/-- Values of the Unicode General_Category property. -/
inductive GeneralCategory where
  | Lu | Ll | Lt | Lm | Lo | Mn | Mc | Me | Nd | Nl | No | Pc | Pd | Ps | Pe | Pi | Pf | Po
  | Sm | Sc | Sk | So | Zs | Zl | Zp | Cc | Cf | Cs | Co | Cn
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5892 2.9:
   I: Hangul_Syllable_Type(cp) is in {L, V, T}
-/
/-- Values of the Unicode Hangul_Syllable_Type property (NA: not applicable). -/
inductive HangulSyllableType where
  | L | V | T | LV | LVT | NA
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5892 2.4:
   D: Block(cp) is in {Combining Diacritical Marks for Symbols,
                       Musical Symbols, Ancient Greek Musical Notation}
-/
/-- The Unicode blocks a rule names; every other block is `other`. -/
inductive Block where
  | combiningDiacriticalMarksForSymbols
  | musicalSymbols
  | ancientGreekMusicalNotation
  | other
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5892 A.4:
      If Script(After(cp)) .eq.  Greek Then True;

RFC 5892 A.5:
      If Script(Before(cp)) .eq.  Hebrew Then True;

RFC 5892 A.7:
         If Script(cp) .in. {Hiragana, Katakana, Han} Then True;
-/
/-- The values of the Unicode Script property a rule names; every other
script is `other`. -/
inductive Script where
  | greek | hebrew | hiragana | katakana | han | other
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5892 A.1:
      If RegExpMatch((Joining_Type:{L,D})(Joining_Type:T)*\u200C

         (Joining_Type:T)*(Joining_Type:{R,D})) Then True;
-/
/-- Values of the Unicode Joining_Type property. -/
inductive JoiningType where
  | U | L | R | D | C | T
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5893 2:
   1.  The first character must be a character with Bidi property L, R,
       or AL.  If it has the R or AL property, it is an RTL label; if it
       has the L property, it is an LTR label.

   2.  In an RTL label, only characters with the Bidi properties R, AL,
       AN, EN, ES, CS, ET, ON, BN, or NSM are allowed.

   3.  In an RTL label, the end of the label must be a character with
       Bidi property R, AL, EN, or AN, followed by zero or more
       characters with Bidi property NSM.

   4.  In an RTL label, if an EN is present, no AN may be present, and
       vice versa.

   5.  In an LTR label, only characters with the Bidi properties L, EN,
       ES, CS, ET, ON, BN, or NSM are allowed.

   6.  In an LTR label, the end of the label must be a character with
       Bidi property L or EN, followed by zero or more characters with
-/
/-- Values of the Unicode Bidi_Class property. -/
inductive BidiClass where
  | L | R | AL | EN | ES | ET | AN | CS | NSM | BN | B | S | WS | ON
  | LRE | LRO | RLE | RLO | PDF | LRI | RLI | FSI | PDI
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5892 2:
   In the following specification of categories, the operation that
   returns the value of a particular Unicode character property for a
   code point is designated by using the formal name of that property
   (from PropertyAliases.txt) followed by '(cp)'.  For example, the
   value of the General_Category property for a code point is indicated
   by General_Category(cp).

RFC 5892 2.2:
   The toCaseFold() operation is defined in Section 3.13 of The Unicode
   Standard [Unicode].

   The toNFKC() operation returns the code point in normalization form
   KC.  For more information, see Section 5 of Unicode Standard Annex

RFC 5892 A:
   Script(cp) returns the value of the Unicode Script property, as
   defined in Scripts.txt in the Unicode Character Database.

RFC 5891 5.4:
      This requirement means that the application must use a list of
      unassigned characters that is matched to the version of Unicode
      that is being used for the other requirements in this section.  It
      is not required that the application know which version of Unicode
      is being used; that information might be part of the operating
      environment in which the application is running.
-/
/-- The Unicode Character Database of the version an implementation uses:
the properties and operations RFC 5891, RFC 5892 and RFC 5893 name. `toNFC`
is normalization to Form C (RFC 5890 2.3.2.1, RFC 5891 4.1). -/
structure Ucd where
  generalCategory : Nat → GeneralCategory
  defaultIgnorableCodePoint : Nat → Bool
  whiteSpace : Nat → Bool
  noncharacterCodePoint : Nat → Bool
  joinControl : Nat → Bool
  block : Nat → Block
  hangulSyllableType : Nat → HangulSyllableType
  canonicalCombiningClass : Nat → Nat
  script : Nat → Script
  joiningType : Nat → JoiningType
  bidiClass : Nat → BidiClass
  toNFKC : List Nat → List Nat
  toCaseFold : List Nat → List Nat
  toNFC : List Nat → List Nat

/-! ## Labels of the DNS (RFC 5890 2.3.1) -/

/- No RFC rule: ASCII letters and digits. -/
def IsLetterDigit (c : Nat) : Prop :=
  (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨ (0x30 ≤ c ∧ c ≤ 0x39)

/- No RFC rule: ASCII lowercase of one code point. -/
def asciiLower (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 0x20 else c

/- RFC text (verbatim):
RFC 5890 2.3.1:
   This is the classical label form used, albeit with some additional
   restrictions, in hostnames [RFC0952].  Its syntax is identical to
   that described as the "preferred name syntax" in Section 3.5 of RFC
   1034 [RFC1034] as modified by RFC 1123 [RFC1123].  Briefly, it is a

   string consisting of ASCII letters, digits, and the hyphen with the
   further restriction that the hyphen cannot appear at the beginning or
   end of the string.  Like all DNS labels, its total length must not
   exceed 63 octets.
-/
/-- An LDH label: ASCII letters, digits and hyphens, not starting or ending
with a hyphen, 1 to 63 octets. -/
def IsLdhLabel (l : List Nat) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 63 ∧ (∀ c ∈ l, IsLetterDigit c ∨ c = 0x2D) ∧
    l.head? ≠ some 0x2D ∧ l.getLast? ≠ some 0x2D

/- RFC text (verbatim):
RFC 5890 2.3.1:
   To facilitate clear description, two new subsets of LDH labels are
   created by the introduction of IDNA.  These are called Reserved LDH
   labels (R-LDH labels) and Non-Reserved LDH labels (NR-LDH labels).
   Reserved LDH labels, known as "tagged domain names" in some other
   contexts, have the property that they contain "--" in the third and
   fourth characters but which otherwise conform to LDH label rules.
   Only a subset of the R-LDH labels can be used in IDNA-aware
   applications.  That subset consists of the class of labels that begin
   with the prefix "xn--" (case independent), but otherwise conform to
   the rules for LDH labels.  That subset is called "XN-labels" in this
   set of documents.  XN-labels are further divided into those whose
   remaining characters (after the "xn--") are valid output of the
   Punycode algorithm [RFC3492] and those that are not (see below).  The
   XN-labels that are valid Punycode output are known as "A-labels" if
   they also meet the other criteria for IDNA-validity described below.
   Because LDH labels (and, indeed, any DNS label) must not be more than
   63 octets in length, the portion of an XN-label derived from the
   Punycode algorithm is limited to no more than 59 ASCII characters.
   Non-Reserved LDH labels are the set of valid LDH labels that do not
   have "--" in the third and fourth positions.
-/
/-- A Reserved LDH label: an LDH label with "--" in the third and fourth
characters. -/
def IsRldhLabel (l : List Nat) : Prop := IsLdhLabel l ∧ l[2]? = some 0x2D ∧ l[3]? = some 0x2D

/- RFC text (verbatim):
RFC 5890 2.3.1:
   To facilitate clear description, two new subsets of LDH labels are
   created by the introduction of IDNA.  These are called Reserved LDH
   labels (R-LDH labels) and Non-Reserved LDH labels (NR-LDH labels).
   Reserved LDH labels, known as "tagged domain names" in some other
   contexts, have the property that they contain "--" in the third and
   fourth characters but which otherwise conform to LDH label rules.
   Only a subset of the R-LDH labels can be used in IDNA-aware
   applications.  That subset consists of the class of labels that begin
   with the prefix "xn--" (case independent), but otherwise conform to
   the rules for LDH labels.  That subset is called "XN-labels" in this
   set of documents.  XN-labels are further divided into those whose
   remaining characters (after the "xn--") are valid output of the
   Punycode algorithm [RFC3492] and those that are not (see below).  The
   XN-labels that are valid Punycode output are known as "A-labels" if
   they also meet the other criteria for IDNA-validity described below.
   Because LDH labels (and, indeed, any DNS label) must not be more than
   63 octets in length, the portion of an XN-label derived from the
   Punycode algorithm is limited to no more than 59 ASCII characters.
   Non-Reserved LDH labels are the set of valid LDH labels that do not
   have "--" in the third and fourth positions.
-/
/-- An XN-label: an LDH label that begins with "xn--", case independent. -/
def IsXnLabel (l : List Nat) : Prop := IsLdhLabel l ∧ (l.take 4).map asciiLower = ascii "xn--"

/- RFC text (verbatim):
RFC 5890 2.3.1:
   To facilitate clear description, two new subsets of LDH labels are
   created by the introduction of IDNA.  These are called Reserved LDH
   labels (R-LDH labels) and Non-Reserved LDH labels (NR-LDH labels).
   Reserved LDH labels, known as "tagged domain names" in some other
   contexts, have the property that they contain "--" in the third and
   fourth characters but which otherwise conform to LDH label rules.
   Only a subset of the R-LDH labels can be used in IDNA-aware
   applications.  That subset consists of the class of labels that begin
   with the prefix "xn--" (case independent), but otherwise conform to
   the rules for LDH labels.  That subset is called "XN-labels" in this
   set of documents.  XN-labels are further divided into those whose
   remaining characters (after the "xn--") are valid output of the
   Punycode algorithm [RFC3492] and those that are not (see below).  The
   XN-labels that are valid Punycode output are known as "A-labels" if
   they also meet the other criteria for IDNA-validity described below.
   Because LDH labels (and, indeed, any DNS label) must not be more than
   63 octets in length, the portion of an XN-label derived from the
   Punycode algorithm is limited to no more than 59 ASCII characters.
   Non-Reserved LDH labels are the set of valid LDH labels that do not
   have "--" in the third and fourth positions.
-/
/-- A Non-Reserved LDH label: an LDH label that is not an R-LDH label. -/
def IsNrLdhLabel (l : List Nat) : Prop := IsLdhLabel l ∧ ¬ (l[2]? = some 0x2D ∧ l[3]? = some 0x2D)

/-! ## Categories (RFC 5892 2) -/

namespace Ucd

variable (U : Ucd)

/- RFC text (verbatim):
RFC 5892 2.1:
   A: General_Category(cp) is in {Ll, Lu, Lo, Nd, Lm, Mn, Mc}

   These rules identify characters commonly used in mnemonics and often
   informally described as "language characters".  In general, only code
   points assigned to this category are suitable for use in IDN.

   For more information, see Section 4.5 of The Unicode Standard
   [Unicode].

   The categories used in this rule are:

   o  Ll - Lowercase_Letter

   o  Lu - Uppercase_Letter

   o  Lo - Other_Letter

   o  Nd - Decimal_Number

   o  Lm - Modifier_Letter

   o  Mn - Nonspacing_Mark

   o  Mc - Spacing_Mark
-/
/-- A, LetterDigits. -/
def LetterDigits (cp : Nat) : Prop :=
  U.generalCategory cp ∈ [.Ll, .Lu, .Lo, .Nd, .Lm, .Mn, .Mc]

/- RFC text (verbatim):
RFC 5892 2.2:
   B: toNFKC(toCaseFold(toNFKC(cp))) != cp

   This category is used to group the characters that are not stable
   under Normalization Form K (NFKC) and case folding.  In general,
   these code points are not suitable for use for IDN.

   The toCaseFold() operation is defined in Section 3.13 of The Unicode
   Standard [Unicode].

   The toNFKC() operation returns the code point in normalization form
   KC.  For more information, see Section 5 of Unicode Standard Annex
   #15 [TR15].

   It should be noted that NFKC is used, although Normalization Form C
   (NFC) is used in the "IDNA Protocol" document [RFC5891].
-/
/-- B, Unstable. -/
def Unstable (cp : Nat) : Prop := U.toNFKC (U.toCaseFold (U.toNFKC [cp])) ≠ [cp]

/- RFC text (verbatim):
RFC 5892 2.3:
   C: Default_Ignorable_Code_Point(cp) = True or
      White_Space(cp) = True or
      Noncharacter_Code_Point(cp) = True

   This category is used to group code points that are not recommended
   for use in identifiers.  In general, these code points are not
   suitable for use in an IDN.

   The definition for Default_Ignorable_Code_Point can be found in
   DerivedCoreProperties.txt [DerivedCoreProperties] and is at the time
   of Unicode 5.2:

   Other_Default_Ignorable_Code_Point + Cf (Format characters)
   + Variation_Selector - White_Space - FFF9..FFFB (Annotation
   Characters) - 0600..0603, 06DD, 070F (exceptional Cf characters
   that should be visible)
-/
/-- C, IgnorableProperties. -/
def IgnorableProperties (cp : Nat) : Prop :=
  U.defaultIgnorableCodePoint cp = true ∨ U.whiteSpace cp = true ∨ U.noncharacterCodePoint cp = true

/- RFC text (verbatim):
RFC 5892 2.4:
   D: Block(cp) is in {Combining Diacritical Marks for Symbols,
                       Musical Symbols, Ancient Greek Musical Notation}

   This category is used to identify code points that are not useful in
   mnemonics or that are otherwise impractical for IDN use.  In general,
   these code points are not suitable for use for IDN.

   The definition of blocks can be found in Blocks.txt [BlockNames].
-/
/-- D, IgnorableBlocks. -/
def IgnorableBlocks (cp : Nat) : Prop :=
  U.block cp ∈ [.combiningDiacriticalMarksForSymbols, .musicalSymbols, .ancientGreekMusicalNotation]

/- RFC text (verbatim):
RFC 5892 2.8:
   H: Join_Control(cp) = True

   This category consists of Join Control characters (i.e., they are not
   in LetterDigits (Section 2.1) but are still required in IDN labels
   under some circumstances).
-/
/-- H, JoinControl. -/
def JoinControl (cp : Nat) : Prop := U.joinControl cp = true

/- RFC text (verbatim):
RFC 5892 2.9:
   I: Hangul_Syllable_Type(cp) is in {L, V, T}

   This category consists of all conjoining Hangul Jamo (Leading Jamo,
   Vowel Jamo, and Trailing Jamo).

   Elimination of conjoining Hangul Jamo from the set of PVALID
   characters results in restricting the set of Korean PVALID characters
   just to preformed, modern Hangul syllable characters.  Old Hangul
   syllables, which must be spelled with sequences of conjoining Hangul
   Jamo, are not PVALID for IDNs.
-/
/-- I, OldHangulJamo. -/
def OldHangulJamo (cp : Nat) : Prop := U.hangulSyllableType cp ∈ [.L, .V, .T]

/- RFC text (verbatim):
RFC 5892 2.10:
   J: General_Category(cp) is in {Cn} and
      Noncharacter_Code_Point(cp) = False

   This category consists of code points in the Unicode character set
   that are not (yet) assigned.  It should be noted that Unicode
   distinguishes between "unassigned code points" and "unassigned
   characters".  The unassigned code points are all but (Cn -
   Noncharacters), while the unassigned *characters* are all but (Cn +
   Cs).
-/
/-- J, Unassigned. -/
def Unassigned (cp : Nat) : Prop := U.generalCategory cp = .Cn ∧ U.noncharacterCodePoint cp = false

end Ucd

/- RFC text (verbatim):
RFC 5892 2.5:
   E: cp is in {002D, 0030..0039, 0061..007A}

   This category is used in the second step to preserve the traditional
   "hostname" (LDH -- as described in the Definitions document
   [RFC5890]) characters ('-', 0-9, and a-z).  In general, these code
   points are suitable for use for IDN.  Note that there are other rules
   regarding the code point U+002D HYPHEN-MINUS that are specified in
   the IDNA Protocol Specification [RFC5891].
-/
/-- E, LDH. -/
def IsLdhCodePoint (cp : Nat) : Prop := cp = 0x2D ∨ (0x30 ≤ cp ∧ cp ≤ 0x39) ∨ (0x61 ≤ cp ∧ cp ≤ 0x7A)

instance (cp : Nat) : Decidable (IsLdhCodePoint cp) := by unfold IsLdhCodePoint; infer_instance

/- RFC text (verbatim):
RFC 5892 3:
   As described above (Section 1) and in more detail in the IDNA
   Protocol document [RFC5891], possible values of the IDN property are:

   o  PVALID

   o  CONTEXTJ

   o  CONTEXTO

   o  DISALLOWED

   o  UNASSIGNED
-/
/-- The values of the derived property. -/
inductive Derived where
  | PVALID | CONTEXTJ | CONTEXTO | DISALLOWED | UNASSIGNED
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5892 2.6:
   F: cp is in {00B7, 00DF, 0375, 03C2, 05F3, 05F4, 0640, 0660,
                0661, 0662, 0663, 0664, 0665, 0666, 0667, 0668,
                0669, 06F0, 06F1, 06F2, 06F3, 06F4, 06F5, 06F6,
                06F7, 06F8, 06F9, 06FD, 06FE, 07FA, 0F0B, 3007,
                302E, 302F, 3031, 3032, 3033, 3034, 3035, 303B,
                30FB}

   This category explicitly lists code points for which the category
   cannot be assigned using only the core property values that exist in
   the Unicode standard.  The values are according to the table below:

 PVALID -- Would otherwise have been DISALLOWED

 00DF; PVALID     # LATIN SMALL LETTER SHARP S
 03C2; PVALID     # GREEK SMALL LETTER FINAL SIGMA
 06FD; PVALID     # ARABIC SIGN SINDHI AMPERSAND
 06FE; PVALID     # ARABIC SIGN SINDHI POSTPOSITION MEN
 0F0B; PVALID     # TIBETAN MARK INTERSYLLABIC TSHEG
 3007; PVALID     # IDEOGRAPHIC NUMBER ZERO

 CONTEXTO -- Would otherwise have been DISALLOWED

 00B7; CONTEXTO   # MIDDLE DOT
 0375; CONTEXTO   # GREEK LOWER NUMERAL SIGN (KERAIA)
 05F3; CONTEXTO   # HEBREW PUNCTUATION GERESH
 05F4; CONTEXTO   # HEBREW PUNCTUATION GERSHAYIM
 30FB; CONTEXTO   # KATAKANA MIDDLE DOT

 CONTEXTO -- Would otherwise have been PVALID

 0660; CONTEXTO   # ARABIC-INDIC DIGIT ZERO
 0661; CONTEXTO   # ARABIC-INDIC DIGIT ONE
 0662; CONTEXTO   # ARABIC-INDIC DIGIT TWO
 0663; CONTEXTO   # ARABIC-INDIC DIGIT THREE
 0664; CONTEXTO   # ARABIC-INDIC DIGIT FOUR
 0665; CONTEXTO   # ARABIC-INDIC DIGIT FIVE
 0666; CONTEXTO   # ARABIC-INDIC DIGIT SIX
 0667; CONTEXTO   # ARABIC-INDIC DIGIT SEVEN
 0668; CONTEXTO   # ARABIC-INDIC DIGIT EIGHT
 0669; CONTEXTO   # ARABIC-INDIC DIGIT NINE
 06F0; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT ZERO
 06F1; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT ONE
 06F2; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT TWO
 06F3; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT THREE
 06F4; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT FOUR
 06F5; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT FIVE
 06F6; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT SIX
 06F7; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT SEVEN
 06F8; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT EIGHT
 06F9; CONTEXTO   # EXTENDED ARABIC-INDIC DIGIT NINE

 DISALLOWED -- Would otherwise have been PVALID

 0640; DISALLOWED # ARABIC TATWEEL
 07FA; DISALLOWED # NKO LAJANYALAN
 302E; DISALLOWED # HANGUL SINGLE DOT TONE MARK
 302F; DISALLOWED # HANGUL DOUBLE DOT TONE MARK
 3031; DISALLOWED # VERTICAL KANA REPEAT MARK
 3032; DISALLOWED # VERTICAL KANA REPEAT WITH VOICED SOUND MARK
 3033; DISALLOWED # VERTICAL KANA REPEAT MARK UPPER HALF
 3034; DISALLOWED # VERTICAL KANA REPEAT WITH VOICED SOUND MARK UPPER HA
 3035; DISALLOWED # VERTICAL KANA REPEAT MARK LOWER HALF
 303B; DISALLOWED # VERTICAL IDEOGRAPHIC ITERATION MARK
-/
/-- F, Exceptions, with the value each code point has in the table. -/
def exceptions (cp : Nat) : Option Derived :=
  if cp ∈ [0x00DF, 0x03C2, 0x06FD, 0x06FE, 0x0F0B, 0x3007] then some .PVALID
  else if cp ∈ [0x00B7, 0x0375, 0x05F3, 0x05F4, 0x30FB] then some .CONTEXTO
  else if 0x0660 ≤ cp ∧ cp ≤ 0x0669 then some .CONTEXTO
  else if 0x06F0 ≤ cp ∧ cp ≤ 0x06F9 then some .CONTEXTO
  else if cp ∈ [0x0640, 0x07FA, 0x302E, 0x302F, 0x3031, 0x3032, 0x3033, 0x3034, 0x3035, 0x303B] then
    some .DISALLOWED
  else none

/- RFC text (verbatim):
RFC 5892 2.7:
   G: cp is in {}

   This category includes the code points that property values in
   versions of Unicode after 5.2 have changed in such a way that the
   derived property value would no longer be PVALID or DISALLOWED.  If
   changes are made to future versions of Unicode so that code points
   might change the property value from PVALID or DISALLOWED, then this
   table can be updated and keep special exception values so that the
   property values for code points stay stable.
-/
/-- G, BackwardCompatible: empty. -/
def backwardCompatible (_cp : Nat) : Option Derived := none

namespace Ucd

variable (U : Ucd)

/- RFC text (verbatim):
RFC 5892 3:
   The algorithm to calculate the value of the derived property is as
   follows.  If the name of a rule (such as Exception) is used, that
   implies the set of code points that the rule defines, while the same
   name as a function call (such as Exception(cp)) implies the value cp
   has in the Exceptions table.

   If .cp. .in.  Exceptions Then Exceptions(cp);
   Else If .cp. .in.  BackwardCompatible Then BackwardCompatible(cp);
   Else If .cp. .in.  Unassigned Then UNASSIGNED;
   Else If .cp. .in.  LDH Then PVALID;
   Else If .cp. .in.  JoinControl Then CONTEXTJ;
   Else If .cp. .in.  Unstable Then DISALLOWED;
   Else If .cp. .in.  IgnorableProperties Then DISALLOWED;
   Else If .cp. .in.  IgnorableBlocks Then DISALLOWED;
   Else If .cp. .in.  OldHangulJamo Then DISALLOWED;
   Else If .cp. .in.  LetterDigits Then PVALID;
   Else DISALLOWED;
-/
/-- The derived property value of a code point (RFC 5892 3). -/
noncomputable def derived (cp : Nat) : Derived :=
  open Classical in
  match exceptions cp with
  | some v => v
  | none =>
    match backwardCompatible cp with
    | some v => v
    | none =>
      if U.Unassigned cp then .UNASSIGNED
      else if IsLdhCodePoint cp then .PVALID
      else if U.JoinControl cp then .CONTEXTJ
      else if U.Unstable cp then .DISALLOWED
      else if U.IgnorableProperties cp then .DISALLOWED
      else if U.IgnorableBlocks cp then .DISALLOWED
      else if U.OldHangulJamo cp then .DISALLOWED
      else if U.LetterDigits cp then .PVALID
      else .DISALLOWED

/-! ## Contextual rules (RFC 5892 Appendix A) -/

/- RFC text (verbatim):
RFC 5892 A:
   Each rule is constructed as a Boolean expression that evaluates to
   either True or False.  A simple "True;" or "False;" rule sets the
   default result value for the rule set.  Subsequent conditional rules
   that evaluate to True or False may re-set the result value.

   A special value "Undefined" is used to deal with any error
   conditions, such as an attempt to test a character before the start
   of a label or after the end of a label.  If any term of a rule
   evaluates to Undefined, further evaluation of the rule immediately
   terminates, as the result value of the rule will itself be Undefined.

RFC 5892 A:
   Canonical_Combining_Class(cp) returns the value of the Unicode
   Canonical_Combining_Class property, as defined in UnicodeData.txt in
   the Unicode Character Database.

   Before(cp) returns the code point of the character immediately
   preceding cp in logical order in the string representing the label.
   Before(FirstChar) evaluates to Undefined.

   After(cp) returns the code point of the character immediately
   following cp in logical order in the string representing the label.
   After(LastChar) evaluates to Undefined.

RFC 5892 A.1:
Appendix A.1.  ZERO WIDTH NON-JOINER

   Code point:
      U+200C

   Overview:
      This may occur in a formally cursive script (such as Arabic) in a
      context where it breaks a cursive connection as required for
      orthographic rules, as in the Persian language, for example.  It
      also may occur in Indic scripts in a consonant-conjunct context
      (immediately following a virama), to control required display of
      such conjuncts.

   Lookup:
      True

   Rule Set:

      False;

      If Canonical_Combining_Class(Before(cp)) .eq.  Virama Then True;

      If RegExpMatch((Joining_Type:{L,D})(Joining_Type:T)*\u200C

         (Joining_Type:T)*(Joining_Type:{R,D})) Then True;

RFC 5892 A.2:
Appendix A.2.  ZERO WIDTH JOINER

   Code point:
      U+200D

   Overview:
      This may occur in Indic scripts in a consonant-conjunct context
      (immediately following a virama), to control required display of
      such conjuncts.

   Lookup:
      True

   Rule Set:

      False;

      If Canonical_Combining_Class(Before(cp)) .eq.  Virama Then True;

RFC 5892 A.3:
Appendix A.3.  MIDDLE DOT

   Code point:
      U+00B7

   Overview:
      Between 'l' (U+006C) characters only, used to permit the Catalan
      character ela geminada to be expressed.

   Lookup:
      False

   Rule Set:

      False;

      If Before(cp) .eq.  U+006C And

         After(cp) .eq.  U+006C Then True;

RFC 5892 A.4:
Appendix A.4.  GREEK LOWER NUMERAL SIGN (KERAIA)

   Code point:
      U+0375

   Overview:
      The script of the following character MUST be Greek.

   Lookup:
      False

   Rule Set:

      False;

      If Script(After(cp)) .eq.  Greek Then True;

RFC 5892 A.5:
Appendix A.5.  HEBREW PUNCTUATION GERESH

   Code point:
      U+05F3

   Overview:
      The script of the preceding character MUST be Hebrew.

   Lookup:
      False

   Rule Set:

      False;

      If Script(Before(cp)) .eq.  Hebrew Then True;

RFC 5892 A.6:
Appendix A.6.  HEBREW PUNCTUATION GERSHAYIM

   Code point:
      U+05F4

   Overview:
      The script of the preceding character MUST be Hebrew.

   Lookup:
      False

   Rule Set:

      False;

      If Script(Before(cp)) .eq.  Hebrew Then True;

RFC 5892 A.7:
Appendix A.7.  KATAKANA MIDDLE DOT

   Code point:
      U+30FB

   Overview:
      Note that the Script of Katakana Middle Dot is not any of
      "Hiragana", "Katakana", or "Han".  The effect of this rule is to
      require at least one character in the label to be in one of those
      scripts.

   Lookup:
      False

   Rule Set:

      False;

      For All Characters:

         If Script(cp) .in. {Hiragana, Katakana, Han} Then True;

      End For;

RFC 5892 A.8:
Appendix A.8.  ARABIC-INDIC DIGITS

   Code point:
      0660..0669

   Overview:
      Can not be mixed with Extended Arabic-Indic Digits.

   Lookup:
      False

   Rule Set:

      True;

      For All Characters:

         If cp .in. 06F0..06F9 Then False;

      End For;

RFC 5892 A.9:
Appendix A.9.  EXTENDED ARABIC-INDIC DIGITS

   Code point:
      06F0..06F9

   Overview:
      Can not be mixed with Arabic-Indic Digits.

   Lookup:
      False

   Rule Set:

      True;

      For All Characters:

         If cp .in. 0660..0669 Then False;

      End For;
-/
/-- The contextual rule for the code point at position `i` of label `l`
gives True. A rule that reads Before(FirstChar) or After(LastChar) is
Undefined, which is not True. The Virama value of Canonical_Combining_Class
is 9. The regular expression of A.1 is matched with its U+200C at position
`i`. Code points without a rule have no case here. -/
def ContextRule (l : List Nat) (i : Nat) : Prop :=
  match l[i]? with
  | some 0x200C =>
    (∃ b, i ≥ 1 ∧ l[i - 1]? = some b ∧ U.canonicalCombiningClass b = 9) ∨
    ((∃ j c, j < i ∧ l[j]? = some c ∧ U.joiningType c ∈ [.L, .D] ∧
        ∀ m d, j < m → m < i → l[m]? = some d → U.joiningType d = .T) ∧
      (∃ j c, i < j ∧ l[j]? = some c ∧ U.joiningType c ∈ [.R, .D] ∧
        ∀ m d, i < m → m < j → l[m]? = some d → U.joiningType d = .T))
  | some 0x200D => ∃ b, i ≥ 1 ∧ l[i - 1]? = some b ∧ U.canonicalCombiningClass b = 9
  | some 0x00B7 => i ≥ 1 ∧ l[i - 1]? = some 0x006C ∧ l[i + 1]? = some 0x006C
  | some 0x0375 => ∃ a, l[i + 1]? = some a ∧ U.script a = .greek
  | some 0x05F3 => ∃ b, i ≥ 1 ∧ l[i - 1]? = some b ∧ U.script b = .hebrew
  | some 0x05F4 => ∃ b, i ≥ 1 ∧ l[i - 1]? = some b ∧ U.script b = .hebrew
  | some 0x30FB => ∃ c ∈ l, U.script c ∈ [.hiragana, .katakana, .han]
  | some c =>
    if 0x0660 ≤ c ∧ c ≤ 0x0669 then ∀ d ∈ l, ¬ (0x06F0 ≤ d ∧ d ≤ 0x06F9)
    else if 0x06F0 ≤ c ∧ c ≤ 0x06F9 then ∀ d ∈ l, ¬ (0x0660 ≤ d ∧ d ≤ 0x0669)
    else False
  | none => False

/- RFC text (verbatim):
RFC 5892 A.1:
Appendix A.1.  ZERO WIDTH NON-JOINER

   Code point:
      U+200C

RFC 5892 A.2:
Appendix A.2.  ZERO WIDTH JOINER

   Code point:
      U+200D

RFC 5892 A.3:
Appendix A.3.  MIDDLE DOT

   Code point:
      U+00B7

RFC 5892 A.4:
Appendix A.4.  GREEK LOWER NUMERAL SIGN (KERAIA)

   Code point:
      U+0375

RFC 5892 A.5:
Appendix A.5.  HEBREW PUNCTUATION GERESH

   Code point:
      U+05F3

RFC 5892 A.6:
Appendix A.6.  HEBREW PUNCTUATION GERSHAYIM

   Code point:
      U+05F4

RFC 5892 A.7:
Appendix A.7.  KATAKANA MIDDLE DOT

   Code point:
      U+30FB

RFC 5892 A.8:
Appendix A.8.  ARABIC-INDIC DIGITS

   Code point:
      0660..0669

RFC 5892 A.9:
Appendix A.9.  EXTENDED ARABIC-INDIC DIGITS

   Code point:
      06F0..06F9
-/
/-- The registry of Appendix A has a rule for the code point. -/
def HasContextRule (c : Nat) : Prop :=
  c ∈ [0x200C, 0x200D, 0x00B7, 0x0375, 0x05F3, 0x05F4, 0x30FB] ∨
    (0x0660 ≤ c ∧ c ≤ 0x0669) ∨ (0x06F0 ≤ c ∧ c ≤ 0x06F9)

/- RFC text (verbatim):
RFC 5891 4.2.3.3:
   The Unicode string MUST NOT contain any characters whose validity is
   context-dependent, unless the validity is positively confirmed by a
   contextual rule.  To check this, each code point identified as
   CONTEXTJ or CONTEXTO in the Tables document [RFC5892] MUST have a
   non-null rule.  If such a code point is missing a rule, the label is
   invalid.  If the rule exists but the result of applying the rule is
-/
/-- Every CONTEXTJ or CONTEXTO code point of the label has a rule, and the
rule gives True at its position. -/
def ContextOk (l : List Nat) : Prop :=
  ∀ i c, l[i]? = some c → U.derived c = .CONTEXTJ ∨ U.derived c = .CONTEXTO →
    HasContextRule c ∧ U.ContextRule l i

/-! ## The Bidi rule (RFC 5893) -/

/- RFC text (verbatim):
RFC 5893 1.4:
   An RTL label is a label that contains at least one character of type
   R, AL, or AN.

   An LTR label is any label that is not an RTL label.
-/
/-- An RTL label: some character has Bidi class R, AL or AN. -/
def IsRtlLabel (l : List Nat) : Prop := ∃ c ∈ l, U.bidiClass c ∈ [.R, .AL, .AN]

/- No RFC rule: the label ends with a character whose Bidi class is in
`ends`, followed by zero or more NSM. -/
def EndsWith (l : List Nat) (ends : List BidiClass) : Prop :=
  ∃ pre c post, l = pre ++ [c] ++ post ∧ U.bidiClass c ∈ ends ∧ ∀ d ∈ post, U.bidiClass d = .NSM

/- RFC text (verbatim):
RFC 5893 2:
   The following rule, consisting of six conditions, applies to labels
   in Bidi domain names.  The requirements that this rule satisfies are
   described in Section 3.  All of the conditions must be satisfied for
   the rule to be satisfied.

   1.  The first character must be a character with Bidi property L, R,
       or AL.  If it has the R or AL property, it is an RTL label; if it
       has the L property, it is an LTR label.

   2.  In an RTL label, only characters with the Bidi properties R, AL,
       AN, EN, ES, CS, ET, ON, BN, or NSM are allowed.

   3.  In an RTL label, the end of the label must be a character with
       Bidi property R, AL, EN, or AN, followed by zero or more
       characters with Bidi property NSM.
-/
/-- The Bidi rule: all six conditions. Conditions 2 to 4 apply to an RTL
label and 5 and 6 to an LTR label, as condition 1 classifies them by the
first character. -/
def BidiRule (l : List Nat) : Prop :=
  ∃ f rest, l = f :: rest ∧
    ((U.bidiClass f ∈ [.R, .AL] ∧
        (∀ c ∈ l, U.bidiClass c ∈ [.R, .AL, .AN, .EN, .ES, .CS, .ET, .ON, .BN, .NSM]) ∧
        U.EndsWith l [.R, .AL, .EN, .AN] ∧
        ¬ ((∃ c ∈ l, U.bidiClass c = .EN) ∧ (∃ c ∈ l, U.bidiClass c = .AN))) ∨
     (U.bidiClass f = .L ∧
        (∀ c ∈ l, U.bidiClass c ∈ [.L, .EN, .ES, .CS, .ET, .ON, .BN, .NSM]) ∧
        U.EndsWith l [.L, .EN]))

/- RFC text (verbatim):
RFC 5893 1.4:
   A "Bidi domain name" is a domain name that contains at least one RTL
   label.  (Note: This definition includes domain names containing only
   dots and right-to-left characters.  Providing a separate category of
   "RTL domain names" would not make this specification simpler, so it
   has not been done.)
-/
/-- A Bidi domain name, given as its labels. -/
def IsBidiDomainName (labels : List (List Nat)) : Prop := ∃ l ∈ labels, U.IsRtlLabel l

/- RFC text (verbatim):
RFC 5893 2:
   The following rule, consisting of six conditions, applies to labels
   in Bidi domain names.  The requirements that this rule satisfies are
   described in Section 3.  All of the conditions must be satisfied for
   the rule to be satisfied.
-/
/-- In a Bidi domain name every label meets the Bidi rule. -/
def BidiDomainOk (labels : List (List Nat)) : Prop :=
  U.IsBidiDomainName labels → ∀ l ∈ labels, U.BidiRule l

/-! ## U-labels and A-labels -/

/- RFC text (verbatim):
RFC 5891 4.2.3.1:
   The Unicode string MUST NOT contain "--" (two consecutive hyphens) in
   the third and fourth character positions and MUST NOT start or end
   with a "-" (hyphen).
-/
/-- The hyphen restrictions. -/
def HyphenOk (l : List Nat) : Prop :=
  ¬ (l[2]? = some 0x2D ∧ l[3]? = some 0x2D) ∧ l.head? ≠ some 0x2D ∧ l.getLast? ≠ some 0x2D

/- RFC text (verbatim):
RFC 5891 4.2.3.2:
   The Unicode string MUST NOT begin with a combining mark or combining
   character (see The Unicode Standard, Section 2.11 [Unicode] for an
   exact definition).
-/
/-- The label begins with a combining mark: General_Category Mn, Mc or Me,
the marks of The Unicode Standard section 2.11. -/
def LeadingCombiningMark (l : List Nat) : Prop :=
  ∃ c rest, l = c :: rest ∧ U.generalCategory c ∈ [.Mn, .Mc, .Me]

end Ucd

/- RFC text (verbatim):
RFC 5891 4.4:
   The resulting U-label is converted to an A-label (defined in Section
   2.3.2.1 of the Definitions document [RFC5890]).  The A-label is the
   encoding of the U-label according to the Punycode algorithm [RFC3492]
   with the ACE prefix "xn--" added at the beginning of the string.  The
   resulting string must, of course, conform to the length limits
   imposed by the DNS.  This document does not update or alter the
   Punycode algorithm specified in RFC 3492 in any way.  RFC 3492 does
   make a non-normative reference to the information about the value and
   construction of the ACE prefix that appears in RFC 3490 or Nameprep
   [RFC3491].  For consistency and reader convenience, IDNA2008
   effectively updates that reference to point to this document.  That
   change does not alter the prefix itself.  The prefix, "xn--", is the
   same in both sets of documents.

RFC 5890 2.3.1:
   A consequence of the restrictions on valid characters in the native
   Unicode character form (see U-labels) turns out to be that mixed-case
   annotation, of the sort outlined in Appendix A of RFC 3492 [RFC3492],
   is never useful.  Therefore, since a valid A-label is the result of
   Punycode encoding of a U-label, A-labels should be produced only in
   lowercase, despite matching other (mixed-case or uppercase) potential
   labels in the DNS.
-/
/-- The ACE form of a label: "xn--" followed by its Punycode encoding, or
nothing when the encoding fails. -/
def ace (u : List Nat) : Option (List Nat) := (encode idnaMaxint u).map (ascii "xn--" ++ ·)

namespace Ucd

variable (U : Ucd)

/- RFC text (verbatim):
RFC 5891 4.1:
   needs.  By the time a string enters the IDNA registration process as
   described in this specification, it MUST be in Unicode and in
   Normalization Form C (NFC [Unicode-UAX15]).  Entities responsible for

RFC 5891 4.2.2:
   The candidate Unicode string MUST NOT contain characters that appear
   in the "DISALLOWED" and "UNASSIGNED" lists specified in the Tables

RFC 5891 4.2.3.4:
   If the proposed label contains any characters from scripts that are
   written from right to left, it MUST meet the Bidi criteria [RFC5893].

RFC 5891 4.2.4:
   Strings that contain at least one non-ASCII character, have been
   produced by the steps above, whose contents pass all of the tests in
   Section 4.2.3, and are 63 or fewer characters long in
   ASCII-compatible encoding (ACE) form (see Section 4.4), are U-labels.

RFC 5890 2.3.2.1:
   o  A "U-label" is an IDNA-valid string of Unicode characters, in
      Normalization Form C (NFC) and including at least one non-ASCII
      character, expressed in a standard Unicode Encoding Form (such as
      UTF-8).  It is also subject to the constraints about permitted
      characters that are specified in Section 4.2 of the Protocol
      document and the rules in the Sections 2 and 3 of the Tables
      document, the Bidi constraints in that document if it contains any
      character from scripts that are written right to left, and the
      symmetry constraint described immediately below.  Conversions
      between U-labels and A-labels are performed according to the
      "Punycode" specification [RFC3492], adding or removing the ACE
      prefix as needed.

RFC 5890 2.3.2.1:
   To be valid, U-labels and A-labels must obey an important symmetry
   constraint.  While that constraint may be tested in any of several
   ways, an A-label A1 must be capable of being produced by conversion
   from a U-label U1, and that U-label U1 must be capable of being
   produced by conversion from A-label A1.  Among other things, this
   implies that both U-labels and A-labels must be strings in Unicode
   NFC [Unicode-UAX15] normalized form.  These strings MUST contain only
   characters specified elsewhere in this document series, and only in
   the contexts indicated as appropriate.
-/
/-- A U-label (RFC 5891 4.2.4): a string with a non-ASCII character, in NFC,
with no DISALLOWED or UNASSIGNED code point, passing the tests of 4.2.3,
whose ACE form is at most 63 characters and decodes back to it (the symmetry
constraint of RFC 5890 2.3.2.1). The RTL test of 4.2.3.4 is the Bidi rule
of RFC 5893 on an RTL label. -/
def ULabel (u : List Nat) : Prop :=
  (∃ c ∈ u, ¬ IsBasic c) ∧
  U.toNFC u = u ∧
  (∀ c ∈ u, U.derived c ≠ .DISALLOWED ∧ U.derived c ≠ .UNASSIGNED) ∧
  HyphenOk u ∧
  ¬ U.LeadingCombiningMark u ∧
  U.ContextOk u ∧
  (U.IsRtlLabel u → U.BidiRule u) ∧
  ∃ a, ace u = some a ∧ a.length ≤ 63 ∧ decode idnaMaxint (a.drop 4) = some u

/- RFC text (verbatim):
RFC 5891 4.4:
   The resulting U-label is converted to an A-label (defined in Section
   2.3.2.1 of the Definitions document [RFC5890]).  The A-label is the
   encoding of the U-label according to the Punycode algorithm [RFC3492]
   with the ACE prefix "xn--" added at the beginning of the string.  The

RFC 5890 2.3.2.1:
   o  An "A-label" is the ASCII-Compatible Encoding (ACE, see
      Section 2.3.2.5) form of an IDNA-valid string.  It must be a
      complete label: IDNA is defined for labels, not for parts of them
      and not for complete domain names.  This means, by definition,
      that every A-label will begin with the IDNA ACE prefix, "xn--"
      (see Section 2.3.2.5), followed by a string that is a valid output
      of the Punycode algorithm [RFC3492] and hence a maximum of 59
      ASCII characters in length.  The prefix and string together must
      conform to all requirements for a label that can be stored in the

      DNS including conformance to the rules for LDH labels
      (Section 2.3.1).  If and only if a string meeting the above
      requirements can be decoded into a U-label is it an A-label.
-/
/-- `a` is the A-label of the U-label `u`. -/
def ALabelOf (u a : List Nat) : Prop := U.ULabel u ∧ ace u = some a

/- RFC text (verbatim):
RFC 5890 2.3.2.1:
   o  An "A-label" is the ASCII-Compatible Encoding (ACE, see
      Section 2.3.2.5) form of an IDNA-valid string.  It must be a
      complete label: IDNA is defined for labels, not for parts of them
      and not for complete domain names.  This means, by definition,
      that every A-label will begin with the IDNA ACE prefix, "xn--"
      (see Section 2.3.2.5), followed by a string that is a valid output
      of the Punycode algorithm [RFC3492] and hence a maximum of 59
      ASCII characters in length.  The prefix and string together must
      conform to all requirements for a label that can be stored in the

      DNS including conformance to the rules for LDH labels
      (Section 2.3.1).  If and only if a string meeting the above
      requirements can be decoded into a U-label is it an A-label.
-/
/-- An A-label: the A-label of some U-label. -/
def ALabel (a : List Nat) : Prop := ∃ u, U.ALabelOf u a

end Ucd

/-! ## Facts -/

/- No RFC rule: the ACE form starts with the ACE prefix. -/
theorem ace_prefix {u a : List Nat} (h : ace u = some a) : a.take 4 = ascii "xn--" := by
  unfold ace at h
  cases he : encode idnaMaxint u with
  | none => simp [he] at h
  | some e => simp [he] at h; subst h; simp [ascii]

/- RFC text (verbatim):
RFC 3987 3.1:
   "http://r&#xE9;sum&#xE9;.example.org"

   may be converted to

   "http://xn--rsum-bpad.example.org"
-/
/-- The ACE form of "résumé", the example of RFC 3987 3.1. -/
theorem ace_resume : ace [0x72, 0xE9, 0x73, 0x75, 0x6D, 0xE9] = some (ascii "xn--rsum-bpad") := by
  decide

end Charsets.Idna
