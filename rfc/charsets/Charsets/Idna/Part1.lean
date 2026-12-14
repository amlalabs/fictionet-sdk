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

end Charsets.Idna
