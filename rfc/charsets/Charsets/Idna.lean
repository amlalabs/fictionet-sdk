import Charsets.Idna.Part1

namespace Charsets.Idna

open Charsets.Punycode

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
