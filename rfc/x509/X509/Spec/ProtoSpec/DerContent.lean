import Asn1.Spec.Ber
import Asn1.Spec.Same
import Charsets.Iso2022
import Charsets.PrepFacts
import Charsets.Repertoire

namespace X509Spec

open Classical

export Asn1Spec (digits2 digits4 utf8Encode Oid StringKind Node Node.prim Node.cons Node.tag Node.encode Node.encodeAll Node.IsDer Tag Tag.univ
  Tag.ctx TagClass SetOfOrder lexLe)
export Charsets.Iso2022 (held)

noncomputable section

/-! ## Bytes and characters -/

/- No RFC rule: the octet string type the spec works over -/
abbrev Bytes := List UInt8

/- No RFC rule: reads octets as numbers -/
def Bytes.codes (b : Bytes) : List Nat := b.map UInt8.toNat

/- RFC text (verbatim):
RFC 2234 6.1:
        ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def isUpper (c : Nat) : Prop := 65 ≤ c ∧ c ≤ 90
/- RFC text (verbatim):
RFC 2234 6.1:
        ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def isLower (c : Nat) : Prop := 97 ≤ c ∧ c ≤ 122
/- RFC text (verbatim):
RFC 2234 6.1:
        ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def isAlpha (c : Nat) : Prop := isUpper c ∨ isLower c
/- RFC text (verbatim):
RFC 2234 6.1:
        DIGIT          =  %x30-39
                               ; 0-9
-/
def isDigit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
/- RFC text (verbatim):
RFC 2234 6.1:
        DIGIT          =  %x30-39
                               ; 0-9

RFC 2234 6.1:
        HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"

RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
def isHexDig (c : Nat) : Prop := isDigit c ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)
/- RFC text (verbatim):
RFC 1034 3.5:
<let-dig> ::= <letter> | <digit>

<letter> ::= any one of the 52 alphabetic characters A through Z in
upper case and a through z in lower case

<digit> ::= any one of the ten digits 0 through 9

RFC 2821 4.1.3:
      Let-dig = ALPHA / DIGIT
-/
def isLetDig (c : Nat) : Prop := isAlpha c ∨ isDigit c
/- RFC text (verbatim):
RFC 1034 3.5:
<ldh-str> ::= <let-dig-hyp> | <let-dig-hyp> <ldh-str>

<let-dig-hyp> ::= <let-dig> | "-"

<let-dig> ::= <letter> | <digit>

RFC 2821 4.1.3:
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig
-/
def isLdh (c : Nat) : Prop := isLetDig c ∨ c = 45

/- RFC text (verbatim):
RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
/-- ASCII case folding for ABNF literal strings, which are case-insensitive
(RFC 2234 section 2.3). -/
def foldCase (c : Nat) : Nat := if isUpper c then c + 32 else c

/- RFC text (verbatim):
RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".

RFC 1034 3.1:
By convention, domain names can be stored with arbitrary case, but
domain name comparisons for all present domain functions are done in a
case-insensitive manner, assuming an ASCII character set, and a high
order zero bit.  This means that you are free to create a node with
label "A" or a node with label "a", but not both as brothers; you could
refer to either using "a" or "A".  When you receive a domain name or
label, you should preserve its case.  The rationale for this choice is
that we may someday need to add full binary domain names for new
services; existing services would not be changed.

RFC 5280 7.2:
   When comparing DNS names for equality, conforming implementations
   MUST perform a case-insensitive exact match on the entire DNS name.
   When evaluating name constraints, conforming implementations MUST
   perform a case-insensitive exact match on a label-by-label basis.  As
   noted in Section 4.2.1.10, any DNS name that may be constructed by
   adding labels to the left-hand side of the domain name given as the
   constraint is considered to fall within the indicated subtree.
-/
def CiEq (a b : List Nat) : Prop := a.map foldCase = b.map foldCase

/- No RFC rule: decimal value of a digit string -/
/-- Decimal value of a digit string. -/
def decValue (s : List Nat) : Nat := s.foldl (fun acc c => acc * 10 + (c - 48)) 0

/-! ## Part 1. DER (X.690), the encoding RFC 5280 section 4.1 requires

"For signature calculation, the data that is to be signed is encoded using
the ASN.1 distinguished encoding rules (DER) [X.690]" (section 4.1). A
certificate is exactly the DER encoding of a `Certificate` value. The DER
itself is `rfc/asn1`'s (X.690): the encoding tree `Node`, its tags, the
identifier, length and contents octets (`Node.encode`), object identifiers
(`Oid`, `Oid.valid`, `Oid.content`), the restricted string kinds and their
contents, the time contents, and the DER rules of every universal type
(`Node.IsDer`). This part states only how the values of this spec become
trees. -/

/- No RFC rule: fixed-width big-endian octets of a number -/
/-- Fixed-width big-endian encoding of `v` in `k` octets. -/
def fixedBE (k v : Nat) : List Nat :=
  (List.range k).reverse.map (fun i => v / 256 ^ i % 256)


/-! ### Content octets of the universal types -/

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.3:
  8.3          Encoding of an integer value
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

  8.3.3      The contents octets shall be a two's complement binary number equal to the integer value, and consisting of bits 8
  to 1 of the first octet, followed by bits 8 to 1 of the second octet, followed by bits 8 to 1 of each octet in turn up to and including
  the last octet of the contents octets.
        NOTE – The value of a two's complement binary number is derived by numbering the bits in the contents octets, starting with bit 1 of
        the last octet as bit zero and ending the numbering with bit 8 of the first octet. Each bit is assigned a numerical value of 2N, where N is
        its position in the above numbering sequence. The value of the two's complement binary number is obtained by summing the numerical
        values assigned to each bit for those bits which are set to one, excluding bit 8 of the first octet, and then reducing this v alue by the
        numerical value assigned to bit 8 of the first octet if that bit is set to one.
-/
/-- Minimal two's complement, big-endian (X.690 8.3.2: the first nine bits
are never all zero or all one). -/
def intBytes (v : Int) : List Nat :=
  if h : -128 ≤ v ∧ v < 128 then [(v % 256).toNat]
  else intBytes (v / 256) ++ [(v % 256).toNat]
termination_by v.natAbs
decreasing_by omega

/- No RFC rule: octets of `intBytes`, where the rule is stated -/
def intContent (v : Int) : Bytes := (intBytes v).map UInt8.ofNat

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.2:
  8.2          Encoding of a boolean value
  8.2.1        The encoding of a boolean value shall be primitive. The contents octets shall consist of a single octet.
  8.2.2        If the boolean value is:
               FALSE

  the octet shall be zero.
  If the boolean value is
               TRUE

  the octet shall have any non-zero value, as a sender's option.

ITU-T X.690 (02/2021) 11.1:
  11.1        Boolean values
  If the encoding represents the boolean value TRUE, its single contents octet shall have all eight bits set to one. (Contrast with
  8.2.2.)
-/
/-- BOOLEAN content (X.690 8.2, 11.1: TRUE is 0xFF in DER). -/
def boolContent (b : Bool) : Bytes := if b then [0xFF] else [0x00]

/- No RFC rule: value of a bit list read as a binary number -/
def bitsValue (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.
  8.6.2.1 The bits in the bitstring value, commencing with the leading bit and proceeding to the trailing bit, shall be placed in
  bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed by bits 8 to 1 of each
  octet in turn, followed by as many bits as are needed of the final subsequent octet, commencing with bit 8.
        NOTE – The terms "leading bit" and "trailing bit" are defined in Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.2.

  8.6.2.2 The initial octet shall encode, as an unsigned binary integer with bit 1 as the least significant bit, the number of
  unused bits in the final subsequent octet. The number shall be in the range zero to seven.
  8.6.2.3      If the bitstring is empty, there shall be no subsequent octets, and the initial octet shall be zero.

ITU-T X.690 (02/2021) 11.2.1:
  11.2        Unused bits
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
-/
/-- BIT STRING content (X.690 8.6, 11.2.1): one octet giving the number of
unused bits, then the bits, first bit in bit 8 of the first octet, unused
bits zero. The empty bit string is the single octet 0x00. -/
def bitContent (bs : List Bool) : Bytes :=
  let unused := (8 - bs.length % 8) % 8
  let padded := bs ++ List.replicate unused false
  (unused :: fixedBE ((bs.length + 7) / 8) (bitsValue padded)).map UInt8.ofNat


/- RFC text (verbatim):
RFC 5280 Appendix B:
   Object Identifiers (OIDs) are used throughout this specification to
   identify certificate policies, public key and signature algorithms,
   certificate extensions, etc.  There is no maximum size for OIDs.
   This specification mandates support for OIDs that have arc elements
   with values that are less than 2^28, that is, they MUST be between 0
   and 268,435,455, inclusive.  This allows each arc element to be
   represented within a single 32-bit word.  Implementations MUST also
   support OIDs where the length of the dotted decimal (see Section 1.4
   of [RFC4512]) string representation can be up to 100 bytes
   (inclusive).  Implementations MUST be able to handle OIDs with up to
   20 elements (inclusive).  CAs SHOULD NOT issue certificates that
   contain OIDs that exceed these requirements.  Likewise, CRL issuers
   SHOULD NOT issue CRLs that contain OIDs that exceed these
   requirements.

RFC 4512 1.4:
   Object identifiers (OIDs) [X.680] are represented in LDAP using a
   dot-decimal format conforming to the ABNF:

      numericoid = number 1*( DOT number )
-/
/-- RFC 5280 Appendix B: the OIDs every implementation MUST support (at most
20 arcs, each below 2^28, and a dotted-decimal form, RFC 4512 1.4, of at most
100 bytes). "CAs SHOULD NOT issue certificates that contain OIDs that exceed
these requirements." A parser accepts every valid OID (`Asn1Spec.Oid.valid`), so it meets the
MUST; an OID outside this set is a SHOULD NOT for the issuer, never a reason
to reject. -/
def OidWithinSupport (o : Oid) : Prop :=
  o.arcs.length ≤ 20 ∧ (∀ a ∈ o.arcs, a < 2 ^ 28) ∧
    (o.arcs.map (fun a => (Nat.toDigits 10 a).length)).sum + (o.arcs.length - 1) ≤ 100

/-! ### Character string types (X.680 clause 41, RFC 3629) -/

/-! The restricted character string types, their tags and the DER rules of
their contents are `rfc/asn1`'s: `Asn1Spec.StringKind`, its `tagNumber`,
`Asn1Spec.StringContent` and `Asn1Spec.TeletexContent` (X.680 41, X.690
8.23). UTF-8 outside ASN.1 values (LDAP strings, URIs, the TLS reference
identifier) is `Asn1Spec.utf8Encode` over `Charsets.IsScalar` code points
(RFC 3629 3). -/

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.23.1:
  8.23       Encoding for values of the restricted character string types
  8.23.1     The data value consists of a string of characters from the character set specified in the ASN.1 type definition.
  8.23.2     Each data value shall be encoded independently of other data values of the same type.

ITU-T X.690 (02/2021) 8.23.3:
  8.23.3      Each character string type shall be encoded as if it had been declared:
  [UNIVERSAL x] IMPLICIT OCTET STRING

  where x is the number of the universal class tag assigned to the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  The value of the octet string is specified in 8.23.4 and 8.23.5.
-/
/-- A character string value: its type and its content octets. -/
structure Str where
  kind : StringKind
  content : Bytes
  deriving Repr

/- RFC text (verbatim):
ITU-T X.690 (02/2021) 8.23.3:
  8.23.3      Each character string type shall be encoded as if it had been declared:
  [UNIVERSAL x] IMPLICIT OCTET STRING

  where x is the number of the universal class tag assigned to the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  The value of the octet string is specified in 8.23.4 and 8.23.5.

ITU-T X.690 (02/2021) 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
def Str.der (s : Str) : Node := .prim (Tag.univ s.kind.tagNumber) s.content

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 51.5.3:
  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/
/-- The string's characters lie in its type's repertoire (`Asn1Spec.PrimDecodes`)
and number between `lo` and `hi` (`hi = none` is MAX), counted as
`rfc/asn1` counts a SIZE constraint (`Asn1Spec.Schema.SizeOk`). -/
def Str.SizeIn (s : Str) (lo : Nat) (hi : Option Nat) : Prop :=
  ∃ v, Asn1Spec.PrimDecodes (.string s.kind) s.content v ∧
    (Asn1Spec.Schema.string s.kind ⟨lo, hi⟩).SizeOk v

end

end X509Spec
