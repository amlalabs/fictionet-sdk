import Charsets.Idna
import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

section

/-!
# Processing rules for internationalized names (RFC 5280 section 7)

RFC 5280 section 7 as updated by RFC 9549, which obsoletes RFC 8399 and
replaces section 7.2, the first paragraph of 7.3, and section 7.5. Which text
each rule follows:

| Section | Text followed | Rule | Stated by |
| --- | --- | --- | --- |
| 7 | RFC 5280 | conformance requirements for storage or comparison of each name form | this file and the 7.1 rows of `X509ProtoSpec` |
| 7.1 | RFC 5280 (not updated) | UTF8String and PrintableString; RFC 4518 preparation with RFC 3454 B.2 case folding; caseIgnoreMatch; stored values; DN and RDN matching; subtree | `NameMatching.valueMatch`, `NameMatching.stringMatch`, `NameMatching.Transcodes`, `AtvMatch`, `RdnMatch`, `DnMatch`, `DnWithin`, `Charsets.prepare`, `Charsets.Profile.caseIgnore` (in `X509ProtoSpec` and `Charsets`) |
| 7.2 | RFC 9549 2.3 | U-labels are converted to A-labels: "xn--" and the Punycode encoding | `DnsNameStored`, `IdnStored`, `StoredLabel`, `Charsets.Idna.Ucd.ALabelOf`, `Charsets.Punycode.encode` |
| 7.2 | RFC 9549 2.3 | DNS names compare case-insensitively whole; name constraints label by label | `DnsNameEqual`, `DnsWithin` |
| 7.2 | RFC 9549 2.3 | SHOULD: display IDNs in Unicode, A-labels converted to U-labels | `IdnDisplay` |
| 7.3 | RFC 9549 2.4 | a domainComponent label from an IDN: all U-labels converted to A-labels | `DcLabelStored` |
| 7.3 | RFC 5280 (rest of 7.3) | domainComponent compares case-insensitively; should display ACE labels as Unicode | `NameMatching.valueMatch`, `DcLabelDisplay` |
| 7.4 | RFC 5280 (not updated) | map IRIs to URIs by RFC 3987 3.1, step 1 variant b (NFC), then step 2 | `IriToUri`, `iriStep2`, `isUcschar`, `isIprivate`, `Asn1Spec.utf8Encode` |
| 7.4 | RFC 5280 | MUST NOT convert the ireg-name before step 2 | `IriToUri` (no such step), `iriStep2_resume` |
| 7.4 | RFC 5280, RFC 3987 5.3, RFC 3986 | prepare URIs for comparison, steps 1 to 5 | `UriComparisonForm`, `UriParts`, `UriSplit`, `uriStep2`, `uriStep3`, `uriStep4`, `uriStep5`, `HostAce` |
| 7.4 | RFC 5280 | recognize scheme-based normalization for ldap, http, https and ftp | `recognizedSchemes`, `defaultPort`, `uriStep5` |
| 7.4 | RFC 5280 | compare URIs case-sensitively, exactly | `UriEquivalent` |
| 7.4 | RFC 5280 | should display URIs converted to Unicode (RFC 3987 3.2) | not stated (see below) |
| 7.5 | RFC 9549 2.5 | ASCII local-part: rfc822Name; non-ASCII local-part: SmtpUTF8Mailbox (RFC 9598 3, which obsoletes RFC 8398) | `MailboxGeneralName` |
| 7.5 | RFC 9549 2.5 | the host-part's U-labels converted to A-labels | `MailboxGeneralName`, `IdnStored` |
| 7.5.2 | RFC 9549 2.5 | no BOM in the UTF8String | `Utf8NoBom`, `MailboxGeneralName` |
| 7.5.2 | RFC 9549 2.5 | the local-part conforms to RFC 6530 and RFC 6531 | `Utf8LocalPart`, `utf8LocalPart_no_backspace` |
| 7.5.1, 7.5.2 | RFC 9549 2.5 | match: local-part exact, host-part case-insensitive | `MailboxMatch` |
| 7.5.1, 7.5.2 | RFC 9549 2.5 | SHOULD: display the host-part in Unicode | `MailboxDisplay` |

Every rule that converts or tests labels is stated over `Charsets.Idna.Ucd`,
the Unicode Character Database of the version the implementation uses (see
`Charsets.Idna`). RFC 3987 3.1 normalizes to NFC as defined by its reference
[UTR15], which RFC 3987 10.1 lists as "Unicode Standard Annex #15, April
2003" (revision 23, Unicode 4.0); `IriToUri` uses the `toNFC` of the same `Ucd`. The Unicode 4.0 tables
are not in this repository (`Charsets.Data` holds Unicode 3.2).

What RFC 8399 changed: it replaced 7.2 and the first paragraph of 7.3 with
IDNA2008 text (U-labels converted to A-labels) and replaced 7.5 to place
addresses with a non-ASCII local-part in SmtpUTF8Mailbox, converting
A-labels to U-labels to compare them. RFC 9549 obsoletes RFC 8399 and is
the text followed here. RFC 9549 1.2: "Now, all IDNs are carried and
processed as A-labels".

Not stated:

* Display (7.2, 7.3, 7.5 "SHOULD convert ... to Unicode"; 7.4 "should
  perform the conversion operation specified in Section 3.2 of [RFC3987]")
  is a property of a user interface. The label conversion they name is
  stated (`IdnDisplay`, `DcLabelDisplay`, `MailboxDisplay`); the URI to IRI
  conversion of RFC 3987 3.2 is not.
* RFC 6530 10.1 "special attention MUST be paid to Unicode normalization"
  addresses, in RFC 6530 10.1, "those who are selecting names for mailboxes"
  and names no test.
* Scheme-based normalization (RFC 3987 5.3.3) of schemes other than the four
  that must be recognized: "Other scheme-specific normalizations are
  possible", defined by each scheme; for those `uriStep5` leaves the URI as
  it is, which is what RFC 5280 7.4 says when "the scheme is not
  recognized".
-/

namespace X509Spec

open Charsets.Idna Charsets.Punycode

/-! ## Domain names (7.2, as replaced by RFC 9549 2.3) -/

/- No RFC rule: every code point is ASCII. -/
def AsciiOnly (s : List Nat) : Prop := ∀ c ∈ s, c < 0x80

/- RFC text (verbatim):
RFC 9549 2.3:
   |  IA5String is limited to the set of ASCII characters.  To
   |  accommodate IDNs, U-labels are converted to A-labels.  The A-label
   |  is the encoding of the U-label according to the Punycode algorithm
   |  [RFC3492] with the ACE prefix "xn--" added at the beginning of the
   |  string.

RFC 9549 1:
   An IDN in Unicode (native character) form contains at least one
   U-label [RFC5890].  IDNs are carried in certificates in ACE-encoded
   form.  That is, all U-labels within an IDN are converted to A-labels.
   Conversion of a U-label to an A-label is described in [RFC5891].
-/
/-- One label of an IDN and the label stored for it: a U-label is stored as
its A-label; a label of ASCII characters only is stored as it is. A label
with a non-ASCII character that is not a U-label has no stored form. -/
def StoredLabel (U : Ucd) (l s : List Nat) : Prop :=
  U.ALabelOf l s ∨ (AsciiOnly l ∧ s = l)

/- RFC text (verbatim):
RFC 9549 2.3:
   |  IA5String is limited to the set of ASCII characters.  To
   |  accommodate IDNs, U-labels are converted to A-labels.  The A-label
   |  is the encoding of the U-label according to the Punycode algorithm
   |  [RFC3492] with the ACE prefix "xn--" added at the beginning of the
   |  string.

RFC 9549 1:
   An IDN in Unicode (native character) form contains at least one
   U-label [RFC5890].  IDNs are carried in certificates in ACE-encoded
   form.  That is, all U-labels within an IDN are converted to A-labels.
   Conversion of a U-label to an A-label is described in [RFC5891].
-/
/-- A domain name, its labels separated by U+002E FULL STOP, and the ASCII
name stored for it: each U-label converted to its A-label. -/
def IdnStored (U : Ucd) (name stored : List Nat) : Prop :=
  ∃ ls ss : List (List Nat), (∀ l ∈ ls, 46 ∉ l) ∧ name = [46].intercalate ls ∧
    stored = [46].intercalate ss ∧ ls.length = ss.length ∧
    ∀ (i : Nat) l s, ls[i]? = some l → ss[i]? = some s → StoredLabel U l s

/- RFC text (verbatim):
RFC 9549 2.3:
   |  Internationalized Domain Names (IDNs) may be included in
   |  certificates and CRLs in the subjectAltName and issuerAltName
   |  extensions, name constraints extension, authority information
   |  access extension, subject information access extension, CRL
   |  distribution points extension, and issuing distribution point
   |  extension.  Each of these extensions uses the GeneralName type;
   |  one choice in GeneralName is the dNSName field, which is defined
   |  as type IA5String.
   |
   |  IA5String is limited to the set of ASCII characters.  To
   |  accommodate IDNs, U-labels are converted to A-labels.  The A-label
   |  is the encoding of the U-label according to the Punycode algorithm
   |  [RFC3492] with the ACE prefix "xn--" added at the beginning of the
   |  string.
-/
/-- The dNSName stored for the domain name `name`: its octets are the ASCII
name with every U-label converted to an A-label. -/
def DnsNameStored (U : Ucd) (name : List Nat) (dnsName : Bytes) : Prop :=
  IdnStored U name dnsName.codes

/- RFC text (verbatim):
RFC 9549 2.3:
   |  When comparing DNS names for equality, conforming implementations
   |  MUST perform a case-insensitive exact match on the entire DNS
   |  name.  When evaluating name constraints, conforming
   |  implementations MUST perform a case-insensitive exact match on a
   |  label-by-label basis.  As noted in Section 4.2.1.10, any DNS name
   |  that may be constructed by adding labels to the left-hand side of
   |  the domain name given as the constraint is considered to fall
   |  within the indicated subtree.
-/
/-- DNS names are equal: a case-insensitive exact match on the entire name.
(Name constraints compare label by label: `DnsWithin`.) -/
def DnsNameEqual (a b : List Nat) : Prop := CiEq a b

/- RFC text (verbatim):
RFC 9549 2.3:
   |  Implementations that have a user interface SHOULD convert IDNs to
   |  Unicode for display.  Specifically, conforming implementations
   |  convert A-labels to U-labels for display purposes.
   |
   |  Implementation consideration: There are increased memory
   |  requirements for IDNs.  An IDN ACE label will begin with the four
   |  additional characters "xn--", and an IDN can require as many as
   |  five ASCII characters to specify a single international character.
-/
/-- The display form of a stored name: each A-label converted to its
U-label, every other label unchanged. Implementations with a user interface
SHOULD display this form. -/
def IdnDisplay (U : Ucd) (stored shown : List Nat) : Prop :=
  ∃ ss ls : List (List Nat), (∀ s ∈ ss, 46 ∉ s) ∧ stored = [46].intercalate ss ∧
    shown = [46].intercalate ls ∧ ss.length = ls.length ∧
    ∀ (i : Nat) s l, ss[i]? = some s → ls[i]? = some l →
      U.ALabelOf l s ∨ (¬ U.ALabel s ∧ l = s)

/-! ## Domain components (7.3, first paragraph replaced by RFC 9549 2.4) -/

/- RFC text (verbatim):
RFC 9549 2.4:
   |  Domain names may also be represented as distinguished names using
   |  domain components in the subject field, the issuer field, the
   |  subjectAltName extension, or the issuerAltName extension.  As with
   |  the dNSName in the GeneralName type, the value of this attribute
   |  is defined as an IA5String.  Each domainComponent attribute
   |  represents a single label.  To represent a label from an IDN in
   |  the distinguished name, the implementation MUST convert all
   |  U-labels to A-labels.
-/
/-- A label of an IDN and the domainComponent value representing it: a
U-label is converted to its A-label. -/
def DcLabelStored (U : Ucd) (label value : List Nat) : Prop :=
  46 ∉ label ∧ StoredLabel U label value

/- RFC text (verbatim):
RFC 5280 7.3:
   Conforming implementations shall perform a case-insensitive exact
   match when comparing domainComponent attributes in distinguished
   names, as described in Section 7.2.

   Implementations should convert ACE labels to Unicode before display.
   Specifically, conforming implementations should perform the
   "ToUnicode" conversion operation specified, as described in Section
   7.2, on each ACE label before displaying the name.
-/
/-- The display form of a domainComponent value: an A-label converted to its
U-label (the conversion of 7.2 as replaced), any other value unchanged.
Comparison is case-insensitive (`NameMatching.valueMatch`). -/
def DcLabelDisplay (U : Ucd) (value shown : List Nat) : Prop :=
  U.ALabelOf shown value ∨ (¬ U.ALabel value ∧ shown = value)

/-! ## IRIs (7.4) -/

/- RFC text (verbatim):
RFC 3987 2.2:
   ucschar        = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF
                  / %x10000-1FFFD / %x20000-2FFFD / %x30000-3FFFD
                  / %x40000-4FFFD / %x50000-5FFFD / %x60000-6FFFD
                  / %x70000-7FFFD / %x80000-8FFFD / %x90000-9FFFD
                  / %xA0000-AFFFD / %xB0000-BFFFD / %xC0000-CFFFD
                  / %xD0000-DFFFD / %xE1000-EFFFD
-/
/-- ucschar of RFC 3987 2.2. -/
def isUcschar (c : Nat) : Bool :=
  (0xA0 ≤ c && c ≤ 0xD7FF) || (0xF900 ≤ c && c ≤ 0xFDCF) || (0xFDF0 ≤ c && c ≤ 0xFFEF) ||
  ((0x10000 ≤ c && c ≤ 0xDFFFD) && c % 0x10000 ≤ 0xFFFD) ||
  (0xE1000 ≤ c && c ≤ 0xEFFFD)

/- RFC text (verbatim):
RFC 3987 2.2:
   iprivate       = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD
-/
/-- iprivate of RFC 3987 2.2. -/
def isIprivate (c : Nat) : Bool :=
  (0xE000 ≤ c && c ≤ 0xF8FF) || (0xF0000 ≤ c && c ≤ 0xFFFFD) || (0x100000 ≤ c && c ≤ 0x10FFFD)

/- No RFC rule: an uppercase hexadecimal digit, for 0 to 15. -/
def hexUpper (d : Nat) : Nat := if d < 10 then 0x30 + d else 0x41 + (d - 10)

/- RFC text (verbatim):
RFC 3987 3.1:
   Step 2.  For each character in 'ucschar' or 'iprivate', apply steps
            2.1 through 2.3 below.

       2.1.  Convert the character to a sequence of one or more octets
             using UTF-8 [RFC3629].

       2.2.  Convert each octet to %HH, where HH is the hexadecimal
             notation of the octet value.  Note that this is identical
             to the percent-encoding mechanism in section 2.1 of
             [RFC3986].  To reduce variability, the hexadecimal notation
             SHOULD use uppercase letters.

       2.3.  Replace the original character with the resulting character
             sequence (i.e., a sequence of %HH triplets).
-/
/-- Step 2 of RFC 3987 3.1: each ucschar or iprivate character replaced by
the %HH triplets of its UTF-8 octets, hexadecimal in uppercase. -/
def iriStep2 (iri : List Nat) : List Nat :=
  iri.flatMap fun c =>
    if isUcschar c || isIprivate c then
      (utf8Encode c).flatMap fun o => [0x25, hexUpper (o / 16), hexUpper (o % 16)]
    else [c]

/- RFC text (verbatim):
RFC 5280 7.4:
   Internationalized Resource Identifiers (IRIs) are the
   internationalized complement to the Uniform Resource Identifier
   (URI).  IRIs are sequences of characters from Unicode, while URIs are
   sequences of characters from the ASCII character set.  [RFC3987]
   defines a mapping from IRIs to URIs.  While IRIs are not encoded
   directly in any certificate fields or extensions, their mapped URIs
   may be included in certificates and CRLs.  URIs may appear in the
   subjectAltName and issuerAltName extensions, name constraints
   extension, authority information access extension, subject
   information access extension, issuing distribution point extension,
   and CRL distribution points extension.  Each of these extensions uses
   the GeneralName type; URIs are encoded in the
   uniformResourceIdentifier field in GeneralName, which is defined as
   type IA5String.

RFC 5280 7.4:
   To accommodate IRIs in the current structure, conforming
   implementations MUST map IRIs to URIs as specified in Section 3.1 of
   [RFC3987], with the following clarifications:

      *  in step 1, generate a UCS character sequence from the original
         IRI format normalizing according to the NFC as specified in
         Variant b (normalization according to NFC);

      *  perform step 2 using the output from step 1.

   Implementations MUST NOT convert the ireg-name component before
   performing step 2.

RFC 3987 3.1:
   Applications MUST map IRIs to URIs by using the following two steps.

   Step 1.  Generate a UCS character sequence from the original IRI
            format.  This step has the following three variants,
            depending on the form of the input:

            a. If the IRI is written on paper, read aloud, or otherwise
               represented as a sequence of characters independent of
               any character encoding, represent the IRI as a sequence
               of characters from the UCS normalized according to
               Normalization Form C (NFC, [UTR15]).

            b. If the IRI is in some digital representation (e.g., an
               octet stream) in some known non-Unicode character
               encoding, convert the IRI to a sequence of characters
               from the UCS normalized according to NFC.
-/
/-- The URI an IRI (a sequence of UCS characters) maps to before it is
stored: step 1 normalizes to NFC (variant b), step 2 percent-encodes. No
step converts the ireg-name (the MAY of RFC 3987 3.1 that 7.4 excludes). -/
def IriToUri (U : Ucd) (iri uri : List Nat) : Prop := uri = iriStep2 (U.toNFC iri)

/-! ### Comparing URIs (7.4) -/

/- RFC text (verbatim):
RFC 3986 3.2:
      authority   = [ userinfo "@" ] host [ ":" port ]

RFC 3986 3.2.3:
      port        = *DIGIT
-/
/-- The subcomponents of an authority. -/
structure AuthorityParts where
  userinfo : Option (List Nat)
  host : List Nat
  port : Option (List Nat)

/- RFC text (verbatim):
RFC 3986 B:
      ^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?
       12            3  4          5       6  7        8 9

   The numbers in the second line above are only to assist readability;
   they indicate the reference points for each subexpression (i.e., each
   paired parenthesis).  We refer to the value matched for subexpression
   <n> as $<n>.  For example, matching the above expression to

      http://www.ics.uci.edu/pub/ietf/uri/#Related

   results in the following subexpression matches:

      $1 = http:
      $2 = http
      $3 = //www.ics.uci.edu
      $4 = www.ics.uci.edu
      $5 = /pub/ietf/uri/
      $6 = <undefined>
      $7 = <undefined>
      $8 = #Related
      $9 = Related

   where <undefined> indicates that the component is not present, as is
   the case for the query component in the above example.  Therefore, we
   can determine the value of the five components as

      scheme    = $2
      authority = $4
      path      = $5
-/
/-- The five components of a URI, the authority split into subcomponents. -/
structure UriParts where
  scheme : List Nat
  authority : Option AuthorityParts
  path : List Nat
  query : Option (List Nat)
  fragment : Option (List Nat)

/- RFC text (verbatim):
RFC 3986 3.2:
      authority   = [ userinfo "@" ] host [ ":" port ]
-/
/-- An authority from its subcomponents. -/
def AuthorityParts.recompose (a : AuthorityParts) : List Nat :=
  (match a.userinfo with | some u => u ++ [64] | none => []) ++ a.host ++
    (match a.port with | some p => 58 :: p | none => [])

/- RFC text (verbatim):
RFC 3986 5.3:
   Parsed URI components can be recomposed to obtain the corresponding
   URI reference string.  Using pseudocode, this would be:

      result = ""

      if defined(scheme) then
         append scheme to result;
         append ":" to result;
      endif;

      if defined(authority) then
         append "//" to result;
         append authority to result;
      endif;

      append path to result;

      if defined(query) then
         append "?" to result;
         append query to result;
      endif;

      if defined(fragment) then
         append "#" to result;
         append fragment to result;
      endif;

      return result;

   Note that we are careful to preserve the distinction between a
   component that is undefined, meaning that its separator was not
   present in the reference, and a component that is empty, meaning that
   the separator was present and was immediately followed by the next
   component separator or the end of the reference.
-/
/-- A URI from its components (RFC 3986 5.3). -/
def UriParts.recompose (p : UriParts) : List Nat :=
  p.scheme ++ [58] ++ (match p.authority with | some a => [47, 47] ++ a.recompose | none => []) ++
    p.path ++ (match p.query with | some q => 63 :: q | none => []) ++
    (match p.fragment with | some f => 35 :: f | none => [])

/- RFC text (verbatim):
RFC 3986 B:
   As the "first-match-wins" algorithm is identical to the "greedy"
   disambiguation method used by POSIX regular expressions, it is
   natural and commonplace to use a regular expression for parsing the
   potential five components of a URI reference.

   The following line is the regular expression for breaking-down a
   well-formed URI reference into its components.

      ^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?
       12            3  4          5       6  7        8 9

   The numbers in the second line above are only to assist readability;
   they indicate the reference points for each subexpression (i.e., each
   paired parenthesis).  We refer to the value matched for subexpression
   <n> as $<n>.  For example, matching the above expression to

      http://www.ics.uci.edu/pub/ietf/uri/#Related

   results in the following subexpression matches:

      $1 = http:
      $2 = http
      $3 = //www.ics.uci.edu
      $4 = www.ics.uci.edu
      $5 = /pub/ietf/uri/
      $6 = <undefined>
      $7 = <undefined>
      $8 = #Related
      $9 = Related

   where <undefined> indicates that the component is not present, as is
   the case for the query component in the above example.  Therefore, we
   can determine the value of the five components as

      scheme    = $2
      authority = $4
      path      = $5

RFC 3986 3.2:
      authority   = [ userinfo "@" ] host [ ":" port ]

RFC 3986 3.2.3:
      port        = *DIGIT
-/
/-- `p` are the components of URI `s`, as the regular expression of RFC 3986
Appendix B finds them: a scheme ending at the first ":", an authority after
"//" up to the next "/", "?" or "#", a path up to "?" or "#", a query up to
"#", a fragment. In the authority, userinfo ends at "@" and the port is the
digits after the ":" that follows the host; a host holds ":" only as an
IP-literal in brackets. -/
def UriSplit (s : List Nat) (p : UriParts) : Prop :=
  s = p.recompose ∧ p.scheme ≠ [] ∧ (∀ c ∈ p.scheme, c ∉ [58, 47, 63, 35]) ∧
  (∀ a, p.authority = some a →
    (∀ c ∈ a.recompose, c ∉ [47, 63, 35]) ∧ (∀ u, a.userinfo = some u → 64 ∉ u) ∧ 64 ∉ a.host ∧
    (58 ∉ a.host ∨ ∃ inner, a.host = 91 :: inner ++ [93] ∧ 93 ∉ inner) ∧
    (∀ q, a.port = some q → ∀ c ∈ q, isDigit c)) ∧
  (p.authority = none → p.path.take 2 ≠ [47, 47]) ∧
  (∀ c ∈ p.path, c ∉ [63, 35]) ∧ (∀ q, p.query = some q → 35 ∉ q)

/- No RFC rule: the value of a hexadecimal digit. -/
def hexValue (c : Nat) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c - 0x41 + 10)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c - 0x61 + 10)
  else none

/- RFC text (verbatim):
RFC 3986 2.1:
   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG
-/
/-- The octets a string percent-decodes to: "%" HEXDIG HEXDIG is one octet,
every other character its own code; a "%" without two hexadecimal digits
fails. -/
def pctDecode : List Nat → Option (List Nat)
  | [] => some []
  | 37 :: a :: b :: rest =>
    match hexValue a, hexValue b with
    | some x, some y => (pctDecode rest).map ((16 * x + y) :: ·)
    | _, _ => none
  | 37 :: _ => none
  | c :: rest => (pctDecode rest).map (c :: ·)

/- RFC text (verbatim):
RFC 5280 7.4:
      *  Step 1: Where IRIs allow the usage of IDNs, those names MUST be
         converted to ASCII Compatible Encoding as specified in Section
         7.2 above.

RFC 3986 3.2.2:
   The reg-name syntax allows percent-encoded octets in order to
   represent non-ASCII registered names in a uniform way that is
   independent of the underlying name resolution technology.  Non-ASCII
   characters must first be encoded according to UTF-8 [STD63], and then
   each octet of the corresponding UTF-8 sequence must be percent-
   encoded to be represented as URI characters.  URI producing
   applications must not use percent-encoding in host unless it is used
   to represent a UTF-8 character sequence.  When a non-ASCII registered
   name represents an internationalized domain name intended for
   resolution via the DNS, the name must be transformed to the IDNA
   encoding [RFC3490] prior to name lookup.  URI producers should
   provide these registered names in the IDNA encoding, rather than a
   percent-encoding, if they wish to maximize interoperability with
   legacy URI resolvers.
-/
/-- Step 1 on a host: a host whose octets are the UTF-8 of a name with a
non-ASCII character is an IDN, and becomes the ASCII name with its U-labels
converted to A-labels (7.2 as replaced); any other host is unchanged. -/
def HostAce (U : Ucd) (host host' : List Nat) : Prop :=
  (∃ octs cps, pctDecode host = some octs ∧ (∀ c ∈ cps, Charsets.IsScalar c) ∧ octs = cps.flatMap utf8Encode ∧ ¬ AsciiOnly cps ∧
    IdnStored U cps host') ∨
  ((¬ ∃ octs cps, pctDecode host = some octs ∧ (∀ c ∈ cps, Charsets.IsScalar c) ∧ octs = cps.flatMap utf8Encode ∧ ¬ AsciiOnly cps) ∧
    host' = host)

/- RFC text (verbatim):
RFC 5280 7.4:
      *  Step 2: The scheme and host are normalized to lowercase, as
         described in Section 5.3.2.1 of [RFC3987].

RFC 3987 5.3.2.1:
   When an IRI uses components of the generic syntax, the component
   syntax equivalence rules always apply; namely, that the scheme and
   US-ASCII only host are case insensitive and therefore should be
   normalized to lowercase.  For example, the URI
   "HTTP://www.EXAMPLE.com/" is equivalent to "http://www.example.com/".
   Case equivalence for non-ASCII characters in IRI components that are
   IDNs are discussed in section 5.3.3.  The other generic syntax
   components are assumed to be case sensitive unless specifically
   defined otherwise by the scheme.
-/
/-- Step 2: scheme and host in lowercase. -/
def uriStep2 (p : UriParts) : UriParts :=
  { p with
    scheme := p.scheme.map asciiLower
    authority := p.authority.map fun a => { a with host := a.host.map asciiLower } }

/- RFC text (verbatim):
RFC 3987 5.3.2.3:
   The percent-encoding mechanism (section 2.1 of [RFC3986]) is a
   frequent source of variance among otherwise identical IRIs.  In
   addition to the case normalization issue noted above, some IRI
   producers percent-encode octets that do not require percent-encoding,
   resulting in IRIs that are equivalent to their non encoded
   counterparts.  These IRIs should be normalized by decoding any
   percent-encoded octet sequence that corresponds to an unreserved
   character, as described in section 2.3 of [RFC3986].

RFC 3987 5.3.2.3:
   If this kind of equivalence is to be tested, the percent-encoding of
   both IRIs to be compared has to be aligned; for example, by
   converting both IRIs to URIs (see section 3.1), eliminating escape
   differences in the resulting URIs, and making sure that the case of
   the hexadecimal characters in the percent-encoding is always the same

RFC 3987 5.3.2.1:
   For all IRIs, the hexadecimal digits within a percent-encoding
   triplet (e.g., "%3a" versus "%3A") are case-insensitive and therefore
   should be normalized to use uppercase letters for the digits A - F.
-/
open Classical in
/-- Percent-encoding normalization: a triplet that encodes an unreserved
character becomes that character; every other triplet has uppercase
hexadecimal digits. Unreserved is `isUnreserved` (RFC 3986 2.3). -/
noncomputable def pctNormalize : List Nat → List Nat
  | [] => []
  | 37 :: a :: b :: rest =>
    match hexValue a, hexValue b with
    | some x, some y =>
      if isUnreserved (16 * x + y) then (16 * x + y) :: pctNormalize rest
      else 37 :: hexUpper x :: hexUpper y :: pctNormalize rest
    | _, _ => 37 :: pctNormalize (a :: b :: rest)
  | c :: rest => c :: pctNormalize rest

/- RFC text (verbatim):
RFC 5280 7.4:
      *  Step 3: Perform percent-encoding normalization, as specified in
         Section 5.3.2.3 of [RFC3987].
-/
/-- Step 3, on every component that may hold percent-encodings. -/
noncomputable def uriStep3 (p : UriParts) : UriParts :=
  { p with
    authority := p.authority.map fun a =>
      { a with userinfo := a.userinfo.map pctNormalize, host := pctNormalize a.host }
    path := pctNormalize p.path
    query := p.query.map pctNormalize
    fragment := p.fragment.map pctNormalize }

/- No RFC rule: the output buffer with its last segment and that segment's
preceding "/" (if any) removed. -/
def dropLastSegment (out : List Nat) : List Nat :=
  ((out.reverse.dropWhile (· != 47)).drop 1).reverse

/- RFC text (verbatim):
RFC 3986 5.2.4:
   2.  While the input buffer is not empty, loop as follows:

       A.  If the input buffer begins with a prefix of "../" or "./",
           then remove that prefix from the input buffer; otherwise,

       B.  if the input buffer begins with a prefix of "/./" or "/.",
           where "." is a complete path segment, then replace that
           prefix with "/" in the input buffer; otherwise,

       C.  if the input buffer begins with a prefix of "/../" or "/..",
           where ".." is a complete path segment, then replace that
           prefix with "/" in the input buffer and remove the last
           segment and its preceding "/" (if any) from the output
           buffer; otherwise,

       D.  if the input buffer consists only of "." or "..", then remove
           that from the input buffer; otherwise,

       E.  move the first path segment in the input buffer to the end of
           the output buffer, including the initial "/" character (if
           any) and any subsequent characters up to, but not including,
           the next "/" character or the end of the input buffer.
-/
/-- The loop of remove_dot_segments. Every step shortens the input buffer,
so `fuel` = its length is never exhausted first. -/
def removeDotLoop : (fuel : Nat) → (input output : List Nat) → List Nat
  | 0, _, output => output
  | _ + 1, [], output => output
  | fuel + 1, 46 :: 46 :: 47 :: rest, output => removeDotLoop fuel rest output
  | fuel + 1, 46 :: 47 :: rest, output => removeDotLoop fuel rest output
  | fuel + 1, 47 :: 46 :: 47 :: rest, output => removeDotLoop fuel (47 :: rest) output
  | fuel + 1, [47, 46], output => removeDotLoop fuel [47] output
  | fuel + 1, 47 :: 46 :: 46 :: 47 :: rest, output =>
    removeDotLoop fuel (47 :: rest) (dropLastSegment output)
  | fuel + 1, [47, 46, 46], output => removeDotLoop fuel [47] (dropLastSegment output)
  | fuel + 1, [46], output => removeDotLoop fuel [] output
  | fuel + 1, [46, 46], output => removeDotLoop fuel [] output
  | fuel + 1, 47 :: rest, output =>
    let seg := rest.takeWhile (· != 47)
    removeDotLoop fuel (rest.drop seg.length) (output ++ 47 :: seg)
  | fuel + 1, c :: rest, output =>
    let seg := (c :: rest).takeWhile (· != 47)
    removeDotLoop fuel ((c :: rest).drop seg.length) (output ++ seg)

end X509Spec

end
