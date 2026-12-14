import X509.Spec.Internationalized.Part1

section

namespace X509Spec

open Charsets.Idna Charsets.Punycode

/- RFC text (verbatim):
RFC 3986 5.2.4:
   1.  The input buffer is initialized with the now-appended path
       components and the output buffer is initialized to the empty
       string.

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

   3.  Finally, the output buffer is returned as the result of
       remove_dot_segments.
-/
/-- remove_dot_segments of RFC 3986 5.2.4. -/
def removeDotSegments (path : List Nat) : List Nat := removeDotLoop path.length path []

/- RFC text (verbatim):
RFC 5280 7.4:
      *  Step 4: Perform path segment normalization, as specified in
         Section 5.3.2.4 of [RFC3987].

RFC 3987 5.3.2.4:
   The complete path segments "." and ".." are intended only for use
   within relative references (section 4.1 of [RFC3986]) and are removed
   as part of the reference resolution process (section 5.2 of
   [RFC3986]).  However, some implementations may incorrectly assume
   that reference resolution is not necessary when the reference is
   already an IRI, and thus fail to remove dot-segments when they occur
   in non-relative paths.  IRI normalizers should remove dot-segments by
   applying the remove_dot_segments algorithm to the path, as described
   in section 5.2.4 of [RFC3986].
-/
/-- Step 4: dot-segments removed from the path. -/
def uriStep4 (p : UriParts) : UriParts := { p with path := removeDotSegments p.path }

/- RFC text (verbatim):
RFC 5280 7.4:
   Conforming implementations MUST recognize and perform scheme-based
   normalization for the following schemes: ldap, http, https, and ftp.
   If the scheme is not recognized, step 5 is omitted.
-/
/-- The schemes whose scheme-based normalization must be recognized. -/
def recognizedSchemes : List (List Nat) := [ascii "ldap", ascii "http", ascii "https", ascii "ftp"]

/- RFC text (verbatim):
RFC 9110 4.2.1:
   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the

RFC 9110 4.2.2:
   The origin server for an "https" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 443 (the reserved port
   for HTTP over TLS) is the default.  The origin determines who has the

RFC 1738 3.2:
   omitted, the port defaults to 21.

RFC 4516 3:
      The default LDAP port is TCP port 389.
-/
/-- The default port of a recognized scheme. -/
def defaultPort (scheme : List Nat) : Option Nat :=
  if scheme = ascii "http" then some 80
  else if scheme = ascii "https" then some 443
  else if scheme = ascii "ftp" then some 21
  else if scheme = ascii "ldap" then some 389
  else none

/- RFC text (verbatim):
RFC 5280 7.4:
      *  Step 5: If recognized, the implementation MUST perform scheme-
         based normalization as specified in Section 5.3.3 of [RFC3987].

RFC 3987 5.3.3:
   In general, an IRI that uses the generic syntax for authority with an
   empty path should be normalized to a path of "/".  Likewise, an
   explicit ":port", for which the port is empty or the default for the
   scheme, is equivalent to one where the port and its ":" delimiter are
   elided and thus should be removed by scheme-based normalization.  For
   example, the second IRI above is the normal form for the "http"
-/
/-- Step 5 for a recognized scheme: a port that is empty or the scheme's
default is removed with its ":", and an empty path after an authority
becomes "/". Other schemes are left as they are. -/
def uriStep5 (p : UriParts) : UriParts :=
  if p.scheme ∈ recognizedSchemes then
    { p with
      authority := p.authority.map fun a =>
        { a with port := match a.port with
          | some q => if q = [] ∨ some (decValue q) = defaultPort p.scheme then none else some q
          | none => none }
      path := if p.authority.isSome ∧ p.path = [] then [47] else p.path }
  else p

/- RFC text (verbatim):
RFC 5280 7.4:
   Before URIs may be compared, conforming implementations MUST perform
   a combination of the syntax-based and scheme-based normalization
   techniques described in [RFC3987].  Specifically, conforming
   implementations MUST prepare URIs for comparison as follows:

      *  Step 1: Where IRIs allow the usage of IDNs, those names MUST be
         converted to ASCII Compatible Encoding as specified in Section
         7.2 above.

      *  Step 2: The scheme and host are normalized to lowercase, as
         described in Section 5.3.2.1 of [RFC3987].

      *  Step 3: Perform percent-encoding normalization, as specified in
         Section 5.3.2.3 of [RFC3987].

      *  Step 4: Perform path segment normalization, as specified in
         Section 5.3.2.4 of [RFC3987].

      *  Step 5: If recognized, the implementation MUST perform scheme-
         based normalization as specified in Section 5.3.3 of [RFC3987].

   Conforming implementations MUST recognize and perform scheme-based
   normalization for the following schemes: ldap, http, https, and ftp.
   If the scheme is not recognized, step 5 is omitted.
-/
/-- The form of URI `uri` that is compared: the URI split into components,
step 1 on the host where `idnHost` (applied to the lowercase scheme) says
the scheme carries domain names in its host, then steps 2 to 5. A URI whose
host has a non-ASCII label that is not a U-label has no form. -/
def UriComparisonForm (U : Ucd) (idnHost : List Nat → Prop) (uri form : List Nat) : Prop :=
  ∃ p q, UriSplit uri p ∧
    (match p.authority with
     | some a =>
       ∃ h, (idnHost (p.scheme.map asciiLower) → HostAce U a.host h) ∧
         (¬ idnHost (p.scheme.map asciiLower) → h = a.host) ∧
         q = { p with authority := some { a with host := h } }
     | none => q = p) ∧
    form = (uriStep5 (uriStep4 (uriStep3 (uriStep2 q)))).recompose

/- RFC text (verbatim):
RFC 5280 7.4:
   When comparing URIs for equivalence, conforming implementations shall
   perform a case-sensitive exact match.
-/
/-- Two URIs are equivalent: their comparison forms match exactly. The hosts
of the recognized schemes are domain names. -/
def UriEquivalent (U : Ucd) (idnHost : List Nat → Prop) (a b : List Nat) : Prop :=
  (∀ s ∈ recognizedSchemes, idnHost s) ∧
  ∃ f, UriComparisonForm U idnHost a f ∧ UriComparisonForm U idnHost b f

/-! ## Electronic mail addresses (7.5, replaced by RFC 9549 2.5) -/

/- RFC text (verbatim):
RFC 6532 3.1:
   UTF8-non-ascii  =   UTF8-2 / UTF8-3 / UTF8-4

RFC 3629 4:
   UTF8-2      = %xC2-DF UTF8-tail

   UTF8-3      = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                 %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
   UTF8-4      = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                 %xF4 %x80-8F 2( UTF8-tail )
   UTF8-tail   = %x80-BF
-/
/-- A character UTF8-non-ascii encodes: a Unicode scalar value from U+0080
(UTF8-2, UTF8-3 and UTF8-4 are the UTF-8 forms of exactly these). -/
def IsUtf8NonAscii (c : Nat) : Prop := 0x80 ≤ c ∧ Charsets.IsScalar c

/- RFC text (verbatim):
RFC 5321 4.1.2:
   qtextSMTP      = %d32-33 / %d35-91 / %d93-126

RFC 6531 3.3:
   qtextSMTP  =/ UTF8-non-ascii
    ; extend the definition of qtextSMTP in RFC 5321, Section 4.1.2
-/
/-- qtextSMTP as extended by RFC 6531. -/
def IsQtextSmtpUtf8 (c : Nat) : Prop :=
  (32 ≤ c ∧ c ≤ 33) ∨ (35 ≤ c ∧ c ≤ 91) ∨ (93 ≤ c ∧ c ≤ 126) ∨ IsUtf8NonAscii c

/- RFC text (verbatim):
RFC 5321 4.1.2:
   Local-part     = Dot-string / Quoted-string
                  ; MAY be case-sensitive

   Dot-string     = Atom *("."  Atom)

   Atom           = 1*atext

   Quoted-string  = DQUOTE *QcontentSMTP DQUOTE

   QcontentSMTP   = qtextSMTP / quoted-pairSMTP

   quoted-pairSMTP  = %d92 %d32-126

RFC 6531 3.3:
   o  The definition of <atext> is extended to permit both the RFC 5321
      definition and a UTF-8 string.  That string MUST NOT contain any
      of the ASCII graphics or control characters.

RFC 6531 3.3:
   atext   =/  UTF8-non-ascii
    ; extend the implicit definition of atext in
    ; RFC 5321, Section 4.1.2, which ultimately points to
    ; the actual definition in RFC 5322, Section 3.2.3
-/
/-- Local-part of RFC 5321 4.1.2 with atext and qtextSMTP extended by
UTF8-non-ascii (RFC 6531 3.3), on characters. -/
def Utf8LocalPart (s : List Nat) : Prop :=
  (∃ atoms : List (List Nat), atoms ≠ [] ∧
    (∀ a ∈ atoms, a ≠ [] ∧ ∀ c ∈ a, isAtext c ∨ IsUtf8NonAscii c) ∧ s = [46].intercalate atoms) ∨
  (∃ inner, s = 34 :: inner ++ [34] ∧ Quoted IsQtextSmtpUtf8 inner)

/- RFC text (verbatim):
RFC 3629 6:
   The UCS character U+FEFF "ZERO WIDTH NO-BREAK SPACE" is also known
   informally as "BYTE ORDER MARK" (abbreviated "BOM").  This character
   can be used as a genuine "ZERO WIDTH NO-BREAK SPACE" within text, but
   the BOM name hints at a second possible usage of the character:  to
   prepend a U+FEFF character to a stream of UCS characters as a
   "signature".  A receiver of such a serialized stream may then use the
   initial character as a hint that the stream consists of UCS
   characters and also to recognize which UCS encoding is involved and,
   with encodings having a multi-octet encoding unit, as a way to

   recognize the serialization order of the octets.  UTF-8 having a
   single-octet encoding unit, this last function is useless and the BOM
   will always appear as the octet sequence EF BB BF.
-/
/-- The octets do not start with a Byte Order Mark, EF BB BF. -/
def Utf8NoBom (octets : List Nat) : Prop := octets.take 3 ≠ [0xEF, 0xBB, 0xBF]

/- RFC text (verbatim):
RFC 9549 2.5:
   |  Electronic Mail addresses may be included in certificates and CRLs
   |  in the subjectAltName and issuerAltName extensions, name
   |  constraints extension, authority information access extension,
   |  subject information access extension, issuing distribution point
   |  extension, or CRL distribution points extension.  Each of these
   |  extensions uses the GeneralName construct.  If the email address
   |  includes an IDN but the local-part of the email address can be
   |  represented in ASCII, then the email address is placed in the
   |  rfc822Name choice of GeneralName, which is defined as type
   |  IA5String.  If the local-part of the internationalized email
   |  address cannot be represented in ASCII, then the internationalized
   |  email address is placed in the otherName choice of GeneralName
   |  using the conventions in RFC 8398 [RFC8398].
   |
   |  When the host-part contains an IDN, conforming implementations
   |  MUST convert all U-labels to A-labels.

RFC 9549 2.5:
   |  When the local-part contains non-ASCII characters, conforming
   |  implementations MUST place the internationalized email address in
   |  the SmtpUTF8Mailbox within the otherName choice of GeneralName as
   |  specified in Section 3 of RFC 8398 [RFC8398].  Note that the UTF8
   |  encoding of the internationalized email address MUST NOT contain a
   |  Byte-Order-Mark (BOM) [RFC3629] to aid comparison.  The email
   |  address local-part within the SmtpUTF8Mailbox MUST conform to the
   |  requirements of [RFC6530] and [RFC6531].

RFC 9598 3:
   When the subjectAltName (or issuerAltName) extension contains an
   internationalized email address with a non-ASCII Local-part, the
   address MUST be stored in the SmtpUTF8Mailbox name form of otherName.
-/
/-- The GeneralName for the email address with local part `lp` and host-part
`host` (in Unicode form): the host-part's U-labels converted to A-labels;
an ASCII local-part gives an rfc822Name; a non-ASCII local-part, which
conforms to RFC 6531, gives an SmtpUTF8Mailbox otherName whose UTF8String
holds no BOM. -/
def MailboxGeneralName (U : Ucd) (lp host : List Nat) (g : GeneralName) : Prop :=
  ∃ h, IdnStored U host h ∧
    ((AsciiOnly lp ∧ ∃ b, g = .rfc822Name b ∧ Bytes.codes b = lp ++ [64] ++ h) ∨
     (¬ AsciiOnly lp ∧ Utf8LocalPart lp ∧ ∃ b, g = .otherName oidSmtpUTF8Mailbox (.prim (Tag.univ Asn1Spec.StringKind.utf8.tagNumber) b) ∧
        Bytes.codes b = (lp ++ [64] ++ h).flatMap utf8Encode ∧ Utf8NoBom (Bytes.codes b)))

/- RFC text (verbatim):
RFC 9549 2.5:
   |  7.5.1.  Local-Part Contains Only ASCII Characters
   |
   |  Two email addresses are considered to match if:
   |
   |  1)  The local-part of each name is an exact match, AND
   |
   |  2)  The host-part of each name matches using a case-insensitive
   |      ASCII comparison.

RFC 9549 2.5:
   |  7.5.2.  Local-Part Contains Non-ASCII Characters
   |
   |  When the local-part contains non-ASCII characters, conforming
   |  implementations MUST place the internationalized email address in
   |  the SmtpUTF8Mailbox within the otherName choice of GeneralName as
   |  specified in Section 3 of RFC 8398 [RFC8398].  Note that the UTF8
   |  encoding of the internationalized email address MUST NOT contain a
   |  Byte-Order-Mark (BOM) [RFC3629] to aid comparison.  The email
   |  address local-part within the SmtpUTF8Mailbox MUST conform to the
   |  requirements of [RFC6530] and [RFC6531].

RFC 9549 2.5:
   |  Two email addresses are considered to match if:
   |
   |  1)  The local-part of each name is an exact match, AND
   |
   |  2)  The host-part of each name matches using a case-insensitive
   |      ASCII comparison.
-/
/-- Two email addresses (as characters) match: the local-parts, everything
before the last "@", are an exact match and the host-parts match by a
case-insensitive ASCII comparison. -/
def MailboxMatch (a b : List Nat) : Prop :=
  ∃ la ha lb hb, a = la ++ [64] ++ ha ∧ b = lb ++ [64] ++ hb ∧ 64 ∉ ha ∧ 64 ∉ hb ∧ la = lb ∧ CiEq ha hb

/- RFC text (verbatim):
RFC 9549 2.5:
   |  Implementations that have a user interface SHOULD convert the
   |  host-part of internationalized email addresses specified in these
   |  extensions to Unicode before display.  Specifically, conforming
   |  implementations convert A-labels to U-labels for display purposes.
-/
/-- The display form of an email address: the host-part with A-labels
converted to U-labels. Implementations with a user interface SHOULD display
this form. -/
def MailboxDisplay (U : Ucd) (addr shown : List Nat) : Prop :=
  ∃ lp h h', addr = lp ++ [64] ++ h ∧ 64 ∉ h ∧ IdnDisplay U h h' ∧ shown = lp ++ [64] ++ h'

end X509Spec

end
