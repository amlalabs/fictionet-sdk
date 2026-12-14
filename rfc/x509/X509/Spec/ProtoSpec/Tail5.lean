import X509.Spec.ProtoSpec.Tail4

section

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 7.1:
   Conforming implementations MUST use the LDAP StringPrep profile
   (including insignificant space handling), as specified in [RFC4518],
   as the basis for comparison of distinguished name attributes encoded
   in either PrintableString or UTF8String.  Conforming implementations
   MUST support name comparisons using caseIgnoreMatch.  Support for
   attribute types that use other equality matching rules is optional.

RFC 5280 4.2.1.10:
   The syntax and semantics for name constraints for otherName,
   ediPartyName, and registeredID are not defined by this specification,
   however, syntax and semantics for name constraints for other name
   forms may be specified in other documents.
-/
/-- The comparisons that RFC 5280 makes optional, leaves to the
implementation, or does not define. -/
structure NameMatching where
  /- RFC text (verbatim):
  RFC 5280 7.1:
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
  -/
  /-- 7.1: "Implementations may encounter certificates and CRLs with names
  encoded using TeletexString, BMPString, or UniversalString, but support
  for these is OPTIONAL." Whether the implementation compares values of the
  kind. PrintableString and UTF8String are always compared: "Conforming
  implementations MUST support UTF8String and PrintableString." -/
  comparesLegacy : StringKind → Bool
  /- RFC text (verbatim):
  RFC 4518 2.1:
  2.1.  Transcode

     Each non-Unicode string value is transcoded to Unicode.

     PrintableString [X.680] values are transcoded directly to Unicode.

     UniversalString, UTF8String, and bmpString [X.680] values need not be
     transcoded as they are Unicode-based strings (in the case of
     bmpString, a subset of Unicode).

     TeletexString [X.680] values are transcoded to Unicode.  As there is
     no standard for mapping TeletexString values to Unicode, the mapping
     is left a local matter.

     For these and other reasons, use of TeletexString is NOT RECOMMENDED.

     The output is the transcoded string.
  -/
  /-- RFC 4518 2.1: "TeletexString [X.680] values are transcoded to Unicode.
  As there is no standard for mapping TeletexString values to Unicode, the
  mapping is left a local matter." The implementation's mapping, used when
  it compares TeletexString. -/
  teletexToUnicode : Bytes → Option (List Nat)
  /- RFC text (verbatim):
  RFC 5280 7.1:
     Conforming implementations MUST use the LDAP StringPrep profile
     (including insignificant space handling), as specified in [RFC4518],
     as the basis for comparison of distinguished name attributes encoded
     in either PrintableString or UTF8String.  Conforming implementations
     MUST support name comparisons using caseIgnoreMatch.  Support for
     attribute types that use other equality matching rules is optional.

  RFC 5280 4.1.2.6:
     The subject field is defined as the X.501 type Name.  Implementation
     requirements for this field are those defined for the issuer field
     (Section 4.1.2.4).  Implementations of this specification MUST be
     prepared to receive subject names containing the attribute types
     required for the issuer field.  Implementations of this specification
     SHOULD be prepared to receive subject names containing the
     recommended attribute types for the issuer field.  The syntax and
     associated object identifiers (OIDs) for these attribute types are
     provided in the ASN.1 modules in Appendix A.  Implementations of this
     specification MAY use the comparison rules in Section 7.1 to process
     unfamiliar attribute types (i.e., for name chaining) whose attribute
     values use one of the encoding options from DirectoryString.  Binary
     comparison should be used when unfamiliar attribute types include
     attribute values with encoding options other than those found in
     DirectoryString.  This allows implementations to process certificates
     with unfamiliar attributes in the subject name.
  -/
  /-- 7.1: "Support for attribute types that use other equality matching
  rules is optional." The comparison of two values neither of which is a
  DirectoryString kind of string, for attribute types other than
  domainComponent and emailAddress. It is symmetric and transitive. -/
  otherMatch : Oid → Node → Node → Prop
  /- No RFC rule: a property the comparison must have to be a matching rule; no RFC sentence states it -/
  otherSymm : ∀ o v w, otherMatch o v w → otherMatch o w v
  /- No RFC rule: a property the comparison must have to be a matching rule; no RFC sentence states it -/
  otherTrans : ∀ o u v w, otherMatch o u v → otherMatch o v w → otherMatch o u w
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     The syntax and semantics for name constraints for otherName,
     ediPartyName, and registeredID are not defined by this specification,
     however, syntax and semantics for name constraints for other name
     forms may be specified in other documents.

  RFC 5280 4.2.1.10:
     Restrictions of the form directoryName MUST be applied to the subject
     field in the certificate (when the certificate includes a non-empty
     subject field) and to any names of type directoryName in the
     subjectAltName extension.  Restrictions of the form x400Address MUST
     be applied to any names of type x400Address in the subjectAltName
     extension.
  -/
  /-- Name `g` lies in the subtree of base `c` for the forms whose
  constraint semantics RFC 5280 does not define: "The syntax and semantics
  for name constraints for otherName, ediPartyName, and registeredID are
  not defined by this specification" (4.2.1.10); for x400Address the
  section requires the restrictions be applied but gives no matching rule. -/
  otherWithin : GeneralName → GeneralName → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Within this profile, the minimum and maximum fields are not used with
     any name forms, thus, the minimum MUST be zero, and maximum MUST be
     absent.  However, if an application encounters a critical name
     constraints extension that specifies other values for minimum or
     maximum for a name form that appears in a subsequent certificate, the
     application MUST either process these fields or reject the
     certificate.
  -/
  /-- Name `g` lies in subtree `t` whose minimum is not zero or whose
  maximum is present: "the minimum and maximum fields are not used with any
  name forms" in this profile (4.2.1.10), and their meaning is X.509's. -/
  boundedWithin : GeneralName → GeneralSubtree → Prop

/- RFC text (verbatim):
RFC 4518 2.1:
2.1.  Transcode

   Each non-Unicode string value is transcoded to Unicode.

   PrintableString [X.680] values are transcoded directly to Unicode.

   UniversalString, UTF8String, and bmpString [X.680] values need not be
   transcoded as they are Unicode-based strings (in the case of
   bmpString, a subset of Unicode).

   TeletexString [X.680] values are transcoded to Unicode.  As there is
   no standard for mapping TeletexString values to Unicode, the mapping
   is left a local matter.

   For these and other reasons, use of TeletexString is NOT RECOMMENDED.

   The output is the transcoded string.

RFC 5280 7.1:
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
-/
/-- RFC 4518 2.1, Transcode: the Unicode code points of a string value.
"PrintableString values are transcoded directly to Unicode. UniversalString,
UTF8String, and bmpString values need not be transcoded as they are
Unicode-based strings". `none` when the content is not in the type's
repertoire (`Asn1Spec.StringContent`), when the implementation does not
compare the kind (7.1), and for the kinds that are not DirectoryString. -/
def NameMatching.Transcodes (M : NameMatching) (s : Str) (a : List Nat) : Prop :=
  match s.kind with
  | .printable => Asn1Spec.StringContent .printable s.content a
  | .utf8 => Asn1Spec.StringContent .utf8 s.content a
  | .universal => M.comparesLegacy .universal = true ∧ Asn1Spec.StringContent .universal s.content a
  | .bmp => M.comparesLegacy .bmp = true ∧ Asn1Spec.StringContent .bmp s.content a
  | .teletex => M.comparesLegacy .teletex = true ∧ M.teletexToUnicode s.content = some a
  | _ => False

/- RFC text (verbatim):
RFC 5280 7.1:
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

RFC 4518 2:
   Failure in any step causes the assertion to evaluate to Undefined.
-/
/-- caseIgnoreMatch on two string values (7.1): "Before comparing names
using the caseIgnoreMatch matching rule, conforming implementations MUST
perform the six-step string preparation algorithm described in [RFC4518] for
each attribute of type DirectoryString, with the following clarifications:
In step 2, Map, the mapping shall include case folding as specified in
Appendix B.2 of [RFC3454]. In step 6, Insignificant Character Removal,
perform white space compression as specified in Section 2.6.1 ... When
performing the string preparation algorithm, attributes MUST be treated as
stored values." The preparation and its tables are `Charsets.prepare` with
`Charsets.Profile.caseIgnore`; the values match when both prepare, to the
same string (`Charsets.Match`). A value that fails a step matches nothing,
itself included: RFC 4518 2 makes such an assertion Undefined. -/
def NameMatching.stringMatch (M : NameMatching) (s t : Str) : Prop :=
  ∃ a b, M.Transcodes s a ∧ M.Transcodes t b ∧ Charsets.Match .caseIgnore a b

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
   Name ::= CHOICE { -- only one possibility for now --
     rdnSequence  RDNSequence }

   RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

   RelativeDistinguishedName ::=
     SET SIZE (1..MAX) OF AttributeTypeAndValue

   AttributeTypeAndValue ::= SEQUENCE {
     type     AttributeType,
     value    AttributeValue }

   AttributeType ::= OBJECT IDENTIFIER

   AttributeValue ::= ANY -- DEFINED BY AttributeType

   DirectoryString ::= CHOICE {
         teletexString           TeletexString (SIZE (1..MAX)),
         printableString         PrintableString (SIZE (1..MAX)),
         universalString         UniversalString (SIZE (1..MAX)),
         utf8String              UTF8String (SIZE (1..MAX)),
         bmpString               BMPString (SIZE (1..MAX)) }
-/
/-- A DER value that is a string of one of the DirectoryString kinds. -/
def IsDirectoryStringValue (v : Node) : Prop := ∃ s : Str, v = s.der ∧ isDirectoryString s.kind

/- RFC text (verbatim):
RFC 5280 7.1:
   Conforming implementations MUST use the LDAP StringPrep profile
   (including insignificant space handling), as specified in [RFC4518],
   as the basis for comparison of distinguished name attributes encoded
   in either PrintableString or UTF8String.  Conforming implementations
   MUST support name comparisons using caseIgnoreMatch.  Support for
   attribute types that use other equality matching rules is optional.

RFC 5280 7.1:
   Comparisons of domainComponent attributes MUST be performed as
   specified in Section 7.3.

RFC 5280 7.3:
   Conforming implementations shall perform a case-insensitive exact
   match when comparing domainComponent attributes in distinguished
   names, as described in Section 7.2.

RFC 5280 4.1.2.6:
   Legacy implementations exist where an electronic mail address is
   embedded in the subject distinguished name as an emailAddress
   attribute [RFC2985].  The attribute value for emailAddress is of type
   IA5String to permit inclusion of the character '@', which is not part
   of the PrintableString character set.  emailAddress attribute values
   are not case-sensitive (e.g., "subscriber@example.com" is the same as
   "SUBSCRIBER@EXAMPLE.COM").

RFC 5280 4.1.2.6:
   The subject field is defined as the X.501 type Name.  Implementation
   requirements for this field are those defined for the issuer field
   (Section 4.1.2.4).  Implementations of this specification MUST be
   prepared to receive subject names containing the attribute types
   required for the issuer field.  Implementations of this specification
   SHOULD be prepared to receive subject names containing the
   recommended attribute types for the issuer field.  The syntax and
   associated object identifiers (OIDs) for these attribute types are
   provided in the ASN.1 modules in Appendix A.  Implementations of this
   specification MAY use the comparison rules in Section 7.1 to process
   unfamiliar attribute types (i.e., for name chaining) whose attribute
   values use one of the encoding options from DirectoryString.  Binary
   comparison should be used when unfamiliar attribute types include
   attribute values with encoding options other than those found in
   DirectoryString.  This allows implementations to process certificates
   with unfamiliar attributes in the subject name.
-/
/-- Two attribute values of type `o` match (7.1): "the values of the
attributes are an exact match after processing with the string preparation
algorithm."
* domainComponent: "Comparisons of domainComponent attributes MUST be
  performed as specified in Section 7.3" (7.1), "a case-insensitive exact
  match" (7.3). emailAddress: its values "are not case-sensitive" (4.1.2.6),
  local part included, unlike rfc822Name (7.5). Both are IA5String.
* A value encoded as PrintableString, UTF8String, TeletexString, BMPString
  or UniversalString: `stringMatch`. "Conforming implementations MUST use the
  LDAP StringPrep profile (including insignificant space handling), as
  specified in [RFC4518], as the basis for comparison of distinguished name
  attributes encoded in either PrintableString or UTF8String." The two
  values may use different kinds; they are compared after transcoding.
* Any other pair: the implementation's `otherMatch`. -/
def NameMatching.valueMatch (M : NameMatching) (o : Oid) (v w : Node) : Prop :=
  if o = oidDomainComponent ∨ o = oidEmailAddress then
    ∃ a b : Bytes, v = Str.der ⟨.ia5, a⟩ ∧ w = Str.der ⟨.ia5, b⟩ ∧ CiEq a.codes b.codes
  else if IsDirectoryStringValue v ∨ IsDirectoryStringValue w then
    ∃ s t : Str, v = s.der ∧ w = t.der ∧ M.stringMatch s t
  else M.otherMatch o v w

/- RFC text (verbatim):
RFC 5280 7.1:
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
/-- 7.1: "Two naming attributes match if the attribute types are the same
and the values of the attributes are an exact match after processing with
the string preparation algorithm." -/
def AtvMatch (M : NameMatching) (a b : ATV) : Prop := a.type = b.type ∧ M.valueMatch a.type a.value b.value

/- RFC text (verbatim):
RFC 5280 7.1:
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
/-- 7.1: "Two relative distinguished names RDN1 and RDN2 match if they have
the same number of naming attributes and for each naming attribute in RDN1
there is a matching naming attribute in RDN2." -/
def RdnMatch (M : NameMatching) (r1 r2 : RDN) : Prop :=
  r1.length = r2.length ∧ ∀ a ∈ r1, ∃ b ∈ r2, AtvMatch M a b

/- RFC text (verbatim):
RFC 5280 7.1:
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
/-- 7.1: "Two distinguished names DN1 and DN2 match if they have the same
number of RDNs, for each RDN in DN1 there is a matching RDN in DN2, and the
matching RDNs appear in the same order in both DNs." -/
def DnMatch (M : NameMatching) (n1 n2 : DName) : Prop :=
  n1.length = n2.length ∧ ∀ i, i < n1.length → RdnMatch M (n1.getD i []) (n2.getD i [])

/-! ### Rules only the issuer can check -/

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   Where the information is available via LDAP, the accessLocation
   SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
   include a <dn> field containing the distinguished name of the entry
   holding the certificates, MUST include an <attributes> field that
   lists appropriate attribute descriptions for the attributes that hold
   the DER encoded certificates or cross-certificate pairs [RFC4523],
   and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
   dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
   Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
   cACertificate;binary>) has the effect of relying on whatever a priori
   knowledge the client might have to contact an appropriate server.

RFC 5280 4.2.2.1:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].

RFC 5280 4.2.2.2:
   The id-ad-timeStamping OID is used when the subject offers
   timestamping services using the Time Stamp Protocol defined in
   [RFC3161].  Where the timestamping services are available via HTTP or
   FTP, accessLocation MUST be a uniformResourceIdentifier.  Where the
   timestamping services are available via electronic mail,
   accessLocation MUST be an rfc822Name.  Where timestamping services
   are available using TCP/IP, the dNSName or iPAddress name forms may
   be used.  The semantics of other name forms of accessLocation (when
   accessMethod is id-ad-timeStamping) are not defined by this
   specification.
-/
/-- The transport behind an access location (4.2.2.1, 4.2.2.2). -/
inductive AccessTransport where
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | http
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | ftp
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | ldap
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | email
  /- No RFC rule: names a transport in the paragraphs quoted above the inductive -/
  | other
  deriving DecidableEq, Repr

/- No RFC rule: an identifier for an entity -/
/-- An entity is independent of its names and keys: one entity can have
several certificates, names and keys (4.1.2.2, 4.1.2.6, 4.2.1.1). -/
abbrev Entity := Nat

/- No RFC rule: pairs the extensions of an issued certificate with their decoded contents -/
/-- Issuance history includes certificates with malformed extension
values. Every value that decodes to a section 4.2 type has that exact
decoded content; other values remain opaque. A malformed extension cannot
erase the certificate's serial number or names from the history. -/
def HistoryContentsMatch : List Extension → List ExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if ∃ v, ExtDecodes e.extnID e.extnValue v then
      ∃ v, k = .known v ∧ ExtDecodes e.extnID e.extnValue v
    else k = .opaque) ∧ HistoryContentsMatch es ks
  | _, _ => False

/- No RFC rule: a record of one issued certificate -/
/-- An issued certificate and the real entities and signing key to which
it belongs. These are observations about issuance, not assertions that the
certificate conforms to the profile. -/
structure IssuedCertificate where
  parsed : Parsed
  decoded : parsed.cert.Syntax ∧ HistoryContentsMatch parsed.extensions parsed.contents
  issuer : Entity
  subject : Entity
  signingKey : SubjectPublicKeyInfo
  issuedAt : DateTime
  issuedAtValid : issuedAt.Valid

/- No RFC rule: a record of one issued CRL -/
/-- The decoded facts about a CRL needed by sections 4.1.2.6 and 4.2.1.13.
The external CRL decoder supplies these projections of `encoding`; they
must describe that same CRL, not independently chosen properties. Its
signature and complete ASN.1 syntax are section 5, stated in
`X509CrlSpec` (which imports this file). -/
structure IssuedCrl where
  encoding : Bytes
  issuer : Entity
  issuerName : DName
  signingKey : SubjectPublicKeyInfo
  reasons : Nat → Prop
  covers : Certificate → Prop

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 5280 4.2.2.1:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
-/
/-- A resource's decoded format. The retrieval observations below refer to
actual resources; these constructors distinguish the formats required by
4.2.1.13 and 4.2.2 from other content. -/
inductive RetrievedResource where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPointName contains a general name of type URI, the
     following semantics MUST be assumed: the URI is a pointer to the
     current CRL for the associated reasons and will be issued by the
     associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
     URI MUST point to a single DER encoded CRL as specified in
     [RFC2585].  HTTP server implementations accessed via the URI SHOULD
     specify the media type application/pkix-crl in the content-type
     header field of the response.  When the LDAP URI scheme [RFC4516] is
     used, the URI MUST include a <dn> field containing the distinguished
     name of the entry holding the CRL, MUST include a single <attrdesc>
     that contains an appropriate attribute description for the attribute
     that holds the CRL [RFC4523], and SHOULD include a <host>
     (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
     certificateRevocationList;binary>).  Omitting the <host> (e.g.,
     <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
     the effect of relying on whatever a priori knowledge the client might
     have to contact an appropriate server.  When present,
     DistributionPointName SHOULD include at least one LDAP or HTTP URI.
  -/
  | derCrl (crl : IssuedCrl)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the distributionPoint field contains a directoryName, the entry
     for that directoryName contains the current CRL for the associated
     reasons and the CRL is issued by the associated cRLIssuer.  The CRL
     may be stored in either the certificateRevocationList or
     authorityRevocationList attribute.  The CRL is to be obtained by the
     application from whatever directory server is locally configured.
     The protocol the application uses to access the directory (e.g., DAP
     or LDAP) is a local matter.
  -/
  | decodedCrl (crl : IssuedCrl)
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].
  -/
  | derCertificate (certificate : Certificate)
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Where the information is available via HTTP or FTP, accessLocation
     MUST be a uniformResourceIdentifier and the URI MUST point to either
     a single DER encoded certificate as specified in [RFC2585] or a
     collection of certificates in a BER or DER encoded "certs-only" CMS
     message as specified in [RFC2797].
  -/
  | certsOnlyCms (certificates : List Certificate)
  /- No RFC rule: any other content -/
  | other (content : Bytes)

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   When the subjectAltName extension contains an Internet mail address,
   the address MUST be stored in the rfc822Name.  The format of an
   rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
   A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
   no phrase (such as a common name) before it, has no comment (text
   surrounded in parentheses) after it, and is not surrounded by "<" and
   ">".  Rules for encoding Internet mail addresses that include
   internationalized domain names are specified in Section 7.5.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a domain name system
   label, the domain name MUST be stored in the dNSName (an IA5String).
   The name MUST be in the "preferred name syntax", as specified by
   Section 3.5 of [RFC1034] and as modified by Section 2.1 of
   [RFC1123].  Note that while uppercase and lowercase letters are
   allowed in domain names, no significance is attached to the case.  In
   addition, while the string " " is a legal domain name, subjectAltName
   extensions with a dNSName of " " MUST NOT be used.  Finally, the use
   of the DNS representation for Internet mail addresses
   (subscriber.example.com instead of subscriber@example.com) MUST NOT
   be used; such identities are to be encoded as rfc822Name.  Rules for
   encoding internationalized domain names are specified in Section 7.2.
-/
/-- What an alternative name identifies, independently of its ASN.1 tag. -/
inductive IdentityKind where
  /- No RFC rule: names a kind of identity in the paragraphs quoted above the inductive -/
  | mailbox
  /- No RFC rule: names a kind of identity in the paragraphs quoted above the inductive -/
  | host
  /- No RFC rule: names a kind of identity in the paragraphs quoted above the inductive -/
  | other

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   Because the subject alternative name is considered to be definitively
   bound to the public key, all parts of the subject alternative name
   MUST be verified by the CA.
-/
/-- A CA's verification of a particular subject's name (4.2.1.6). -/
structure VerifiedName where
  verifier : Entity
  subject : Entity
  name : GeneralName
  identity : IdentityKind

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   Key purposes may be defined by any organization with a need.  Object
   identifiers used to identify key purposes MUST be assigned in
   accordance with IANA or ITU-T Recommendation X.660 [X.660].
-/
/-- The two allocation procedures permitted for purpose OIDs (4.2.1.12). -/
inductive OidAllocationAuthority where
  /- No RFC rule: names one of the two authorities in the sentence quoted above the inductive -/
  | iana
  /- No RFC rule: names one of the two authorities in the sentence quoted above the inductive -/
  | x660

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   Key purposes may be defined by any organization with a need.  Object
   identifiers used to identify key purposes MUST be assigned in
   accordance with IANA or ITU-T Recommendation X.660 [X.660].
-/
structure PurposeAllocation where
  purpose : Oid
  authority : OidAllocationAuthority


end

end X509Spec

end
