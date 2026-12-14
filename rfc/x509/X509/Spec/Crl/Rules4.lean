import X509.Spec.Crl.Rules3

section

set_option autoImplicit false

namespace X509Spec.Crl

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 5.1:
   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1
-/
/-- Forms an application may refuse in a CRL although no MUST forbids them:
the same as `Choice.leapSecond` and `Choice.opaqueNotDer` for certificates,
since the CRL uses the Time and Extensions types of section 4.1. -/
inductive CrlChoice where
  /- RFC text (verbatim):
RFC 5280 5.1.2.4:
   Where encoded as UTCTime, thisUpdate MUST be specified and
   interpreted as defined in Section 4.1.2.5.1.  Where encoded as
   GeneralizedTime, thisUpdate MUST be specified and interpreted as
   defined in Section 4.1.2.5.2.
  -/
  | leapSecond
  /- RFC text (verbatim):
RFC 5280 4.1:
   Extension  ::=  SEQUENCE  {
        extnID      OBJECT IDENTIFIER,
        critical    BOOLEAN DEFAULT FALSE,
        extnValue   OCTET STRING
                    -- contains the DER encoding of an ASN.1 value
                    -- corresponding to the extension type identified
                    -- by extnID
        }
  -/
  | opaqueNotDer
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.1:
   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1
-/
def ParsedCrl.Uses (p : ParsedCrl) : CrlChoice → Prop
  | .leapSecond =>
    (∃ t ∈ p.times, t.dateTime.second = 60) ∨
    ∃ r ps d, (r, ps) ∈ p.entryPairs ∧ EntryExtValue.invalidityDate d ∈ entryValues ps ∧ d.second = 60
  | .opaqueNotDer =>
    (∃ e, (e, CrlExtnContent.opaque) ∈ p.pairs ∧ ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue) ∨
    ∃ r ps e, (r, ps) ∈ p.entryPairs ∧ (e, EntryExtnContent.opaque) ∈ ps ∧ ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue

/-! ## Part 7. The receiver contract -/

/- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.

RFC 5280 5.3:
   The CRL entry extensions defined by ISO/IEC, ITU-T, and ANSI X9 for
   X.509 v2 CRLs provide methods for associating additional attributes
   with CRL entries [X.509] [X9.55].  The X.509 v2 CRL format also
   allows communities to define private CRL entry extensions to carry
   information unique to those communities.  Each extension in a CRL
   entry may be designated as critical or non-critical.  If a CRL
   contains a critical CRL entry extension that the application cannot
   process, then the application MUST NOT use that CRL to determine the
   status of any certificates.  However, applications may ignore
   unrecognized non-critical CRL entry extensions.
-/
inductive CrlRejection where
  /- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
  -/
  | notDer
  /- RFC text (verbatim):
RFC 5280 4.1:
   Extension  ::=  SEQUENCE  {
        extnID      OBJECT IDENTIFIER,
        critical    BOOLEAN DEFAULT FALSE,
        extnValue   OCTET STRING
                    -- contains the DER encoding of an ASN.1 value
                    -- corresponding to the extension type identified
                    -- by extnID
        }
  -/
  | malformedExtension (oid : Oid)
  /- RFC text (verbatim):
RFC 5280 4.1:
   Extension  ::=  SEQUENCE  {
        extnID      OBJECT IDENTIFIER,
        critical    BOOLEAN DEFAULT FALSE,
        extnValue   OCTET STRING
                    -- contains the DER encoding of an ASN.1 value
                    -- corresponding to the extension type identified
                    -- by extnID
        }
  -/
  | malformedEntryExtension (oid : Oid)
  /- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.
  -/
  | rule (r : CrlRule)
  /- RFC text (verbatim):
RFC 5280 5.1:
   -- Version, Time, CertificateSerialNumber, and Extensions
   -- are all defined in the ASN.1 in Section 4.1
  -/
  | choice (c : CrlChoice)
  /- RFC text (verbatim):
RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.

RFC 5280 5.3:
   The CRL entry extensions defined by ISO/IEC, ITU-T, and ANSI X9 for
   X.509 v2 CRLs provide methods for associating additional attributes
   with CRL entries [X.509] [X9.55].  The X.509 v2 CRL format also
   allows communities to define private CRL entry extensions to carry
   information unique to those communities.  Each extension in a CRL
   entry may be designated as critical or non-critical.  If a CRL
   contains a critical CRL entry extension that the application cannot
   process, then the application MUST NOT use that CRL to determine the
   status of any certificates.  However, applications may ignore
   unrecognized non-critical CRL entry extensions.
  -/
  | unusable (u : UnusableReason)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.

RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.
-/
/-- When a rejection is allowed. -/
def CrlJustified (R : CrlRecognition) (input : Bytes) : CrlRejection → Prop
  | .notDer => ¬ ∃ c, CrlDenotes input c
  | .malformedExtension o =>
    ∃ c, CrlDenotes input c ∧ o ∈ R.oids ∧
      ∃ e ∈ c.tbsCertList.crlExtensions.getD [], e.extnID = o ∧ ¬ ∃ v, CrlExtDecodes o e.extnValue v
  | .malformedEntryExtension o =>
    ∃ c, CrlDenotes input c ∧ o ∈ R.entryOids ∧
      ∃ r ∈ c.tbsCertList.revokedCertificates.getD [], ∃ e ∈ r.extensions,
        e.extnID = o ∧ ¬ ∃ v, EntryExtDecodes o e.extnValue v
  | .rule r =>
    ∃ p : ParsedCrl, (p.Valid R ∨ p.Valid CrlRecognition.full) ∧ p.encode = input ∧ p.Violates r
  | .choice ch => ∃ p : ParsedCrl, p.Valid R ∧ p.encode = input ∧ p.Uses ch
  | .unusable u => ∃ p : ParsedCrl, p.Valid R ∧ p.encode = input ∧ p.Unusable R u

/- RFC text (verbatim):
RFC 5280 5:
   Conforming CAs are not required to issue CRLs if other revocation or
   certificate status mechanisms are provided.  When CRLs are issued,
   the CRLs MUST be version 2 CRLs, include the date by which the next
   CRL will be issued in the nextUpdate field (Section 5.1.2.5), include
   the CRL number extension (Section 5.2.3), and include the authority
   key identifier extension (Section 5.2.1).  Conforming applications
   that support CRLs are REQUIRED to process both version 1 and version
   2 complete CRLs that provide revocation information for all
   certificates issued by one CA.  Conforming applications are not
   required to support processing of delta CRLs, indirect CRLs, or CRLs
   with a scope other than all certificates issued by one CA.

RFC 5280 5.1.2.4:
   this profile MUST encode thisUpdate as GeneralizedTime for dates in
   the year 2050 or later.  Conforming applications MUST be able to
   process dates that are encoded in either UTCTime or GeneralizedTime.

RFC 5280 5.2.3:
   Given the requirements above, CRL numbers can be expected to contain
   long integers.  CRL verifiers MUST be able to handle CRLNumber values
   up to 20 octets.  Conforming CRL issuers MUST NOT use CRLNumber
   values longer than 20 octets.

RFC 5280 5.2:
   The extensions defined by ANSI X9, ISO/IEC, and ITU-T for X.509 v2
   CRLs [X.509] [X9.55] provide methods for associating additional
   attributes with CRLs.  The X.509 v2 CRL format also allows
   communities to define private extensions to carry information unique
   to those communities.  Each extension in a CRL may be designated as
   critical or non-critical.  If a CRL contains a critical extension
   that the application cannot process, then the application MUST NOT
   use that CRL to determine the status of certificates.  However,
   applications may ignore unrecognized non-critical extensions.  The
   following subsections present those extensions used within Internet
   CRLs.  Communities may elect to include extensions in CRLs that are
   not defined in this specification.  However, caution should be
   exercised in adopting any critical extensions in CRLs that might be
   used in a general context.
-/
/-- A CRL parser for recognition set `R`:

* every accepted input is the DER encoding of the returned value, which is
  valid under `R`;
* every rejection is justified;
* every CRL that is valid, usable, breaks no `CrlRule` under either the
  local or the full decoding and uses no refusable form is accepted with
  exactly its value. A `CrlIssuerOnlyRule` is not among the conditions:
  version 1 CRLs and GeneralizedTime dates before 2050 must be accepted,
  and so must CRL numbers through 20 octets (`CrlRule.crlNumberTooLong`
  needs more). -/
def CrlParserSpec (R : CrlRecognition) (parse : Bytes → Except CrlRejection ParsedCrl) : Prop :=
  (∀ input p, parse input = .ok p → p.Valid R ∧ p.encode = input) ∧
  (∀ input r, parse input = .error r → CrlJustified R input r) ∧
  (∀ p, p.Valid R → p.Usable R →
    (∀ q : ParsedCrl, (q.Valid R ∨ q.Valid CrlRecognition.full) → q.encode = p.encode →
      ∀ r, ¬ q.Violates r) →
    (∀ ch, ¬ p.Uses ch) →
    parse p.encode = .ok p)

/-! ## Part 8. Combining a complete CRL and a delta CRL (5.2.4) -/

/- RFC text (verbatim):
RFC 5280 5.2.4:
   A complete CRL and a delta CRL MAY be combined if the following four
   conditions are satisfied:

      (a)  The complete CRL and delta CRL have the same issuer.

      (b)  The complete CRL and delta CRL have the same scope.  The two
           CRLs have the same scope if either of the following
           conditions are met:

         (1)  The issuingDistributionPoint extension is omitted from
              both the complete CRL and the delta CRL.

         (2)  The issuingDistributionPoint extension is present in both
              the complete CRL and the delta CRL, and the values for
              each of the fields in the extensions are the same in both
              CRLs.

      (c)  The CRL number of the complete CRL is equal to or greater
           than the BaseCRLNumber specified in the delta CRL.  That is,
           the complete CRL contains (at a minimum) all the revocation
           information held by the referenced base CRL.

      (d)  The CRL number of the complete CRL is less than the CRL
           number of the delta CRL.  That is, the delta CRL follows the
           complete CRL in the numbering sequence.
-/
/-- A complete CRL `c` and a delta CRL `d` may be combined: the same issuer,
the same scope (no issuing distribution point in either, or the same field
values in both), the complete CRL's number at least the delta's base, and
below the delta's number. -/
def Combinable (M : NameMatching) (c d : ParsedCrl) : Prop :=
  DnMatch M c.tbs.issuer d.tbs.issuer ∧
  ((c.idp? = none ∧ d.idp? = none) ∨ ∃ i, c.idp? = some i ∧ d.idp? = some i) ∧
  ∃ nc nd base, c.crlNumber? = some nc ∧ d.crlNumber? = some nd ∧ d.baseCrlNumber? = some base ∧
    base ≤ nc ∧ nc < nd

/- RFC text (verbatim):
RFC 5280 5.2.4:
   An application that supports delta CRLs MUST be able to construct a
   current complete CRL by combining a previously issued complete CRL
   and the most current delta CRL.  An application that supports delta
   CRLs MAY also be able to construct a current complete CRL by
   combining a previously locally constructed complete CRL and the
   current delta CRL.  A delta CRL is considered to be the current one
   if the current time is between the times contained in the thisUpdate
   and nextUpdate fields.  Under some circumstances, the CRL issuer may
   publish one or more delta CRLs before the time indicated by the
   nextUpdate field.  If more than one current delta CRL for a given
   scope is encountered, the application SHOULD consider the one with
   the latest value in thisUpdate to be the most current one.
-/
/-- "A delta CRL is considered to be the current one if the current time is
between the times contained in the thisUpdate and nextUpdate fields." -/
def ParsedCrl.CurrentDelta (d : ParsedCrl) (t : DateTime) : Prop :=
  DateTime.Le d.tbs.thisUpdate.dateTime t ∧ ∃ n, d.tbs.nextUpdate = some n ∧ DateTime.Le t n.dateTime

/-! ## Part 9. The CRL issuer's obligations -/

/- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.

RFC 5280 5:
   Each CRL has a particular scope.  The CRL scope is the set of
   certificates that could appear on a given CRL.  For example, the
   scope could be "all certificates issued by CA X", "all CA
   certificates issued by CA X", "all certificates issued by CA X that
   have been revoked for reasons of key compromise and CA compromise",
   or a set of certificates based on arbitrary local information, such
   as "all certificates issued to the NIST employees located in
   Boulder".
-/
/-- A CRL as issued, with the real entity that issued it and the key that
signed it. An observation about issuance, not an assertion that the CRL
conforms. -/
structure IssuedCrlRecord where
  /- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
  -/
  parsed : ParsedCrl
  /- RFC text (verbatim):
RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
  -/
  decoded : parsed.crl.Syntax
  /- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.

RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  issuer : Entity
  /- RFC text (verbatim):
RFC 5280 5.1.1.3:
   CAs that are also CRL issuers MAY use one private key to digitally
   sign certificates and CRLs, or MAY use separate private keys to
   digitally sign certificates and CRLs.  When separate private keys are
   employed, each of the public keys associated with these private keys
   is placed in a separate certificate, one with the keyCertSign bit set
   in the key usage extension, and one with the cRLSign bit set in the
   key usage extension (Section 4.2.1.3).  When separate private keys
   are employed, certificates issued by the CA contain one authority key
   identifier, and the corresponding CRLs contain a different authority
   key identifier.  The use of separate CA certificates for validation
   of certificate signatures and CRL signatures can offer improved
   security characteristics; however, it imposes a burden on
   applications, and it might limit interoperability.  Many applications
   construct a certification path, and then validate the certification
   path (Section 6).  CRL checking in turn requires a separate
   certification path to be constructed and validated for the CA's CRL
   signature validation certificate.  Applications that perform CRL
   checking MUST support certification path validation when certificates
   and CRLs are digitally signed with the same CA private key.  These
   applications SHOULD support certification path validation when
   certificates and CRLs are digitally signed with different CA private
   keys.
  -/
  signingKey : SubjectPublicKeyInfo

/- No RFC rule: the issue date of a CRL -/
def IssuedCrlRecord.thisUpdate (c : IssuedCrlRecord) : DateTime := c.parsed.tbs.thisUpdate.dateTime

/- RFC text (verbatim):
RFC 5280 5.2.5:
   The reason codes associated with a distribution point MUST be
   specified in onlySomeReasons.  If onlySomeReasons does not appear,
   the distribution point MUST contain revocations for all reason codes.
   CAs may use CRL distribution points to partition the CRL on the basis
   of compromise and routine revocation.  In this case, the revocations
   with reason code keyCompromise (1), cACompromise (2), and
   aACompromise (8) appear in one distribution point, and the
   revocations with other reason codes appear in another distribution
   point.
-/
/-- The CRL covers revocations for this reason: every reason when
onlySomeReasons is absent, otherwise the reasons it names. -/
def IssuedCrlRecord.Covers (c : IssuedCrlRecord) (r : CRLReason) : Prop :=
  match c.parsed.idp?.bind IssuingDistributionPoint.onlySomeReasons with
  | none => True
  | some flags => ∃ i, r.flagBit = some i ∧ flags.getD i false = true

/- RFC text (verbatim):
RFC 5280 5:
   A complete CRL lists all unexpired certificates, within its scope,
   that have been revoked for one of the revocation reasons covered by
   the CRL scope.  A full and complete CRL lists all unexpired
   certificates issued by a CA that have been revoked for any reason.
   (Note that since CAs and CRL issuers are identified by name, the
   scope of a CRL is not affected by the key used to sign the CRL or the
   key(s) used to sign certificates.)

RFC 5280 5:
   If the scope of the CRL includes one or more certificates issued by
   an entity other than the CRL issuer, then it is an indirect CRL.  The
   scope of an indirect CRL may be limited to certificates issued by a
   single CA or may include certificates issued by multiple CAs.  If the
   issuer of the indirect CRL is a CA, then the scope of the indirect
   CRL MAY also include certificates issued by the issuer of the CRL.

RFC 5280 5:
   The CRL issuer MAY also generate delta CRLs.  A delta CRL only lists
   those certificates, within its scope, whose revocation status has
   changed since the issuance of a referenced complete CRL.  The
   referenced complete CRL is referred to as a base CRL.  The scope of a
   delta CRL MUST be the same as the base CRL that it references.
-/
/-- Facts the CRL issuer knows that are not in the CRL. They describe the
actual world, including every relevant record. -/
structure CrlIssuanceContext where
  /- No RFC rule: the CRL being judged -/
  current : IssuedCrlRecord
  /- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.
  -/
  crls : IssuedCrlRecord → Prop
  /- RFC text (verbatim):
RFC 5280 5:
   CRL issuers issue CRLs.  The CRL issuer is either the CA or an entity
   that has been authorized by the CA to issue CRLs.  CAs publish CRLs
   to provide status information about the certificates they issued.
   However, a CA may delegate this responsibility to another trusted
   authority.
  -/
  certificates : IssuedCertificate → Prop
  /- RFC text (verbatim):
RFC 5280 5.1.2.3:
   The issuer name identifies the entity that has signed and issued the
   CRL.  The issuer identity is carried in the issuer field.
   Alternative name forms may also appear in the issuerAltName extension
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).
  -/
  matching : NameMatching
  /- RFC text (verbatim):
RFC 5280 4.1.2.4:
   The DirectoryString type is defined as a choice of PrintableString,
   TeletexString, BMPString, UTF8String, and UniversalString.  CAs
   conforming to this profile MUST use either the PrintableString or
   UTF8String encoding of DirectoryString, with two exceptions.  When
   CAs have previously issued certificates with issuer fields with
   attributes encoded using TeletexString, BMPString, or
   UniversalString, then the CA MAY continue to use these encodings of
   the DirectoryString to preserve backward compatibility.  Also, new

   CAs that are added to a domain where existing CAs issue certificates
   with issuer fields with attributes encoded using TeletexString,
   BMPString, or UniversalString MAY encode attributes that they share
   with the existing CAs using the same encodings as the existing CAs
   use.
  -/
  namingDomain : Entity → Nat
  /- RFC text (verbatim):
RFC 5280 5:
   Each CRL has a particular scope.  The CRL scope is the set of
   certificates that could appear on a given CRL.  For example, the
   scope could be "all certificates issued by CA X", "all CA
   certificates issued by CA X", "all certificates issued by CA X that
   have been revoked for reasons of key compromise and CA compromise",
   or a set of certificates based on arbitrary local information, such
   as "all certificates issued to the NIST employees located in
   Boulder".
  -/
  scope : IssuedCrlRecord → IssuedCertificate → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   The status of a certificate is considered to have changed if it is
   revoked (for any revocation reason, including certificateHold), if it
   is released from hold, or if its revocation reason changes.
  -/
  /-- The revocation state of a certificate at an instant: the reason in
  effect (certificateHold while on hold), or none when it is not revoked. -/
  revocation : IssuedCertificate → DateTime → Option CRLReason
  /- RFC text (verbatim):
RFC 5280 5.3.3:
   This CRL entry extension identifies the certificate issuer associated
   with an entry in an indirect CRL, that is, a CRL that has the
   indirectCRL indicator set in its issuing distribution point
   extension.  When present, the certificate issuer CRL entry extension
   includes one or more names from the issuer field and/or issuer
   alternative name extension of the certificate that corresponds to the
   CRL entry.  If this extension is not present on the first entry in an
   indirect CRL, the certificate issuer defaults to the CRL issuer.  On

   subsequent entries in an indirect CRL, if this extension is not
   present, the certificate issuer for the entry is the same as that for
   the preceding entry.  This field is defined as follows:
  -/
  /-- The certificate the i-th entry of a CRL corresponds to. -/
  entryFor : IssuedCrlRecord → Nat → Option IssuedCertificate
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  reasonAvailable : IssuedCertificate → Prop
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.

RFC 5280 5.3.2:
   The invalidity date is a non-critical CRL entry extension that
   provides the date on which it is known or suspected that the private
   key was compromised or that the certificate otherwise became invalid.
   This date may be earlier than the revocation date in the CRL entry,
   which is the date at which the CA processed the revocation.  When a
   revocation is first posted by a CRL issuer in a CRL, the invalidity
   date may precede the date of issue of earlier CRLs, but the
   revocation date SHOULD NOT precede the date of issue of earlier CRLs.
   Whenever this information is available, CRL issuers are strongly
   encouraged to share it with CRL users.
  -/
  invalidityDate : IssuedCertificate → Option DateTime
  /- RFC text (verbatim):
RFC 5280 5.2.2:
   The issuer alternative name extension allows additional identities to
   be associated with the issuer of the CRL.  Defined options include an
   electronic mail address (rfc822Name), a DNS name, an IP address, and
   a URI.  Multiple instances of a name form and multiple name forms may

   be included.  Whenever such identities are used, the issuer
   alternative name extension MUST be used; however, a DNS name MAY be
   represented in the issuer field using the domainComponent attribute
   as described in Section 4.1.2.4.
  -/
  /-- Identities associated with the issuer of the current CRL. -/
  issuerIdentities : GeneralName → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].

RFC 5280 5.2.7:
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
  -/
  accessVia : AccessDescription → AccessTransport
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
  -/
  retrieves : GeneralName → Option RetrievedResource
  /- RFC text (verbatim):
RFC 5280 5.2.7:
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
  -/
  ldapCertLocation : AccessDescription → List Nat → List (List Nat) → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.6:
   Each distribution point name provides the location at which a delta
   CRL for this complete CRL can be found.  The scope of these delta
   CRLs MUST be the same as the scope of this complete CRL.  The
   contents of this CRL extension are only used to locate delta CRLs;
   the contents are not used to validate the CRL or the referenced delta
   CRLs.  The encoding conventions defined for distribution points in
   Section 4.2.1.13 apply to this extension.
  -/
  /-- The delta CRLs found at a location. -/
  deltaAt : GeneralName → IssuedCrlRecord → Prop
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a conforming CRL issuer generates a delta CRL, the delta CRL
   MUST include a critical delta CRL indicator extension.
  -/
  /-- The CRL issuer generated this CRL as a delta CRL. -/
  generatedAsDelta : IssuedCrlRecord → Prop

/- No RFC rule: strict order of instants -/
def Earlier (a b : DateTime) : Prop := ¬ DateTime.Le b a

/- RFC text (verbatim):
RFC 5280 5:
   A complete CRL lists all unexpired certificates, within its scope,
   that have been revoked for one of the revocation reasons covered by
   the CRL scope.  A full and complete CRL lists all unexpired
   certificates issued by a CA that have been revoked for any reason.
   (Note that since CAs and CRL issuers are identified by name, the
   scope of a CRL is not affected by the key used to sign the CRL or the
   key(s) used to sign certificates.)
-/
/-- The certificate has not expired at `t`. -/
def UnexpiredAt (c : IssuedCertificate) (t : DateTime) : Prop :=
  DateTime.Le t c.parsed.tbs.validity.notAfter.dateTime

/- RFC text (verbatim):
RFC 5280 5.1.2.6:
   When there are no revoked certificates, the revoked certificates list
   MUST be absent.  Otherwise, revoked certificates are listed by their
   serial numbers.  Certificates revoked by the CA are uniquely
   identified by the certificate serial number.  The date on which the
   revocation occurred is specified.  The time for revocationDate MUST
   be expressed as described in Section 5.1.2.4.  Additional information
   may be supplied in CRL entry extensions; CRL entry extensions are
   discussed in Section 5.3.

RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.
-/
/-- CRL `c` has an entry for `cert`, with reason code `r` (none when the
entry has no reason code). -/
def CrlIssuanceContext.Lists (ctx : CrlIssuanceContext) (c : IssuedCrlRecord)
    (cert : IssuedCertificate) (r : Option CRLReason) : Prop :=
  ∃ i e ps, c.parsed.entryPairs[i]? = some (e, ps) ∧ ctx.entryFor c i = some cert ∧ entryReason? ps = r

/- RFC text (verbatim):
RFC 5280 5.3.1:
   The removeFromCRL (8) reasonCode value may only appear in delta CRLs
   and indicates that a certificate is to be removed from a CRL because
   either the certificate expired or was removed from hold.  All other
   reason codes may appear in any CRL and indicate that the specified
   certificate should be considered revoked.
-/
/-- CRL `c` lists `cert` as revoked: an entry whose reason is not
removeFromCRL. -/
def CrlIssuanceContext.ListsRevoked (ctx : CrlIssuanceContext) (c : IssuedCrlRecord)
    (cert : IssuedCertificate) : Prop :=
  ∃ r, ctx.Lists c cert r ∧ r ≠ some .removeFromCRL

/- RFC text (verbatim):
RFC 5280 5:
   Each CRL has a particular scope.  The CRL scope is the set of
   certificates that could appear on a given CRL.  For example, the
   scope could be "all certificates issued by CA X", "all CA
   certificates issued by CA X", "all certificates issued by CA X that
   have been revoked for reasons of key compromise and CA compromise",
   or a set of certificates based on arbitrary local information, such
   as "all certificates issued to the NIST employees located in
   Boulder".

RFC 5280 5.2.4:
   When a delta CRL is issued, it MUST cover the same set of reasons and
   the same set of certificates that were covered by the base CRL it
   references.  That is, the scope of the delta CRL MUST be the same as
   the scope of the complete CRL referenced as the base.  The referenced
   base CRL and the delta CRL MUST omit the issuing distribution point
   extension or contain identical issuing distribution point extensions.
   Further, the CRL issuer MUST use the same private key to sign the
   delta CRL and any complete CRL that it can be used to update.
-/
/-- Two CRLs have the same scope: the same certificates and the same
reasons. -/
def CrlIssuanceContext.SameScope (ctx : CrlIssuanceContext) (a b : IssuedCrlRecord) : Prop :=
  (∀ cert, ctx.scope a cert ↔ ctx.scope b cert) ∧ (∀ r, a.Covers r ↔ b.Covers r)

/- RFC text (verbatim):
RFC 5280 5.2.4:
   The delta CRL indicator extension contains the single value of type
   BaseCRLNumber.  The CRL number identifies the CRL, complete for a
   given scope, that was used as the starting point in the generation of
   this delta CRL.  A conforming CRL issuer MUST publish the referenced
   base CRL as a complete CRL.  The delta CRL contains all updates to
   the revocation status for that same scope.  The combination of a
   delta CRL plus the referenced base CRL is equivalent to a complete
   CRL, for the applicable scope, at the time of publication of the
   delta CRL.
-/
/-- `b` is the base CRL that delta `d` references: a complete CRL the same
issuer issued with the delta's BaseCRLNumber. -/
def CrlIssuanceContext.BaseOf (ctx : CrlIssuanceContext) (d b : IssuedCrlRecord) : Prop :=
  ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = d.issuer ∧
    ∃ n, d.parsed.baseCrlNumber? = some n ∧ b.parsed.crlNumber? = some n

/- RFC text (verbatim):
RFC 5280 5.2.4:
   When a delta CRL is combined with a complete CRL or a locally
   constructed CRL, the resulting locally constructed CRL has the CRL
   number specified in the CRL number extension found in the delta CRL
   used in its construction.  In addition, the resulting locally
   constructed CRL has the thisUpdate and nextUpdate times specified in

   the corresponding fields of the delta CRL used in its construction.
   In addition, the locally constructed CRL inherits the issuing
   distribution point from the delta CRL.
-/
/-- The locally constructed CRL of complete CRL `b` and delta CRL `d` lists
`cert` as revoked: the delta's entry decides when it has one (removeFromCRL
removes it), and otherwise the complete CRL's. -/
def CrlIssuanceContext.CombinedRevoked (ctx : CrlIssuanceContext) (b d : IssuedCrlRecord)
    (cert : IssuedCertificate) : Prop :=
  ctx.ListsRevoked d cert ∨ ((¬ ∃ r, ctx.Lists d cert r) ∧ ctx.ListsRevoked b cert)

/- RFC text (verbatim):
RFC 5280 5.2.4:
   CRL issuers MUST ensure that the combination of a delta CRL and any
   appropriate complete CRL accurately reflects the current revocation
   status.  The CRL issuer MUST include an entry in the delta CRL for
   each certificate within the scope of the delta CRL whose status has
   changed since the generation of the referenced base CRL:

      (a)  If the certificate is revoked for a reason included in the
           scope of the CRL, list the certificate as revoked.

      (b)  If the certificate is valid and was listed on the referenced
           base CRL or any subsequent CRL with reason code
           certificateHold, and the reason code certificateHold is
           included in the scope of the CRL, list the certificate with
           the reason code removeFromCRL.

      (c)  If the certificate is revoked for a reason outside the scope
           of the CRL, but the certificate was listed on the referenced
           base CRL or any subsequent CRL with a reason code included in
           the scope of this CRL, list the certificate as revoked but
           omit the reason code.

      (d)  If the certificate is revoked for a reason outside the scope
           of the CRL and the certificate was neither listed on the
           referenced base CRL nor any subsequent CRL with a reason code
           included in the scope of this CRL, do not list the
           certificate on this CRL.
-/
/-- `cert` was listed, with a reason code satisfying `P`, on base CRL `b` or a
CRL of the same issuer and scope issued after it and before `d`. -/
def CrlIssuanceContext.ListedSince (ctx : CrlIssuanceContext) (b d : IssuedCrlRecord)
    (cert : IssuedCertificate) (P : Option CRLReason → Prop) : Prop :=
  ∃ c r, ctx.crls c ∧ c.issuer = d.issuer ∧ ctx.SameScope c d ∧
    DateTime.Le b.thisUpdate c.thisUpdate ∧ Earlier c.thisUpdate d.thisUpdate ∧
    ctx.Lists c cert r ∧ P r

/- RFC text (verbatim):
RFC 5280 5.2.2:
   The issuer alternative name extension allows additional identities to
   be associated with the issuer of the CRL.  Defined options include an
   electronic mail address (rfc822Name), a DNS name, an IP address, and
   a URI.  Multiple instances of a name form and multiple name forms may

   be included.  Whenever such identities are used, the issuer
   alternative name extension MUST be used; however, a DNS name MAY be
   represented in the issuer field using the domainComponent attribute
   as described in Section 4.1.2.4.
-/
/-- The domainComponent values of a DN, in order. -/
def dcLabels (n : DName) : List (List Nat) :=
  n.flatMap fun r => r.filterMap fun a =>
    if a.type = oidDomainComponent then
      match a.value with
      | .prim _ c => some (Bytes.codes c)
      | .cons _ _ => none
    else none

end
end X509Spec.Crl

end
