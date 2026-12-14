import X509.Spec.Crl.Rules5

section

set_option autoImplicit false

namespace X509Spec.Crl

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 5.1.2.5:
   This field indicates the date by which the next CRL will be issued.
   The next CRL could be issued before the indicated date, but it will
   not be issued any later than the indicated date.  CRL issuers SHOULD
   issue CRLs with a nextUpdate time equal to or later than all previous
   CRLs.  nextUpdate may be encoded as UTCTime or GeneralizedTime.

RFC 5280 5.2.2:
   Conforming CRL issuers SHOULD mark the issuerAltName extension as
   non-critical.

RFC 5280 5.2.7:
   When present in a CRL, this extension MUST include at least one
   AccessDescription specifying id-ad-caIssuers as the accessMethod.
   The id-ad-caIssuers OID is used when the information available lists
   certificates that can be used to verify the signature on the CRL
   (i.e., certificates that have a subject name that matches the issuer
   name on the CRL and that have a subject public key that corresponds
   to the private key used to sign the CRL).  Access method types other
   than id-ad-caIssuers MUST NOT be included.  At least one instance of
   AccessDescription SHOULD specify an accessLocation that is an HTTP
   [RFC2616] or LDAP [RFC4516] URI.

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

RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.

RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.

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
def CrlIssuanceContext.Departs (ctx : CrlIssuanceContext) : CrlShould → Prop
  | .nextUpdateEarlier =>
    ∃ c n m, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧
      Earlier c.thisUpdate ctx.current.thisUpdate ∧
      c.parsed.tbs.nextUpdate = some m ∧ ctx.current.parsed.tbs.nextUpdate = some n ∧
      Earlier n.dateTime m.dateTime
  | .issuerAltNameCritical => ctx.current.parsed.CriticalOid oidIssuerAltName
  | .reasonCodeUnspecified =>
    ∃ r ps, (r, ps) ∈ ctx.current.parsed.entryPairs ∧
      EntryExtValue.reasonCode .unspecified ∈ entryValues ps
  | .reasonCodeOmitted =>
    ∃ i e ps cert, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      ctx.entryFor ctx.current i = some cert ∧ ctx.reasonAvailable cert ∧ entryReason? ps = none
  | .invalidityDateOmitted =>
    ∃ i e ps cert d, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      ctx.entryFor ctx.current i = some cert ∧ ctx.invalidityDate cert = some d ∧
      entryInvalidityDate? ps = none
  | .revocationDateBeforeEarlierCrl =>
    ∃ i e ps cert c, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      ctx.entryFor ctx.current i = some cert ∧
      (¬ ∃ c' r, ctx.crls c' ∧ c'.issuer = ctx.current.issuer ∧
          Earlier c'.thisUpdate ctx.current.thisUpdate ∧ ctx.Lists c' cert r) ∧
      ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ Earlier c.thisUpdate ctx.current.thisUpdate ∧
      Earlier e.revocationDate.dateTime c.thisUpdate
  | .accessNoHttpOrLdap =>
    ∃ ads, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧
      ¬ ∃ a ∈ ads, ∃ s, a.accessLocation = .uniformResourceIdentifier s ∧
        (HttpUri s ∨ UsesLdapScheme s.codes)
  | .accessLdapNotUri =>
    ∃ ads a, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      ctx.accessVia a = .ldap ∧ ¬ a.accessLocation.isUri
  | .accessLdapNoHost =>
    ∃ ads a s sch rest, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ UsesLdapScheme s.codes ∧
      s.codes = sch ++ [58, 47, 47, 47] ++ rest ∧ CiEq sch [108, 100, 97, 112]

/-! ## Part 10. The issuer contract -/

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

RFC 5280 5.1.2:
   has issued.  This profile requires conforming CRL issuers to include
   the nextUpdate field and the CRL number and authority key identifier
   CRL extensions in all CRLs issued.
-/
/-- A CRL a conforming CRL issuer may issue: every CRL and entry extension of
section 5 decodes to its type (`CrlRecognition.full`), and the CRL breaks no
MUST of section 5 checkable from the CRL (`CrlRule`, `CrlIssuerOnlyRule`)
and none that needs the issuer's facts (`CrlIssuanceRule`). -/
def CrlConforming (ctx : CrlIssuanceContext) : Prop :=
  ctx.current.parsed.Valid CrlRecognition.full ∧ (∀ r, ¬ ctx.current.parsed.Violates r) ∧
    (∀ r, ¬ ctx.current.parsed.ViolatesIssuerOnly r) ∧ (∀ r, ¬ ctx.Violates r)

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

RFC 5280 5.1:
   The X.509 v2 CRL syntax is as follows.  For signature calculation,
   the data that is to be signed is ASN.1 DER encoded.  ASN.1 DER
   encoding is a tag, length, value encoding system for each element.
-/
/-- A CRL issuer's encoder, given the facts only the issuer knows: it
produces exactly the DER encoding of every conforming CRL and nothing for
any other. -/
def CrlEncoderSpec (encode : CrlIssuanceContext → Option Bytes) : Prop :=
  ∀ ctx, (encode ctx = some ctx.current.parsed.encode ↔ CrlConforming ctx) ∧
    ∀ b, encode ctx = some b → b = ctx.current.parsed.encode

/-! ## Part 11. Certificates a CRL's authority information access names (5.2.7) -/

/- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
-/
/-- The directory attributes that may hold the certificate needed to verify
a CRL's signature. -/
inductive CertificateAttribute where
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
  -/
  | crossCertificatePair
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
  -/
  | cACertificate
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
  -/
  | userCertificate
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 5.2.7:
   When the accessLocation is a directoryName, the information is to be
   obtained by the application from whatever directory server is locally
   configured.  When one CA public key is used to validate signatures on
   certificates and CRLs, the desired CA certificate is stored in the
   crossCertificatePair and/or cACertificate attributes as specified in
   [RFC4523].  When different public keys are used to validate
   signatures on certificates and CRLs, the desired certificate is
   stored in the userCertificate attribute as specified in [RFC4523].
   Thus, implementations that support the directoryName form of
   accessLocation MUST be prepared to find the needed certificate in any
   of these three attributes.  The protocol that an application uses to
   access the directory (e.g., DAP or LDAP) is a local matter.
-/
/-- An application that supports the directoryName form of accessLocation
looks in all three attributes: every certificate stored in any of them at
the entry is among those it finds. -/
def DirectoryLookupSpec (stored : DName → CertificateAttribute → Certificate → Prop)
    (find : DName → List Certificate) : Prop :=
  ∀ entry attr c, stored entry attr c → c ∈ find entry

end
end X509Spec.Crl

end
