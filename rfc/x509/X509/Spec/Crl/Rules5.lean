import X509.Spec.Crl.Rules4

section

set_option autoImplicit false

namespace X509Spec.Crl

open Classical

noncomputable section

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
/-- Each MUST of section 5 that needs facts only the CRL issuer knows. -/
inductive CrlIssuanceRule where
  /- No RFC rule: the facts describe the CRL being judged -/
  | contextFactsInconsistent
  /- RFC text (verbatim):
RFC 5280 5.1.2.3:
   (Section 5.2.2).  The issuer field MUST contain a non-empty X.500
   distinguished name (DN).  The issuer field is defined as the X.501
   type Name, and MUST follow the encoding rules for the issuer name
   field in the certificate (Section 4.1.2.4).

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
  | issuerDirectoryStringEncoding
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
  | issuerIdentityNotInAltName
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
  /-- The definition of a complete CRL, which every CRL without the delta
  CRL indicator claims to be. -/
  | completeCrlMissingEntry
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
  | deltaBaseNotPublished
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   When a conforming CRL issuer generates a delta CRL, the delta CRL
   MUST include a critical delta CRL indicator extension.
  -/
  | deltaIndicatorMissing
  /- RFC text (verbatim):
RFC 5280 5:
   The CRL issuer MAY also generate delta CRLs.  A delta CRL only lists
   those certificates, within its scope, whose revocation status has
   changed since the issuance of a referenced complete CRL.  The
   referenced complete CRL is referred to as a base CRL.  The scope of a
   delta CRL MUST be the same as the base CRL that it references.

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
  | deltaScopeDiffers
  /- RFC text (verbatim):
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
  | deltaIdpDiffers
  /- RFC text (verbatim):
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
  | deltaKeyDiffers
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
  | deltaInaccurate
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

RFC 5280 5.2.4:
   The status of a certificate is considered to have changed if it is
   revoked (for any revocation reason, including certificateHold), if it
   is released from hold, or if its revocation reason changes.
  -/
  | deltaChangeNotListed
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   It is appropriate to list a certificate with reason code
   removeFromCRL on a delta CRL even if the certificate was not on hold
   in the referenced base CRL.  If the certificate was placed on hold in
   any CRL issued after the base but before this delta CRL and then
   released from hold, it MUST be listed on the delta CRL with
   revocation reason removeFromCRL.
  -/
  | deltaReleasedHoldNotListed
  /- RFC text (verbatim):
RFC 5280 5.2.4:
   If a certificate revocation notice first appears on a delta CRL, then
   it is possible for the certificate validity period to expire before
   the next complete CRL for the same scope is issued.  In this case,
   the revocation notice MUST be included in all subsequent delta CRLs
   until the revocation notice is included on at least one explicitly
   issued complete CRL for this scope.
  -/
  | deltaNoticeDropped
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   The CRL number is a non-critical CRL extension that conveys a
   monotonically increasing sequence number for a given CRL scope and
   CRL issuer.  This extension allows users to easily determine when a
   particular CRL supersedes another CRL.  CRL numbers also support the
   identification of complementary complete CRLs and delta CRLs.  CRL
   issuers conforming to this profile MUST include this extension in all
   CRLs and MUST mark this extension as non-critical.

RFC 5280 5.2.3:
   If a CRL issuer generates delta CRLs in addition to complete CRLs for
   a given scope, the complete CRLs and delta CRLs MUST share one
   numbering sequence.  If a delta CRL and a complete CRL that cover the
   same scope are issued at the same time, they MUST have the same CRL
   number and provide the same revocation information.  That is, the
   combination of the delta CRL and an acceptable complete CRL MUST
   provide the same revocation information as the simultaneously issued
   complete CRL.
  -/
  | crlNumberNotIncreasing
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   If a CRL issuer generates delta CRLs in addition to complete CRLs for
   a given scope, the complete CRLs and delta CRLs MUST share one
   numbering sequence.  If a delta CRL and a complete CRL that cover the
   same scope are issued at the same time, they MUST have the same CRL
   number and provide the same revocation information.  That is, the
   combination of the delta CRL and an acceptable complete CRL MUST
   provide the same revocation information as the simultaneously issued
   complete CRL.
  -/
  | simultaneousNumberDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   If a CRL issuer generates delta CRLs in addition to complete CRLs for
   a given scope, the complete CRLs and delta CRLs MUST share one
   numbering sequence.  If a delta CRL and a complete CRL that cover the
   same scope are issued at the same time, they MUST have the same CRL
   number and provide the same revocation information.  That is, the
   combination of the delta CRL and an acceptable complete CRL MUST
   provide the same revocation information as the simultaneously issued
   complete CRL.
  -/
  | simultaneousInformationDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.3:
   If a CRL issuer generates two CRLs (two complete CRLs, two delta
   CRLs, or a complete CRL and a delta CRL) for the same scope at
   different times, the two CRLs MUST NOT have the same CRL number.
   That is, if the this update field (Section 5.1.2.4) in the two CRLs
   are not identical, the CRL numbers MUST be different.
  -/
  | crlNumberReused
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If a CRL includes an issuingDistributionPoint extension with
   onlySomeReasons present, then every certificate in the scope of the
   CRL that is revoked MUST be assigned a revocation reason other than
   unspecified.  The assigned revocation reason is used to determine on
   which CRL(s) to list the revoked certificate, however, there is no
   requirement to include the reasonCode CRL entry extension in the
   corresponding CRL entry.
  -/
  | unspecifiedReasonInPartition
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   The syntax and semantics for the distributionPoint field are the same
   as for the distributionPoint field in the cRLDistributionPoints
   extension (Section 4.2.1.13).  If the distributionPoint field is
   present, then it MUST include at least one of names from the
   corresponding distributionPoint field of the cRLDistributionPoints

   extension of every certificate that is within the scope of this CRL.
   The identical encoding MUST be used in the distributionPoint fields
   of the certificate and the CRL.
  -/
  | idpNameNotInCertificate
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the distributionPoint field is absent, the CRL MUST contain
   entries for all revoked unexpired certificates issued by the CRL
   issuer, if any, within the scope of the CRL.
  -/
  | idpWithoutNameMissingEntry
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes certificates issued by the CRL
   issuer, then the indirectCRL boolean MUST be set to FALSE.
   Otherwise, if the scope of the CRL includes certificates issued by
   one or more authorities other than the CRL issuer, the indirectCRL
   boolean MUST be set to TRUE.  The authority responsible for each
   entry is indicated by the certificate issuer CRL entry extension
   (Section 5.3.3).
  -/
  | indirectFlagWrong
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | onlyUserCertsFlagMissing
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | onlyCACertsFlagMissing
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes end entity public key
   certificates, then onlyContainsUserCerts MUST be set to TRUE.  If the
   scope of the CRL only includes CA certificates, then
   onlyContainsCACerts MUST be set to TRUE.  If either
   onlyContainsUserCerts or onlyContainsCACerts is set to TRUE, then the
   scope of the CRL MUST NOT include any version 1 or version 2
   certificates.  Conforming CRLs issuers MUST set the
   onlyContainsAttributeCerts boolean to FALSE.
  -/
  | restrictedScopeOldVersion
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
  | freshestScopeDiffers
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
  -/
  | accessLocationForm
  /- RFC text (verbatim):
RFC 5280 5.2.7:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
  -/
  | accessCertificateResource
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
  | ldapCertTarget
  /- RFC text (verbatim):
RFC 5280 5.3.3:
   Conforming CRL issuers MUST include in this extension the
   distinguished name (DN) from the issuer field of the certificate that
   corresponds to this CRL entry.  The encoding of the DN MUST be
   identical to the encoding used in the certificate.
  -/
  | certificateIssuerDnMissing
  /- RFC text (verbatim):
RFC 5280 5.2.5:
   If the scope of the CRL only includes certificates issued by the CRL
   issuer, then the indirectCRL boolean MUST be set to FALSE.
   Otherwise, if the scope of the CRL includes certificates issued by
   one or more authorities other than the CRL issuer, the indirectCRL
   boolean MUST be set to TRUE.  The authority responsible for each
   entry is indicated by the certificate issuer CRL entry extension
   (Section 5.3.3).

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
  | entryIssuerMismatch
  deriving DecidableEq, Repr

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
def CrlIssuanceContext.Violates (ctx : CrlIssuanceContext) : CrlIssuanceRule → Prop
  | .contextFactsInconsistent =>
    ¬ ctx.crls ctx.current ∨
    ∃ i r cert, ctx.current.parsed.entries[i]? = some r ∧ ctx.entryFor ctx.current i = some cert ∧
      r.userCertificate ≠ cert.parsed.tbs.serialNumber
  | .issuerDirectoryStringEncoding =>
    ∃ (a : ATV) (s : Str), (directoryStringBound a.type).isSome = true ∧ a.value = s.der ∧
      s.kind ≠ .printable ∧ s.kind ≠ .utf8 ∧ (∃ r ∈ ctx.current.parsed.tbs.issuer, a ∈ r) ∧
      ¬ ((∃ c, ctx.certificates c ∧ c.issuer = ctx.current.issuer ∧
            Earlier c.issuedAt ctx.current.thisUpdate ∧
            ∃ r ∈ c.parsed.tbs.issuer, ∃ b ∈ r, a.type = b.type ∧
              ∃ old cur : Str, a.value = cur.der ∧ b.value = old.der ∧ cur.kind = old.kind) ∨
         (∃ c, ctx.certificates c ∧
            ctx.namingDomain c.issuer = ctx.namingDomain ctx.current.issuer ∧
            ∃ r ∈ c.parsed.tbs.issuer, ∃ b ∈ r, a.der.encode = b.der.encode))
  | .issuerIdentityNotInAltName =>
    ∃ g, ctx.issuerIdentities g ∧
      (g.form = .rfc822Name ∨ g.form = .dNSName ∨ g.form = .iPAddress ∨
        g.form = .uniformResourceIdentifier) ∧
      ¬ (∃ gs h, ctx.current.parsed.HasV (.issuerAltName gs) ∧ h ∈ gs ∧ h.der.encode = g.der.encode) ∧
      ¬ (∃ s, g = .dNSName s ∧
          List.intercalate [46] (dcLabels ctx.current.parsed.tbs.issuer) = s.codes)
  | .completeCrlMissingEntry =>
    ¬ ctx.current.parsed.IsDelta ∧
    ∃ cert r, ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      UnexpiredAt cert ctx.current.thisUpdate ∧
      ctx.revocation cert ctx.current.thisUpdate = some r ∧ ctx.current.Covers r ∧
      ¬ ctx.ListsRevoked ctx.current cert
  | .deltaBaseNotPublished =>
    ctx.current.parsed.IsDelta ∧ ¬ ∃ b, ctx.BaseOf ctx.current b
  | .deltaIndicatorMissing =>
    ctx.generatedAsDelta ctx.current ∧ ¬ ctx.current.parsed.IsDelta
  | .deltaScopeDiffers =>
    ctx.current.parsed.IsDelta ∧ ∃ b, ctx.BaseOf ctx.current b ∧ ¬ ctx.SameScope ctx.current b
  | .deltaIdpDiffers =>
    ctx.current.parsed.IsDelta ∧ ∃ b, ctx.BaseOf ctx.current b ∧
      b.parsed.extensionOctets? oidIssuingDistributionPoint ≠
        ctx.current.parsed.extensionOctets? oidIssuingDistributionPoint
  | .deltaKeyDiffers =>
    ctx.current.parsed.IsDelta ∧
    ∃ b, ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = ctx.current.issuer ∧
      Combinable ctx.matching b.parsed ctx.current.parsed ∧
      b.signingKey.der.encode ≠ ctx.current.signingKey.der.encode
  | .deltaInaccurate =>
    ctx.current.parsed.IsDelta ∧
    ∃ b cert, ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = ctx.current.issuer ∧
      Combinable ctx.matching b.parsed ctx.current.parsed ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ((UnexpiredAt cert ctx.current.thisUpdate ∧
          (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ctx.current.Covers r) ∧
          ¬ ctx.CombinedRevoked b ctx.current cert) ∨
       (ctx.revocation cert ctx.current.thisUpdate = none ∧ ctx.CombinedRevoked b ctx.current cert))
  | .deltaChangeNotListed =>
    ctx.current.parsed.IsDelta ∧
    ∃ b cert, ctx.BaseOf ctx.current b ∧ ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ctx.revocation cert b.thisUpdate ≠ ctx.revocation cert ctx.current.thisUpdate ∧
      (-- (a) revoked for a reason in the scope
       (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ctx.current.Covers r ∧
          ¬ ctx.ListsRevoked ctx.current cert) ∨
       -- (b) valid again after certificateHold
       (ctx.revocation cert ctx.current.thisUpdate = none ∧ ctx.current.Covers .certificateHold ∧
          ctx.ListedSince b ctx.current cert (fun x => x = some CRLReason.certificateHold) ∧
          ¬ ctx.Lists ctx.current cert (some .removeFromCRL)) ∨
       -- (c) revoked for a reason outside the scope, listed before with a reason inside it
       (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ¬ ctx.current.Covers r ∧
          ctx.ListedSince b ctx.current cert
            (fun x => x ≠ some .removeFromCRL ∧ ctx.current.Covers (x.getD .unspecified)) ∧
          ¬ ctx.Lists ctx.current cert none) ∨
       -- (d) revoked for a reason outside the scope, never listed with a reason inside it
       (∃ r, ctx.revocation cert ctx.current.thisUpdate = some r ∧ ¬ ctx.current.Covers r ∧
          ¬ ctx.ListedSince b ctx.current cert
            (fun x => x ≠ some .removeFromCRL ∧ ctx.current.Covers (x.getD .unspecified)) ∧
          ∃ x, ctx.Lists ctx.current cert x))
  | .deltaReleasedHoldNotListed =>
    ctx.current.parsed.IsDelta ∧
    ∃ b c cert, ctx.BaseOf ctx.current b ∧ ctx.crls c ∧ c.issuer = ctx.current.issuer ∧
      Earlier b.thisUpdate c.thisUpdate ∧ Earlier c.thisUpdate ctx.current.thisUpdate ∧
      ctx.Lists c cert (some .certificateHold) ∧
      ctx.revocation cert ctx.current.thisUpdate = none ∧
      ¬ ctx.Lists ctx.current cert (some .removeFromCRL)
  | .deltaNoticeDropped =>
    ctx.current.parsed.IsDelta ∧
    ∃ d cert, ctx.crls d ∧ d.parsed.IsDelta ∧ d.issuer = ctx.current.issuer ∧
      ctx.SameScope d ctx.current ∧ Earlier d.thisUpdate ctx.current.thisUpdate ∧
      ctx.ListsRevoked d cert ∧
      (¬ ∃ c, ctx.crls c ∧ ¬ c.parsed.IsDelta ∧ c.issuer = ctx.current.issuer ∧
          ctx.SameScope c ctx.current ∧ DateTime.Le c.thisUpdate d.thisUpdate ∧
          ctx.ListsRevoked c cert) ∧
      ¬ UnexpiredAt cert ctx.current.thisUpdate ∧
      (¬ ∃ c, ctx.crls c ∧ ¬ c.parsed.IsDelta ∧ c.issuer = ctx.current.issuer ∧
          ctx.SameScope c ctx.current ∧ DateTime.Le d.thisUpdate c.thisUpdate ∧
          DateTime.Le c.thisUpdate ctx.current.thisUpdate ∧ ctx.ListsRevoked c cert) ∧
      ¬ ctx.ListsRevoked ctx.current cert
  | .crlNumberNotIncreasing =>
    ∃ c nc n, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ ctx.SameScope c ctx.current ∧
      Earlier c.thisUpdate ctx.current.thisUpdate ∧
      c.parsed.crlNumber? = some nc ∧ ctx.current.parsed.crlNumber? = some n ∧ n ≤ nc
  | .simultaneousNumberDiffers =>
    ∃ c, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ ctx.SameScope c ctx.current ∧
      (c.parsed.IsDelta ↔ ¬ ctx.current.parsed.IsDelta) ∧
      c.parsed.tbs.thisUpdate.der.encode = ctx.current.parsed.tbs.thisUpdate.der.encode ∧
      c.parsed.crlNumber? ≠ ctx.current.parsed.crlNumber?
  | .simultaneousInformationDiffers =>
    ctx.current.parsed.IsDelta ∧
    ∃ c b cert, ctx.crls c ∧ ¬ c.parsed.IsDelta ∧ c.issuer = ctx.current.issuer ∧
      ctx.SameScope c ctx.current ∧
      c.parsed.tbs.thisUpdate.der.encode = ctx.current.parsed.tbs.thisUpdate.der.encode ∧
      ctx.crls b ∧ ¬ b.parsed.IsDelta ∧ b.issuer = ctx.current.issuer ∧
      Combinable ctx.matching b.parsed ctx.current.parsed ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ¬ (ctx.CombinedRevoked b ctx.current cert ↔ ctx.ListsRevoked c cert)
  | .crlNumberReused =>
    ∃ c n, ctx.crls c ∧ c.issuer = ctx.current.issuer ∧ ctx.SameScope c ctx.current ∧
      c.parsed.tbs.thisUpdate.der.encode ≠ ctx.current.parsed.tbs.thisUpdate.der.encode ∧
      c.parsed.crlNumber? = some n ∧ ctx.current.parsed.crlNumber? = some n
  | .unspecifiedReasonInPartition =>
    ∃ i flags cert, ctx.current.parsed.idp? = some i ∧ i.onlySomeReasons = some flags ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ctx.revocation cert ctx.current.thisUpdate = some .unspecified
  | .idpNameNotInCertificate =>
    ∃ i n cert, ctx.current.parsed.idp? = some i ∧ i.distributionPoint = some n ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      ¬ ∃ ds d names g h, cert.parsed.HasV (.cRLDistributionPoints ds) ∧ d ∈ ds ∧
          cert.parsed.DistributionPointNames d names ∧ g ∈ names ∧
          h ∈ ctx.current.parsed.pointNames n ∧ g.der.encode = h.der.encode
  | .idpWithoutNameMissingEntry =>
    ∃ i cert r, ctx.current.parsed.idp? = some i ∧ i.distributionPoint = none ∧
      ctx.certificates cert ∧ ctx.scope ctx.current cert ∧ cert.issuer = ctx.current.issuer ∧
      UnexpiredAt cert ctx.current.thisUpdate ∧
      ctx.revocation cert ctx.current.thisUpdate = some r ∧
      ¬ ctx.ListsRevoked ctx.current cert
  | .indirectFlagWrong =>
    let indirect := ∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      cert.issuer ≠ ctx.current.issuer
    let flagged := ∃ i, ctx.current.parsed.idp? = some i ∧ i.indirectCRL = true
    (indirect ∧ ¬ flagged) ∨ (¬ indirect ∧ flagged)
  | .onlyUserCertsFlagMissing =>
    (∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert) ∧
    (∀ cert, ctx.certificates cert → ctx.scope ctx.current cert → ¬ cert.parsed.isCA) ∧
    ¬ ∃ i, ctx.current.parsed.idp? = some i ∧ i.onlyContainsUserCerts = true
  | .onlyCACertsFlagMissing =>
    (∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert) ∧
    (∀ cert, ctx.certificates cert → ctx.scope ctx.current cert → cert.parsed.isCA) ∧
    ¬ ∃ i, ctx.current.parsed.idp? = some i ∧ i.onlyContainsCACerts = true
  | .restrictedScopeOldVersion =>
    (∃ i, ctx.current.parsed.idp? = some i ∧
      (i.onlyContainsUserCerts = true ∨ i.onlyContainsCACerts = true)) ∧
    ∃ cert, ctx.certificates cert ∧ ctx.scope ctx.current cert ∧
      (cert.parsed.tbs.version = 0 ∨ cert.parsed.tbs.version = 1)
  | .freshestScopeDiffers =>
    ∃ ds d n g dl, ctx.current.parsed.HasV (.freshestCRL ds) ∧ d ∈ ds ∧ d.distributionPoint = some n ∧
      g ∈ ctx.current.parsed.pointNames n ∧ ctx.deltaAt g dl ∧ ¬ ctx.SameScope dl ctx.current
  | .accessLocationForm =>
    ∃ ads a, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp) ∧ ¬ a.accessLocation.isUri
  | .accessCertificateResource =>
    ∃ ads a, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp ∨
        ∃ s, a.accessLocation = .uniformResourceIdentifier s ∧ HttpOrFtpUri s) ∧
      ¬ ∃ resource, ctx.retrieves a.accessLocation = some resource ∧ resource.CertificateFormat
  | .ldapCertTarget =>
    ∃ ads a s dn sels, ctx.current.parsed.HasV (.authorityInfoAccess ads) ∧ a ∈ ads ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ LdapUrl s.codes (some dn) (some sels) ∧
      ¬ ctx.ldapCertLocation a dn sels
  | .certificateIssuerDnMissing =>
    ∃ i e ps gs cert, ctx.current.parsed.entryPairs[i]? = some (e, ps) ∧
      EntryExtValue.certificateIssuer gs ∈ entryValues ps ∧ ctx.entryFor ctx.current i = some cert ∧
      ¬ ∃ n, GeneralName.directoryName n ∈ gs ∧ n.der.encode = cert.parsed.tbs.issuer.der.encode
  | .entryIssuerMismatch =>
    ∃ i gs cert, ctx.current.parsed.entryIssuers[i]? = some gs ∧
      ctx.entryFor ctx.current i = some cert ∧
      ¬ ∃ n, GeneralName.directoryName n ∈ gs ∧ DnMatch ctx.matching n cert.parsed.tbs.issuer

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
/-- The CRL issuer's SHOULDs of section 5. A CRL that departs from one still
conforms. -/
inductive CrlShould where
  /- RFC text (verbatim):
RFC 5280 5.1.2.5:
   This field indicates the date by which the next CRL will be issued.
   The next CRL could be issued before the indicated date, but it will
   not be issued any later than the indicated date.  CRL issuers SHOULD
   issue CRLs with a nextUpdate time equal to or later than all previous
   CRLs.  nextUpdate may be encoded as UTCTime or GeneralizedTime.
  -/
  | nextUpdateEarlier
  /- RFC text (verbatim):
RFC 5280 5.2.2:
   Conforming CRL issuers SHOULD mark the issuerAltName extension as
   non-critical.
  -/
  | issuerAltNameCritical
  /- RFC text (verbatim):
RFC 5280 5.3.1:
   The reasonCode is a non-critical CRL entry extension that identifies
   the reason for the certificate revocation.  CRL issuers are strongly
   encouraged to include meaningful reason codes in CRL entries;
   however, the reason code CRL entry extension SHOULD be absent instead
   of using the unspecified (0) reasonCode value.
  -/
  | reasonCodeUnspecified
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  | reasonCodeOmitted
  /- RFC text (verbatim):
RFC 5280 5.3:
   Support for the CRL entry extensions defined in this specification is
   optional for conforming CRL issuers and applications.  However, CRL
   issuers SHOULD include reason codes (Section 5.3.1) and invalidity
   dates (Section 5.3.2) whenever this information is available.
  -/
  | invalidityDateOmitted
  /- RFC text (verbatim):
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
  | revocationDateBeforeEarlierCrl
  /- RFC text (verbatim):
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
  -/
  | accessNoHttpOrLdap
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
  | accessLdapNotUri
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
  | accessLdapNoHost
  deriving DecidableEq, Repr

/- RFC text (verbatim):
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
-/
/-- An HTTP URI. -/
def HttpUri (s : Bytes) : Prop :=
  ∃ sch rest, s.codes = sch ++ 58 :: rest ∧ CiEq sch [104, 116, 116, 112]

end
end X509Spec.Crl

end
