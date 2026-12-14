import X509.Spec.ProtoSpec.Tail5

section

namespace X509Spec

open Classical

noncomputable section

/- No RFC rule: the facts only the issuer knows; the fields that bear on a rule carry its RFC text -/
/-- Facts the issuer knows that are not in the certificate. The issuance,
verification, allocation, retrieval and path relations describe the actual
world, including every relevant record; they are not selectable subsets
for a particular conformance judgment. Visible facts are checked against
the certificate by `contextFactsInconsistent`. Path validity is supplied
by section 6; retirement quantifies over its actual paths and times. -/
structure IssuanceContext where
  current : IssuedCertificate
  /- RFC text (verbatim):
  RFC 5280 4.2:
     Conforming CAs MUST support key identifiers (Sections 4.2.1.1 and
     4.2.1.2), basic constraints (Section 4.2.1.9), key usage (Section
     4.2.1.3), and certificate policies (Section 4.2.1.4) extensions.  If
     the CA issues certificates with an empty sequence for the subject
     field, the CA MUST support the subject alternative name extension
     (Section 4.2.1.6).  Support for the remaining extensions is OPTIONAL.
     Conforming CAs MAY support extensions that are not identified within
     this specification; certificate issuers are cautioned that marking
     such extensions as critical may inhibit interoperability.
  -/
  /-- Extensions the issuing CA supports, whether or not this particular
  certificate includes them (4.2). -/
  supportsExtension : Oid → Prop
  certificates : IssuedCertificate → Prop
  crls : IssuedCrl → Prop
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
  /-- CAs in the same naming domain, for the legacy issuer encoding
  exception in 4.1.2.4. -/
  namingDomain : Entity → Nat
  verifiedNames : VerifiedName → Prop
  purposeAllocations : PurposeAllocation → Prop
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
  /-- The current CRL denoted by a distribution point. -/
  distributionCrl : DistributionPoint → Option IssuedCrl
  /-- What a named location currently returns. -/
  retrieves : GeneralName → Option RetrievedResource
  /-- CRLs stored in a directory entry, independently of its access URI. -/
  directoryCrls : DName → IssuedCrl → Prop
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     When the issuer will not be able to maintain status information until
     the notAfter date (including when the notAfter date is
     99991231235959Z), the issuer MUST ensure that no valid certification
     path exists for the certificate after maintenance of status
     information is terminated.  This may be accomplished by expiration or
     revocation of all CA certificates containing the public key used to
     verify the signature on the certificate and discontinuing use of the
     public key used to verify the signature on the certificate as a trust
     anchor.
  -/
  /-- None means status maintenance continues through notAfter. -/
  statusMaintenanceEnds : Option DateTime
  statusMaintenanceTimeValid : ∀ t, statusMaintenanceEnds = some t → t.Valid
  /-- Actual valid paths, ordered from trust anchor toward the target;
  the last certificate is the target (section 6). -/
  validPaths : DateTime → List Certificate → Prop
  pathTimesValid : ∀ t path, validPaths t path → t.Valid
  /- RFC text (verbatim):
  RFC 5280 4.2.1.1:
     The keyIdentifier field of the authorityKeyIdentifier extension MUST
     be included in all certificates generated by conforming CAs to
     facilitate certification path construction.  There is one exception;
     where a CA distributes its public key in the form of a "self-signed"
     certificate, the authority key identifier MAY be omitted.  The
     signature on a self-signed certificate is generated with the private
     key associated with the certificate's subject public key.  (This
     proves that the issuer possesses both the public and private keys.)
     In this case, the subject and authority key identifiers would be
     identical, but only the subject key identifier is needed for
     certification path building.
  -/
  /-- The certificate is self-signed (signed with its own subject key). -/
  selfSigned : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyCertSign bit is asserted when the subject public key is
        used for verifying signatures on public key certificates.  If the
        keyCertSign bit is asserted, then the cA bit in the basic
        constraints extension (Section 4.2.1.9) MUST also be asserted.

  RFC 5280 4.2.1.9:
     Conforming CAs MUST include this extension in all CA certificates
     that contain public keys used to validate digital signatures on
     certificates and MUST mark the extension as critical in such
     certificates.  This extension MAY appear as a critical or non-
     critical extension in CA certificates that contain public keys used
     exclusively for purposes other than validating digital signatures on
     certificates.  Such CA certificates include ones that contain public
     keys used exclusively for validating digital signatures on CRLs and
     ones that contain key management public keys used with certificate
     enrollment protocols.  This extension MAY appear as a critical or
     non-critical extension in end entity certificates.
  -/
  /-- The subject key will verify signatures on certificates. -/
  signsCertificates : Bool
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The cRLSign bit is asserted when the subject public key is used
        for verifying signatures on certificate revocation lists (e.g.,
        CRLs, delta CRLs, or ARLs).

  RFC 5280 4.2.1.3:
     Conforming CAs MUST include this extension in certificates that
     contain public keys that are used to validate digital signatures on
     other public key certificates or CRLs.  When present, conforming CAs
     SHOULD mark this extension as critical.
  -/
  /-- The subject key will verify signatures on CRLs. -/
  signsCrls : Bool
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

  RFC 5280 4.1.2.6:
     When encoding attribute values of type DirectoryString, conforming
     CAs MUST use PrintableString or UTF8String encoding, with the
     following exceptions:

        (a)  When the subject of the certificate is a CA, the subject
             field MUST be encoded in the same way as it is encoded in the
             issuer field (Section 4.1.2.4) in all certificates issued by
             the subject CA.  Thus, if the subject CA encodes attributes
             in the issuer fields of certificates that it issues using the
             TeletexString, BMPString, or UniversalString encodings, then
             the subject field of certificates issued to that CA MUST use
             the same encoding.

        (b)  When the subject of the certificate is a CRL issuer, the
             subject field MUST be encoded in the same way as it is
             encoded in the issuer field (Section 5.1.2.3) in all CRLs
             issued by the subject CRL issuer.
        (c)  TeletexString, BMPString, and UniversalString are included
             for backward compatibility, and SHOULD NOT be used for
             certificates for new subjects.  However, these types MAY be
             used in certificates where the name was previously
             established, including cases in which a new certificate is
             being issued to an existing subject or a certificate is being
             issued to a new subject where the attributes being encoded
             have been previously established in certificates issued to
             other subjects.  Certificate users SHOULD be prepared to
             receive certificates with these types.
  -/
  /-- The attribute keeps a legacy TeletexString, BMPString or UniversalString
  encoding under the exceptions of 4.1.2.4 and 4.1.2.6 (c). -/
  legacyEncoding : ATV → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLDistributionPoints extension is a SEQUENCE of
     DistributionPoint.  A DistributionPoint consists of three fields,
     each of which is optional: distributionPoint, reasons, and cRLIssuer.
     While each of these fields is optional, a DistributionPoint MUST NOT
     consist of only the reasons field; either distributionPoint or
     cRLIssuer MUST be present.  If the certificate issuer is not the CRL
     issuer, then the cRLIssuer field MUST be present and contain the Name
     of the CRL issuer.  If the certificate issuer is also the CRL issuer,
     then conforming CAs MUST omit the cRLIssuer field and MUST include
     the distributionPoint field.
  -/
  /-- The CRL behind this distribution point is issued by the certificate issuer. -/
  crlIssuedByCertIssuer : DistributionPoint → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     The cRLIssuer identifies the entity that signs and issues the CRL.
     If present, the cRLIssuer MUST only contain the distinguished name
     (DN) from the issuer field of the CRL to which the DistributionPoint
     is pointing.  The encoding of the name in the cRLIssuer field MUST be
     exactly the same as the encoding in issuer field of the CRL.  If the
     cRLIssuer field is included and the DN in that field does not
     correspond to an X.500 or LDAP directory entry where CRL is located,
     then conforming CAs MUST include the distributionPoint field.
  -/
  /-- The cRLIssuer DN corresponds to an X.500 or LDAP directory entry where
  the CRL is located. -/
  crlIssuerIsDirectoryEntry : DistributionPoint → Prop
  /- RFC text (verbatim):
  RFC 5280 4.2.2.1:
     Each entry in the sequence AuthorityInfoAccessSyntax describes the
     format and location of additional information provided by the issuer
     of the certificate in which this extension appears.  The type and
     format of the information are specified by the accessMethod field;
     the accessLocation field specifies the location of the information.
     The retrieval mechanism may be implied by the accessMethod or
     specified by accessLocation.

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
  /-- How the information or service behind an access description is reached. -/
  accessVia : AccessDescription → AccessTransport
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
  /-- For an LDAP URI in this distribution point: the decoded DN names "the
  entry holding the CRL" and the attribute description is "appropriate ...
  for the attribute that holds the CRL [RFC4523]" (4.2.1.13). -/
  ldapCrlLocation : DistributionPoint → List Nat → List Nat → Prop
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

  RFC 5280 4.2.2.2:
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
  /-- For an LDAP URI in this access description: the decoded DN names "the
  entry holding the certificates" and the listed attribute descriptions are
  "appropriate attribute descriptions for the attributes that hold the DER
  encoded certificates or cross-certificate pairs [RFC4523]" (4.2.2.1,
  4.2.2.2). -/
  ldapCertLocation : AccessDescription → List Nat → List (List Nat) → Prop
  /- RFC text (verbatim):
RFC 5280 4.2.1.6:
   The subject alternative name extension allows identities to be bound
   to the subject of the certificate.  These identities may be included
   in addition to or in place of the identity in the subject field of
   the certificate.  Defined options include an Internet electronic mail
   address, a DNS name, an IP address, and a Uniform Resource Identifier
   (URI).  Other options exist, including completely local definitions.
   Multiple name forms, and multiple instances of each name form, MAY be
   included.  Whenever such identities are to be bound into a
   certificate, the subject alternative name (or issuer alternative
   name) extension MUST be used; however, a DNS name MAY also be
   represented in the subject field using the domainComponent attribute
   as described in Section 4.1.2.4.  Note that where such names are
   represented in the subject field implementations are not required to
   convert them into DNS names.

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

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a URI, the name MUST be
   stored in the uniformResourceIdentifier (an IA5String).  The name
   MUST NOT be a relative URI, and it MUST follow the URI syntax and
   encoding rules specified in [RFC3986].  The name MUST include both a
   scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
   include an authority ([RFC3986], Section 3.2) MUST include a fully
   qualified domain name or IP address as the host.  Rules for encoding
   Internationalized Resource Identifiers (IRIs) are specified in
   Section 7.4.
-/
  /-- The identities of the certificate's subject that the CA binds into
  this certificate, each as a general name of its own form: an Internet
  electronic mail address as rfc822Name, a DNS name as dNSName, an IP
  address as iPAddress, a URI as uniformResourceIdentifier, and any other
  identity in its form (4.2.1.6). -/
  boundIdentities : GeneralName → Prop

/- RFC text (verbatim):
RFC 5280 4.2.1.1:
   The keyIdentifier field of the authorityKeyIdentifier extension MUST
   be included in all certificates generated by conforming CAs to
   facilitate certification path construction.  There is one exception;
   where a CA distributes its public key in the form of a "self-signed"
   certificate, the authority key identifier MAY be omitted.  The
   signature on a self-signed certificate is generated with the private
   key associated with the certificate's subject public key.  (This
   proves that the issuer possesses both the public and private keys.)
   In this case, the subject and authority key identifiers would be
   identical, but only the subject key identifier is needed for
   certification path building.
-/
/-- The actual signing key and matching issuer and subject names determine
self-signing; an unchecked Boolean cannot waive the authority identifier
requirement (4.2.1.1). -/
def IssuanceContext.SelfSigned (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.current.issuer = ctx.current.subject ∧
  ctx.current.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode ∧
  DnMatch ctx.matching p.tbs.issuer p.tbs.subject

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      The keyCertSign bit is asserted when the subject public key is
      used for verifying signatures on public key certificates.  If the
      keyCertSign bit is asserted, then the cA bit in the basic
      constraints extension (Section 4.2.1.9) MUST also be asserted.

RFC 5280 4.2.1.3:
   Conforming CAs MUST include this extension in certificates that
   contain public keys that are used to validate digital signatures on
   other public key certificates or CRLs.  When present, conforming CAs
   SHOULD mark this extension as critical.
-/
/-- Actual issued signatures also establish key use, even if a declared
intention says otherwise (4.2.1.3). -/
def IssuanceContext.CertSigner (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.signsCertificates = true ∨
  ∃ c, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
    c.parsed.encode ≠ p.encode ∧
    c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      The cRLSign bit is asserted when the subject public key is used
      for verifying signatures on certificate revocation lists (e.g.,
      CRLs, delta CRLs, or ARLs).

RFC 5280 4.2.1.3:
   Conforming CAs MUST include this extension in certificates that
   contain public keys that are used to validate digital signatures on
   other public key certificates or CRLs.  When present, conforming CAs
   SHOULD mark this extension as critical.
-/
def IssuanceContext.CrlSigner (ctx : IssuanceContext) (p : Parsed) : Prop :=
  ctx.signsCrls = true ∨
  ∃ c, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
    c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   When applying restrictions of the form directoryName, an
   implementation MUST compare DN attributes.  At a minimum,
   implementations MUST perform the DN comparison rules specified in
   Section 7.1.  CAs issuing certificates with a restriction of the form
   directoryName SHOULD NOT rely on implementation of the full ISO DN
   name comparison algorithm.  This implies name restrictions MUST be
   stated identically to the encoding used in the subject field or
   subjectAltName extension.
-/
/-- Actual issued certificate chains, whether or not path validation
accepts them. Rejected paths still matter when checking how a CA encoded
a name restriction (4.2.1.10). -/
inductive IssuanceContext.Follows (ctx : IssuanceContext) : IssuedCertificate → IssuedCertificate → Prop
  /- No RFC rule: one issuance step: a certificate signed with the key of the CA certificate before it -/
  | direct {ca child : IssuedCertificate} :
      ctx.certificates ca → ctx.certificates child → child.issuer = ca.subject →
      child.signingKey.der.encode = ca.parsed.tbs.subjectPublicKeyInfo.der.encode →
      ctx.Follows ca child
  /- No RFC rule: the transitive closure of the issuance steps -/
  | trans {ca middle child : IssuedCertificate} :
      ctx.Follows ca middle → ctx.Follows middle child → ctx.Follows ca child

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

RFC 5280 4.1.2.6:
   When encoding attribute values of type DirectoryString, conforming
   CAs MUST use PrintableString or UTF8String encoding, with the
   following exceptions:

      (a)  When the subject of the certificate is a CA, the subject
           field MUST be encoded in the same way as it is encoded in the
           issuer field (Section 4.1.2.4) in all certificates issued by
           the subject CA.  Thus, if the subject CA encodes attributes
           in the issuer fields of certificates that it issues using the
           TeletexString, BMPString, or UniversalString encodings, then
           the subject field of certificates issued to that CA MUST use
           the same encoding.

      (b)  When the subject of the certificate is a CRL issuer, the
           subject field MUST be encoded in the same way as it is
           encoded in the issuer field (Section 5.1.2.3) in all CRLs
           issued by the subject CRL issuer.
      (c)  TeletexString, BMPString, and UniversalString are included
           for backward compatibility, and SHOULD NOT be used for
           certificates for new subjects.  However, these types MAY be
           used in certificates where the name was previously
           established, including cases in which a new certificate is
           being issued to an existing subject or a certificate is being
           issued to a new subject where the attributes being encoded
           have been previously established in certificates issued to
           other subjects.  Certificate users SHOULD be prepared to
           receive certificates with these types.
-/
/-- Historical evidence for a legacy encoding (4.1.2.4, 4.1.2.6).
An existing issuer can continue a string encoding without keeping the old
attribute value. A new CA inheriting an encoding from its naming domain
shares the established attribute; subject history also establishes the
attribute value. -/
def IssuanceContext.LegacyAttribute (ctx : IssuanceContext) (issuerField : Bool) (a : ATV) : Prop :=
  ∃ c, ctx.certificates c ∧ DateTime.Le c.issuedAt ctx.current.issuedAt ∧
    ¬ DateTime.Le ctx.current.issuedAt c.issuedAt ∧
    if issuerField then
      ∃ r ∈ c.parsed.tbs.issuer, ∃ b ∈ r,
        (c.issuer = ctx.current.issuer ∧ a.type = b.type ∧
          ∃ old current : Str, a.value = current.der ∧ b.value = old.der ∧ current.kind = old.kind) ∨
        (ctx.namingDomain c.issuer = ctx.namingDomain ctx.current.issuer ∧ a.der.encode = b.der.encode)
    else
      ∃ r ∈ c.parsed.tbs.subject, ∃ b ∈ r, a.der.encode = b.der.encode

/- RFC text (verbatim):
RFC 5280 4.1.2.6:
   When encoding attribute values of type DirectoryString, conforming
   CAs MUST use PrintableString or UTF8String encoding, with the
   following exceptions:

      (a)  When the subject of the certificate is a CA, the subject
           field MUST be encoded in the same way as it is encoded in the
           issuer field (Section 4.1.2.4) in all certificates issued by
           the subject CA.  Thus, if the subject CA encodes attributes
           in the issuer fields of certificates that it issues using the
           TeletexString, BMPString, or UniversalString encodings, then
           the subject field of certificates issued to that CA MUST use
           the same encoding.

      (b)  When the subject of the certificate is a CRL issuer, the
           subject field MUST be encoded in the same way as it is
           encoded in the issuer field (Section 5.1.2.3) in all CRLs
           issued by the subject CRL issuer.
      (c)  TeletexString, BMPString, and UniversalString are included
           for backward compatibility, and SHOULD NOT be used for
           certificates for new subjects.  However, these types MAY be
           used in certificates where the name was previously
           established, including cases in which a new certificate is
           being issued to an existing subject or a certificate is being
           issued to a new subject where the attributes being encoded
           have been previously established in certificates issued to
           other subjects.  Certificate users SHOULD be prepared to
           receive certificates with these types.
-/
/-- A subject can preserve an established encoding, and a CA or CRL
issuer must preserve the encoding of its own issuer names (4.1.2.6). -/
def IssuanceContext.SubjectLegacyAttribute (ctx : IssuanceContext) (a : ATV) : Prop :=
  ctx.LegacyAttribute false a ∨
  (∃ c r b, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
    r ∈ c.parsed.tbs.issuer ∧ b ∈ r ∧ a.der.encode = b.der.encode) ∨
  (∃ c r b, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
    r ∈ c.issuerName ∧ b ∈ r ∧ a.der.encode = b.der.encode)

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

RFC 3986 3.1:
   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.
-/
/-- HTTP and FTP URI schemes, independent of a caller's transport hint. -/
def HttpOrFtpUri (s : Bytes) : Prop :=
  ∃ sch rest, s.codes = sch ++ 58 :: rest ∧
    (CiEq sch [104, 116, 116, 112] ∨ CiEq sch [102, 116, 112])

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].

RFC 5280 4.2.2.2:
   Where the information is available via HTTP or FTP, accessLocation
   MUST be a uniformResourceIdentifier and the URI MUST point to either
   a single DER encoded certificate as specified in [RFC2585] or a
   collection of certificates in a BER or DER encoded "certs-only" CMS
   message as specified in [RFC2797].
-/
/-- The certificate formats allowed at an HTTP or FTP CA information
location (4.2.2.1, 4.2.2.2). -/
def RetrievedResource.CertificateFormat : RetrievedResource → Prop
  | .derCertificate c => c.Syntax
  | .certsOnlyCms cs => ∀ c ∈ cs, c.Syntax
  | _ => False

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
/-- Other transports may expose a decoded CRL without the single DER
object transfer format required specifically for HTTP and FTP. -/
def RetrievedResource.ContainsCrl (resource : RetrievedResource) (crl : IssuedCrl) : Prop :=
  match resource with
  | .derCrl actual | .decodedCrl actual => actual.encoding = crl.encoding
  | _ => False


end

end X509Spec

end
