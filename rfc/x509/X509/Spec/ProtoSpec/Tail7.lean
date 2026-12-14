import X509.Spec.ProtoSpec.Tail6

section

namespace X509Spec

open Classical

noncomputable section

/- No RFC rule: groups the rules that need the issuer's facts; each constructor carries its RFC text -/
inductive IssuanceRule where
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
  /-- 4.2: all CAs support key identifiers, basic constraints, key usage
  and policies; issuing an empty subject also requires SAN support. -/
  | caExtensionSupport
  /- No RFC rule: the issuer's facts agree with the certificate they describe -/
  /-- Contextual facts agree with the certificate being issued. -/
  | contextFactsInconsistent
  /- RFC text (verbatim):
  RFC 5280 4.1.2.2:
     The serial number MUST be a positive integer assigned by the CA to
     each certificate.  It MUST be unique for each certificate issued by a
     given CA (i.e., the issuer name and serial number identify a unique
     certificate).  CAs MUST force the serialNumber to be a non-negative
     integer.
  -/
  /-- 4.1.2.2: a CA never assigns one serial number to distinct certificates. -/
  | serialNumberReused
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     Where it is non-empty, the subject field MUST contain an X.500
     distinguished name (DN).  The DN MUST be unique for each subject
     entity certified by the one CA as defined by the issuer field.  A CA
     MAY issue more than one certificate with the same DN to the same
     subject entity.

  RFC 5280 4.2.1.6:
     When the subjectAltName extension contains a DN in the directoryName,
     the encoding rules are the same as those specified for the issuer
     field in Section 4.1.2.4.  The DN MUST be unique for each subject
     entity certified by the one CA as defined by the issuer field.  A CA
     MAY issue more than one certificate with the same DN to the same
     subject entity.
  -/
  /-- 4.1.2.6, 4.2.1.6: one issuing CA never assigns the same subject DN
  to different entities, including directoryName alternative names. -/
  | subjectNameReused
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     The subject field identifies the entity associated with the public
     key stored in the subject public key field.  The subject name MAY be
     carried in the subject field and/or the subjectAltName extension.  If
     the subject is a CA (e.g., the basic constraints extension, as
     discussed in Section 4.2.1.9, is present and the value of cA is
     TRUE), then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     4.1.2.4) in all certificates issued by the subject CA.  If the
     subject is a CRL issuer (e.g., the key usage extension, as discussed
     in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
     then the subject field MUST be populated with a non-empty
     distinguished name matching the contents of the issuer field (Section
     5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
     naming information is present only in the subjectAltName extension
     (e.g., a key bound only to an email address or URI), then the subject
     name MUST be an empty sequence and the subjectAltName extension MUST
     be critical.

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
  /-- 4.1.2.6: a CA's subject name matches and has the identical encoding
  in the issuer fields of certificates and CRLs it issues. -/
  | subjectIssuerNameMismatch
  /- RFC text (verbatim):
  RFC 5280 4.2.1.2:
     To facilitate certification path construction, this extension MUST
     appear in all conforming CA certificates, that is, all certificates
     including the basic constraints extension (Section 4.2.1.9) where the
     value of cA is TRUE.  In conforming CA certificates, the value of the
     subject key identifier MUST be the value placed in the key identifier
     field of the authority key identifier extension (Section 4.2.1.1) of
     certificates issued by the subject of this certificate.  Applications
     are not required to verify that key identifiers match when performing
     certification path validation.
  -/
  /-- 4.2.1.2: a CA's subject key identifier is the authority key
  identifier used in certificates signed with that key. -/
  | subjectKeyIdentifierMismatch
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
  /-- 4.2.1.10: directoryName restrictions use the identical encoding
  employed in the subject names they constrain. -/
  | directoryNameConstraintEncoding
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     Because the subject alternative name is considered to be definitively
     bound to the public key, all parts of the subject alternative name
     MUST be verified by the CA.
  -/
  /-- 4.2.1.6: the CA verifies every subject alternative name. -/
  | subjectAlternativeNameUnverified
  /- RFC text (verbatim):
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
  /-- 4.2.1.6: DNS names must not represent Internet mail addresses. -/
  | dnsNameRepresentsMailbox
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

  RFC 9549 2.5:
     NEW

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

  RFC 9598 3:
     When the subjectAltName (or issuerAltName) extension contains an
     internationalized email address with a non-ASCII Local-part, the
     address MUST be stored in the SmtpUTF8Mailbox name form of otherName.
     The format of SmtpUTF8Mailbox is a modified version of the
     internationalized Mailbox that was defined in Section 3.3 of
     [RFC6531], which was derived from Mailbox as defined in Section 4.1.2
     of [RFC5321].  [RFC6531] defines the following ABNF rules for Mailbox
     whose parts are modified for internationalization: Local-part, Dot-
     string, Quoted-string, QcontentSMTP, Domain, and Atom.  In
     particular, Local-part was updated to also support UTF8-non-ascii.
     UTF8-non-ascii was described by Section 3.1 of [RFC6532].  Also,
     domain was extended to support U-labels, as defined in [RFC5890].
  -/
  /-- 4.2.1.6, with RFC 9549 2.5 and RFC 9598 3: every Internet mail address
  in SAN uses rfc822Name, or SmtpUTF8Mailbox when its Local-part is not
  ASCII (`CertRule.smtpUtf8MailboxAsciiLocalPart`); never a URI or another
  otherName. -/
  | mailboxIdentityWrongForm
  /- RFC text (verbatim):
  RFC 5280 4.2.1.12:
     Key purposes may be defined by any organization with a need.  Object
     identifiers used to identify key purposes MUST be assigned in
     accordance with IANA or ITU-T Recommendation X.660 [X.660].
  -/
  /-- 4.2.1.12: purpose identifiers are assigned by IANA or under X.660. -/
  | keyPurposeUnallocated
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
  /-- 4.1.2.5: no valid path remains after early status maintenance ends. -/
  | statusMaintenanceEndedWithValidPath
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

  RFC 5280 4.2.1.13:
     If the DistributionPoint omits the reasons field, the CRL MUST
     include revocation information for all reasons.  This profile
     RECOMMENDS against segmenting CRLs by reason code.  When a conforming
     CA includes a cRLDistributionPoints extension in a certificate, it
     MUST include at least one DistributionPoint that points to a CRL that
     covers the certificate for all reasons.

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
  /-- 4.2.1.13: the distribution point denotes a current CRL with the
  stated issuer, reasons and certificate coverage. -/
  | distributionCrlMismatch
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     If the DistributionPoint omits the reasons field, the CRL MUST
     include revocation information for all reasons.  This profile
     RECOMMENDS against segmenting CRLs by reason code.  When a conforming
     CA includes a cRLDistributionPoints extension in a certificate, it
     MUST include at least one DistributionPoint that points to a CRL that
     covers the certificate for all reasons.
  -/
  /-- 4.2.1.13: at least one referenced CRL covers this certificate for
  all revocation reasons, independently of the distribution point mask. -/
  | distributionCrlForAllReasons
  /- RFC text (verbatim):
  RFC 5280 4.2.1.13:
     When the distributionPoint field is present, it contains either a
     SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
     If the DistributionPointName contains multiple values, each name
     describes a different mechanism to obtain the same CRL.  For example,
     the same CRL could be available for retrieval through both LDAP and
     HTTP.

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
  /-- 4.2.1.13: all fullName alternatives obtain the same current CRL;
  an HTTP or FTP URI returns a single DER encoded CRL. -/
  | distributionCrlResource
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
  /-- 4.2.2.1, 4.2.2.2: an HTTP or FTP CA information location returns
  a DER certificate or a BER/DER certs-only CMS message. -/
  | accessCertificateResource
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
  /-- 4.2.1.1: keyIdentifier MUST be included except in self-signed certificates. -/
  | authorityKeyIdentifierMissing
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

RFC 5280 4.1.2.6:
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

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a DN in the directoryName,
   the encoding rules are the same as those specified for the issuer
   field in Section 4.1.2.4.  The DN MUST be unique for each subject
   entity certified by the one CA as defined by the issuer field.  A CA
   MAY issue more than one certificate with the same DN to the same
   subject entity.
-/
  /-- 4.1.2.4, 4.2.1.6: DirectoryString attributes of the issuer field
  and of directoryName alternative names MUST be PrintableString or
  UTF8String outside the legacy exceptions of 4.1.2.4. In the subject
  field, the exceptions of 4.1.2.6 apply: (a) and (b) are
  `subjectIssuerNameMismatch`, and (c) makes TeletexString, BMPString and
  UniversalString a SHOULD NOT for new subjects and a MAY where the name
  was previously established, so the subject is not checked here
  (`Recommended.ShouldRule.subjectLegacyEncoding`). -/
  | directoryStringEncoding
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
     Conforming CAs MUST include this extension in certificates that
     contain public keys that are used to validate digital signatures on
     other public key certificates or CRLs.  When present, conforming CAs
     SHOULD mark this extension as critical.
  -/
  /-- 4.2.1.3: keys that verify certificate or CRL signatures carry key usage. -/
  | signerWithoutKeyUsage
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
     If the keyUsage extension is present, then the subject public key
     MUST NOT be used to verify signatures on certificates or CRLs unless
     the corresponding keyCertSign or cRLSign bit is set.  If the subject
     public key is only to be used for verifying signatures on
     certificates and/or CRLs, then the digitalSignature and
     nonRepudiation bits SHOULD NOT be set.  However, the digitalSignature
     and/or nonRepudiation bits MAY be set in addition to the keyCertSign
     and/or cRLSign bits if the subject public key is to be used to verify
     signatures on certificates and/or CRLs as well as other objects.
  -/
  /-- 4.2.1.3: such a key MUST NOT be used unless keyCertSign or cRLSign is set. -/
  | signerKeyUsageBit
  /- RFC text (verbatim):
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
  /-- 4.2.1.9: a key that verifies certificate signatures needs critical
  basic constraints with cA TRUE. -/
  | certSignerWithoutBasicConstraints
  /- RFC text (verbatim):
  RFC 5280 4.1:
     Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.1:
     This field describes the version of the encoded certificate.  When
     extensions are used, as expected in this profile, version MUST be 3
     (value is 2).  If no extensions are present, but a UniqueIdentifier
     is present, the version SHOULD be 2 (value is 1); however, the
     version MAY be 3.  If only basic fields are present, the version
     SHOULD be 1 (the value is omitted from the certificate as the default
     value); however, the version MAY be 2 or 3.
  -/
  /-- 4.1.2.1: the version is v1, v2 or v3. -/
  | versionUndefined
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

  RFC 5280 4.2:
     Each extension includes an OID and an ASN.1 structure.  When an
     extension appears in a certificate, the OID appears as the field
     extnID and the corresponding ASN.1 DER encoded structure is the value
     of the octet string extnValue.  A certificate MUST NOT include more
     than one instance of a particular extension.  For example, a
     certificate may contain only one authority key identifier extension
     (Section 4.2.1.1).  An extension includes the boolean critical, with
     a default value of FALSE.  The text for each extension specifies the
     acceptable values for the critical field for CAs conforming to this
     profile.
  -/
  /-- 4.2: each extnValue contains the DER encoding of an ASN.1 value. -/
  | extensionValueNotDer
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
  /-- 4.2.1.13: if the certificate issuer is the CRL issuer, cRLIssuer is
  omitted and distributionPoint included; otherwise cRLIssuer is present. -/
  | crlIssuerField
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
  /-- 4.2.1.13: a cRLIssuer that is not a directory entry needs distributionPoint. -/
  | crlIssuerWithoutDistributionPoint
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
     Conforming implementations generating new certificates with
     electronic mail addresses MUST use the rfc822Name in the subject
     alternative name extension (Section 4.2.1.6) to describe such
     identities.  Simultaneous inclusion of the emailAddress attribute in
     the subject distinguished name to support legacy implementations is
     deprecated but permitted.
  -/
  /-- 4.1.2.6: new certificates with email addresses MUST use rfc822Name in
  subjectAltName (the emailAddress attribute may appear in addition). -/
  | emailAddressNotInAltName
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
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers, id-ad-caRepository and
  id-ad-timeStamping reached over HTTP or FTP the accessLocation MUST be a
  uniformResourceIdentifier; for id-ad-timeStamping reached by e-mail it
  MUST be an rfc822Name. -/
  | accessLocationForm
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
  /-- 4.2.1.13, 4.2.1.15: an LDAP URI distribution point names the entry
  holding the CRL and an appropriate attribute description. -/
  | ldapCrlTarget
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
  /-- 4.2.2.1, 4.2.2.2: an LDAP URI for id-ad-caIssuers or id-ad-caRepository
  names the entry holding the certificates and appropriate attribute
  descriptions. -/
  | ldapCertTarget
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
  /-- 4.2.1.6: "Whenever such identities are to be bound into a
  certificate, the subject alternative name (or issuer alternative name)
  extension MUST be used": an Internet electronic mail address, a DNS name,
  an IP address or a URI of the subject that the CA binds into the
  certificate is in its subjectAltName, as rfc822Name, dNSName, iPAddress
  or uniformResourceIdentifier. A DNS name "MAY also be represented in the
  subject field using the domainComponent attribute": also, not instead. -/
  | identityNotInAltName
  deriving DecidableEq, Repr

/- No RFC rule: a name form test -/
def GeneralName.isUri : GeneralName → Prop
  | .uniformResourceIdentifier _ => True
  | _ => False

/- No RFC rule: a name form test -/
def GeneralName.isRfc822 : GeneralName → Prop
  | .rfc822Name _ => True
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.1.2.6:
   The subject field identifies the entity associated with the public
   key stored in the subject public key field.  The subject name MAY be
   carried in the subject field and/or the subjectAltName extension.  If
   the subject is a CA (e.g., the basic constraints extension, as
   discussed in Section 4.2.1.9, is present and the value of cA is
   TRUE), then the subject field MUST be populated with a non-empty
   distinguished name matching the contents of the issuer field (Section
   4.1.2.4) in all certificates issued by the subject CA.  If the
   subject is a CRL issuer (e.g., the key usage extension, as discussed
   in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
   then the subject field MUST be populated with a non-empty
   distinguished name matching the contents of the issuer field (Section
   5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
   naming information is present only in the subjectAltName extension
   (e.g., a key bound only to an email address or URI), then the subject
   name MUST be an empty sequence and the subjectAltName extension MUST
   be critical.

RFC 5280 4.2.1.6:
   When the subjectAltName extension contains a DN in the directoryName,
   the encoding rules are the same as those specified for the issuer
   field in Section 4.1.2.4.  The DN MUST be unique for each subject
   entity certified by the one CA as defined by the issuer field.  A CA
   MAY issue more than one certificate with the same DN to the same
   subject entity.
-/
/-- Subject distinguished names carried in either allowed place. -/
def Parsed.SubjectDirectoryName (p : Parsed) (n : DName) : Prop :=
  (p.tbs.subject ≠ [] ∧ n = p.tbs.subject) ∨
  ∃ gs, p.HasV (.subjectAltName gs) ∧ GeneralName.directoryName n ∈ gs


end

end X509Spec

end
