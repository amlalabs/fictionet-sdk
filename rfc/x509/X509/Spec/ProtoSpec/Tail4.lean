import X509.Spec.ProtoSpec.Tail3

section

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   If the subjectAltName extension is present, the sequence MUST contain
   at least one entry.  Unlike the subject field, conforming CAs MUST
   NOT issue certificates with subjectAltNames containing empty
   GeneralName fields.  For example, an rfc822Name is represented as an
   IA5String.  While an empty string is a valid IA5String, such an
   rfc822Name is not permitted by this profile.  The behavior of clients
   that encounter such a certificate when processing a certification
   path is not defined by this profile.
-/
/-- The general names a rule about empty fields looks at. -/
def GeneralName.Empty : GeneralName → Prop
  | .rfc822Name s | .dNSName s | .uniformResourceIdentifier s | .iPAddress s => s = []
  | .directoryName n => n = []
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   If the DistributionPoint omits the reasons field, the CRL MUST
   include revocation information for all reasons.  This profile
   RECOMMENDS against segmenting CRLs by reason code.  When a conforming
   CA includes a cRLDistributionPoints extension in a certificate, it
   MUST include at least one DistributionPoint that points to a CRL that
   covers the certificate for all reasons.

RFC 5280 4.2.1.13:
   ReasonFlags ::= BIT STRING {
        unused                  (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
        privilegeWithdrawn      (7),
        aACompromise            (8) }
-/
/-- The reasons ReasonFlags names, bits 1..8 (4.2.1.13). -/
def CoversAllReasons (d : DistributionPoint) : Prop :=
  d.reasons = none ∨ ∃ r, d.reasons = some r ∧ ∀ i, 1 ≤ i → i ≤ 8 → r.getD i false = true

/- No RFC rule: the condition of each CertRule constructor; the RFC text of each rule is above its constructor -/
def Parsed.Violates (p : Parsed) : CertRule → Prop
  | .signatureAlgorithmMismatch =>
    p.cert.signatureAlgorithm.der.encode ≠ p.tbs.signature.der.encode
  | .serialNotPositive => p.tbs.serialNumber ≤ 0
  | .serialTooLong => (intContent p.tbs.serialNumber).length > 20
  | .issuerEmpty => p.tbs.issuer = []
  | .fractionalSeconds =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.frac ≠ []
  | .emptySubjectWithoutCriticalSan =>
    p.tbs.subject = [] ∧ ¬ ∃ gs, p.Has true (.subjectAltName gs)
  | .caSubjectEmpty => p.isCA ∧ p.tbs.subject = []
  | .crlIssuerSubjectEmpty => p.keyUsageBit bitCrlSign ∧ p.tbs.subject = []
  | .uniqueIdentifierInV1 =>
    (p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome) ∧ p.tbs.version = 0
  | .uniqueIdentifierOutsideV2V3 =>
    (p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome) ∧
      p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .uniqueIdentifierPresent => p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome
  | .extensionsNotV3 => p.tbs.extensions.isSome ∧ p.tbs.version ≠ 2
  | .duplicateExtension =>
    ∃ i j : Nat, i < j ∧ ∃ a b : Extension, p.extensions[i]? = some a ∧ p.extensions[j]? = some b ∧ a.extnID = b.extnID
  | .authorityKeyIdentifierCritical => p.CriticalOid oidAuthorityKeyIdentifier
  | .authorityCertIssuerSerialUnpaired =>
    ∃ k i s, p.HasV (.authorityKeyIdentifier k i s) ∧ i.isSome ≠ s.isSome
  | .subjectKeyIdentifierCritical => p.CriticalOid oidSubjectKeyIdentifier
  | .caWithoutSubjectKeyIdentifier => p.isCA ∧ ¬ p.HasOid oidSubjectKeyIdentifier
  | .keyUsageEmpty => p.HasV (.keyUsage []) ∨ ∃ bs, p.HasV (.keyUsage bs) ∧ ∀ b ∈ bs, b = false
  | .keyCertSignWithoutCA => p.keyUsageBit bitKeyCertSign ∧ ¬ p.isCA
  | .certSignerBasicConstraintsNotCritical =>
    p.keyUsageBit bitKeyCertSign ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .pathLenWithoutCertSign =>
    (∃ ca n, p.HasV (.basicConstraints ca (some n))) ∧ ¬ (p.isCA ∧ p.keyUsageBit bitKeyCertSign)
  | .duplicatePolicy =>
    ∃ ps, p.HasV (.certificatePolicies ps) ∧
      ∃ i j : Nat, i < j ∧ ∃ a b : PolicyInformation, ps[i]? = some a ∧ ps[j]? = some b ∧ a.policyIdentifier = b.policyIdentifier
  | .anyPolicyOtherQualifier =>
    ∃ pi qs o q, p.Policy pi ∧ pi.policyIdentifier = oidAnyPolicy ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs
  | .cpsPointerNotUri =>
    ∃ pi qs u, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.cps u ∈ qs ∧ ¬ Uri3986 u.codes
  | .explicitTextEncoding =>
    ∃ pi qs r s, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r (some s) ∈ qs ∧
      s.kind = .ia5
  | .displayTextTooLong =>
    ∃ pi qs r s, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r (some s) ∈ qs ∧
      ¬ s.SizeIn 1 (some 200)
  | .policyMappingAnyPolicy =>
    ∃ ms, p.HasV (.policyMappings ms) ∧ ∃ m ∈ ms, m.1 = oidAnyPolicy ∨ m.2 = oidAnyPolicy
  | .altNameEmpty => ∃ g, p.AltName g ∧ g.Empty
  | .altNameIPAddressLength => ∃ b, p.AltName (.iPAddress b) ∧ b.length ≠ 4 ∧ b.length ≠ 16
  | .altNameDnsSyntax =>
    ∃ s, p.AltName (.dNSName s) ∧ ¬ ((DnsPreferred s.codes ∧ s.codes ≠ [32]) ∨ DnsWildcard s.codes)
  | .altNameRfc822Syntax => ∃ s, p.AltName (.rfc822Name s) ∧ ¬ Mailbox s.codes
  | .altNameUriSyntax => ∃ s, p.AltName (.uniformResourceIdentifier s) ∧ ¬ Uri5280 s.codes
  | .attributeValueSyntax =>
    (∃ a, p.ATVs a ∧ ¬ AttributeValueOk a.type a.value) ∨
    (∃ n r a, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r ∧ ¬ AttributeValueOk a.type a.value)
  | .directoryAttributeValueSyntax =>
    ∃ attrs a v, p.HasV (.subjectDirectoryAttributes attrs) ∧ a ∈ attrs ∧
      v ∈ a.values ∧ ¬ AttributeValueOk a.type v
  | .locationUriSyntax =>
    ∃ crit site s, (site = NameSite.distributionPoint ∨ site = .accessLocation) ∧
      p.NameAt crit site (.uniformResourceIdentifier s) ∧ ¬ Uri3986 s.codes
  | .subjectDirectoryAttributesCritical => p.CriticalOid oidSubjectDirectoryAttributes
  | .nameConstraintsNotCA => p.HasOid oidNameConstraints ∧ ¬ p.isCA
  | .nameConstraintsNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidNameConstraints ∧ e.critical = false
  | .nameConstraintsEmpty => p.HasV (.nameConstraints none none)
  | .subtreeMinimumNonZero => ∃ t, p.Subtree t ∧ t.minimum ≠ 0
  | .subtreeMaximumPresent => ∃ t, p.Subtree t ∧ t.maximum.isSome
  | .subtreeIPAddressForm =>
    ∃ t b, p.Subtree t ∧ t.base = .iPAddress b ∧
      ¬ ((b.length = 8 ∨ b.length = 32) ∧ PrefixMask (b.drop (b.length / 2)))
  | .subtreeUriForm =>
    ∃ t s, p.Subtree t ∧ t.base = .uniformResourceIdentifier s ∧
      ¬ (DnsSubdomain s.codes ∨ ∃ r, s.codes = 46 :: r ∧ DnsSubdomain r)
  -- A mail constraint is a mailbox, a host or a domain (4.2.1.10). RFC
  -- 9549 2.2 removes the particular mailbox and RFC 9598 6 says such a
  -- constraint "SHOULD NOT be used"; neither is a MUST, so it stays
  -- issuable here. An RFC 9598 application compares only its domain
  -- (`MailWithin9598`); an RFC 5280 one, the whole mailbox (`Rfc822Within`).
  | .subtreeDnsOrMailForm =>
    (∃ t s, p.Subtree t ∧ t.base = .dNSName s ∧ ¬ DnsSubdomain s.codes) ∨
    (∃ t s, p.Subtree t ∧ t.base = .rfc822Name s ∧
      ¬ (Mailbox s.codes ∨ DnsSubdomain s.codes ∨
        ∃ r, s.codes = 46 :: r ∧ DnsSubdomain r))
  | .policyConstraintsEmpty => p.HasV (.policyConstraints none none)
  | .policyConstraintsNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidPolicyConstraints ∧ e.critical = false
  | .distributionPointOnlyReasons =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = none ∧ d.cRLIssuer = none
  | .crlIssuerNotDirectoryName =>
    ∃ ds d gs g, p.DistPoints ds ∧ d ∈ ds ∧ d.cRLIssuer = some gs ∧ g ∈ gs ∧
      ¬ ∃ n, g = .directoryName n
  | .relativeNameWithSeveralCrlIssuers =>
    ∃ ds d r gs, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.nameRelativeToCRLIssuer r) ∧
      d.cRLIssuer = some gs ∧ 1 < (gs.filter (fun g => match g with | .directoryName _ => true | _ => false)).length
  | .crlLdapUrl =>
    ∃ ds d gs s, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.fullName gs) ∧
      GeneralName.uniformResourceIdentifier s ∈ gs ∧ UsesLdapScheme s.codes ∧
      ¬ ∃ dn sel, LdapUrl s.codes (some dn) (some [sel]) ∧ dn ≠ [] ∧ AttributeDescription sel
  | .accessLdapUrl =>
    ∃ ads a s, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository) ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ UsesLdapScheme s.codes ∧
      ¬ ∃ dn sels, LdapUrl s.codes (some dn) (some sels) ∧ dn ≠ [] ∧ ∀ x ∈ sels, AttributeDescription x
  | .inhibitAnyPolicyNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidInhibitAnyPolicy ∧ e.critical = false
  | .freshestCrlCritical => p.CriticalOid oidFreshestCrl
  | .authorityInfoAccessCritical => p.CriticalOid oidAuthorityInfoAccess
  | .subjectInfoAccessCritical => p.CriticalOid oidSubjectInfoAccess
  | .smtpUtf8MailboxAsciiLocalPart =>
    ∃ g c lp d, p.AltName g ∧ g.smtpUtf8Mailbox? = some c ∧
      c.codes = lp ++ [64] ++ d ∧ 64 ∉ d ∧ ∀ x ∈ lp, x < 128
  | .smtpUtf8MailboxByteOrderMark =>
    ∃ g c, p.AltName g ∧ g.smtpUtf8Mailbox? = some c ∧ c.codes.take 3 = [0xEF, 0xBB, 0xBF]
  | .smtpUtf8MailboxDomainForm =>
    ∃ g c lp d, p.AltName g ∧ g.smtpUtf8Mailbox? = some c ∧
      c.codes = lp ++ [64] ++ d ∧ 64 ∉ d ∧ ∃ x ∈ d, 128 ≤ x ∨ isUpper x
  | .smtpUtf8MailboxConstraint => ∃ t c, p.Subtree t ∧ t.base.smtpUtf8Mailbox? = some c

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   CAs conforming to this profile MUST always encode certificate
   validity dates through the year 2049 as UTCTime; certificate validity
   dates in 2050 or later MUST be encoded as GeneralizedTime.
   Conforming applications MUST be able to process validity dates that
   are encoded in either UTCTime or GeneralizedTime.
-/
/-- MUSTs of sections 4.1 and 4.2 that bind only the CA, where the RFC
requires applications to process certificates that break them. A
conforming CA never issues such a certificate; a parser never rejects one
for it. -/
inductive CaOnlyRule where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     CAs conforming to this profile MUST always encode certificate
     validity dates through the year 2049 as UTCTime; certificate validity
     dates in 2050 or later MUST be encoded as GeneralizedTime.
     Conforming applications MUST be able to process validity dates that
     are encoded in either UTCTime or GeneralizedTime.

  RFC 5280 4.1.2.5.1:
     For the purposes of this profile, UTCTime values MUST be expressed in
     Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
     YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
     systems MUST interpret the year field (YY) as follows:

        Where YY is greater than or equal to 50, the year SHALL be
        interpreted as 19YY; and

        Where YY is less than 50, the year SHALL be interpreted as 20YY.
  -/
  /-- 4.1.2.5: "CAs conforming to this profile MUST always encode
  certificate validity dates through the year 2049 as UTCTime; certificate
  validity dates in 2050 or later MUST be encoded as GeneralizedTime.
  Conforming applications MUST be able to process validity dates that are
  encoded in either UTCTime or GeneralizedTime." UTCTime cannot express
  2050 or later (4.1.2.5.1), so only the first half needs a check. -/
  | validityNotUtcBefore2050
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   CAs conforming to this profile MUST always encode certificate
   validity dates through the year 2049 as UTCTime; certificate validity
   dates in 2050 or later MUST be encoded as GeneralizedTime.
   Conforming applications MUST be able to process validity dates that
   are encoded in either UTCTime or GeneralizedTime.
-/
def Parsed.ViolatesCaOnly (p : Parsed) : CaOnlyRule → Prop
  | .validityNotUtcBefore2050 =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], ∃ d, t = .gen d ∧ d.year ≤ 2049

/- No RFC rule: groups the refusals the RFC allows; each constructor carries its RFC text -/
/-- Forms the RFC lets an application refuse although no MUST forbids them. -/
inductive Choice where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.1:
     Implementations SHOULD be prepared to accept any version certificate.
     At a minimum, conforming implementations MUST recognize version 3
     certificates.

  RFC 5280 4.1.2.1:
     Generation of version 2 certificates is not expected by
     implementations based on this profile.
  -/
  /-- 4.1.2.1: accepting v1 and v2 is a SHOULD; only v3 recognition is
  mandatory. An application may decline these older certificate versions. -/
  | legacyVersion
  /- RFC text (verbatim):
  RFC 5280 4.1:
     Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.1:
     Implementations SHOULD be prepared to accept any version certificate.
     At a minimum, conforming implementations MUST recognize version 3
     certificates.
  -/
  /-- 4.1.2.1: "Implementations SHOULD be prepared to accept any version
  certificate"; only v3 MUST be recognized. A version other than v1, v2, v3. -/
  | unknownVersion
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
     CAs conforming to this profile MUST always encode certificate
     validity dates through the year 2049 as UTCTime; certificate validity
     dates in 2050 or later MUST be encoded as GeneralizedTime.
     Conforming applications MUST be able to process validity dates that
     are encoded in either UTCTime or GeneralizedTime.

  RFC 5280 4.1.2.5.1:
     For the purposes of this profile, UTCTime values MUST be expressed in
     Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
     YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
     systems MUST interpret the year field (YY) as follows:

        Where YY is greater than or equal to 50, the year SHALL be
        interpreted as 19YY; and

        Where YY is less than 50, the year SHALL be interpreted as 20YY.

  RFC 5280 4.1.2.5.2:
     For the purposes of this profile, GeneralizedTime values MUST be
     expressed in Greenwich Mean Time (Zulu) and MUST include seconds
     (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
     is zero.  GeneralizedTime values MUST NOT include fractional seconds.
  -/
  /-- A validity time with second 60 (ISO 8601 leap second). -/
  | leapSecond
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
     Finally, the semantics of subject alternative names that include
     wildcard characters (e.g., as a placeholder for a set of names) are
     not addressed by this specification.  Applications with specific
     requirements MAY use such names, but they must define the semantics.
  -/
  /-- 4.2.1.6: wildcard semantics are left to applications. -/
  | wildcardDnsName
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     To promote interoperability, this profile RECOMMENDS that policy
     information terms consist of only an OID.  Where an OID alone is
     insufficient, this profile strongly recommends that the use of
     qualifiers be limited to those identified in this section.  When
     qualifiers are used with the special policy anyPolicy, they MUST be
     limited to the qualifiers identified in this section.  Only those
     qualifiers returned as a result of path validation are considered.

  RFC 5280 Appendix A.2:
  -- Implementations that recognize additional policy qualifiers MUST
  -- augment the following definition for PolicyQualifierId

  PolicyQualifierId ::= OBJECT IDENTIFIER ( id-qt-cps | id-qt-unotice )
  -/
  /-- 4.2.1.4: an unrecognized additional policy qualifier may be refused;
  Appendix A.2 also allows implementations to recognize additional ones. -/
  | otherPolicyQualifier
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
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.
  -/
  /-- 4.2: extnValue "contains the DER encoding of an ASN.1 value"; an
  unrecognized extension whose octets are not one DER value. -/
  | opaqueNotDer
  /- RFC text (verbatim):
  RFC 5280 4.2.1.10:
     Applications conforming to this profile MUST be able to process name
     constraints that are imposed on the directoryName name form and
     SHOULD be able to process name constraints that are imposed on the
     rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
     forms.  If a name constraints extension that is marked as critical
     imposes constraints on a particular name form, and an instance of
     that name form appears in the subject field or subjectAltName
     extension of a subsequent certificate, then the application MUST
     either process the constraint or reject the certificate.

  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.
  -/
  /-- 4.2.1.10: a critical name constraints extension holding a constraint
  on a name form the application does not process. Section 4.2.1.10 makes
  rejection mandatory only "if ... an instance of that name form appears in
  the subject field or subjectAltName extension of a subsequent
  certificate" (`NameConstraintsMustReject`); the CA certificate itself may
  be refused, as the general rule of section 4.2 would have it. -/
  | unprocessedNameConstraint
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
  /-- 4.2.1.10: a critical name constraints extension with a minimum other
  than zero or a maximum, which the application does not process. Rejection
  is mandatory only "for a name form that appears in a subsequent
  certificate" (`NameConstraintsMustReject`). -/
  | unprocessedSubtreeBounds
  /- RFC text (verbatim):
RFC 5280 4.1.2.4:
   As noted above, distinguished names are composed of attributes.  This
   specification does not restrict the set of attribute types that may
   appear in names.  However, conforming implementations MUST be
   prepared to receive certificates with issuer names containing the set
   of attribute types defined below.  This specification RECOMMENDS
   support for additional attribute types.

RFC 5280 4.1.2.4:
   Standard sets of attributes have been defined in the X.500 series of
   specifications [X.520].  Implementations of this specification MUST
   be prepared to receive the following standard attribute types in
   issuer and subject (Section 4.1.2.6) names:

RFC 5280 4.1.2.4:
      * country,
      * organization,
      * organizational unit,
      * distinguished name qualifier,
      * state or province name,
      * common name (e.g., "Susan Housley"), and
      * serial number.

RFC 5280 4.1.2.4:
   In addition, implementations of this specification SHOULD be prepared
   to receive the following standard attribute types in issuer and
   subject names:

RFC 5280 4.1.2.4:
      * locality,
      * title,
      * surname,
      * given name,
      * initials,
      * pseudonym, and
      * generation qualifier (e.g., "Jr.", "3rd", or "IV").

RFC 5280 4.1.2.4:
   In addition, implementations of this specification MUST be prepared
   to receive the domainComponent attribute, as defined in [RFC4519].
   The Domain Name System (DNS) provides a hierarchical resource
   labeling system.  This attribute provides a convenient mechanism for
   organizations that wish to use DNs that parallel their DNS names.
   This is not a replacement for the dNSName component of the
   alternative name extensions.  Implementations are not required to
   convert such names into DNS names.  The syntax and associated OID for
   this attribute type are provided in the ASN.1 modules in Appendix A.
   Rules for encoding internationalized domain names for use with the
   domainComponent attribute type are specified in Section 7.3.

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
  /-- 4.1.2.4, 4.1.2.6: an issuer or subject attribute of a type outside
  `mustReceiveAttributeTypes`. Receiving the types of the SHOULD list is a
  SHOULD, and support for any other type is RECOMMENDED; neither is a MUST,
  so an application may refuse such a certificate. The recommendation is
  `Recommended.ParserRecommended`. -/
  | unlistedAttributeType
  /- RFC text (verbatim):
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
  /-- 4.1.2.6 (c): an issuer or subject attribute value encoded as
  TeletexString, BMPString or UniversalString. "Certificate users SHOULD be
  prepared to receive certificates with these types", a SHOULD, and
  section 7.1 makes support for them OPTIONAL. The recommendation is
  `Recommended.ParserRecommended`. -/
  | legacyDirectoryString
  deriving DecidableEq, Repr

/- No RFC rule: the condition of each Choice constructor; the RFC text is above each constructor -/
def Parsed.Uses (R : Recognition) (p : Parsed) : Choice → Prop
  | .legacyVersion => p.tbs.version = 0 ∨ p.tbs.version = 1
  | .unknownVersion => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .leapSecond => ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.second = 60
  | .wildcardDnsName => ∃ s, p.AltName (.dNSName s) ∧ DnsWildcard s.codes
  | .otherPolicyQualifier =>
    ∃ pi qs o q, p.Policy pi ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs ∧ R.interpretsOtherQualifier o = false
  | .opaqueNotDer => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue
  | .unprocessedNameConstraint => ∃ g, p.NameAt true .constraint g ∧ ¬ R.ProcessesName .constraint g
  | .unprocessedSubtreeBounds =>
    R.processesSubtreeBounds = false ∧
    ∃ pe ex t, p.Has true (.nameConstraints pe ex) ∧
      ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts)) ∧
      (t.minimum ≠ 0 ∨ t.maximum.isSome)
  | .unlistedAttributeType => ∃ a, p.ATVs a ∧ a.type ∉ mustReceiveAttributeTypes
  | .legacyDirectoryString =>
    ∃ (a : ATV) (s : Str), p.ATVs a ∧ a.value = s.der ∧
      (s.kind = .teletex ∨ s.kind = .bmp ∨ s.kind = .universal)

/- RFC text (verbatim):
RFC 5280 4.2:
   The extensions defined for X.509 v3 certificates provide methods for
   associating additional attributes with users or public keys and for
   managing relationships between CAs.  The X.509 v3 certificate format
   also allows communities to define private extensions to carry
   information unique to those communities.  Each extension in a
   certificate is designated as either critical or non-critical.  A
   certificate-using system MUST reject the certificate if it encounters
   a critical extension it does not recognize or a critical extension
   that contains information that it cannot process.  A non-critical
   extension MAY be ignored if it is not recognized, but MUST be
   processed if it is recognized.  The following sections present
   recommended extensions used within Internet certificates and standard
   locations for information.  Communities may elect to use additional
   extensions; however, caution ought to be exercised in adopting any
   critical extensions in certificates that might prevent use in a
   general context.
-/
/-- Section 4.2: "A certificate-using system MUST reject the certificate if
it encounters a critical extension it does not recognize or a critical
extension that contains information that it cannot process." -/
inductive MandatoryReject where
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.
  -/
  /-- A critical extension that is not recognized. -/
  | unrecognizedCritical (oid : Oid)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.4:
     Applications with specific policy requirements are expected to have a
     list of those policies that they will accept and to compare the
     policy OIDs in the certificate to that list.  If this extension is
     critical, the path validation software MUST be able to interpret this
     extension (including the optional qualifier), or MUST reject the
     certificate.

  RFC 5280 4.2.1.4:
     The CPS Pointer qualifier contains a pointer to a Certification
     Practice Statement (CPS) published by the CA.  The pointer is in the
     form of a URI.  Processing requirements for this qualifier are a
     local matter.  No action is mandated by this specification regardless
     of the criticality value asserted for the extension.

  RFC 5280 4.2.1.4:
     User notice is intended for display to a relying party when a
     certificate is used.  Only user notices returned as a result of path
     validation are intended for display to the user.  If a notice is
     duplicated, only one copy need be displayed.  To prevent such
     duplication, this qualifier SHOULD only be present in end entity
     certificates and CA certificates issued to other organizations.
  -/
  /-- A critical certificate policies extension carrying a User Notice or
  other qualifier the implementation does not interpret: "If this extension
  is critical, the path validation software MUST be able to interpret this
  extension (including the optional qualifier), or MUST reject the
  certificate" (4.2.1.4). A CPS Pointer qualifier never makes rejection
  mandatory: "Processing requirements for this qualifier are a local
  matter. No action is mandated by this specification regardless of the
  criticality value asserted for the extension." -/
  | uninterpretableCriticalPolicyQualifier
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.1.10:
     Applications conforming to this profile MUST be able to process name
     constraints that are imposed on the directoryName name form and
     SHOULD be able to process name constraints that are imposed on the
     rfc822Name, uniformResourceIdentifier, dNSName, and iPAddress name
     forms.  If a name constraints extension that is marked as critical
     imposes constraints on a particular name form, and an instance of
     that name form appears in the subject field or subjectAltName
     extension of a subsequent certificate, then the application MUST
     either process the constraint or reject the certificate.
  -/
  /-- A critical extension holding, at `site`, a general name the
  implementation cannot process (4.2): an alternative name, a distribution
  point fullName or cRLIssuer name (4.2.1.13, 4.2.1.15), an
  authorityCertIssuer name (4.2.1.1), or an access location (4.2.2.1,
  4.2.2.2). A name constraint base is not among them: section 4.2.1.10
  ties that rejection to a subsequent certificate that holds a name of the
  form (`Choice.unprocessedNameConstraint`, `NameConstraintsMustReject`). -/
  | unprocessableCriticalName (site : NameSite)
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.1.13:
     If the DistributionPointName contains the single value
     nameRelativeToCRLIssuer, the value provides a distinguished name
     fragment.  The fragment is appended to the X.500 distinguished name
     of the CRL issuer to obtain the distribution point name.  If the
     cRLIssuer field in the DistributionPoint is present, then the name
     fragment is appended to the distinguished name that it contains;
     otherwise, the name fragment is appended to the certificate issuer
     distinguished name.  Conforming CAs SHOULD NOT use
     nameRelativeToCRLIssuer to specify distribution point names.  The
     DistributionPointName MUST NOT use the nameRelativeToCRLIssuer
     alternative when cRLIssuer contains more than one distinguished name.
  -/
  /-- A critical cRLDistributionPoints or freshestCRL holding a
  nameRelativeToCRLIssuer the implementation cannot process (4.2). -/
  | unprocessableCriticalRelativeName
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.2.1:
     Each entry in the sequence AuthorityInfoAccessSyntax describes the
     format and location of additional information provided by the issuer
     of the certificate in which this extension appears.  The type and
     format of the information are specified by the accessMethod field;
     the accessLocation field specifies the location of the information.
     The retrieval mechanism may be implied by the accessMethod or
     specified by accessLocation.
  -/
  /-- A critical authorityInfoAccess or subjectInfoAccess holding an access
  method the implementation cannot process (4.2). -/
  | unprocessableCriticalAccessMethod
  /- RFC text (verbatim):
  RFC 5280 4.2:
     The extensions defined for X.509 v3 certificates provide methods for
     associating additional attributes with users or public keys and for
     managing relationships between CAs.  The X.509 v3 certificate format
     also allows communities to define private extensions to carry
     information unique to those communities.  Each extension in a
     certificate is designated as either critical or non-critical.  A
     certificate-using system MUST reject the certificate if it encounters
     a critical extension it does not recognize or a critical extension
     that contains information that it cannot process.  A non-critical
     extension MAY be ignored if it is not recognized, but MUST be
     processed if it is recognized.  The following sections present
     recommended extensions used within Internet certificates and standard
     locations for information.  Communities may elect to use additional
     extensions; however, caution ought to be exercised in adopting any
     critical extensions in certificates that might prevent use in a
     general context.

  RFC 5280 4.2.1.8:
     The subject directory attributes extension is used to convey
     identification attributes (e.g., nationality) of the subject.  The
     extension is defined as a sequence of one or more attributes.
     Conforming CAs MUST mark this extension as non-critical.
  -/
  /-- A critical subjectDirectoryAttributes holding an attribute type the
  implementation cannot process (4.2). -/
  | unprocessableCriticalDirectoryAttribute
  /- RFC text (verbatim):
  RFC 5280 4.2.1.11:
     Conforming applications MUST be able to process the
     requireExplicitPolicy field and SHOULD be able to process the
     inhibitPolicyMapping field.  Applications that support the
     inhibitPolicyMapping field MUST also implement support for the
     policyMappings extension.  If the policyConstraints extension is
     marked as critical and the inhibitPolicyMapping field is present,
     applications that do not implement support for the
     inhibitPolicyMapping field MUST reject the certificate.
  -/
  /-- "If the policyConstraints extension is marked as critical and the
  inhibitPolicyMapping field is present, applications that do not implement
  support for the inhibitPolicyMapping field MUST reject the certificate"
  (4.2.1.11). -/
  | unsupportedInhibitPolicyMapping
  deriving Repr

/- No RFC rule: the condition of each MandatoryReject constructor; the RFC text is above each constructor -/
def Parsed.Must (R : Recognition) (p : Parsed) : MandatoryReject → Prop
  | .unrecognizedCritical o => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ e.extnID = o ∧ e.critical = true
  | .uninterpretableCriticalPolicyQualifier =>
    ∃ ps pi qs q, p.Has true (.certificatePolicies ps) ∧ pi ∈ ps ∧ pi.policyQualifiers = some qs ∧ q ∈ qs ∧
      match q with
      -- 4.2.1.4: for the CPS Pointer "No action is mandated by this
      -- specification regardless of the criticality value".
      | .cps _ => False
      | .userNotice _ _ => R.interpretsUserNotice = false
      | .other o _ => R.interpretsOtherQualifier o = false
  | .unprocessableCriticalName site =>
    site ≠ .constraint ∧ ∃ g, p.NameAt true site g ∧ ¬ R.ProcessesName site g
  | .unprocessableCriticalRelativeName =>
    R.processesRelativeCrlName = false ∧
    ∃ ds d r, (p.Has true (.cRLDistributionPoints ds) ∨ p.Has true (.freshestCRL ds)) ∧ d ∈ ds ∧
      d.distributionPoint = some (.nameRelativeToCRLIssuer r)
  | .unprocessableCriticalAccessMethod =>
    ∃ ads a, (p.Has true (.authorityInfoAccess ads) ∨ p.Has true (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      R.processesAccessMethod a.accessMethod = false
  | .unprocessableCriticalDirectoryAttribute =>
    ∃ as a, p.Has true (.subjectDirectoryAttributes as) ∧ a ∈ as ∧
      R.processesDirectoryAttribute a.type = false
  | .unsupportedInhibitPolicyMapping =>
    R.supportsInhibitPolicyMapping = false ∧ ∃ r n, p.Has true (.policyConstraints r (some n))

/- RFC text (verbatim):
RFC 5280 4.1.2.5.1:
   For the purposes of this profile, UTCTime values MUST be expressed in
   Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
   YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
   systems MUST interpret the year field (YY) as follows:

      Where YY is greater than or equal to 50, the year SHALL be
      interpreted as 19YY; and

      Where YY is less than 50, the year SHALL be interpreted as 20YY.

RFC 5280 4.1.2.5.2:
   For the purposes of this profile, GeneralizedTime values MUST be
   expressed in Greenwich Mean Time (Zulu) and MUST include seconds
   (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
   is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
/-- The fields of a time in order of significance, the fractional digits
padded with zeros to `n` digits. Both time types are in Greenwich Mean
Time ("Z", 4.1.2.5.1, 4.1.2.5.2), and the decoded year of a UTCTime is
already the year 4.1.2.5.1 assigns to YY (19YY for YY of 50 or more, 20YY
below 50; `utcContent`, `UtcOk`). -/
def DateTime.key (d : DateTime) (n : Nat) : List Nat :=
  [d.year, d.month, d.day, d.hour, d.minute, d.second] ++ d.frac ++ List.replicate (n - d.frac.length) 0

/- No RFC rule: orders two instants; the definitions that compare times carry the RFC text -/
/-- `a` is the same instant as `b` or earlier. -/
def DateTime.Le (a b : DateTime) : Prop :=
  let n := max a.frac.length b.frac.length
  lexLe (a.key n) (b.key n)


end

end X509Spec

end
