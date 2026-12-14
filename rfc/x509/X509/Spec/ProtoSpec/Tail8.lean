import X509.Spec.ProtoSpec.Tail7

section

namespace X509Spec

open Classical

noncomputable section

/- No RFC rule: the condition of each IssuanceRule constructor; the RFC text is above each constructor -/
def Parsed.ViolatesIssuance (ctx : IssuanceContext) (p : Parsed) : IssuanceRule → Prop
  | .caExtensionSupport =>
    (∃ oid ∈ [oidAuthorityKeyIdentifier, oidSubjectKeyIdentifier, oidBasicConstraints,
      oidKeyUsage, oidCertificatePolicies], ¬ ctx.supportsExtension oid) ∨
    (p.tbs.subject = [] ∧ ¬ ctx.supportsExtension oidSubjectAltName)
  | .contextFactsInconsistent =>
    ctx.current.parsed.encode ≠ p.encode ∨ ¬ ctx.certificates ctx.current ∨
    (ctx.selfSigned = true ∧ ¬ ctx.SelfSigned p) ∨
    (ctx.selfSigned = false ∧ ctx.SelfSigned p) ∨
    (∃ ds d crl, p.DistPoints ds ∧ d ∈ ds ∧ ctx.distributionCrl d = some crl ∧
      ((ctx.crlIssuedByCertIssuer d ∧ crl.issuer ≠ ctx.current.issuer) ∨
       (¬ ctx.crlIssuedByCertIssuer d ∧ crl.issuer = ctx.current.issuer) ∨
       (ctx.crlIssuerIsDirectoryEntry d ∧
         ¬ ∃ gs n, d.cRLIssuer = some gs ∧ GeneralName.directoryName n ∈ gs ∧ ctx.directoryCrls n crl)))
  | .serialNumberReused =>
    ∃ c, ctx.certificates c ∧ c.issuer = ctx.current.issuer ∧
      c.parsed.tbs.serialNumber = p.tbs.serialNumber ∧ c.parsed.encode ≠ p.encode
  | .subjectNameReused =>
    ∃ c n m, ctx.certificates c ∧ c.issuer = ctx.current.issuer ∧
      c.subject ≠ ctx.current.subject ∧ p.SubjectDirectoryName n ∧
      c.parsed.SubjectDirectoryName m ∧ DnMatch ctx.matching n m
  | .subjectIssuerNameMismatch =>
    (∃ c, ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
      (p.isCA ∨ c.parsed.encode ≠ p.encode) ∧
      p.tbs.subject.der.encode ≠ c.parsed.tbs.issuer.der.encode) ∨
    (∃ c, ctx.crls c ∧ c.issuer = ctx.current.subject ∧
      p.tbs.subject.der.encode ≠ c.issuerName.der.encode)
  | .subjectKeyIdentifierMismatch =>
    (p.isCA ∧ ∃ ski c aki i s, p.HasV (.subjectKeyIdentifier ski) ∧
      ctx.certificates c ∧ c.issuer = ctx.current.subject ∧
      c.signingKey.der.encode = p.tbs.subjectPublicKeyInfo.der.encode ∧
      c.parsed.HasV (.authorityKeyIdentifier (some aki) i s) ∧ ski ≠ aki) ∨
    (∃ ski c aki i s, ctx.certificates c ∧ c.subject = ctx.current.issuer ∧ c.parsed.isCA ∧
      c.parsed.tbs.subjectPublicKeyInfo.der.encode = ctx.current.signingKey.der.encode ∧
      c.parsed.HasV (.subjectKeyIdentifier ski) ∧ p.HasV (.authorityKeyIdentifier (some aki) i s) ∧ ski ≠ aki)
  | .directoryNameConstraintEncoding =>
    ∃ t base c name, p.Subtree t ∧ t.base = .directoryName base ∧
      ctx.Follows ctx.current c ∧ c.parsed.SubjectDirectoryName name ∧
      base.length ≤ name.length ∧ DnMatch ctx.matching (name.take base.length) base ∧
      (DName.der (name.take base.length)).encode ≠ base.der.encode
  | .subjectAlternativeNameUnverified =>
    ∃ gs g, p.HasV (.subjectAltName gs) ∧ g ∈ gs ∧
      ¬ ∃ v, ctx.verifiedNames v ∧ v.verifier = ctx.current.issuer ∧
        v.subject = ctx.current.subject ∧ v.name.der.encode = g.der.encode
  | .dnsNameRepresentsMailbox =>
    ∃ gs s v, p.HasV (.subjectAltName gs) ∧ GeneralName.dNSName s ∈ gs ∧
      ctx.verifiedNames v ∧ v.subject = ctx.current.subject ∧
      v.name.der.encode = (GeneralName.dNSName s).der.encode ∧ v.identity = .mailbox
  | .mailboxIdentityWrongForm =>
    ∃ gs g v, p.HasV (.subjectAltName gs) ∧ g ∈ gs ∧
      ctx.verifiedNames v ∧ v.subject = ctx.current.subject ∧
      v.name.der.encode = g.der.encode ∧ v.identity = .mailbox ∧ g.form ≠ .rfc822Name ∧
      g.smtpUtf8Mailbox? = none
  | .keyPurposeUnallocated =>
    ∃ ps o, p.HasV (.extKeyUsage ps) ∧ o ∈ ps ∧
      ¬ ∃ allocation, ctx.purposeAllocations allocation ∧ allocation.purpose = o
  | .statusMaintenanceEndedWithValidPath =>
    ∃ cutoff t path, ctx.statusMaintenanceEnds = some cutoff ∧
      DateTime.Le cutoff p.tbs.validity.notAfter.dateTime ∧
      ¬ DateTime.Le p.tbs.validity.notAfter.dateTime cutoff ∧
      DateTime.Le cutoff t ∧ ¬ DateTime.Le t cutoff ∧
      ctx.validPaths t path ∧ path.getLast? = some p.cert
  | .distributionCrlMismatch =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧
      ¬ ∃ crl, ctx.distributionCrl d = some crl ∧ ctx.crls crl ∧ crl.covers p.cert ∧
        (d.cRLIssuer = none → crl.issuer = ctx.current.issuer ∧
          crl.issuerName.der.encode = p.tbs.issuer.der.encode) ∧
        (∀ gs, d.cRLIssuer = some gs →
          ∀ g ∈ gs, ∃ n, g = .directoryName n ∧ n.der.encode = crl.issuerName.der.encode) ∧
        (∀ i, 1 ≤ i → i ≤ 8 →
          (d.reasons = none ∨ ∃ r, d.reasons = some r ∧ r.getD i false = true) → crl.reasons i)
  | .distributionCrlForAllReasons =>
    ∃ ds, p.DistPoints ds ∧ ¬ ∃ d ∈ ds, ∃ crl,
      ctx.distributionCrl d = some crl ∧ crl.covers p.cert ∧
      ∀ i, 1 ≤ i → i ≤ 8 → crl.reasons i
  | .distributionCrlResource =>
    ∃ ds d crl, p.DistPoints ds ∧ d ∈ ds ∧ ctx.distributionCrl d = some crl ∧
      ((∃ gs s, d.distributionPoint = some (.fullName gs) ∧
          GeneralName.uniformResourceIdentifier s ∈ gs ∧
          ¬ ∃ resource, ctx.retrieves (.uniformResourceIdentifier s) = some resource ∧
            resource.ContainsCrl crl ∧ (HttpOrFtpUri s →
              ∃ actual, resource = .derCrl actual ∧ actual.encoding = crl.encoding)) ∨
       (∃ gs n, d.distributionPoint = some (.fullName gs) ∧
          GeneralName.directoryName n ∈ gs ∧ ¬ ctx.directoryCrls n crl) ∨
       (∃ r, d.distributionPoint = some (.nameRelativeToCRLIssuer r) ∧
          ¬ ctx.directoryCrls (crl.issuerName ++ [r]) crl))
  | .accessCertificateResource =>
    ∃ ads a, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository) ∧
      (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp ∨
        ∃ s, a.accessLocation = .uniformResourceIdentifier s ∧ HttpOrFtpUri s) ∧
      ¬ ∃ resource, ctx.retrieves a.accessLocation = some resource ∧ resource.CertificateFormat
  | .authorityKeyIdentifierMissing =>
    ¬ ctx.SelfSigned p ∧ ¬ ∃ k i s, p.HasV (.authorityKeyIdentifier (some k) i s)
  | .directoryStringEncoding =>
    ∃ (a : ATV) (s : Str), (directoryStringBound a.type).isSome ∧ a.value = s.der ∧
      s.kind ≠ .printable ∧ s.kind ≠ .utf8 ∧
      (((∃ r ∈ p.tbs.issuer, a ∈ r) ∧ ¬ ctx.LegacyAttribute true a) ∨
       ((∃ n r, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r) ∧ ¬ ctx.LegacyAttribute true a))
  | .signerWithoutKeyUsage =>
    (ctx.CertSigner p ∨ ctx.CrlSigner p) ∧ ¬ p.keyUsagePresent
  | .signerKeyUsageBit =>
    (ctx.CertSigner p ∧ ¬ p.keyUsageBit bitKeyCertSign) ∨
    (ctx.CrlSigner p ∧ ¬ p.keyUsageBit bitCrlSign)
  | .certSignerWithoutBasicConstraints =>
    ctx.CertSigner p ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .versionUndefined => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .extensionValueNotDer => ∃ e ∈ p.extensions, ¬ ∃ d : Node, d.IsDer held ∧ d.encode = e.extnValue
  | .crlIssuerField =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧
      ((ctx.crlIssuedByCertIssuer d ∧ (d.cRLIssuer.isSome ∨ d.distributionPoint.isNone)) ∨
       (¬ ctx.crlIssuedByCertIssuer d ∧ d.cRLIssuer.isNone))
  | .crlIssuerWithoutDistributionPoint =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ d.cRLIssuer.isSome ∧ ¬ ctx.crlIssuerIsDirectoryEntry d ∧
      d.distributionPoint.isNone
  | .emailAddressNotInAltName =>
    ∃ r ∈ p.tbs.subject, ∃ a ∈ r, ∃ c, a.type = oidEmailAddress ∧ a.value = Str.der ⟨.ia5, c⟩ ∧
      ¬ ∃ gs email, p.HasV (.subjectAltName gs) ∧ GeneralName.rfc822Name email ∈ gs ∧ CiEq c.codes email.codes
  | .accessLocationForm =>
    ∃ ads a, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (((a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository ∨
          a.accessMethod = oidAdTimeStamping) ∧
        (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp) ∧ ¬ a.accessLocation.isUri) ∨
       (a.accessMethod = oidAdTimeStamping ∧ ctx.accessVia a = .email ∧ ¬ a.accessLocation.isRfc822))
  | .ldapCrlTarget =>
    ∃ ds d gs s dn sel, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.fullName gs) ∧
      GeneralName.uniformResourceIdentifier s ∈ gs ∧ LdapUrl s.codes (some dn) (some [sel]) ∧
      ¬ ctx.ldapCrlLocation d dn sel
  | .ldapCertTarget =>
    ∃ ads a s dn sels, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository) ∧
      a.accessLocation = .uniformResourceIdentifier s ∧ LdapUrl s.codes (some dn) (some sels) ∧
      ¬ ctx.ldapCertLocation a dn sels
  | .identityNotInAltName =>
    ∃ g, ctx.boundIdentities g ∧
      (g.form = .rfc822Name ∨ g.form = .dNSName ∨ g.form = .iPAddress ∨
        g.form = .uniformResourceIdentifier) ∧
      ¬ p.SubjectAltName g

/-! ### Usage restrictions on the certified key (4.2.1.3, 4.2.1.9, 4.2.1.12) -/

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.

RFC 5280 4.2.1.12:
   The following key usage purposes are defined:

   anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }

   id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

   id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
   -- TLS WWW server authentication
   -- Key usage bits that may be consistent: digitalSignature,
   -- keyEncipherment or keyAgreement

   id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
   -- TLS WWW client authentication
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or keyAgreement

   id-kp-codeSigning             OBJECT IDENTIFIER ::= { id-kp 3 }
   -- Signing of downloadable executable code
   -- Key usage bits that may be consistent: digitalSignature

   id-kp-emailProtection         OBJECT IDENTIFIER ::= { id-kp 4 }
   -- Email protection
   -- Key usage bits that may be consistent: digitalSignature,
   -- nonRepudiation, and/or (keyEncipherment or keyAgreement)

   id-kp-timeStamping            OBJECT IDENTIFIER ::= { id-kp 8 }
   -- Binding the hash of an object to a time
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or nonRepudiation

   id-kp-OCSPSigning            OBJECT IDENTIFIER ::= { id-kp 9 }
   -- Signing OCSP responses
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or nonRepudiation
-/
/-- Which key purposes the application judges consistent with a key usage
value. Section 4.2.1.12 requires use only "for a purpose consistent with
both extensions" and leaves consistency to the application (its per-purpose
key usage bits are ASN.1 comments: "may be consistent"). -/
structure PurposeConsistency where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.12:
     If a certificate contains both a key usage extension and an extended
     key usage extension, then both extensions MUST be processed
     independently and the certificate MUST only be used for a purpose
     consistent with both extensions.  If there is no purpose consistent
     with both extensions, then the certificate MUST NOT be used for any
     purpose.
  -/
  consistentWithKeyUsage : Oid → List Bool → Prop

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If the extension is present, then the certificate MUST only be used
   for one of the purposes indicated.  If multiple purposes are
   indicated the application need not recognize all purposes indicated,
   as long as the intended purpose is present.  Certificate using
   applications MAY require that the extended key usage extension be
   present and that a particular purpose be indicated in order for the
   certificate to be acceptable to that application.

RFC 5280 4.2.1.12:
   If a CA includes extended key usages to satisfy such applications,
   but does not wish to restrict usages of the key, the CA can include
   the special KeyPurposeId anyExtendedKeyUsage in addition to the
   particular key purposes required by the applications.  Conforming CAs
   SHOULD NOT mark this extension as critical if the anyExtendedKeyUsage
   KeyPurposeId is present.  Applications that require the presence of a
   particular purpose MAY reject certificates that include the
   anyExtendedKeyUsage OID but not the particular OID expected for the
   application.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.12: the purpose is consistent with the extended key usage
extension (listed, or covered by anyExtendedKeyUsage) and, under the
application's relation, with the key usage extension. Each extension is
"processed independently". -/
def ConsistentWithBoth (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  purpose.valid ∧
  (∀ ps, p.HasV (.extKeyUsage ps) → purpose ∈ ps ∨ oidAnyExtendedKeyUsage ∈ ps) ∧
  (∀ bs, p.HasV (.keyUsage bs) → C.consistentWithKeyUsage purpose bs)

/- No RFC rule: an extension lookup -/
def Parsed.extKeyUsagePresent (p : Parsed) : Prop := ∃ ps, p.HasV (.extKeyUsage ps)

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.12: "If a certificate contains both a key usage extension and an
extended key usage extension ... If there is no purpose consistent with
both extensions, then the certificate MUST NOT be used for any purpose." -/
def MustNotBeUsed (C : PurposeConsistency) (p : Parsed) : Prop :=
  p.keyUsagePresent ∧ p.extKeyUsagePresent ∧ ∀ purpose, ¬ ConsistentWithBoth C p purpose

/- RFC text (verbatim):
RFC 5280 4.2.1.9:
   The cA boolean indicates whether the certified public key may be used
   to verify certificate signatures.  If the cA boolean is not asserted,
   then the keyCertSign bit in the key usage extension MUST NOT be
   asserted.  If the basic constraints extension is not present in a
   version 3 certificate, or the extension is present but the cA boolean
   is not asserted, then the certified public key MUST NOT be used to
   verify certificate signatures.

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

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- The certified key may verify certificate signatures only if: in a v3
certificate basic constraints is present with cA TRUE, and in a certificate
of any version a basic constraints extension that is present asserts cA
("If the basic constraints extension is not present in a version 3
certificate, or the extension is present but the cA boolean is not
asserted, then the certified public key MUST NOT be used to verify
certificate signatures", 4.2.1.9); when key usage is present, keyCertSign is
set (4.2.1.3); the certificate is not one that "MUST NOT be used for any
purpose" (4.2.1.12). -/
def MayVerifyCertSignatures (C : PurposeConsistency) (p : Parsed) : Prop :=
  (p.tbs.version = 2 → p.isCA) ∧ (¬ ∃ pl, p.HasV (.basicConstraints false pl)) ∧
  (p.keyUsagePresent → p.keyUsageBit bitKeyCertSign) ∧ ¬ MustNotBeUsed C p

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

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- When key usage is present the key verifies CRL signatures only with
cRLSign set (4.2.1.3); never when the certificate "MUST NOT be used for any
purpose" (4.2.1.12). -/
def MayVerifyCrlSignatures (C : PurposeConsistency) (p : Parsed) : Prop :=
  (p.keyUsagePresent → p.keyUsageBit bitCrlSign) ∧ ¬ MustNotBeUsed C p

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If the extension is present, then the certificate MUST only be used
   for one of the purposes indicated.  If multiple purposes are
   indicated the application need not recognize all purposes indicated,
   as long as the intended purpose is present.  Certificate using
   applications MAY require that the extended key usage extension be
   present and that a particular purpose be indicated in order for the
   certificate to be acceptable to that application.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.12: with extended key usage present the certificate MUST only be
used for an indicated purpose: a purpose that is neither listed nor covered
by anyExtendedKeyUsage must be refused. With key usage also present, "the
certificate MUST only be used for a purpose consistent with both
extensions". -/
def PurposeMustBeRefused (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  (∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps ∧ oidAnyExtendedKeyUsage ∉ ps) ∨
  (p.keyUsagePresent ∧ p.extKeyUsagePresent ∧ ¬ ConsistentWithBoth C p purpose)

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   If the extension is present, then the certificate MUST only be used
   for one of the purposes indicated.  If multiple purposes are
   indicated the application need not recognize all purposes indicated,
   as long as the intended purpose is present.  Certificate using
   applications MAY require that the extended key usage extension be
   present and that a particular purpose be indicated in order for the
   certificate to be acceptable to that application.

RFC 5280 4.2.1.12:
   If a CA includes extended key usages to satisfy such applications,
   but does not wish to restrict usages of the key, the CA can include
   the special KeyPurposeId anyExtendedKeyUsage in addition to the
   particular key purposes required by the applications.  Conforming CAs
   SHOULD NOT mark this extension as critical if the anyExtendedKeyUsage
   KeyPurposeId is present.  Applications that require the presence of a
   particular purpose MAY reject certificates that include the
   anyExtendedKeyUsage OID but not the particular OID expected for the
   application.
-/
/-- 4.2.1.12: "Certificate using applications MAY require that the extended
key usage extension be present and that a particular purpose be indicated
in order for the certificate to be acceptable to that application", and
"Applications that require the presence of a particular purpose MAY reject
certificates that include the anyExtendedKeyUsage OID but not the
particular OID expected for the application". Such an application may
refuse a certificate without the extension, or whose extension does not
list the purpose itself. -/
def PurposeMayBeRefused (C : PurposeConsistency) (p : Parsed) (purpose : Oid) : Prop :=
  PurposeMustBeRefused C p purpose ∨ ¬ p.extKeyUsagePresent ∨
  ∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

      KeyUsage ::= BIT STRING {
           digitalSignature        (0),
           nonRepudiation          (1), -- recent editions of X.509 have
                                -- renamed this bit to contentCommitment
           keyEncipherment         (2),
           dataEncipherment        (3),
           keyAgreement            (4),
           keyCertSign             (5),
           cRLSign                 (6),
           encipherOnly            (7),
           decipherOnly            (8) }
-/
/-- Operations distinguished by the key usage bits (4.2.1.3). The two
agreement directions make encipherOnly and decipherOnly restrictions
observable independently of an application's EKU purpose vocabulary. -/
inductive KeyOperation where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The digitalSignature bit is asserted when the subject public key
        is used for verifying digital signatures, other than signatures on
        certificates (bit 5) and CRLs (bit 6), such as those used in an
        entity authentication service, a data origin authentication
        service, and/or an integrity service.
  -/
  | digitalSignature
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The nonRepudiation bit is asserted when the subject public key is
        used to verify digital signatures, other than signatures on
        certificates (bit 5) and CRLs (bit 6), used to provide a non-
        repudiation service that protects against the signing entity
        falsely denying some action.  In the case of later conflict, a
        reliable third party may determine the authenticity of the signed
        data.  (Note that recent editions of X.509 have renamed the
        nonRepudiation bit to contentCommitment.)
  -/
  | nonRepudiation
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyEncipherment bit is asserted when the subject public key is
        used for enciphering private or secret keys, i.e., for key
        transport.  For example, this bit shall be set when an RSA public
        key is to be used for encrypting a symmetric content-decryption
        key or an asymmetric private key.
  -/
  | keyEncipherment
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The dataEncipherment bit is asserted when the subject public key
        is used for directly enciphering raw user data without the use of
        an intermediate symmetric cipher.  Note that the use of this bit
        is extremely uncommon; almost all applications use key transport
        or key agreement to establish a symmetric key.
  -/
  | dataEncipherment
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyAgreement bit is asserted when the subject public key is
        used for key agreement.  For example, when a Diffie-Hellman key is
        to be used for key management, then this bit is set.

  RFC 5280 4.2.1.3:
        The meaning of the encipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the encipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for enciphering data while performing key agreement.

  RFC 5280 4.2.1.3:
        The meaning of the decipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the decipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for deciphering data while performing key agreement.
  -/
  | agreementEncipher
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyAgreement bit is asserted when the subject public key is
        used for key agreement.  For example, when a Diffie-Hellman key is
        to be used for key management, then this bit is set.

  RFC 5280 4.2.1.3:
        The meaning of the encipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the encipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for enciphering data while performing key agreement.

  RFC 5280 4.2.1.3:
        The meaning of the decipherOnly bit is undefined in the absence of
        the keyAgreement bit.  When the decipherOnly bit is asserted and
        the keyAgreement bit is also set, the subject public key may be
        used only for deciphering data while performing key agreement.
  -/
  | agreementDecipher
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The keyCertSign bit is asserted when the subject public key is
        used for verifying signatures on public key certificates.  If the
        keyCertSign bit is asserted, then the cA bit in the basic
        constraints extension (Section 4.2.1.9) MUST also be asserted.
  -/
  | certificateSignature
  /- RFC text (verbatim):
  RFC 5280 4.2.1.3:
        The cRLSign bit is asserted when the subject public key is used
        for verifying signatures on certificate revocation lists (e.g.,
        CRLs, delta CRLs, or ARLs).
  -/
  | crlSignature
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

      KeyUsage ::= BIT STRING {
           digitalSignature        (0),
           nonRepudiation          (1), -- recent editions of X.509 have
                                -- renamed this bit to contentCommitment
           keyEncipherment         (2),
           dataEncipherment        (3),
           keyAgreement            (4),
           keyCertSign             (5),
           cRLSign                 (6),
           encipherOnly            (7),
           decipherOnly            (8) }

RFC 5280 4.2.1.3:
      The meaning of the encipherOnly bit is undefined in the absence of
      the keyAgreement bit.  When the encipherOnly bit is asserted and
      the keyAgreement bit is also set, the subject public key may be
      used only for enciphering data while performing key agreement.

RFC 5280 4.2.1.3:
      The meaning of the decipherOnly bit is undefined in the absence of
      the keyAgreement bit.  When the decipherOnly bit is asserted and
      the keyAgreement bit is also set, the subject public key may be
      used only for deciphering data while performing key agreement.

RFC 5280 4.2.1.3:
   This profile does not restrict the combinations of bits that may be
   set in an instantiation of the keyUsage extension.  However,
   appropriate values for keyUsage extensions for particular algorithms
   are specified in [RFC3279], [RFC4055], and [RFC4491].  When the
   keyUsage extension appears in a certificate, at least one of the bits
   MUST be set to 1.
-/
/-- 4.2.1.3: each operation uses its designated bit. When keyAgreement is
asserted, encipherOnly excludes deciphering and decipherOnly excludes
enciphering. Their meaning without keyAgreement is undefined, so neither
bit grants key agreement use by itself. Absence of keyUsage imposes no
restriction from that extension. This is a usage predicate, not an extra
restriction on which bit combinations may be issued. -/
def KeyUsageAllows (p : Parsed) (op : KeyOperation) : Prop :=
  ∀ bs, p.HasV (.keyUsage bs) →
    match op with
    | .digitalSignature => bs.getD 0 false = true
    | .nonRepudiation => bs.getD 1 false = true
    | .keyEncipherment => bs.getD 2 false = true
    | .dataEncipherment => bs.getD 3 false = true
    | .agreementEncipher => bs.getD 4 false = true ∧ bs.getD 8 false = false
    | .agreementDecipher => bs.getD 4 false = true ∧ bs.getD 7 false = false
    | .certificateSignature => bs.getD 5 false = true
    | .crlSignature => bs.getD 6 false = true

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

RFC 5280 4.2.1.9:
   The cA boolean indicates whether the certified public key may be used
   to verify certificate signatures.  If the cA boolean is not asserted,
   then the keyCertSign bit in the key usage extension MUST NOT be
   asserted.  If the basic constraints extension is not present in a
   version 3 certificate, or the extension is present but the cA boolean
   is not asserted, then the certified public key MUST NOT be used to
   verify certificate signatures.

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
/-- 4.2.1.3, 4.2.1.9, 4.2.1.12: permission for a particular operation
and application purpose requires both independent restrictions, including
basic constraints when verifying certificate signatures. -/
def KeyUseAllowed (C : PurposeConsistency) (p : Parsed) (op : KeyOperation) (purpose : Oid) : Prop :=
  purpose.valid ∧ KeyUsageAllows p op ∧ ConsistentWithBoth C p purpose ∧
    (op = .certificateSignature → MayVerifyCertSignatures C p) ∧
    (op = .crlSignature → MayVerifyCrlSignatures C p)

/-! ### What a name constraint permits and excludes (4.2.1.10)

Section 4.2.1.10 defines, for one constraint and one name, whether the name
lies in the constraint's subtree, and which names of a certificate the
constraints apply to. Name comparison follows section 7, to which 4.2.1.10
refers ("Additional rules for encoding and processing name constraints are
specified in Section 7"). -/

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   DNS name restrictions are expressed as host.example.com.  Any DNS
   name that can be constructed by simply adding zero or more labels to
   the left-hand side of the name satisfies the name constraint.  For
   example, www.host.example.com would satisfy the constraint but
   host1.example.com would not.
-/
/-- A non-empty run of non-empty labels joined by dots: what "adding one or
more labels to the left-hand side" of a name adds, before the joining dot. -/
def Labels (pre : List Nat) : Prop :=
  ∃ ls : List (List Nat), ls ≠ [] ∧ (∀ l ∈ ls, l ≠ [] ∧ 46 ∉ l) ∧ pre = [46].intercalate ls

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   DNS name restrictions are expressed as host.example.com.  Any DNS
   name that can be constructed by simply adding zero or more labels to
   the left-hand side of the name satisfies the name constraint.  For
   example, www.host.example.com would satisfy the constraint but
   host1.example.com would not.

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
/-- dNSName constraint `c` is satisfied by name `n`: "Any DNS name that can
be constructed by simply adding zero or more labels to the left-hand side of
the name satisfies the name constraint" (4.2.1.10), comparing "a
case-insensitive exact match on a label-by-label basis" (7.2). -/
def DnsWithin (n c : List Nat) : Prop :=
  CiEq n c ∨ ∃ pre, Labels pre ∧ n.map foldCase = pre ++ [46] ++ c.map foldCase

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   For URIs, the constraint applies to the host part of the name.  The
   constraint MUST be specified as a fully qualified domain name and MAY
   specify a host or a domain.  Examples would be "host.example.com" and
   ".example.com".  When the constraint begins with a period, it MAY be
   expanded with one or more labels.  That is, the constraint
   ".example.com" is satisfied by both host.example.com and
   my.host.example.com.  However, the constraint ".example.com" is not
   satisfied by "example.com".  When the constraint does not begin with
   a period, it specifies a host.  If a constraint is applied to the
   uniformResourceIdentifier name form and a subsequent certificate
   includes a subjectAltName extension with a uniformResourceIdentifier
   that does not include an authority component with a host name
   specified as a fully qualified domain name (e.g., if the URI either
   does not include an authority component or includes an authority
   component in which the host name is specified as an IP address), then
   the application MUST reject the certificate.

RFC 9549 2.2:
   NEW

   |  A name constraint for Internet mail addresses MAY specify all
   |  addresses at a particular host or all mailboxes in a domain.  To
   |  indicate all Internet mail addresses on a particular host, the
   |  constraint is specified as the host name.  For example, the
   |  constraint "example.com" is satisfied by any mail address at the
   |  host "example.com".  To specify any address within a domain, the
   |  constraint is specified with a leading period (as with URIs).  For
   |  example, ".example.com" indicates all the Internet mail addresses
   |  in the domain "example.com" but not Internet mail addresses on the
   |  host "example.com".

RFC 9549 2.5:
   |  7.5.1.  Local-Part Contains Only ASCII Characters
   |
   |  Two email addresses are considered to match if:
   |
   |  1)  The local-part of each name is an exact match, AND
   |
   |  2)  The host-part of each name matches using a case-insensitive
   |      ASCII comparison.
-/
/-- A host constraint for URIs and the host forms of rfc822Name constraints
(4.2.1.10): with a leading period it is a domain, satisfied by a host made
by adding one or more labels on the left ("the constraint \".example.com\"
is satisfied by both host.example.com and my.host.example.com. However, the
constraint \".example.com\" is not satisfied by \"example.com\""); without
one it is a single host. Hosts compare case-insensitively (7.4 step 2,
7.5). -/
def HostWithin (h c : List Nat) : Prop :=
  (∃ r, c = 46 :: r ∧ ∃ pre, Labels pre ∧ h.map foldCase = pre ++ [46] ++ r.map foldCase) ∨
  (c.head? ≠ some 46 ∧ CiEq h c)

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   A name constraint for Internet mail addresses MAY specify a
   particular mailbox, all addresses at a particular host, or all
   mailboxes in a domain.  To indicate a particular mailbox, the
   constraint is the complete mail address.  For example,
   "root@example.com" indicates the root mailbox on the host
   "example.com".  To indicate all Internet mail addresses on a
   particular host, the constraint is specified as the host name.  For
   example, the constraint "example.com" is satisfied by any mail
   address at the host "example.com".  To specify any address within a
   domain, the constraint is specified with a leading period (as with
   URIs).  For example, ".example.com" indicates all the Internet mail
   addresses in the domain "example.com", but not Internet mail
   addresses on the host "example.com".

RFC 9549 2.2:
   NEW

   |  A name constraint for Internet mail addresses MAY specify all
   |  addresses at a particular host or all mailboxes in a domain.  To
   |  indicate all Internet mail addresses on a particular host, the
   |  constraint is specified as the host name.  For example, the
   |  constraint "example.com" is satisfied by any mail address at the
   |  host "example.com".  To specify any address within a domain, the
   |  constraint is specified with a leading period (as with URIs).  For
   |  example, ".example.com" indicates all the Internet mail addresses
   |  in the domain "example.com" but not Internet mail addresses on the
   |  host "example.com".

RFC 9549 2.5:
   |  7.5.1.  Local-Part Contains Only ASCII Characters
   |
   |  Two email addresses are considered to match if:
   |
   |  1)  The local-part of each name is an exact match, AND
   |
   |  2)  The host-part of each name matches using a case-insensitive
   |      ASCII comparison.
-/
/-- rfc822Name constraint `c` is satisfied by mailbox `n` (4.2.1.10): a
constraint holding "@" is "the complete mail address" of one mailbox, which
matches when "the local-part of each name is an exact match, AND the
host-part of each name matches using a case-insensitive ASCII comparison"
(7.5); a constraint without "@" is a host ("all Internet mail addresses on a
particular host") or, with a leading period, a domain ("all the Internet
mail addresses in the domain \"example.com\", but not Internet mail
addresses on the host \"example.com\""). -/
def Rfc822Within (n c : List Nat) : Prop :=
  ∃ lp d, n = lp ++ [64] ++ d ∧ LocalPart lp ∧ MailDomain d ∧
    ((∃ clp cd, c = clp ++ [64] ++ cd ∧ LocalPart clp ∧ MailDomain cd ∧ lp = clp ∧ CiEq d cd) ∨
     (64 ∉ c ∧ HostWithin d c))

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   For URIs, the constraint applies to the host part of the name.  The
   constraint MUST be specified as a fully qualified domain name and MAY
   specify a host or a domain.  Examples would be "host.example.com" and
   ".example.com".  When the constraint begins with a period, it MAY be
   expanded with one or more labels.  That is, the constraint
   ".example.com" is satisfied by both host.example.com and
   my.host.example.com.  However, the constraint ".example.com" is not
   satisfied by "example.com".  When the constraint does not begin with
   a period, it specifies a host.  If a constraint is applied to the
   uniformResourceIdentifier name form and a subsequent certificate
   includes a subjectAltName extension with a uniformResourceIdentifier
   that does not include an authority component with a host name
   specified as a fully qualified domain name (e.g., if the URI either
   does not include an authority component or includes an authority
   component in which the host name is specified as an IP address), then
   the application MUST reject the certificate.
-/
/-- URI `s` has an authority component whose host `h` is a fully qualified
domain name (4.2.1.10: not absent, not an IP address). -/
def UriFqdnHost (s h : List Nat) : Prop :=
  ∃ sch a p q f, s = sch ++ [58, 47, 47] ++ a ++ p ++ q ++ f ∧ Scheme sch ∧
    Authority (fun x => x = h) a ∧ PathAbempty p ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f') ∧
    DnsSubdomain h ∧ ¬ IPv4address h

/- RFC text (verbatim):
RFC 5280 4.2.1.10:
   The syntax of iPAddress MUST be as described in Section 4.2.1.6 with
   the following additions specifically for name constraints.  For IPv4
   addresses, the iPAddress field of GeneralName MUST contain eight (8)
   octets, encoded in the style of RFC 4632 (CIDR) to represent an
   address range [RFC4632].  For IPv6 addresses, the iPAddress field
   MUST contain 32 octets similarly encoded.  For example, a name
   constraint for "class C" subnet 192.0.2.0 is represented as the
   octets C0 00 02 00 FF FF FF 00, representing the CIDR notation
   192.0.2.0/24 (mask 255.255.255.0).

RFC 4632 3.1:
   In the simplest sense, the change from Class A/B/C network numbers to
   classless prefixes is to make explicit which bits in a 32-bit IPv4
   address are interpreted as the network number (or prefix) associated
   with a site and which are the used to number individual end systems
   within the site.  In CIDR notation, a prefix is shown as a 4-octet
   quantity, just like a traditional IPv4 address or network number,
   followed by the "/" (slash) character, followed by a decimal value
   between 0 and 32 that describes the number of significant bits.

RFC 4632 3.1:
   For example, the legacy "Class B" network 172.16.0.0, with an implied
   network mask of 255.255.0.0, is defined as the prefix 172.16.0.0/16,
   the "/16" indicating that the mask to extract the network portion of
   the prefix is a 32-bit value where the most significant 16 bits are
   ones and the least significant 16 bits are zeros.  Similarly, the
   legacy "Class C" network number 192.168.99.0 is defined as the prefix
   192.168.99.0/24; the most significant 24 bits are ones and the least
   significant 8 bits are zeros.
-/
/-- iPAddress constraint `c` (an address, then a CIDR mask of the same
length, RFC 4632) is satisfied by address `n` of the same family: the two
agree on every bit the mask sets (4.2.1.10). -/
def IpWithin (n c : Bytes) : Prop :=
  (n.length = 4 ∨ n.length = 16) ∧ c.length = 2 * n.length ∧
  ∀ i, i < n.length →
    n.getD i 0 &&& c.getD (n.length + i) 0 = c.getD i 0 &&& c.getD (n.length + i) 0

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
/-- 7.1: "A distinguished name DN1 is within the subtree defined by the
distinguished name DN2 if DN1 contains at least as many RDNs as DN2, and DN1
and DN2 are a match when trailing RDNs in DN1 are ignored." -/
def DnWithin (M : NameMatching) (n c : DName) : Prop :=
  c.length ≤ n.length ∧ DnMatch M (n.take c.length) c


end

end X509Spec

end
