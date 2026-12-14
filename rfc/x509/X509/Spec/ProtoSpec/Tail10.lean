import X509.Spec.ProtoSpec.Tail9

section

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 4.2.1.13:
   When the distributionPoint field is present, it contains either a
   SEQUENCE of general names or a single value, nameRelativeToCRLIssuer.
   If the DistributionPointName contains multiple values, each name
   describes a different mechanism to obtain the same CRL.  For example,
   the same CRL could be available for retrieval through both LDAP and
   HTTP.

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
/-- The distribution point name of `d` in certificate `p` (4.2.1.13): a
fullName is its general names; "If the DistributionPointName contains the
single value nameRelativeToCRLIssuer, the value provides a distinguished
name fragment. The fragment is appended to the X.500 distinguished name of
the CRL issuer to obtain the distribution point name. If the cRLIssuer
field in the DistributionPoint is present, then the name fragment is
appended to the distinguished name that it contains; otherwise, the name
fragment is appended to the certificate issuer distinguished name." The
fragment becomes the last (least significant) RDN. A cRLIssuer without
exactly one distinguished name gives a relative name no meaning (it breaks
`CertRule.crlIssuerNotDirectoryName` or
`CertRule.relativeNameWithSeveralCrlIssuers`). -/
def Parsed.DistributionPointNames (p : Parsed) (d : DistributionPoint) (names : List GeneralName) : Prop :=
  match d.distributionPoint with
  | none => names = []
  | some (.fullName gs) => names = gs
  | some (.nameRelativeToCRLIssuer r) =>
    (d.cRLIssuer = none ∧ names = [.directoryName (p.tbs.issuer ++ [r])]) ∨
    (∃ gs n, d.cRLIssuer = some gs ∧ GeneralName.directoryName n ∈ gs ∧
      (∀ m, GeneralName.directoryName m ∈ gs → m = n) ∧ names = [.directoryName (n ++ [r])])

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

RFC 5280 4.2.1.13:
   If the DistributionPoint omits the reasons field, the CRL MUST
   include revocation information for all reasons.  This profile
   RECOMMENDS against segmenting CRLs by reason code.  When a conforming
   CA includes a cRLDistributionPoints extension in a certificate, it
   MUST include at least one DistributionPoint that points to a CRL that
   covers the certificate for all reasons.

RFC 5280 4.2.1.15:
   The same syntax is used for this extension and the
   cRLDistributionPoints extension, and is described in Section
   4.2.1.13.  The same conventions apply to both extensions.
-/
/-- Distribution point `d` of certificate `p` means `m` (4.2.1.13): its
names as above; "If the DistributionPoint omits the reasons field, the CRL
MUST include revocation information for all reasons", otherwise the
asserted reasons; the CRL issuer is cRLIssuer when present, and otherwise
the certificate issuer ("If the certificate issuer is not the CRL issuer,
then the cRLIssuer field MUST be present and contain the Name of the CRL
issuer"). -/
def Parsed.DistributionPointMeans (p : Parsed) (d : DistributionPoint) (m : CrlSource) : Prop :=
  p.DistributionPointNames d m.names ∧
  (∀ i, m.reasons i ↔
    1 ≤ i ∧ i ≤ 8 ∧ (d.reasons = none ∨ ∃ r, d.reasons = some r ∧ r.getD i false = true)) ∧
  m.crlIssuer = d.cRLIssuer.getD [.directoryName p.tbs.issuer]

/-! ### The validity period (4.1.2.5) -/

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   The validity period for a certificate is the period of time from
   notBefore through notAfter, inclusive.
-/
/-- "The validity period for a certificate is the period of time from
notBefore through notAfter, inclusive" (4.1.2.5): the certificate is
within its validity period at time `t` (Greenwich Mean Time). -/
def Parsed.InValidityPeriod (p : Parsed) (t : DateTime) : Prop :=
  DateTime.Le p.tbs.validity.notBefore.dateTime t ∧ DateTime.Le t p.tbs.validity.notAfter.dateTime

/- RFC text (verbatim):
RFC 5280 4.1.2.5:
   To indicate that a certificate has no well-defined expiration date,
   the notAfter SHOULD be assigned the GeneralizedTime value of
   99991231235959Z.
-/
/-- "To indicate that a certificate has no well-defined expiration date,
the notAfter SHOULD be assigned the GeneralizedTime value of
99991231235959Z" (4.1.2.5). -/
def Parsed.NoWellDefinedExpiration (p : Parsed) : Prop :=
  p.tbs.validity.notAfter = .gen ⟨9999, 12, 31, 23, 59, 59, []⟩

/-! ## Part 6. Parser and encoder contracts -/

/- No RFC rule: names the reason a parser gives; `Justified` says when each is allowed -/
inductive Rejection where
  /- RFC text (verbatim):
  RFC 5280 4.1:
     The X.509 v3 certificate basic syntax is as follows.  For signature
     calculation, the data that is to be signed is encoded using the ASN.1
     distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
     tag, length, value encoding system for each element.
  -/
  /-- Not the DER encoding of a Certificate. -/
  | notDer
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
  /-- A recognized extension whose value is not the DER encoding of its type. -/
  | malformedExtension (oid : Oid)
  /- No RFC rule: a mandatory rejection; its rule carries its RFC text -/
  | mandatory (m : MandatoryReject)
  /- No RFC rule: a broken certificate rule; its rule carries its RFC text -/
  | rule (r : CertRule)
  /- No RFC rule: a refusal the RFC allows; its constructor carries its RFC text -/
  | choice (c : Choice)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
   The X.509 v3 certificate basic syntax is as follows.  For signature
   calculation, the data that is to be signed is encoded using the ASN.1
   distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
   tag, length, value encoding system for each element.
-/
/-- The input is the encoding of the certificate `c`. -/
def Denotes (input : Bytes) (c : Certificate) : Prop := c.Syntax ∧ c.der.encode = input

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   Conforming applications that support HTTP or FTP for accessing
   certificates MUST be able to accept individual DER encoded
   certificates and SHOULD be able to accept "certs-only" CMS messages.

RFC 5280 4.2.2.2:
   Conforming applications that support HTTP or FTP for accessing
   certificates MUST be able to accept individual DER encoded
   certificates and SHOULD be able to accept "certs-only" CMS messages.
-/
/-- 4.2.2.1 and 4.2.2.2: applications supporting HTTP or FTP certificate
retrieval must accept individual DER certificates as a transfer format.
This decodes the transferred certificate; trust and profile acceptance
remain separate (`ParserSpec` and path validation). CMS support is a
SHOULD, so this contract does not require it. -/
def CertificateRetrievalSpec (supports : AccessTransport → Prop)
    (read : AccessTransport → Bytes → Option Certificate) : Prop :=
  ∀ transport, (transport = .http ∨ transport = .ftp) → supports transport →
    ∀ c, c.Syntax → read transport c.der.encode = some c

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
/-- When a rejection is allowed. -/
def Justified (R : Recognition) (input : Bytes) : Rejection → Prop
  | .notDer => ¬ ∃ c, Denotes input c
  | .malformedExtension o =>
    ∃ c, Denotes input c ∧ o ∈ R.oids ∧
      ∃ e ∈ c.tbsCertificate.extensions.getD [], e.extnID = o ∧ ¬ ∃ v, ExtDecodes o e.extnValue v
  | .mandatory m => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Must R m
  | .rule r =>
    ∃ p : Parsed, (p.Valid R ∨ p.Valid Recognition.full) ∧ p.encode = input ∧ p.Violates r
  | .choice ch => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Uses R ch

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

RFC 5280 4.1.2.1:
   Implementations SHOULD be prepared to accept any version certificate.
   At a minimum, conforming implementations MUST recognize version 3
   certificates.

RFC 5280 4.1.2.2:
   Given the uniqueness requirements above, serial numbers can be
   expected to contain long integers.  Certificate users MUST be able to
   handle serialNumber values up to 20 octets.  Conforming CAs MUST NOT
   use serialNumber values longer than 20 octets.

RFC 5280 4.1.2.5:
   CAs conforming to this profile MUST always encode certificate
   validity dates through the year 2049 as UTCTime; certificate validity
   dates in 2050 or later MUST be encoded as GeneralizedTime.
   Conforming applications MUST be able to process validity dates that
   are encoded in either UTCTime or GeneralizedTime.
-/
/-- A certificate parser for recognition set `R`:

* every accepted input is the DER encoding of the returned value, which is
  valid and triggers no mandatory rejection;
* every rejection is justified;
* every certificate that is valid, triggers no mandatory rejection, breaks
  no `CertRule` under either the local or full decoding and uses no refusable form is accepted with exactly its
  value. A `CaOnlyRule` is not among the conditions: a certificate that
  breaks only a CA-only rule must be accepted. -/
def ParserSpec (R : Recognition) (parse : Bytes → Except Rejection Parsed) : Prop :=
  (∀ input p, parse input = .ok p → p.Valid R ∧ p.encode = input ∧ ∀ m, ¬ p.Must R m) ∧
  (∀ input r, parse input = .error r → Justified R input r) ∧
  (∀ p, p.Valid R → (∀ m, ¬ p.Must R m) →
    (∀ q : Parsed, (q.Valid R ∨ q.Valid Recognition.full) → q.encode = p.encode → ∀ r, ¬ q.Violates r) →
    (∀ ch, ¬ p.Uses R ch) →
    parse p.encode = .ok p)

/- No RFC rule: the conjunction of the rule sets above; each rule carries its RFC text -/
/-- A certificate a conforming CA may issue: every section 4.2 extension
decodes to its type (`Recognition.full`, so the CA's obligations never
depend on what a relying party recognizes), it breaks no MUST of sections
4.1 and 4.2 checkable from the certificate (`CertRule` and the CA-only
`CaOnlyRule`), and none that needs the issuer's own facts (`IssuanceRule`,
which includes every extnValue being a DER value). The choices (wildcards,
leap seconds, other qualifiers) remain open to the issuer except where a
rule closes them. -/
def Conforming (ctx : IssuanceContext) (p : Parsed) : Prop :=
  p.Valid Recognition.full ∧ (∀ r, ¬ p.Violates r) ∧ (∀ r, ¬ p.ViolatesCaOnly r) ∧
    (∀ r, ¬ p.ViolatesIssuance ctx r)

/- RFC text (verbatim):
RFC 5280 4.1:
   The X.509 v3 certificate basic syntax is as follows.  For signature
   calculation, the data that is to be signed is encoded using the ASN.1
   distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
   tag, length, value encoding system for each element.
-/
/-- A certificate issuer's encoder, given the facts only the issuer knows:
it produces exactly the DER encoding of every conforming certificate and
nothing for any other (one that breaks an encoder-side MUST or MUST NOT of
sections 4.1 and 4.2: a serial number that is not positive or is longer
than 20 octets, a duplicate extension, a wrong criticality, an empty name
constraints or policy constraints, keyCertSign without cA, a
GeneralizedTime before 2050, a unique identifier, a malformed alternative
name, an extnValue that is not DER, and the rest of `CertRule`,
`CaOnlyRule` and `IssuanceRule`). -/
def EncoderSpec (encode : IssuanceContext → Parsed → Option Bytes) : Prop :=
  ∀ ctx p, (encode ctx p = some p.encode ↔ Conforming ctx p) ∧ (∀ b, encode ctx p = some b → b = p.encode)

end


/-! ### Mail name constraints across rfc822Name and SmtpUTF8Mailbox (RFC 9598 6)

For an application that follows RFC 9598, an rfc822Name constraint for
the host "example.com" admits both an rfc822Name and an SmtpUTF8Mailbox at
that host, and admits neither form at "other.example". As a permitted
subtree it rejects a certificate whose only such name is outside it; as an
excluded subtree it rejects one whose name is inside it. -/

namespace MailExamples

/- No RFC rule: a test value for the examples below -/
/-- "example.com", "user", "other.example" and the UTF-8 octets of
"δοκιμή". -/
def hostCodes : List Nat := [101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109]
/- No RFC rule: a test value for the examples below -/
def userCodes : List Nat := [117, 115, 101, 114]
/- No RFC rule: a test value for the examples below -/
def otherCodes : List Nat := [111, 116, 104, 101, 114, 46, 101, 120, 97, 109, 112, 108, 101]
/- No RFC rule: a test value for the examples below -/
def greekCodes : List Nat := [206, 180, 206, 191, 206, 186, 206, 185, 206, 188, 206, 174]

/- No RFC rule: a test value for the examples below -/
def bytesOf (l : List Nat) : Bytes := l.map UInt8.ofNat

/- No RFC rule: a test value for the examples below -/
def host : Bytes := bytesOf hostCodes
/- No RFC rule: a test value for the examples below -/
def asciiInside : Bytes := bytesOf (userCodes ++ [64] ++ hostCodes)
/- No RFC rule: a test value for the examples below -/
def utf8Inside : Bytes := bytesOf (greekCodes ++ [64] ++ hostCodes)
/- No RFC rule: a test value for the examples below -/
def asciiOutside : Bytes := bytesOf (userCodes ++ [64] ++ otherCodes)
/- No RFC rule: a test value for the examples below -/
def utf8Outside : Bytes := bytesOf (greekCodes ++ [64] ++ otherCodes)

/- No RFC rule: a test value for the examples below -/
def smtp (b : Bytes) : GeneralName :=
  .otherName oidSmtpUTF8Mailbox (.prim (Tag.univ Asn1Spec.StringKind.utf8.tagNumber) b)
/- No RFC rule: a test value for the examples below -/
def subtree : GeneralSubtree := ⟨.rfc822Name host, 0, none⟩

end MailExamples


end X509Spec

end
