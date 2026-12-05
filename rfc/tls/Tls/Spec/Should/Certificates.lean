import Tls.Spec.CertFacts
import Tls.Spec.ExtensionBodiesNameStatus
import Tls.Spec.Should.Inputs

section
namespace Tls

/-! ## Certificates -/

/- RFC text (verbatim):
RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.

RFC 5280 6.1:
      (a)  for all x in {1, ..., n-1}, the subject of certificate x is
           the issuer of certificate x+1;

RFC 5280 6.1.3:
         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.
-/
/-- §4.4.2: certificate `issuer` directly certifies certificate `subject`:
the subject's issuer name matches the issuer's subject name, and the
subject's signature verifies with the issuer's public key. -/
def CertificateCertifies (M : X509Spec.NameMatching)
    (verify : X509Spec.AlgorithmIdentifier → X509Spec.SubjectPublicKeyInfo → Bytes → List Bool → Prop)
    (issuer subject : Bytes) : Prop :=
  ∃ ci cs : X509Spec.Certificate, X509Spec.Denotes issuer ci ∧ X509Spec.Denotes subject cs ∧
    X509Spec.DnMatch M cs.tbsCertificate.issuer ci.tbsCertificate.subject ∧
    verify cs.signatureAlgorithm ci.tbsCertificate.subjectPublicKeyInfo
      cs.tbsCertificate.der.encode cs.signatureValue

/- RFC text (verbatim):
RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
/-- §4.4.2: in an X.509 chain each following certificate directly
certifies the one before it. -/
def ChainOrderShould (M : X509Spec.NameMatching)
    (verify : X509Spec.AlgorithmIdentifier → X509Spec.SubjectPublicKeyInfo → Bytes → List Bool → Prop)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 →
    ∀ (i : Nat) e e', c.certificateList[i]? = some e → c.certificateList[i + 1]? = some e' →
      CertificateCertifies M verify e'.certData e.certData

/- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.
-/
/-- §4.4.2: an extension applying to the entire chain is in the first
CertificateEntry only. -/
def ChainExtensionsFirstShould (appliesToChain : UInt16 → Prop) (c : Certificate) : Prop :=
  ∀ e ∈ c.certificateList.drop 1, ∀ x ∈ e.extensions, ¬ appliesToChain x.etype

/- RFC text (verbatim):
RFC 8446 4.2.3:
   Legacy algorithms:  Indicates algorithms which are being deprecated
      because they use algorithms with known weaknesses, specifically
      SHA-1 which is used in this context with either (1) RSA using
      RSASSA-PKCS1-v1_5 or (2) ECDSA.  These values refer solely to
      signatures which appear in certificates (see Section 4.4.2.2) and
      are not defined for use in signed TLS handshake messages, although
      they MAY appear in "signature_algorithms" and
      "signature_algorithms_cert" for backward compatibility with
      TLS 1.2.  Endpoints SHOULD NOT negotiate these algorithms but are
      permitted to do so solely for backward compatibility.  Clients
      offering these values MUST list them as the lowest priority
      (listed after all other algorithms in SignatureSchemeList).
      TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless
      no valid certificate chain can be produced without it (see
      Section 4.4.2.2).

RFC 8446 4.4.2.2:
   If the server cannot produce a certificate chain that is signed only
   via the indicated supported algorithms, then it SHOULD continue the
   handshake by sending the client a certificate chain of its choice
   that may include algorithms that are not known to be supported by the
   client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
   algorithm in general, but MAY do so if the client's advertisement
   permits it, and MUST NOT do so otherwise.

RFC 8446 4.4.2.4:
   Any endpoint receiving any certificate which it would need to
   validate using any signature algorithm using an MD5 hash MUST abort
   the handshake with a "bad_certificate" alert.  SHA-1 is deprecated,
   and it is RECOMMENDED that any endpoint receiving any certificate
   which it would need to validate using any signature algorithm using a
   SHA-1 hash abort the handshake with a "bad_certificate" alert.  For
   clarity, this means that endpoints can accept these algorithms for
   certificates that are self-signed or are trust anchors.
-/
/-- §4.2.3 "Endpoints SHOULD NOT negotiate these algorithms" and §4.4.2.2
"This fallback chain SHOULD NOT use the deprecated SHA-1 hash algorithm":
no certificate validated as part of the chain is signed with SHA-1
(certificates that begin a path are not validated, §4.4.2.2). -/
def NoSha1Should (facts : CertFacts) (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData → ¬ facts.usesSha1 e.certData

/- RFC text (verbatim):
RFC 8446 4.2.4:
   The "certificate_authorities" extension is used to indicate the
   certificate authorities (CAs) which an endpoint supports and which
   SHOULD be used by the receiving endpoint to guide certificate
   selection.

RFC 8446 4.4.2.3:
   -  If the "certificate_authorities" extension in the
      CertificateRequest message was present, at least one of the
      certificates in the certificate chain SHOULD be issued by one of
      the listed CAs.
-/
/-- §4.2.4, §4.4.2.3: an X.509 certificate issued by one of the listed
certificate authorities (the DER `DistinguishedName` values). -/
def IssuedByListed (M : X509Spec.NameMatching) (cas : List Bytes) (cert : Bytes) : Prop :=
  ∃ (x : X509Spec.Certificate) (dn : X509Spec.DName), X509Spec.Denotes cert x ∧
    dn.der.encode ∈ cas ∧ X509Spec.DnMatch M x.tbsCertificate.issuer dn

/- RFC text (verbatim):
RFC 8446 4.2.4:
   The "certificate_authorities" extension is used to indicate the
   certificate authorities (CAs) which an endpoint supports and which
   SHOULD be used by the receiving endpoint to guide certificate
   selection.
-/
/-- §4.2.4: the ClientHello's "certificate_authorities" guides the server:
when one of its valid chains has a certificate issued by a listed CA, the
chain it sends has one. -/
def CaGuidedServerShould (M : X509Spec.NameMatching) (facts : CertFacts) (ch : ClientHello)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 →
    ∀ cas, ExtIs ch.exts ExtType.certificateAuthorities certificateAuthoritiesG cas →
      (∃ chain ∈ facts.availableChains, facts.validChain chain ∧ chain ≠ [] ∧
        ∃ cert ∈ chain, IssuedByListed M cas cert) →
      ∃ e ∈ c.certificateList, IssuedByListed M cas e.certData

/- RFC text (verbatim):
RFC 8446 4.4.2.3:
   -  If the "certificate_authorities" extension in the
      CertificateRequest message was present, at least one of the
      certificates in the certificate chain SHOULD be issued by one of
      the listed CAs.
-/
/-- §4.4.2.3: a non-empty client chain answering a CertificateRequest with
"certificate_authorities" has a certificate issued by a listed CA. -/
def CaIssuedClientShould (M : X509Spec.NameMatching) (cr : CertificateRequest)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 → c.certificateList ≠ [] →
    ∀ cas, ExtIs cr.extensions ExtType.certificateAuthorities certificateAuthoritiesG cas →
      ∃ e ∈ c.certificateList, IssuedByListed M cas e.certData

/- RFC text (verbatim):
RFC 6066 8:
   Servers that receive a client hello containing the "status_request"
   extension MAY return a suitable certificate status response to the
   client along with their certificate.  If OCSP is requested, they
   SHOULD use the information contained in the extension when selecting
   an OCSP responder and SHOULD include request_extensions in the OCSP
   request.

RFC 6066 8:
   In the OCSPStatusRequest, the "ResponderIDs" provides a list of OCSP
   responders that the client trusts.  A zero-length "responder_id_list"
   sequence has the special meaning that the responders are implicitly
   known to the server, e.g., by prior arrangement.  "Extensions" is a
   DER encoding of OCSP request extensions.
-/
/-- RFC 6066 section 8: the server's OCSP request asks a responder from a
non-empty responder_id_list and carries the client's request_extensions. -/
def OcspFetchShould (fetch : Option (Bytes × List X509Spec.Extension)) (ch : ClientHello) : Prop :=
  ∀ ids requestExtensions responder sent,
    ExtIs ch.exts ExtType.statusRequest statusRequestCH (.ocsp ids requestExtensions) →
    fetch = some (responder, sent) →
    (ids ≠ [] → responder ∈ ids) ∧
    ∀ extensions : List X509Spec.Extension,
      (X509Spec.seqDer (extensions.map X509Spec.Extension.der)).encode = requestExtensions →
      ∀ x ∈ extensions, x ∈ sent

/- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.

RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
/-- The SHOULD rules on a server's Certificate. -/
def ServerCertificateShould (inp : ShouldInputs) (facts : CertFacts) (ch : ClientHello)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  NoSha1Should facts c certificateType ∧
  ChainOrderShould inp.nameMatching inp.verify c certificateType ∧
  ChainExtensionsFirstShould inp.appliesToChain c ∧
  CaGuidedServerShould inp.nameMatching facts ch c certificateType ∧
  OcspFetchShould inp.ocspFetch ch

/- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.

RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
/-- The SHOULD rules on a client's Certificate. -/
def ClientCertificateShould (inp : ShouldInputs) (facts : CertFacts) (cr : CertificateRequest)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  NoSha1Should facts c certificateType ∧
  ChainOrderShould inp.nameMatching inp.verify c certificateType ∧
  ChainExtensionsFirstShould inp.appliesToChain c ∧
  CaIssuedClientShould inp.nameMatching cr c certificateType

/- RFC text (verbatim):
RFC 8446 4.4.2:
   Note: Prior to TLS 1.3, "certificate_list" ordering required each
   certificate to certify the one immediately preceding it; however,
   some implementations allowed some flexibility.  Servers sometimes
   send both a current and deprecated intermediate for transitional
   purposes, and others are simply configured incorrectly, but these
   cases can nonetheless be validated properly.  For maximum
   compatibility, all implementations SHOULD be prepared to handle
   potentially extraneous certificates and arbitrary orderings from any
   TLS version, with the exception of the end-entity certificate which
   MUST be first.
-/
/-- §4.4.2: the receiver's chain validation (`HandshakeEnvironment.chainResult`)
accepts a chain whose end-entity certificate comes first followed by the
other certificates of an acceptable chain in any order, with extraneous
certificates added. -/
def ChainOrderTolerantShould (result : UInt8 → Certificate → ChainResult) : Prop :=
  ∀ certificateType (c c' : Certificate) e rest rest',
    c.certificateList = e :: rest → c'.certificateList = e :: rest' → c'.context = c.context →
    (∀ x ∈ rest, ∃ y ∈ rest', y.certData = x.certData) →
    result certificateType c = .acceptable → result certificateType c' = .acceptable

end Tls
end
