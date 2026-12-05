import Tls.Spec.SignatureParameters
import X509.Spec.OcspResponse

section
namespace Tls

/-! ### §4.2.3 The public key of each signature scheme -/

/- RFC text (verbatim):
RFC 8017 Appendix C:
   pkcs-1    OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 1
   }

   --
   -- When rsaEncryption is used in an AlgorithmIdentifier,
   -- the parameters MUST be present and MUST be NULL.
   --
   rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }

RFC 8017 Appendix A.1:
   The object identifier rsaEncryption identifies RSA public and private
   keys as defined in Appendices A.1.1 and A.1.2.  The parameters field
   has associated with this OID in a value of type AlgorithmIdentifier
   SHALL have a value of type NULL.

      rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }
-/
/-- RFC 8017 Appendix C: rsaEncryption. -/
def oidRsaEncryption : X509Spec.Oid := ⟨[1, 2, 840, 113549, 1, 1, 1]⟩
/- RFC text (verbatim):
RFC 8017 Appendix C:
   pkcs-1    OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 1
   }

   --
   -- When rsaEncryption is used in an AlgorithmIdentifier,
   -- the parameters MUST be present and MUST be NULL.
   --
   rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }

RFC 8017 Appendix A.2.3:
   The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
   encryption scheme.

       id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

   The parameters field associated with this OID in a value of type
   AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

   RSASSA-PSS-params ::= SEQUENCE {
       hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
       maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
       saltLength         [2] INTEGER            DEFAULT 20,
       trailerField       [3] TrailerField       DEFAULT trailerFieldBC
   }
-/
/-- RFC 8017 Appendix C: id-RSASSA-PSS. -/
def oidRsassaPss : X509Spec.Oid := ⟨[1, 2, 840, 113549, 1, 1, 10]⟩
/- RFC text (verbatim):
RFC 5480 2.1.1:
   The "unrestricted" algorithm identifier is:

     id-ecPublicKey OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

   The public key (ECPoint) syntax is described in Section 2.2.

   The parameter for id-ecPublicKey is as follows and MUST always be
   present:

     ECParameters ::= CHOICE {
       namedCurve         OBJECT IDENTIFIER
       -- implicitCurve   NULL
       -- specifiedCurve  SpecifiedECDomain
     }
       -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
       -- Details for SpecifiedECDomain can be found in [X9.62].
       -- Any future additions to this CHOICE should be coordinated
       -- with ANSI X9.
-/
/-- RFC 5480 §2.1.1: id-ecPublicKey. -/
def oidEcPublicKey : X509Spec.Oid := ⟨[1, 2, 840, 10045, 2, 1]⟩
/- RFC text (verbatim):
RFC 8410 3:
   id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
   id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
   id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
   id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- RFC 8410 §3: id-Ed25519. -/
def oidEd25519 : X509Spec.Oid := ⟨[1, 3, 101, 112]⟩
/- RFC text (verbatim):
RFC 8410 3:
   id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
   id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
   id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
   id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- RFC 8410 §3: id-Ed448. -/
def oidEd448 : X509Spec.Oid := ⟨[1, 3, 101, 113]⟩

/- RFC text (verbatim):
RFC 8446 4.2.3:
   ECDSA algorithms:  Indicates a signature algorithm using ECDSA
      [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
      and FIPS 186-4 [DSS], and the corresponding hash algorithm as
      defined in [SHS].  The signature is represented as a DER-encoded
      [X690] ECDSA-Sig-Value structure.

RFC 5480 2.1.1.1:
   The namedCurve field in ECParameters uses object identifiers to name
   well-known curves.  This document publishes curve identifiers for the
   fifteen NIST-recommended curves [FIPS186-3].  Other documents can
   publish other name curve identifiers.  The NIST-named curves are:

RFC 5480 2.1.1.1:
     secp256r1 OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
       prime(1) 7 }

RFC 5480 2.1.1.1:
     secp384r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 34 }

RFC 5480 2.1.1.1:
     secp521r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 35 }
-/
/-- RFC 5480 §2.1.1.1: the namedCurve object identifier of each curve an
ECDSA scheme of §4.2.3 names (secp256r1, secp384r1, secp521r1). -/
def curveOid (group : UInt16) : Option X509Spec.Oid :=
  if group = Group.secp256r1 then some ⟨[1, 2, 840, 10045, 3, 1, 7]⟩
  else if group = Group.secp384r1 then some ⟨[1, 3, 132, 0, 34]⟩
  else if group = Group.secp521r1 then some ⟨[1, 3, 132, 0, 35]⟩
  else none

/- RFC text (verbatim):
RFC 8446 4.2.3:
   TLS 1.3 provides two extensions for indicating which signature
   algorithms may be used in digital signatures.  The
   "signature_algorithms_cert" extension applies to signatures in
   certificates, and the "signature_algorithms" extension, which
   originally appeared in TLS 1.2, applies to signatures in
   CertificateVerify messages.  The keys found in certificates MUST also
   be of appropriate type for the signature algorithms they are used
   with.  This is a particular issue for RSA keys and PSS signatures, as
   described below.  If no "signature_algorithms_cert" extension is
   present, then the "signature_algorithms" extension also applies to
   signatures appearing in certificates.  Clients which desire the
   server to authenticate itself via a certificate MUST send the
   "signature_algorithms" extension.  If a server is authenticating via
   a certificate and the client has not sent a "signature_algorithms"
   extension, then the server MUST abort the handshake with a
   "missing_extension" alert (see Section 9.2).

RFC 8446 4.2.3:
   RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
      RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
      as defined in [SHS].  These values refer solely to signatures
      which appear in certificates (see Section 4.4.2.2) and are not
      defined for use in signed TLS handshake messages, although they
      MAY appear in "signature_algorithms" and
      "signature_algorithms_cert" for backward compatibility with
      TLS 1.2.

RFC 8446 4.2.3:
   ECDSA algorithms:  Indicates a signature algorithm using ECDSA
      [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
      and FIPS 186-4 [DSS], and the corresponding hash algorithm as
      defined in [SHS].  The signature is represented as a DER-encoded
      [X690] ECDSA-Sig-Value structure.

RFC 8446 4.2.3:
   RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
      RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
      used in the mask generation function and the digest being signed
      are both the corresponding hash algorithm as defined in [SHS].
      The length of the Salt MUST be equal to the length of the output
      of the digest algorithm.  If the public key is carried in an X.509
      certificate, it MUST use the rsaEncryption OID [RFC5280].

RFC 8446 4.2.3:
   EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
      defined in [RFC8032] or its successors.  Note that these
      correspond to the "PureEdDSA" algorithms and not the "prehash"
      variants.

RFC 8446 4.2.3:
   RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
      RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
      used in the mask generation function and the digest being signed
      are both the corresponding hash algorithm as defined in [SHS].
      The length of the Salt MUST be equal to the length of the digest
      algorithm.  If the public key is carried in an X.509 certificate,
      it MUST use the RSASSA-PSS OID [RFC5756].  When used in
      certificate signatures, the algorithm parameters MUST be DER
      encoded.  If the corresponding public key's parameters are
      present, then the parameters in the signature MUST be identical to
      those in the public key.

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

RFC 4055 1.2:
   The rsaEncryption object identifier continues to identify the subject
   public key when the RSA private key owner does not wish to limit the
   use of the public key exclusively to either RSASSA-PSS or RSAES-OAEP.
   In this case, the rsaEncryption object identifier MUST be used in the
   algorithm field within the subject public key information, and the
   parameters field MUST contain NULL.

      rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }

   Further discussion of the conventions associated with use of the
   rsaEncryption object identifier can be found in RFC 3279 (see
   [PKALGS], Section 2.3.1).

   When the RSA private key owner wishes to limit the use of the public
   key exclusively to RSASSA-PSS, then the id-RSASSA-PSS object
   identifier MUST be used in the algorithm field within the subject
   public key information, and, if present, the parameters field MUST
   contain RSASSA-PSS-params.  The id-RSASSA-PSS object identifier value
   and the RSASSA-PSS-params syntax are fully described in Section 3.

RFC 8017 Appendix A.1:
   The object identifier rsaEncryption identifies RSA public and private
   keys as defined in Appendices A.1.1 and A.1.2.  The parameters field
   has associated with this OID in a value of type AlgorithmIdentifier
   SHALL have a value of type NULL.

      rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }

RFC 5480 2.1.1:
   The "unrestricted" algorithm identifier is:

     id-ecPublicKey OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

   The public key (ECPoint) syntax is described in Section 2.2.

   The parameter for id-ecPublicKey is as follows and MUST always be
   present:

     ECParameters ::= CHOICE {
       namedCurve         OBJECT IDENTIFIER
       -- implicitCurve   NULL
       -- specifiedCurve  SpecifiedECDomain
     }
       -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
       -- Details for SpecifiedECDomain can be found in [X9.62].
       -- Any future additions to this CHOICE should be coordinated
       -- with ANSI X9.

RFC 5480 2.1.1:
   The fields in ECParameters have the following meanings:

      o namedCurve identifies all the required values for a particular
        set of elliptic curve domain parameters to be represented by an
        object identifier.  This choice MUST be supported.  See Section
        2.1.1.1.

      o implicitCurve allows the elliptic curve domain parameters to be
        inherited.  This choice MUST NOT be used.

      o specifiedCurve, which is of type SpecifiedECDomain type (defined
        in [X9.62]), allows all of the elliptic curve domain parameters
        to be explicitly specified.  This choice MUST NOT be used.  See
        Section 5, "ASN.1 Considerations".

RFC 5480 2.1.1:
   The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
   within a certificate where the elliptic curve domain parameters may
   be located.  If the elliptic curve domain parameters are not present,
   then clients MUST reject the certificate.

RFC 8410 3:
   In this document, we define four new OIDs for identifying the
   different curve/algorithm pairs: the curves being curve25519 and
   curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
   all of the OIDs, the parameters MUST be absent.

RFC 8410 3:
   id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
   id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
   id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
   id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- §4.2.3: the public key a signature scheme is defined for, as a
SubjectPublicKeyInfo carries it.

* RSASSA-PSS RSAE (RFC 8446 §4.2.3): "If the public key is carried in an X.509
  certificate, it MUST use the rsaEncryption OID", whose parameters "MUST be
  present and MUST be NULL" (RFC 8017 Appendix C, RFC 4055 §1.2).
* RSASSA-PSS PSS (RFC 8446 §4.2.3): "If the public key is carried in an
  X.509 certificate, it MUST use the RSASSA-PSS OID".
* RSASSA-PKCS1-v1_5: an RSA key under rsaEncryption with NULL parameters; a
  key under id-RSASSA-PSS is limited to RSASSA-PSS (RFC 4055 §1.2).
* ECDSA (RFC 8446 §4.2.3): "the corresponding curve as defined in ANSI X9.62
  [ECDSA] and FIPS 186-4": an id-ecPublicKey key whose parameters, which "MUST
  always be present", are a namedCurve (RFC 5480 §2.1.1: "implicitCurve and
  specifiedCurve MUST NOT be used in PKIX"), and that namedCurve is the
  scheme's curve. The legacy ecdsa_sha1 names no curve.
* EdDSA: an id-Ed25519 or id-Ed448 key, whose parameters "MUST be absent"
  (RFC 8410 §3).

A scheme with no parameters here is a private or future one, whose key
rules are its own. -/
def SchemeKey (scheme : UInt16) (key : X509Spec.SubjectPublicKeyInfo) : Prop :=
  match signatureParameters scheme with
  | some (.pkcs1 _) => key.algorithm.algorithm = oidRsaEncryption ∧
      key.algorithm.parameters = some (.prim (Asn1Spec.Tag.univ 5) [])
  | some (.pss _ pssKeyOid) =>
      if pssKeyOid then key.algorithm.algorithm = oidRsassaPss
      else key.algorithm.algorithm = oidRsaEncryption ∧
        key.algorithm.parameters = some (.prim (Asn1Spec.Tag.univ 5) [])
  | some (.ecdsa _ curve) => key.algorithm.algorithm = oidEcPublicKey ∧
      (∃ oid, key.algorithm.parameters = some (X509Spec.oidDer oid)) ∧
      ∀ group, curve = some group → ∃ oid, curveOid group = some oid ∧
        key.algorithm.parameters = some (X509Spec.oidDer oid)
  | some .ed25519 => key.algorithm.algorithm = oidEd25519 ∧ key.algorithm.parameters = none
  | some .ed448 => key.algorithm.algorithm = oidEd448 ∧ key.algorithm.parameters = none
  | none => True

/- RFC text (verbatim):
RFC 8446 4.4.2:
      enum {
          X509(0),
          RawPublicKey(2),
          (255)
      } CertificateType;

      struct {
          select (certificate_type) {
              case RawPublicKey:
                /* From RFC 7250 ASN.1_subjectPublicKeyInfo */
                opaque ASN1_subjectPublicKeyInfo<1..2^24-1>;

              case X509:
                opaque cert_data<1..2^24-1>;
          };
          Extension extensions<0..2^16-1>;
      } CertificateEntry;

      struct {
          opaque certificate_request_context<0..2^8-1>;
          CertificateEntry certificate_list<0..2^24-1>;
      } Certificate;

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

RFC 8446 4.4.2:
   If the RawPublicKey certificate type was negotiated, then the
   certificate_list MUST contain no more than one CertificateEntry,
   which contains an ASN1_subjectPublicKeyInfo value as defined in
   [RFC7250], Section 3.

RFC 5280 4.1.2.7:
   This field is used to carry the public key and identify the algorithm
   with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
   algorithm is identified using the AlgorithmIdentifier structure
   specified in Section 4.1.1.2.  The object identifiers for the
   supported algorithms and the methods for encoding the public key
   materials (public key and parameters) are specified in [RFC3279],
   [RFC4055], and [RFC4491].

RFC 7250 3:
   The SubjectPublicKeyInfo structure is defined in Section 4.1 of RFC
   5280 [PKIX] and not only contains the raw keys, such as the public
   exponent and the modulus of an RSA public key, but also an algorithm
   identifier.  The algorithm identifier can also include parameters.
   The SubjectPublicKeyInfo value in the Certificate payload MUST
   contain the DER encoding [X.690] of the SubjectPublicKeyInfo.  The
   structure, as shown in Figure 2, therefore also contains length
   information.  An example is provided in Appendix A.

      SubjectPublicKeyInfo  ::=  SEQUENCE  {
           algorithm               AlgorithmIdentifier,
           subjectPublicKey        BIT STRING  }

      AlgorithmIdentifier   ::=  SEQUENCE  {
           algorithm               OBJECT IDENTIFIER,
           parameters              ANY DEFINED BY algorithm OPTIONAL  }

              Figure 2: SubjectPublicKeyInfo ASN.1 Structure
-/
/-- §4.4.2: the public key a `cert_data` entry carries: the
subjectPublicKeyInfo of an X.509 certificate (RFC 5280 §4.1.2.7), or, for a
raw public key, the entry itself (RFC 7250 §3). -/
def EntryKey (certData : Bytes) (key : X509Spec.SubjectPublicKeyInfo) : Prop :=
  (∃ certificate : X509Spec.Certificate, X509Spec.Denotes certData certificate ∧
    certificate.tbsCertificate.subjectPublicKeyInfo = key) ∨
  (key.algorithm.algorithm.valid ∧ key.der.IsDer Charsets.Iso2022.held ∧ key.der.encode = certData)

end Tls
end
