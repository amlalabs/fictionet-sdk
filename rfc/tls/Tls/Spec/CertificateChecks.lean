import Tls.Spec.AlertErrorCodes
import Tls.Spec.SignatureParameters
import X509.Spec.OcspResponse

section
namespace Tls

/-! ## §4.4.2 Receiving a Certificate -/

/- RFC text (verbatim):
RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.

RFC 8446 4.4.2.2:
   If the client cannot construct an acceptable chain using the provided
   certificates and decides to abort the handshake, then it MUST abort
   the handshake with an appropriate certificate-related alert (by
   default, "unsupported_certificate"; see Section 6.2 for more
   information).

RFC 8446 4.4.2.4:
   If the client does not send any certificates (i.e., it sends an empty
   Certificate message), the server MAY at its discretion either
   continue the handshake without client authentication or abort the
   handshake with a "certificate_required" alert.  Also, if some aspect
   of the certificate chain was unacceptable (e.g., it was not signed by
   a known, trusted CA), the server MAY at its discretion either
   continue the handshake (considering the client unauthenticated) or
   abort the handshake.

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
/-- The result of validating a certificate chain, an input to this spec
(§4.4.2.4: "detailed certificate validation procedures are out of scope for
TLS"). -/
inductive ChainResult where
  /- RFC text (verbatim):
  RFC 8446 4.4.2.4:
     In general, detailed certificate validation procedures are out of
     scope for TLS (see [RFC5280]).  This section provides TLS-specific
     requirements.
  -/
  | acceptable
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     If the client cannot construct an acceptable chain using the provided
     certificates and decides to abort the handshake, then it MUST abort
     the handshake with an appropriate certificate-related alert (by
     default, "unsupported_certificate"; see Section 6.2 for more
     information).

  RFC 8446 4.4.2.4:
     If the client does not send any certificates (i.e., it sends an empty
     Certificate message), the server MAY at its discretion either
     continue the handshake without client authentication or abort the
     handshake with a "certificate_required" alert.  Also, if some aspect
     of the certificate chain was unacceptable (e.g., it was not signed by
     a known, trusted CA), the server MAY at its discretion either
     continue the handshake (considering the client unauthenticated) or
     abort the handshake.
  -/
  /-- The chain is unacceptable. -/
  | unacceptable
  /- RFC text (verbatim):
RFC 8446 Appendix C.2:
   Implementations are responsible for verifying the integrity of
   certificates and should generally support certificate revocation
   messages.  Absent a specific indication from an application profile,
   certificates should always be verified to ensure proper signing by a
   trusted certificate authority (CA).  The selection and addition of
   trust anchors should be done very carefully.  Users should be able to
   view information about the certificate and trust anchor.
   Applications SHOULD also enforce minimum and maximum key sizes.  For
   example, certification paths containing keys or signatures weaker
   than 2048-bit RSA or 224-bit ECDSA are not appropriate for secure
   applications.
  -/
  /-- The chain holds a key or signature outside the application's minimum
  and maximum key sizes (Appendix C.2). -/
  | keySizeOutOfRange
  /- RFC text (verbatim):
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
  /-- Validation needs a signature algorithm using MD5 (§4.4.2.4). -/
  | needsMd5
  /- RFC text (verbatim):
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
  /-- Validation needs a signature algorithm using SHA-1 (§4.4.2.4). -/
  | needsSha1

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   If the client cannot construct an acceptable chain using the provided
   certificates and decides to abort the handshake, then it MUST abort
   the handshake with an appropriate certificate-related alert (by
   default, "unsupported_certificate"; see Section 6.2 for more
   information).

RFC 8446 6.2:
   bad_certificate:  A certificate was corrupt, contained signatures
      that did not verify correctly, etc.

RFC 8446 6.2:
   unsupported_certificate:  A certificate was of an unsupported type.

RFC 8446 6.2:
   certificate_revoked:  A certificate was revoked by its signer.

RFC 8446 6.2:
   certificate_expired:  A certificate has expired or is not currently
      valid.

RFC 8446 6.2:
   certificate_unknown:  Some other (unspecified) issue arose in
      processing the certificate, rendering it unacceptable.

RFC 8446 6.2:
   unknown_ca:  A valid certificate chain or partial chain was received,
      but the certificate was not accepted because the CA certificate
      could not be located or could not be matched with a known trust
      anchor.

RFC 8446 6.2:
   bad_certificate_status_response:  Sent by clients when an invalid or
      unacceptable OCSP response is provided by the server via the
      "status_request" extension (see [RFC6066]).
-/
/-- §6.2: the alerts about a received certificate ("bad_certificate"
through "unknown_ca", and "bad_certificate_status_response").
§4.4.2.2: "it MUST abort the handshake with an appropriate
certificate-related alert (by default, "unsupported_certificate")". -/
def CertificateAlert (a : UInt8) : Prop :=
  a = Alert.badCertificate ∨ a = Alert.unsupportedCertificate ∨
  a = Alert.certificateRevoked ∨ a = Alert.certificateExpired ∨
  a = Alert.certificateUnknown ∨ a = Alert.unknownCa ∨
  a = Alert.badCertificateStatusResponse

/- RFC text (verbatim):
RFC 8017 Appendix B.1:
   The object identifiers id-md2, id-md5, id-sha1, id-sha224, id-sha256,
   id-sha384, id-sha512, id-sha512/224, and id-sha512/256 identify the
   respective hash functions:

       id-md2      OBJECT IDENTIFIER ::= {
           iso (1) member-body (2) us (840) rsadsi (113549)
           digestAlgorithm (2) 2
       }

       id-md5      OBJECT IDENTIFIER ::= {
           iso (1) member-body (2) us (840) rsadsi (113549)
           digestAlgorithm (2) 5
       }

       id-sha1    OBJECT IDENTIFIER ::= {
           iso(1) identified-organization(3) oiw(14) secsig(3)
            algorithms(2) 26
       }

       id-sha224    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 4
       }

       id-sha256    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 1
       }

       id-sha384    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 2
       }

       id-sha512    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 3
       }

       id-sha512-224    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 5
       }

       id-sha512-256    OBJECT IDENTIFIER ::= {
           joint-iso-itu-t (2) country (16) us (840) organization (1)
           gov (101) csor (3) nistalgorithm (4) hashalgs (2) 6
       }

RFC 8017 Appendix B.1:
   The parameters field associated with id-sha1, id-sha224, id-sha256,
   id-sha384, id-sha512, id-sha512/224, and id-sha512/256 should
   generally be omitted, but if present, it shall have a value of type
   NULL.

   This is to align with the definitions originally promulgated by NIST.
   For the SHA algorithms, implementations MUST accept
   AlgorithmIdentifier values both without parameters and with NULL
   parameters.
-/
/-- RFC 8446 section 4.2.3 and RFC 8017 Appendix B.1: the digest OID in
the certificate signature's PSS hash and MGF1 algorithm identifiers. -/
def SignatureHash.oid : SignatureHash → X509Spec.Oid
  | .sha1 => ⟨[1, 3, 14, 3, 2, 26]⟩
  | .sha256 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 1]⟩
  | .sha384 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 2]⟩
  | .sha512 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 3]⟩

/- RFC text (verbatim):
RFC 8446 4.2.3:
   RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
      RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
      used in the mask generation function and the digest being signed
      are both the corresponding hash algorithm as defined in [SHS].
      The length of the Salt MUST be equal to the length of the output
      of the digest algorithm.  If the public key is carried in an X.509
      certificate, it MUST use the rsaEncryption OID [RFC5280].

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

RFC 8017 Appendix C:
   PKCS-1 {
       iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) pkcs-1(1)
       modules(0) pkcs-1(1)
   }

   DEFINITIONS EXPLICIT TAGS ::=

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

RFC 8017 Appendix A.2.3:
   The fields of type RSASSA-PSS-params have the following meanings:

   o  hashAlgorithm identifies the hash function.  It SHALL be an
      algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
      Appendix A.2.1).  The default hash function is SHA-1.

   o  maskGenAlgorithm identifies the mask generation function.  It
      SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
      (see Appendix A.2.1).  The default mask generation function is
      MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
      generation functions based on a hash function), it is RECOMMENDED
      that the underlying hash function be the same as the one
      identified by hashAlgorithm; see Note 2 in Section 9.1 for further
      comments.

   o  saltLength is the octet length of the salt.  It SHALL be an
      integer.  For a given hashAlgorithm, the default value of
      saltLength is the octet length of the hash value.  Unlike the
      other fields of type RSASSA-PSS-params, saltLength does not need
      to be fixed for a given RSA key pair.

   o  trailerField is the trailer field number, for compatibility with
      IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
      document, which represents the trailer field with hexadecimal
      value 0xbc.  Other trailer fields (including the trailer field
      HashID || 0xcc in IEEE 1363a) are not supported in this document.

       TrailerField ::= INTEGER { trailerFieldBC(1) }

RFC 8017 Appendix B.1:
   The parameters field associated with id-sha1, id-sha224, id-sha256,
   id-sha384, id-sha512, id-sha512/224, and id-sha512/256 should
   generally be omitted, but if present, it shall have a value of type
   NULL.

   This is to align with the definitions originally promulgated by NIST.
   For the SHA algorithms, implementations MUST accept
   AlgorithmIdentifier values both without parameters and with NULL
   parameters.

RFC 8017 Appendix B.2.1:
   The object identifier id-mgf1 identifies the MGF1 mask generation
   function:

      id-mgf1    OBJECT IDENTIFIER ::= { pkcs-1 8 }

   The parameters field associated with this OID in a value of type
   AlgorithmIdentifier shall have a value of type hashAlgorithm,
   identifying the hash function on which MGF1 is based.

RFC 4055 3.1:
   When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
   MUST employ the RSASSA-PSS-params syntax.  The parameters may be
   either absent or present when used as subject public key information.
   The parameters MUST be present when used in the algorithm identifier
   associated with a signature value.

RFC 4055 3.1:
      trailerField

         The trailerField field is an integer.  It provides
         compatibility with IEEE Std 1363a-2004 [P1363A].  The value
         MUST be 1, which represents the trailer field with hexadecimal
         value 0xBC.  Other trailer fields, including the trailer field
         composed of HashID concatenated with 0xCC that is specified in
         IEEE Std 1363a, are not supported.  Implementations that
         perform signature generation MUST omit the trailerField field,
         indicating that the default trailer field value was used.
         Implementations that perform signature validation MUST
         recognize both a present trailerField field with value 1 and an
         absent trailerField field.
-/
/-- RFC 8446 section 4.2.3, RSASSA-PSS RSAE and PSS certificate signatures:
parameters are DER RSASSA-PSS-params, use the scheme's hash for both the
signature and MGF1, have digest-sized salt and trailer one, and are
identical to the PSS signing public key's parameters when those are present.
RSAE callers pass none: rsaEncryption key parameters are not PSS parameters.
RFC 8017 Appendix A.2.3 gives EXPLICIT tags. For the TLS PSS schemes the
hash, MGF1 hash and salt are not their SHA-1/twenty-octet defaults, so all
three fields occur; trailerField is its default one and is omitted in DER.
RFC 8017 Appendix B.1 permits absent or NULL hash parameters. The exact
parameter equality is stricter than RFC 4055's generic minimum-salt rule. -/
def PssCertificateParametersOk (hash : SignatureHash) (signature : Bytes)
    (key : Option Bytes) : Prop :=
  hash ≠ .sha1 ∧
  (∃ hashNull mgfHashNull : Bool,
    let hashId := fun includeNull =>
      (X509Spec.AlgorithmIdentifier.mk hash.oid
        (if includeNull then some (.prim (Asn1Spec.Tag.univ 5) []) else none)).der
    signature = (X509Spec.seqDer [
      .cons (Asn1Spec.Tag.ctx 0) [hashId hashNull],
      .cons (Asn1Spec.Tag.ctx 1) [
        (X509Spec.AlgorithmIdentifier.mk ⟨[1, 2, 840, 113549, 1, 1, 8]⟩
          (some (hashId mgfHashNull))).der],
      .cons (Asn1Spec.Tag.ctx 2) [X509Spec.intDer (Int.ofNat hash.length)]]).encode) ∧
  (∀ publicParameters, key = some publicParameters → signature = publicParameters)

/- RFC text (verbatim):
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

RFC 4055 3.1:
   When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
   MUST employ the RSASSA-PSS-params syntax.  The parameters may be
   either absent or present when used as subject public key information.
   The parameters MUST be present when used in the algorithm identifier
   associated with a signature value.
-/
/-- RFC 8446 section 4.2.3: the required parameters are read from the
actual transmitted certificate's signatureAlgorithm, not an independently
supplied byte string. The corresponding issuer key parameters are PKI facts. -/
def CertificatePssSignatureOk (hash : SignatureHash) (bytes : Bytes)
    (key : Option Bytes) : Prop :=
  ∃ certificate : X509Spec.Certificate,
    X509Spec.Denotes bytes certificate ∧
    certificate.signatureAlgorithm.algorithm = ⟨[1, 2, 840, 113549, 1, 1, 10]⟩ ∧
    ∃ parameters, certificate.signatureAlgorithm.parameters = some parameters ∧
      PssCertificateParametersOk hash parameters.encode key

/- RFC text (verbatim):
RFC 8446 4.4.2:
   If the RawPublicKey certificate type was negotiated, then the
   certificate_list MUST contain no more than one CertificateEntry,
   which contains an ASN1_subjectPublicKeyInfo value as defined in
   [RFC7250], Section 3.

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
/-- RFC 7250 section 3: exactly a DER SubjectPublicKeyInfo, including
well-formed algorithm parameters and no trailing bytes. -/
def DerSubjectPublicKeyInfo (bytes : Bytes) : Prop :=
  ∃ value : X509Spec.SubjectPublicKeyInfo,
    value.algorithm.algorithm.valid ∧ value.der.IsDer Charsets.Iso2022.held ∧ value.der.encode = bytes

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
      negotiated otherwise (e.g., [RFC7250]).

RFC 8446 4.4.2.3:
   -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
      negotiated otherwise (e.g., [RFC7250]).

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

RFC 5280 4.1.2.1:
   This field describes the version of the encoded certificate.  When
   extensions are used, as expected in this profile, version MUST be 3
   (value is 2).  If no extensions are present, but a UniqueIdentifier
   is present, the version SHOULD be 2 (value is 1); however, the
   version MAY be 3.  If only basic fields are present, the version
   SHOULD be 1 (the value is omitted from the certificate as the default
   value); however, the version MAY be 2 or 3.
-/
/-- RFC 8446 sections 4.4.2.2 and 4.4.2.3: an X.509v3 certificate uses
the certificate spec's actual DER syntax and version, not an opaque bit. -/
def DerX509v3 (bytes : Bytes) : Prop :=
  ∃ certificate : X509Spec.Certificate,
    X509Spec.Denotes bytes certificate ∧ certificate.tbsCertificate.version = 2

end Tls
end
