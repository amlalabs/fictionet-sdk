import Tls.Spec.CertificateChecks
import Tls.Spec.ExtensionBodies
import Tls.Spec.SignatureVerify

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
4.4.2.2.  Server Certificate Selection

   The following rules apply to the certificates sent by the server:

   -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
      negotiated otherwise (e.g., [RFC7250]).

   -  The server's end-entity certificate's public key (and associated
      restrictions) MUST be compatible with the selected authentication
      algorithm from the client's "signature_algorithms" extension
      (currently RSA, ECDSA, or EdDSA).

   -  The certificate MUST allow the key to be used for signing (i.e.,
      the digitalSignature bit MUST be set if the Key Usage extension is
      present) with a signature scheme indicated in the client's
      "signature_algorithms"/"signature_algorithms_cert" extensions (see
      Section 4.2.3).

   -  The "server_name" [RFC6066] and "certificate_authorities"
      extensions are used to guide certificate selection.  As servers
      MAY require the presence of the "server_name" extension, clients
      SHOULD send this extension, when applicable.

   All certificates provided by the server MUST be signed by a signature
   algorithm advertised by the client if it is able to provide such a
   chain (see Section 4.2.3).  Certificates that are self-signed or
   certificates that are expected to be trust anchors are not validated
   as part of the chain and therefore MAY be signed with any algorithm.

RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.
-/
/-- Facts about the contents of a certificate (`cert_data`, an X.509
certificate, RFC 5280) that the TLS rules of §4.4.2.2, §4.4.2.3 and §4.2.5
refer to. Reading them out of the DER is RFC 5280's business (RFC 8446
§4.4.2.4: "detailed certificate validation procedures are out of scope for
TLS"), so
they are inputs; the TLS rules over them are stated here. -/
structure CertFacts where
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
        negotiated otherwise (e.g., [RFC7250]).

  RFC 8446 4.4.2.3:
     -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
        negotiated otherwise (e.g., [RFC7250]).

  RFC 5280 4.1.2.1:
     This field describes the version of the encoded certificate.  When
     extensions are used, as expected in this profile, version MUST be 3
     (value is 2).  If no extensions are present, but a UniqueIdentifier
     is present, the version SHOULD be 2 (value is 1); however, the
     version MAY be 3.  If only basic fields are present, the version
     SHOULD be 1 (the value is omitted from the certificate as the default
     value); however, the version MAY be 2 or 3.
  -/
  /-- §4.4.2.2, §4.4.2.3: the bytes encode an X.509 version 3 certificate. -/
  x509v3 : Bytes → Prop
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
  /-- §4.4.2 and RFC 7250 §3: DER SubjectPublicKeyInfo syntax. -/
  subjectPublicKeyInfo : Bytes → Prop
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

  RFC 8446 4.4.2.2:
     -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
        negotiated otherwise (e.g., [RFC7250]).

  RFC 5280 4.1.2.1:
     This field describes the version of the encoded certificate.  When
     extensions are used, as expected in this profile, version MUST be 3
     (value is 2).  If no extensions are present, but a UniqueIdentifier
     is present, the version SHOULD be 2 (value is 1); however, the
     version MAY be 3.  If only basic fields are present, the version
     SHOULD be 1 (the value is omitted from the certificate as the default
     value); however, the version MAY be 2 or 3.
  -/
  x509v3Syntax : ∀ bytes, x509v3 bytes ↔ DerX509v3 bytes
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
  subjectPublicKeyInfoSyntax : ∀ bytes, subjectPublicKeyInfo bytes ↔ DerSubjectPublicKeyInfo bytes
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     All certificates provided by the server MUST be signed by a signature
     algorithm advertised by the client if it is able to provide such a
     chain (see Section 4.2.3).  Certificates that are self-signed or
     certificates that are expected to be trust anchors are not validated
     as part of the chain and therefore MAY be signed with any algorithm.

  RFC 8446 4.4.2.2:
     If the server cannot produce a certificate chain that is signed only
     via the indicated supported algorithms, then it SHOULD continue the
     handshake by sending the client a certificate chain of its choice
     that may include algorithms that are not known to be supported by the
     client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
     algorithm in general, but MAY do so if the client's advertisement
     permits it, and MUST NOT do so otherwise.

  RFC 8446 4.4.2.2:
     If the server has multiple certificates, it chooses one of them based
     on the above-mentioned criteria (in addition to other criteria, such
     as transport-layer endpoint, local configuration, and preferences).
  -/
  /-- §4.4.2.2: locally available certificate chains, with path validity
  determined by the certificate library, independently of TLS offers. -/
  availableChains : List (List Bytes)
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     All certificates provided by the server MUST be signed by a signature
     algorithm advertised by the client if it is able to provide such a
     chain (see Section 4.2.3).  Certificates that are self-signed or
     certificates that are expected to be trust anchors are not validated
     as part of the chain and therefore MAY be signed with any algorithm.

  RFC 8446 4.4.2.2:
     If the server cannot produce a certificate chain that is signed only
     via the indicated supported algorithms, then it SHOULD continue the
     handshake by sending the client a certificate chain of its choice
     that may include algorithms that are not known to be supported by the
     client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
     algorithm in general, but MAY do so if the client's advertisement
     permits it, and MUST NOT do so otherwise.
  -/
  validChain : List Bytes → Prop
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

  RFC 8446 4.4.2.2:
     All certificates provided by the server MUST be signed by a signature
     algorithm advertised by the client if it is able to provide such a
     chain (see Section 4.2.3).  Certificates that are self-signed or
     certificates that are expected to be trust anchors are not validated
     as part of the chain and therefore MAY be signed with any algorithm.
  -/
  /-- The SignatureScheme (§4.2.3) the certificate is signed with, when its
  signature algorithm is one. -/
  sigScheme : Bytes → Option UInt16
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
  -/
  /-- The corresponding issuer public-key parameters, as read by the
  certificate service (section 4.2.3). -/
  signerKeyParameters : Bytes → Option Bytes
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
  -/
  /-- The certificate's signature uses the SHA-1 hash. -/
  usesSha1 : Bytes → Prop
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
     The signatures on certificates that are self-signed or certificates
     that are trust anchors are not validated, since they begin a
     certification path (see [RFC5280], Section 3.2).  A certificate that
     begins a certification path MAY use a signature algorithm that is not
     advertised as being supported in the "signature_algorithms"
     extension.

  RFC 8446 4.4.2.2:
     All certificates provided by the server MUST be signed by a signature
     algorithm advertised by the client if it is able to provide such a
     chain (see Section 4.2.3).  Certificates that are self-signed or
     certificates that are expected to be trust anchors are not validated
     as part of the chain and therefore MAY be signed with any algorithm.
  -/
  /-- The certificate is self-signed or is expected to be a trust anchor
  (§4.2.3: such certificates "begin a certification path"; §4.4.2.2
  "Certificates that are self-signed or certificates that are expected to
  be trust anchors are not validated as part of the chain"). -/
  beginsPath : Bytes → Prop
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     -  The server's end-entity certificate's public key (and associated
        restrictions) MUST be compatible with the selected authentication
        algorithm from the client's "signature_algorithms" extension
        (currently RSA, ECDSA, or EdDSA).

  RFC 8446 4.4.3:
     In addition, the signature algorithm MUST be compatible with the key
     in the sender's end-entity certificate.  RSA signatures MUST use an
     RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
     algorithms appear in "signature_algorithms".  The SHA-1 algorithm
     MUST NOT be used in any signatures of CertificateVerify messages.
  -/
  /-- The certificate's public key (and associated restrictions) is
  compatible with the authentication algorithm of this scheme
  (§4.4.2.2). -/
  keyCompatible : Bytes → UInt16 → Prop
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

  RFC 8446 4.2.3:
     ECDSA algorithms:  Indicates a signature algorithm using ECDSA
        [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
        and FIPS 186-4 [DSS], and the corresponding hash algorithm as
        defined in [SHS].  The signature is represented as a DER-encoded
        [X690] ECDSA-Sig-Value structure.

  RFC 8446 4.2.3:
     EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
        defined in [RFC8032] or its successors.  Note that these
        correspond to the "PureEdDSA" algorithms and not the "prehash"
        variants.
  -/
  /-- §4.2.3: a key is compatible with a scheme only when the entry carries
  a public key of the kind the scheme is defined for: the RSAE and PSS key
  OIDs, the ECDSA curve, the EdDSA key (`SchemeKey`), and an id-RSASSA-PSS
  key's parameters fit the scheme (`SchemeKeyParameters`, RFC 4055 1.2,
  3.3). -/
  keyCompatibleKey : ∀ cert scheme, keyCompatible cert scheme →
    ∃ key, EntryKey cert key ∧ SchemeKey scheme key ∧ SchemeKeyParameters scheme key
  /-- The certificate allows its key to be used for signing with this
  scheme ("the digitalSignature bit MUST be set if the Key Usage extension
  is present", §4.4.2.2). -/
  signingAllowed : Bytes → UInt16 → Prop
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
     filters:  A list of certificate extension OIDs [RFC5280] with their
        allowed value(s) and represented in DER-encoded [X690] format.
        Some certificate extension OIDs allow multiple values (e.g.,
        Extended Key Usage).  If the server has included a non-empty
        filters list, the client certificate included in the response MUST
        contain all of the specified extension OIDs that the client
        recognizes.  For each extension OID recognized by the client, all
        of the specified values MUST be present in the client certificate
        (but the certificate MAY have other values as well).  However, the
        client MUST ignore and skip any unrecognized certificate extension
        OIDs.  If the client ignored some of the required certificate
        extension OIDs and supplied a certificate that does not satisfy
        the request, the server MAY at its discretion either continue the
        connection without client authentication or abort the handshake
        with an "unsupported_certificate" alert.  Any given OID MUST NOT
        appear more than once in the filters list.
  -/
  /-- The client recognizes this certificate extension OID (§4.2.5). -/
  oidRecognized : Bytes → Prop
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
     filters:  A list of certificate extension OIDs [RFC5280] with their
        allowed value(s) and represented in DER-encoded [X690] format.
        Some certificate extension OIDs allow multiple values (e.g.,
        Extended Key Usage).  If the server has included a non-empty
        filters list, the client certificate included in the response MUST
        contain all of the specified extension OIDs that the client
        recognizes.  For each extension OID recognized by the client, all
        of the specified values MUST be present in the client certificate
        (but the certificate MAY have other values as well).  However, the
        client MUST ignore and skip any unrecognized certificate extension
        OIDs.  If the client ignored some of the required certificate
        extension OIDs and supplied a certificate that does not satisfy
        the request, the server MAY at its discretion either continue the
        connection without client authentication or abort the handshake
        with an "unsupported_certificate" alert.  Any given OID MUST NOT
        appear more than once in the filters list.

  RFC 8446 4.4.2.3:
     -  If the CertificateRequest message contained a non-empty
        "oid_filters" extension, the end-entity certificate MUST match the
        extension OIDs that are recognized by the client, as described in
        Section 4.2.5.
  -/
  /-- The certificate contains the filter's extension OID with all of the
  filter's values (§4.2.5: "all of the specified values MUST be present in
  the client certificate (but the certificate MAY have other values as
  well)"). -/
  matchesFilter : Bytes → OidFilter → Prop
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
     PKIX RFCs define a variety of certificate extension OIDs and their
     corresponding value types.  Depending on the type, matching
     certificate extension values are not necessarily bitwise-equal.  It
     is expected that TLS implementations will rely on their PKI libraries
     to perform certificate selection using certificate extension OIDs.

     This document defines matching rules for two standard certificate
     extensions defined in [RFC5280]:

     -  The Key Usage extension in a certificate matches the request when
        all key usage bits asserted in the request are also asserted in
        the Key Usage certificate extension.

     -  The Extended Key Usage extension in a certificate matches the
        request when all key purpose OIDs present in the request are also
        found in the Extended Key Usage certificate extension.  The
        special anyExtendedKeyUsage OID MUST NOT be used in the request.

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
  /-- §4.2.5: decoded Key Usage and Extended Key Usage certificate
  extensions; none means the extension is absent. -/
  keyUsage : Bytes → Option (List Nat)
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
     PKIX RFCs define a variety of certificate extension OIDs and their
     corresponding value types.  Depending on the type, matching
     certificate extension values are not necessarily bitwise-equal.  It
     is expected that TLS implementations will rely on their PKI libraries
     to perform certificate selection using certificate extension OIDs.

     This document defines matching rules for two standard certificate
     extensions defined in [RFC5280]:

     -  The Key Usage extension in a certificate matches the request when
        all key usage bits asserted in the request are also asserted in
        the Key Usage certificate extension.

     -  The Extended Key Usage extension in a certificate matches the
        request when all key purpose OIDs present in the request are also
        found in the Extended Key Usage certificate extension.  The
        special anyExtendedKeyUsage OID MUST NOT be used in the request.

  RFC 5280 4.2.1.12:
     This extension indicates one or more purposes for which the certified
     public key may be used, in addition to or in place of the basic
     purposes indicated in the key usage extension.  In general, this
     extension will appear only in end entity certificates.  This
     extension is defined as follows:

     id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

     ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

     KeyPurposeId ::= OBJECT IDENTIFIER
  -/
  extendedKeyUsage : Bytes → Option (List Bytes)
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
     PKIX RFCs define a variety of certificate extension OIDs and their
     corresponding value types.  Depending on the type, matching
     certificate extension values are not necessarily bitwise-equal.  It
     is expected that TLS implementations will rely on their PKI libraries
     to perform certificate selection using certificate extension OIDs.

     This document defines matching rules for two standard certificate
     extensions defined in [RFC5280]:

     -  The Key Usage extension in a certificate matches the request when
        all key usage bits asserted in the request are also asserted in
        the Key Usage certificate extension.

     -  The Extended Key Usage extension in a certificate matches the
        request when all key purpose OIDs present in the request are also
        found in the Extended Key Usage certificate extension.  The
        special anyExtendedKeyUsage OID MUST NOT be used in the request.
  -/
  /-- §4.2.5 fixes matching for these two OIDs, rather than leaving it to
  an arbitrary matching predicate. -/
  keyUsageMatching : ∀ cert f, OidIs f.oid oidKeyUsage →
    (matchesFilter cert f ↔ ∃ present, keyUsage cert = some present ∧
      (f.values = [] ∨ ∃ required, KeyUsageValues f.values required ∧
        ∀ b ∈ required, b ∈ present))
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
     PKIX RFCs define a variety of certificate extension OIDs and their
     corresponding value types.  Depending on the type, matching
     certificate extension values are not necessarily bitwise-equal.  It
     is expected that TLS implementations will rely on their PKI libraries
     to perform certificate selection using certificate extension OIDs.

     This document defines matching rules for two standard certificate
     extensions defined in [RFC5280]:

     -  The Key Usage extension in a certificate matches the request when
        all key usage bits asserted in the request are also asserted in
        the Key Usage certificate extension.

     -  The Extended Key Usage extension in a certificate matches the
        request when all key purpose OIDs present in the request are also
        found in the Extended Key Usage certificate extension.  The
        special anyExtendedKeyUsage OID MUST NOT be used in the request.
  -/
  extendedKeyUsageMatching : ∀ cert f, OidIs f.oid oidExtKeyUsage →
    (matchesFilter cert f ↔ ∃ present, extendedKeyUsage cert = some present ∧
      (f.values = [] ∨ ∃ required, EkuValues f.values required ∧
        ∀ oid ∈ required, oid ∈ present))
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     -  The certificate MUST allow the key to be used for signing (i.e.,
        the digitalSignature bit MUST be set if the Key Usage extension is
        present) with a signature scheme indicated in the client's
        "signature_algorithms"/"signature_algorithms_cert" extensions (see
        Section 4.2.3).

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
        The digitalSignature bit is asserted when the subject public key
        is used for verifying digital signatures, other than signatures on
        certificates (bit 5) and CRLs (bit 6), such as those used in an
        entity authentication service, a data origin authentication
        service, and/or an integrity service.
  -/
  /-- RFC 8446 §4.4.2.2: "the digitalSignature bit MUST be set if the Key
  Usage extension is present". digitalSignature is bit 0 of KeyUsage (RFC 5280
  §4.2.1.3); `keyUsage` lists the asserted bits. -/
  signingAllowedKeyUsage : ∀ cert scheme, signingAllowed cert scheme →
    ∀ present, keyUsage cert = some present → 0 ∈ present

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

RFC 8446 4.2.3:
   The signatures on certificates that are self-signed or certificates
   that are trust anchors are not validated, since they begin a
   certification path (see [RFC5280], Section 3.2).  A certificate that
   begins a certification path MAY use a signature algorithm that is not
   advertised as being supported in the "signature_algorithms"
   extension.
-/
/-- RFC 8446 section 4.2.3: both PSS families require matching digest/MGF1
and digest-sized salt on every transmitted non-anchor certificate. Only
PSS keys additionally require exact equality with present key parameters. -/
def CertFacts.CertificateSignatureOk (facts : CertFacts) (certificate : Bytes) : Prop :=
  ∀ scheme hash pssKeyOid, facts.sigScheme certificate = some scheme →
    Tls.signatureParameters scheme = some (.pss hash pssKeyOid) →
    CertificatePssSignatureOk hash certificate
      (if pssKeyOid then facts.signerKeyParameters certificate else none)

end Tls
end
