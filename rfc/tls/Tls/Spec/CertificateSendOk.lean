import Tls.Spec.ZeroRtt

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.4.2:
   The server MUST send a Certificate message whenever the agreed-upon
   key exchange method uses certificates for authentication (this
   includes all key exchange methods defined in this document
   except PSK).

   The client MUST send a Certificate message if and only if the server
   has requested client authentication via a CertificateRequest message
   (Section 4.3.2).  If the server requests client authentication but no
   suitable certificate is available, the client MUST send a Certificate
   message containing no certificates (i.e., with the "certificate_list"
   field having length 0).  A Finished message MUST be sent regardless
   of whether the Certificate message is empty.

RFC 8446 4.4.2:
   certificate_request_context:  If this message is in response to a
      CertificateRequest, the value of certificate_request_context in
      that message.  Otherwise (in the case of server authentication),
      this field SHALL be zero length.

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

RFC 8446 4.4.2:
   If the RawPublicKey certificate type was negotiated, then the
   certificate_list MUST contain no more than one CertificateEntry,
   which contains an ASN1_subjectPublicKeyInfo value as defined in
   [RFC7250], Section 3.

RFC 8446 4.4.2:
   The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.

RFC 8446 4.4.2:
   The server's certificate_list MUST always be non-empty.  A client
   will send an empty certificate_list if it does not have an
   appropriate certificate to send in response to the server's
   authentication request.

RFC 8446 4.4.2.1:
   Note: The status_request_v2 extension [RFC6961] is deprecated.
   TLS 1.3 servers MUST NOT act upon its presence or information in it
   when processing ClientHello messages; in particular, they MUST NOT
   send the status_request_v2 extension in the EncryptedExtensions,
   CertificateRequest, or Certificate messages.  TLS 1.3 servers MUST be
   able to process ClientHello messages that include it, as it MAY be
   sent by clients that wish to use it in earlier protocol versions.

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

RFC 8446 4.2.3:
   The signatures on certificates that are self-signed or certificates
   that are trust anchors are not validated, since they begin a
   certification path (see [RFC5280], Section 3.2).  A certificate that
   begins a certification path MAY use a signature algorithm that is not
   advertised as being supported in the "signature_algorithms"
   extension.

RFC 8446 4.4.2.2:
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
/-- §4.4.2, §4.4.2.2: a Certificate a server sends. `own` is the server's
own (end-entity) certificate, `facts` what its certificates contain, and
`advertisedChain` whether the server "is able to provide" a chain signed
only by algorithms the client advertised (§4.4.2.2). -/
def ServerCertificateOk (ch : ClientHello) (facts : CertFacts) (own : Bytes)
    (advertisedChain : Bool) (c : Certificate)
    (certificateType : UInt8 := CertificateType.x509) : Prop :=
  certificateG.syn c ∧
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    facts.CertificateSignatureOk e.certData) ∧
  -- §4.4.2: RawPublicKey has at most one DER SubjectPublicKeyInfo.
  (certificateType = CertificateType.x509 ∨ certificateType = CertificateType.rawPublicKey) ∧
  (certificateType = CertificateType.rawPublicKey → c.certificateList.length ≤ 1 ∧
    ∀ e ∈ c.certificateList, facts.subjectPublicKeyInfo e.certData) ∧
  -- §4.4.2.2: the selected chain is among the server's actual available
  -- chains, so an empty inventory cannot justify fallback while sending one.
  (certificateType = CertificateType.x509 →
    c.certificateList.map (·.certData) ∈ facts.availableChains) ∧
  -- §4.4.2.2: certificate availability is established by the local
  -- certificate store, rather than a freely chosen fallback flag.
  (certificateType = CertificateType.x509 →
   (advertisedChain = true ↔ AdvertisedChainAvailable facts ch)) ∧
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, facts.x509v3 e.certData) ∧
  -- §4.2.3: a SHA-1 certificate is forbidden if a valid chain can be
  -- produced without it. Trust anchors retain their explicit exemption.
  (certificateType = CertificateType.x509 →
   (∃ chain ∈ facts.availableChains, facts.validChain chain ∧ chain ≠ [] ∧
      ∀ cert ∈ chain, ¬ facts.beginsPath cert → ¬ facts.usesSha1 cert) →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData → ¬ facts.usesSha1 e.certData) ∧
  -- "this field SHALL be zero length"; "The server's certificate_list MUST
  -- always be non-empty."
  c.context = [] ∧ c.certificateList ≠ [] ∧
  -- §4.4.2 "The sender's certificate MUST come in the first
  -- CertificateEntry in the list."
  c.certificateList.head?.map (·.certData) = some own ∧
  -- §4.4.2.2 "The server's end-entity certificate's public key (and
  -- associated restrictions) MUST be compatible with the selected
  -- authentication algorithm from the client's "signature_algorithms"
  -- extension (currently RSA, ECDSA, or EdDSA)."
  (∃ s, InSigAlgs ch.exts s ∧ facts.keyCompatible own s) ∧
  -- §4.4.2.2 "The certificate MUST allow the key to be used for signing
  -- (i.e., the digitalSignature bit MUST be set if the Key Usage extension
  -- is present) with a signature scheme indicated in the client's
  -- "signature_algorithms"/"signature_algorithms_cert" extensions".
  (∃ s, (InSigAlgs ch.exts s ∨ InSigAlgsCert ch.exts s) ∧ facts.signingAllowed own s) ∧
  -- §4.4.2.2 "All certificates provided by the server MUST be signed by a
  -- signature algorithm advertised by the client if it is able to provide
  -- such a chain (see Section 4.2.3). Certificates that are self-signed or
  -- certificates that are expected to be trust anchors are not validated
  -- as part of the chain and therefore MAY be signed with any algorithm."
  (certificateType = CertificateType.x509 → advertisedChain = true →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    ∃ s, facts.sigScheme e.certData = some s ∧ CertSigAdvertised ch.exts s) ∧
  -- §4.4.2.2 the fallback chain "SHOULD NOT use the deprecated SHA-1 hash
  -- algorithm in general, but MAY do so if the client's advertisement
  -- permits it, and MUST NOT do so otherwise": a SHA-1 signature in it is
  -- one whose scheme the client advertised for certificates (§4.2.3). The
  -- certificates that begin a path are exempt as above (§4.2.3 "A
  -- certificate that begins a certification path MAY use a signature
  -- algorithm that is not advertised as being supported").
  (certificateType = CertificateType.x509 → advertisedChain = false →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    facts.usesSha1 e.certData →
    ∃ s, facts.sigScheme e.certData = some s ∧ CertSigAdvertised ch.exts s) ∧
  -- "Extensions in the Certificate message from the server MUST correspond
  -- to ones from the ClientHello message", allowed in CT, with valid
  -- bodies; §4.4.2.1 never "status_request_v2".
  (∀ e ∈ c.certificateList, NoDupExts e.extensions ∧
    ∀ x ∈ e.extensions, x.etype ∈ extTypes ch.exts ∧ AllowedIn .ct x.etype ∧
      (InScope x.etype → ExtBodyValid .ct x.etype x.data))

/- RFC text (verbatim):
RFC 8446 4.4.2:
   The server MUST send a Certificate message whenever the agreed-upon
   key exchange method uses certificates for authentication (this
   includes all key exchange methods defined in this document
   except PSK).

   The client MUST send a Certificate message if and only if the server
   has requested client authentication via a CertificateRequest message
   (Section 4.3.2).  If the server requests client authentication but no
   suitable certificate is available, the client MUST send a Certificate
   message containing no certificates (i.e., with the "certificate_list"
   field having length 0).  A Finished message MUST be sent regardless
   of whether the Certificate message is empty.

RFC 8446 4.4.2:
   certificate_request_context:  If this message is in response to a
      CertificateRequest, the value of certificate_request_context in
      that message.  Otherwise (in the case of server authentication),
      this field SHALL be zero length.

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

RFC 8446 4.4.2:
   If the RawPublicKey certificate type was negotiated, then the
   certificate_list MUST contain no more than one CertificateEntry,
   which contains an ASN1_subjectPublicKeyInfo value as defined in
   [RFC7250], Section 3.

RFC 8446 4.4.2:
   The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.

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
   The signatures on certificates that are self-signed or certificates
   that are trust anchors are not validated, since they begin a
   certification path (see [RFC5280], Section 3.2).  A certificate that
   begins a certification path MAY use a signature algorithm that is not
   advertised as being supported in the "signature_algorithms"
   extension.

RFC 8446 4.4.2.3:
   The following rules apply to certificates sent by the client:

   -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
      negotiated otherwise (e.g., [RFC7250]).

   -  If the "certificate_authorities" extension in the
      CertificateRequest message was present, at least one of the
      certificates in the certificate chain SHOULD be issued by one of
      the listed CAs.

   -  The certificates MUST be signed using an acceptable signature
      algorithm, as described in Section 4.3.2.  Note that this relaxes
      the constraints on certificate-signing algorithms found in prior
      versions of TLS.

   -  If the CertificateRequest message contained a non-empty
      "oid_filters" extension, the end-entity certificate MUST match the
      extension OIDs that are recognized by the client, as described in
      Section 4.2.5.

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
/-- §4.4.2, §4.4.2.3: a Certificate a client sends in answer to `cr`; its
list may be empty ("If the server requests client authentication but no
suitable certificate is available, the client MUST send a Certificate
message containing no certificates"). `own` is the client's own
(end-entity) certificate when it sends one, and `facts` what its
certificates contain. -/
def ClientCertificateOk (cr : CertificateRequest) (facts : CertFacts) (own : Bytes)
    (c : Certificate) (certificateType : UInt8 := CertificateType.x509) : Prop :=
  certificateG.syn c ∧
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    facts.CertificateSignatureOk e.certData) ∧
  (certificateType = CertificateType.x509 ∨ certificateType = CertificateType.rawPublicKey) ∧
  (certificateType = CertificateType.rawPublicKey → c.certificateList.length ≤ 1 ∧
    ∀ e ∈ c.certificateList, facts.subjectPublicKeyInfo e.certData) ∧
  -- §4.4.2.3: without another negotiated type, certificates are X.509v3.
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, facts.x509v3 e.certData) ∧
  c.context = cr.context ∧
  -- §4.4.2 "The sender's certificate MUST come in the first
  -- CertificateEntry in the list."
  (c.certificateList ≠ [] → c.certificateList.head?.map (·.certData) = some own) ∧
  -- §4.4.2.3 "The certificates MUST be signed using an acceptable
  -- signature algorithm, as described in Section 4.3.2": one in the
  -- CertificateRequest's "signature_algorithms_cert", or without it its
  -- "signature_algorithms" (§4.2.3); certificates that begin a path are
  -- not validated and "MAY use a signature algorithm that is not
  -- advertised" (§4.2.3).
  (certificateType = CertificateType.x509 → ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData →
    ∃ s, facts.sigScheme e.certData = some s ∧ CertSigAdvertised cr.extensions s) ∧
  -- §4.4.2.3 "If the CertificateRequest message contained a non-empty
  -- "oid_filters" extension, the end-entity certificate MUST match the
  -- extension OIDs that are recognized by the client, as described in
  -- Section 4.2.5": §4.2.5 "the client certificate included in the
  -- response MUST contain all of the specified extension OIDs that the
  -- client recognizes. For each extension OID recognized by the client, all
  -- of the specified values MUST be present"; "the client MUST ignore and
  -- skip any unrecognized certificate extension OIDs".
  (certificateType = CertificateType.x509 →
    ∀ fs, ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → fs ≠ [] →
    c.certificateList ≠ [] → ∀ f ∈ fs, facts.oidRecognized f.oid → facts.matchesFilter own f) ∧
  (∀ e ∈ c.certificateList, NoDupExts e.extensions ∧
    ∀ x ∈ e.extensions, x.etype ∈ extTypes cr.extensions ∧ AllowedIn .ct x.etype ∧
      (InScope x.etype → ExtBodyValid .ct x.etype x.data))

/- RFC text (verbatim):
RFC 8446 4.4.3:
   This message is used to provide explicit proof that an endpoint
   possesses the private key corresponding to its certificate.  The
   CertificateVerify message also provides integrity for the handshake
   up to this point.  Servers MUST send this message when authenticating
   via a certificate.  Clients MUST send this message whenever
   authenticating via a certificate (i.e., when the Certificate message
   is non-empty).  When sent, this message MUST appear immediately after
   the Certificate message and immediately prior to the Finished
   message.

RFC 8446 4.4.3:
   The algorithm field specifies the signature algorithm used (see
   Section 4.2.3 for the definition of this type).  The signature is a
   digital signature using that algorithm.  The content that is covered
   under the signature is the hash output as described in Section 4.4.1,
   namely:

      Transcript-Hash(Handshake Context, Certificate)

   The digital signature is then computed over the concatenation of:

   -  A string that consists of octet 32 (0x20) repeated 64 times

   -  The context string

   -  A single 0 byte which serves as the separator

   -  The content to be signed

RFC 8446 4.4.3:
   The context string for a server signature is
   "TLS 1.3, server CertificateVerify".  The context string for a
   client signature is "TLS 1.3, client CertificateVerify".  It is
   used to provide separation between signatures made in different
   contexts, helping against potential cross-protocol attacks.

RFC 8446 4.4.3:
   If the CertificateVerify message is sent by a server, the signature
   algorithm MUST be one offered in the client's "signature_algorithms"
   extension unless no valid certificate chain can be produced without
   unsupported algorithms (see Section 4.2.3).

   If sent by a client, the signature algorithm used in the signature
   MUST be one of those present in the supported_signature_algorithms
   field of the "signature_algorithms" extension in the
   CertificateRequest message.

   In addition, the signature algorithm MUST be compatible with the key
   in the sender's end-entity certificate.  RSA signatures MUST use an
   RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
   algorithms appear in "signature_algorithms".  The SHA-1 algorithm
   MUST NOT be used in any signatures of CertificateVerify messages.

RFC 8446 4.4.3:
   All SHA-1 signature algorithms in this specification are defined
   solely for use in legacy certificates and are not valid for
   CertificateVerify signatures.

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
   -  In TLS 1.2, the extension contained hash/signature pairs.  The
      pairs are encoded in two octets, so SignatureScheme values have
      been allocated to align with TLS 1.2's encoding.  Some legacy
      pairs are left unallocated.  These algorithms are deprecated as of
      TLS 1.3.  They MUST NOT be offered or negotiated by any
      implementation.  In particular, MD5 [SLOTH], SHA-224, and DSA
      MUST NOT be used.

RFC 8701 3.2:
   When processing a ClientHello, servers MUST NOT treat GREASE values
   differently from any unknown value.  Servers MUST NOT negotiate any
   GREASE value when offered in a ClientHello.  Servers MUST correctly
   ignore unknown values in a ClientHello and attempt to negotiate with
   one of the remaining parameters.  (There may not be any known
   parameters remaining, in which case parameter negotiation will fail.)

RFC 8701 4.2:
   When processing a CertificateRequest or NewSessionTicket, clients
   MUST NOT treat GREASE values differently from any unknown value.
   Clients MUST NOT negotiate any GREASE value when offered by the
   server.  Clients MUST correctly ignore unknown values offered by the
   server and attempt to negotiate with one of the remaining parameters.
   (There may not be any known parameters remaining, in which case
   parameter negotiation will fail.)
-/
/-- §4.4.3: a CertificateVerify. `offered` is the peer's
"signature_algorithms" list, `unsupportedChainOnly` that no valid chain
exists without unsupported algorithms (server only), `signs` the signature
algorithm with the sender's key (an input), `hash` the Hash of the
handshake and `context` the messages before it ("Handshake Context,
Certificate", `AuthContext`). -/
def CertificateVerifyOk (fromServer : Bool) (offered : List UInt16)
    (unsupportedChainOnly : Bool) (keyCompatible : UInt16 → Prop)
    (signs : UInt16 → Bytes → Bytes → Prop) (hash : Bytes → Bytes) (context : AuthContext)
    (cv : CertificateVerify) (facts : CertFacts) (certificateOffers : List Extension) : Prop :=
  -- §4.4.3: the server's exception depends on the chains it can actually
  -- produce, not an unconstrained permission to use an unoffered scheme.
  (fromServer = true →
    (unsupportedChainOnly = true ↔ ¬ ∃ chain ∈ facts.availableChains,
      facts.validChain chain ∧ chain ≠ [] ∧
      ∀ cert ∈ chain, ¬ facts.beginsPath cert →
        ∃ s, facts.sigScheme cert = some s ∧ CertSigAdvertised certificateOffers s)) ∧
  context.Ordered ∧
  certificateVerifyG.syn cv ∧
  (cv.algorithm ∈ offered ∨ (fromServer = true ∧ unsupportedChainOnly = true)) ∧
  ¬ Sig.IsPkcs1 cv.algorithm ∧ ¬ Sig.IsLegacySha1 cv.algorithm ∧
  -- §4.2.3 the unallocated TLS 1.2 pairs "MUST NOT be offered or
  -- negotiated by any implementation. In particular, MD5 [SLOTH], SHA-224,
  -- and DSA MUST NOT be used." This holds also under the
  -- `unsupportedChainOnly` exception.
  ¬ Sig.IsUnallocatedLegacyPair cv.algorithm ∧
  -- RFC 8701: "Servers MUST NOT negotiate any GREASE value when offered in
  -- a ClientHello" (RFC 8701 §3.2); "Clients MUST NOT negotiate any GREASE
  -- value when offered by the server" (RFC 8701 §4.2). Also under the
  -- `unsupportedChainOnly` exception.
  ¬ IsGrease cv.algorithm ∧
  keyCompatible cv.algorithm ∧
  signs cv.algorithm
    (signedContent (if fromServer then serverCvContext else clientCvContext)
      (transcriptHash hash context.msgs))
    cv.signature

end Tls
end
