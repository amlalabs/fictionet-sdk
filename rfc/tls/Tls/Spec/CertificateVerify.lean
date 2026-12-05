import Tls.Spec.ReceiverOutcomes
import Tls.Spec.SignatureSchemes
import Tls.Spec.Transcript

section
namespace Tls

/-! ## §4.4.3 Receiving a CertificateVerify -/

/- RFC text (verbatim):
RFC 8446 4.4.3:
   The receiver of a CertificateVerify message MUST verify the signature
   field.  The verification process takes as input:

   -  The content covered by the digital signature

   -  The public key contained in the end-entity certificate found in
      the associated Certificate message

   -  The digital signature received in the signature field of the
      CertificateVerify message

RFC 8446 4.4.3:
   If the CertificateVerify message is sent by a server, the signature
   algorithm MUST be one offered in the client's "signature_algorithms"
   extension unless no valid certificate chain can be produced without
   unsupported algorithms (see Section 4.2.3).

RFC 8446 4.4.3:
   If sent by a client, the signature algorithm used in the signature
   MUST be one of those present in the supported_signature_algorithms
   field of the "signature_algorithms" extension in the
   CertificateRequest message.

RFC 8446 4.4.3:
   In addition, the signature algorithm MUST be compatible with the key
   in the sender's end-entity certificate.  RSA signatures MUST use an
   RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
   algorithms appear in "signature_algorithms".  The SHA-1 algorithm
   MUST NOT be used in any signatures of CertificateVerify messages.
-/
structure CertificateVerifyCtx where
  fromServer : Bool
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     If the CertificateVerify message is sent by a server, the signature
     algorithm MUST be one offered in the client's "signature_algorithms"
     extension unless no valid certificate chain can be produced without
     unsupported algorithms (see Section 4.2.3).

  RFC 8446 4.4.3:
     If sent by a client, the signature algorithm used in the signature
     MUST be one of those present in the supported_signature_algorithms
     field of the "signature_algorithms" extension in the
     CertificateRequest message.
  -/
  /-- The "signature_algorithms" list the sender had to choose from: the
  ClientHello's (server signs) or the CertificateRequest's (client
  signs). -/
  offered : List UInt16
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     In addition, the signature algorithm MUST be compatible with the key
     in the sender's end-entity certificate.  RSA signatures MUST use an
     RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
     algorithms appear in "signature_algorithms".  The SHA-1 algorithm
     MUST NOT be used in any signatures of CertificateVerify messages.
  -/
  /-- The algorithm is compatible with the key in the sender's end-entity
  certificate (§4.4.3), an input. -/
  keyCompatible : UInt16 → Prop
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     The receiver of a CertificateVerify message MUST verify the signature
     field.  The verification process takes as input:

     -  The content covered by the digital signature

     -  The public key contained in the end-entity certificate found in
        the associated Certificate message

     -  The digital signature received in the signature field of the
        CertificateVerify message
  -/
  /-- Signature verification of scheme `s` with the public key of the
  sender's end-entity certificate: `sigVerify s content signature` (an
  input: the signature algorithms are outside RFC 8446). -/
  sigVerify : UInt16 → Bytes → Bytes → Prop
  /-- The Hash of the handshake (the negotiated cipher suite's). -/
  hash : Bytes → Bytes
  /- RFC text (verbatim):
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

  RFC 8446 4.4:
     The computations for the Authentication messages all uniformly take
     the following inputs:

     -  The certificate and signing key to be used.

     -  A Handshake Context consisting of the set of messages to be
        included in the transcript hash.

     -  A Base Key to be used to compute a MAC key.

     Based on these inputs, the messages then contain:

     Certificate:  The certificate to be used for authentication, and any
        supporting certificates in the chain.  Note that certificate-based
        client authentication is not available in PSK handshake flows
        (including 0-RTT).

     CertificateVerify:  A signature over the value
        Transcript-Hash(Handshake Context, Certificate).

     Finished:  A MAC over the value Transcript-Hash(Handshake Context,
        Certificate, CertificateVerify) using a MAC key derived from the
        Base Key.

     The following table defines the Handshake Context and MAC Base Key
     for each scenario:

     +-----------+-------------------------+-----------------------------+
     | Mode      | Handshake Context       | Base Key                    |
     +-----------+-------------------------+-----------------------------+
     | Server    | ClientHello ... later   | server_handshake_traffic_   |
     |           | of EncryptedExtensions/ | secret                      |
     |           | CertificateRequest      |                             |
     |           |                         |                             |
     | Client    | ClientHello ... later   | client_handshake_traffic_   |
     |           | of server               | secret                      |
     |           | Finished/EndOfEarlyData |                             |
     |           |                         |                             |
     | Post-     | ClientHello ... client  | client_application_traffic_ |
     | Handshake | Finished +              | secret_N                    |
     |           | CertificateRequest      |                             |
     +-----------+-------------------------+-----------------------------+
  -/
  /-- The messages before the CertificateVerify: "Handshake Context,
  Certificate" (§4.4.3, `AuthContext`). -/
  context : AuthContext
  ordered : context.Ordered

/- RFC text (verbatim):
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
   The receiver of a CertificateVerify message MUST verify the signature
   field.  The verification process takes as input:

   -  The content covered by the digital signature

   -  The public key contained in the end-entity certificate found in
      the associated Certificate message

   -  The digital signature received in the signature field of the
      CertificateVerify message
-/
/-- §4.4.3: the signature verifies over the content the RFC fixes: "The
content that is covered under the signature is the hash output as described
in Section 4.4.1, namely: Transcript-Hash(Handshake Context, Certificate)",
signed as `signedContent` with the context string of the side that sent
it: "The context string for a server signature is "TLS 1.3, server
CertificateVerify". The context string for a client signature is "TLS 1.3,
client CertificateVerify"." -/
def CertificateVerifyCtx.verifies (ctx : CertificateVerifyCtx) (cv : CertificateVerify) : Prop :=
  ctx.sigVerify cv.algorithm
    (signedContent (if ctx.fromServer then serverCvContext else clientCvContext)
      (transcriptHash ctx.hash ctx.context.msgs))
    cv.signature

/- RFC text (verbatim):
RFC 8446 4.4.3:
      struct {
          SignatureScheme algorithm;
          opaque signature<0..2^16-1>;
      } CertificateVerify;

RFC 8446 4.4.3:
   If the CertificateVerify message is sent by a server, the signature
   algorithm MUST be one offered in the client's "signature_algorithms"
   extension unless no valid certificate chain can be produced without
   unsupported algorithms (see Section 4.2.3).

RFC 8446 4.4.3:
   If sent by a client, the signature algorithm used in the signature
   MUST be one of those present in the supported_signature_algorithms
   field of the "signature_algorithms" extension in the
   CertificateRequest message.

RFC 8446 4.4.3:
   In addition, the signature algorithm MUST be compatible with the key
   in the sender's end-entity certificate.  RSA signatures MUST use an
   RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
   algorithms appear in "signature_algorithms".  The SHA-1 algorithm
   MUST NOT be used in any signatures of CertificateVerify messages.

RFC 8446 4.4.3:
   The receiver of a CertificateVerify message MUST verify the signature
   field.  The verification process takes as input:

   -  The content covered by the digital signature

   -  The public key contained in the end-entity certificate found in
      the associated Certificate message

   -  The digital signature received in the signature field of the
      CertificateVerify message

RFC 8446 4.4.3:
   If the verification fails, the receiver MUST terminate the handshake
   with a "decrypt_error" alert.
-/
inductive CertificateVerifyFault (ctx : CertificateVerifyCtx) (cv : CertificateVerify) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     If the CertificateVerify message is sent by a server, the signature
     algorithm MUST be one offered in the client's "signature_algorithms"
     extension unless no valid certificate chain can be produced without
     unsupported algorithms (see Section 4.2.3).

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.3: a server's algorithm "MUST be one offered in the client's
  "signature_algorithms" extension unless no valid certificate chain can be
  produced without unsupported algorithms". The client cannot tell which
  case it is in, so rejecting is its choice. -/
  | serverNotOffered :
      ctx.fromServer = true → cv.algorithm ∉ ctx.offered →
      CertificateVerifyFault ctx cv .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     If sent by a client, the signature algorithm used in the signature
     MUST be one of those present in the supported_signature_algorithms
     field of the "signature_algorithms" extension in the
     CertificateRequest message.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.3: "If sent by a client, the signature algorithm used in the
  signature MUST be one of those present in the
  supported_signature_algorithms field of the "signature_algorithms"
  extension in the CertificateRequest message." Semantically invalid
  otherwise (§6). -/
  | clientNotOffered :
      ctx.fromServer = false → cv.algorithm ∉ ctx.offered →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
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
     RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
        RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
        as defined in [SHS].  These values refer solely to signatures
        which appear in certificates (see Section 4.4.2.2) and are not
        defined for use in signed TLS handshake messages, although they
        MAY appear in "signature_algorithms" and
        "signature_algorithms_cert" for backward compatibility with
        TLS 1.2.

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

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.3: "RSA signatures MUST use an RSASSA-PSS algorithm, regardless
  of whether RSASSA-PKCS1-v1_5 algorithms appear in
  "signature_algorithms". The SHA-1 algorithm MUST NOT be used in any
  signatures of CertificateVerify messages." -/
  | pkcs1OrSha1 :
      (Sig.IsPkcs1 cv.algorithm ∨ Sig.IsLegacySha1 cv.algorithm) →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
     -  In TLS 1.2, the extension contained hash/signature pairs.  The
        pairs are encoded in two octets, so SignatureScheme values have
        been allocated to align with TLS 1.2's encoding.  Some legacy
        pairs are left unallocated.  These algorithms are deprecated as of
        TLS 1.3.  They MUST NOT be offered or negotiated by any
        implementation.  In particular, MD5 [SLOTH], SHA-224, and DSA
        MUST NOT be used.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.2.3: the TLS 1.2 hash/signature pairs left unallocated "MUST NOT
  be offered or negotiated by any implementation. In particular, MD5
  [SLOTH], SHA-224, and DSA MUST NOT be used." A CertificateVerify using
  one negotiates it whether or not the receiver offered it; semantically
  invalid (§6). -/
  | unallocatedLegacy :
      Sig.IsUnallocatedLegacyPair cv.algorithm →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     In addition, the signature algorithm MUST be compatible with the key
     in the sender's end-entity certificate.  RSA signatures MUST use an
     RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5
     algorithms appear in "signature_algorithms".  The SHA-1 algorithm
     MUST NOT be used in any signatures of CertificateVerify messages.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.3: "the signature algorithm MUST be compatible with the key in
  the sender's end-entity certificate". -/
  | incompatibleKey :
      ¬ ctx.keyCompatible cv.algorithm →
      CertificateVerifyFault ctx cv .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
     The receiver of a CertificateVerify message MUST verify the signature
     field.  The verification process takes as input:

     -  The content covered by the digital signature

     -  The public key contained in the end-entity certificate found in
        the associated Certificate message

     -  The digital signature received in the signature field of the
        CertificateVerify message

  RFC 8446 4.4.3:
     If the verification fails, the receiver MUST terminate the handshake
     with a "decrypt_error" alert.

  RFC 8446 6.2:
     decrypt_error:  A handshake (not record layer) cryptographic
        operation failed, including being unable to correctly verify a
        signature or validate a Finished message or a PSK binder.
  -/
  /-- §4.4.3: "If the verification fails, the receiver MUST terminate the
  handshake with a "decrypt_error" alert." -/
  | badSignature :
      ¬ ctx.verifies cv →
      CertificateVerifyFault ctx cv .must Alert.decryptError
  /- RFC text (verbatim):
  RFC 8701 3.1:
     Clients MUST reject GREASE values when negotiated by the server.  In
     particular, the client MUST fail the connection if a GREASE value
     appears in any of the following:

     *  The "version" value in a ServerHello or HelloRetryRequest

     *  The "cipher_suite" value in a ServerHello

     *  Any ServerHello extension

     *  Any HelloRetryRequest, EncryptedExtensions, or Certificate
        extension in TLS 1.3

     *  The "namedcurve" value in a ServerKeyExchange for an Ephemeral
        Elliptic Curve Diffie-Hellman (ECDHE) cipher in TLS 1.2 [RFC5246]
        or earlier

     *  The signature algorithm in a ServerKeyExchange signature in TLS
        1.2 or earlier

     *  The signature algorithm in a server CertificateVerify signature in
        TLS 1.3

  RFC 8701 4.1:
     Servers MUST reject GREASE values when negotiated by the client.  In
     particular, the server MUST fail the connection if a GREASE value
     appears in any of the following:

     *  Any Certificate extension in TLS 1.3

     *  The signature algorithm in a client CertificateVerify signature

  RFC 8446 6.2:
     Whenever an implementation encounters a fatal error condition, it
     SHOULD send an appropriate fatal alert and MUST close the connection
     without sending or receiving any additional data.  In the rest of
     this specification, when the phrases "terminate the connection" and
     "abort the handshake" are used without a specific alert it means that
     the implementation SHOULD send the alert indicated by the
     descriptions below.  The phrases "terminate the connection with an X
     alert" and "abort the handshake with an X alert" mean that the
     implementation MUST send alert X if it sends any alert.  All alerts
     defined below in this section, as well as all unknown alerts, are
     universally considered fatal as of TLS 1.3 (see Section 6).  The
     implementation SHOULD provide a way to facilitate logging the sending
     and receiving of alerts.
  -/
  /-- RFC 8701: the client "MUST fail the connection if a GREASE value appears
  in ... The signature algorithm in a server CertificateVerify signature in
  TLS 1.3" (RFC 8701 §3.1); the server "MUST fail the connection if a GREASE
  value appears in ... The signature algorithm in a client CertificateVerify
  signature" (RFC 8701 §4.1). The receiver may have offered the value (§3.1,
  §4.1). No alert is named. -/
  | grease (a : UInt8) :
      IsGrease cv.algorithm →
      CertificateVerifyFault ctx cv .must a

/- RFC text (verbatim):
RFC 8446 4.4.3:
      struct {
          SignatureScheme algorithm;
          opaque signature<0..2^16-1>;
      } CertificateVerify;

RFC 8446 6:
   Note: TLS defines two generic alerts (see Section 6) to use upon
   failure to parse a message.  Peers which receive a message which
   cannot be parsed according to the syntax (e.g., have a length
   extending beyond the message boundary or contain an out-of-range
   length) MUST terminate the connection with a "decode_error" alert.
   Peers which receive a message which is syntactically correct but
   semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
   MUST terminate the connection with an "illegal_parameter" alert.
-/
def ReceivesCertificateVerify (ctx : CertificateVerifyCtx) (b : Bytes) :
    Outcome CertificateVerify → Prop :=
  Receive certificateVerifyG.Parses (CertificateVerifyFault ctx) b

end Tls
end
