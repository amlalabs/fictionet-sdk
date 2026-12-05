import Tls.Spec.ExtensionBlockRules
import Tls.Spec.SignatureParameters

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.3.2:
  struct {
      opaque certificate_request_context<0..2^8-1>;
      Extension extensions<2..2^16-1>;
  } CertificateRequest;

RFC 8446 4.3.2:
  certificate_request_context:  An opaque string which identifies the
     certificate request and which will be echoed in the client's
     Certificate message.  The certificate_request_context MUST be
     unique within the scope of this connection (thus preventing replay
     of client CertificateVerify messages).  This field SHALL be zero
     length unless used for the post-handshake authentication exchanges
     described in Section 4.6.2.  When requesting post-handshake
     authentication, the server SHOULD make the context unpredictable
     to the client (e.g., by randomly generating it) in order to
     prevent an attacker who has temporary access to the client's
     private key from pre-computing valid CertificateVerify messages.

RFC 8446 4.3.2:
  extensions:  A set of extensions describing the parameters of the
     certificate being requested.  The "signature_algorithms" extension
     MUST be specified, and other extensions may optionally be included
     if defined for this message.  Clients MUST ignore unrecognized
     extensions.

RFC 8446 4.3.2:
  Servers which are authenticating with a PSK MUST NOT send the
  CertificateRequest message in the main handshake, though they MAY
  send it in post-handshake authentication (see Section 4.6.2) provided
  that the client has sent the "post_handshake_auth" extension (see
  Section 4.2.6).
-/
inductive CertificateRequestFault (ctx : ClientCrCtx) (cr : CertificateRequest) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    Servers which are authenticating with a PSK MUST NOT send the
    CertificateRequest message in the main handshake, though they MAY
    send it in post-handshake authentication (see Section 4.6.2) provided
    that the client has sent the "post_handshake_auth" extension (see
    Section 4.2.6).

  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.
  -/
  /-- §4.3.2: "Servers which are authenticating with a PSK MUST NOT send
  the CertificateRequest message in the main handshake"; §4: a message in
  an unexpected order gets "unexpected_message". -/
  | pskMain :
      ctx.phase = .main → ctx.pskAuth = true →
      CertificateRequestFault ctx cr .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 4.6.2:
    A client that receives a CertificateRequest message without having
    sent the "post_handshake_auth" extension MUST send an
    "unexpected_message" fatal alert.

  RFC 8446 4.2.6:
    The "post_handshake_auth" extension is used to indicate that a client
    is willing to perform post-handshake authentication (Section 4.6.2).
    Servers MUST NOT send a post-handshake CertificateRequest to clients
    which do not offer this extension.  Servers MUST NOT send this
    extension.
  -/
  /-- §4.6.2: "A client that receives a CertificateRequest message without
  having sent the "post_handshake_auth" extension MUST send an
  "unexpected_message" fatal alert." -/
  | postWithoutAuth :
      ctx.phase = .post → ¬ HasExt ctx.sent.exts ExtType.postHandshakeAuth →
      CertificateRequestFault ctx cr .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    certificate_request_context:  An opaque string which identifies the
       certificate request and which will be echoed in the client's
       Certificate message.  The certificate_request_context MUST be
       unique within the scope of this connection (thus preventing replay
       of client CertificateVerify messages).  This field SHALL be zero
       length unless used for the post-handshake authentication exchanges
       described in Section 4.6.2.  When requesting post-handshake
       authentication, the server SHOULD make the context unpredictable
       to the client (e.g., by randomly generating it) in order to
       prevent an attacker who has temporary access to the client's
       private key from pre-computing valid CertificateVerify messages.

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
  /-- §4.3.2: "This field SHALL be zero length unless used for the
  post-handshake authentication exchanges". -/
  | mainContext :
      ctx.phase = .main → cr.context ≠ [] →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    certificate_request_context:  An opaque string which identifies the
       certificate request and which will be echoed in the client's
       Certificate message.  The certificate_request_context MUST be
       unique within the scope of this connection (thus preventing replay
       of client CertificateVerify messages).  This field SHALL be zero
       length unless used for the post-handshake authentication exchanges
       described in Section 4.6.2.  When requesting post-handshake
       authentication, the server SHOULD make the context unpredictable
       to the client (e.g., by randomly generating it) in order to
       prevent an attacker who has temporary access to the client's
       private key from pre-computing valid CertificateVerify messages.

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
  /-- §4.3.2: "The certificate_request_context MUST be unique within the
  scope of this connection". -/
  | repeatedContext :
      ctx.phase = .post → cr.context ∈ ctx.earlierContexts →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    extensions:  A set of extensions describing the parameters of the
       certificate being requested.  The "signature_algorithms" extension
       MUST be specified, and other extensions may optionally be included
       if defined for this message.  Clients MUST ignore unrecognized
       extensions.

  RFC 8446 6.2:
    missing_extension:  Sent by endpoints that receive a handshake
       message not containing an extension that is mandatory to send for
       the offered TLS version or other negotiated parameters.
  -/
  /-- §4.3.2: "The "signature_algorithms" extension MUST be specified";
  §6.2 "missing_extension". -/
  | noSigAlgs :
      ¬ HasExt cr.extensions ExtType.signatureAlgorithms →
      CertificateRequestFault ctx cr .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    extensions:  A set of extensions describing the parameters of the
       certificate being requested.  The "signature_algorithms" extension
       MUST be specified, and other extensions may optionally be included
       if defined for this message.  Clients MUST ignore unrecognized
       extensions.

  RFC 8446 9.3:
    -  A server receiving a ClientHello MUST correctly ignore all
       unrecognized cipher suites, extensions, and other parameters.
       Otherwise, it may fail to interoperate with newer clients.  In
       TLS 1.3, a client receiving a CertificateRequest or
       NewSessionTicket MUST also ignore all unrecognized extensions.

  RFC 8446 4.2:
    The table below indicates the messages where a given extension may
    appear, using the following notation: CH (ClientHello),
    SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
    CR (CertificateRequest), NST (NewSessionTicket), and
    HRR (HelloRetryRequest).  If an implementation receives an extension
    which it recognizes and which is not specified for the message in
    which it appears, it MUST abort the handshake with an
    "illegal_parameter" alert.
  -/
  | block {s a} :
      ExtBlockFault ctx.recog .cr none cr.extensions s a →
      CertificateRequestFault ctx cr s a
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
  /-- §4.2.5: "Any given OID MUST NOT appear more than once in the filters
  list." Semantically invalid (§6). -/
  | duplicateOid (fs : List OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs →
      ¬ (fs.map (·.oid)).Nodup →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.5:
    -  The Extended Key Usage extension in a certificate matches the
       request when all key purpose OIDs present in the request are also
       found in the Extended Key Usage certificate extension.  The
       special anyExtendedKeyUsage OID MUST NOT be used in the request.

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
  /-- §4.2.5: "The special anyExtendedKeyUsage OID MUST NOT be used in the
  request." Semantically invalid (§6). -/
  | anyEku (fs : List OidFilter) (f : OidFilter) (oids : List Bytes) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      OidIs f.oid oidExtKeyUsage → EkuValues f.values oids →
      derAnyExtendedKeyUsage ∈ oids →
      CertificateRequestFault ctx cr .must Alert.illegalParameter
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

  RFC 8446 6:
    Note: TLS defines two generic alerts (see Section 6) to use upon
    failure to parse a message.  Peers which receive a message which
    cannot be parsed according to the syntax (e.g., have a length
    extending beyond the message boundary or contain an out-of-range
    length) MUST terminate the connection with a "decode_error" alert.
    Peers which receive a message which is syntactically correct but
    semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
    MUST terminate the connection with an "illegal_parameter" alert.

  X.690 8.19.2 to 8.19.5:
    8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
    together.
    Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
    series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
    encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
    significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
    encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
    8.19.3 The number of subidentifiers (N) shall be one less than the number of object identifier components in the object
    identifier value being encoded.
    8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
    in the object identifier value being encoded, using the formula:

                                                                   (X*40) + Y
    where X is the value of the first object identifier component and Y is the value of the second object identifier component.
         NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
         and at most 39 subsequent values from nodes reached by X = 0 and X = 1.

    8.19.5      The numerical value of the ith subidentifier, (2  i  N) is that of the (i + 1)th object identifier component.
  -/
  /-- §4.2.5, §6: OIDs and their standard values use DER syntax. -/
  | malformedOid (fs : List OidFilter) (f : OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      ¬ DerOid f.oid → CertificateRequestFault ctx cr .must Alert.decodeError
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

  RFC 8446 4.2.5:
    -  The Key Usage extension in a certificate matches the request when
       all key usage bits asserted in the request are also asserted in
       the Key Usage certificate extension.

  RFC 5280 4.2.1.3:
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
  | malformedKeyUsage (fs : List OidFilter) (f : OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      OidIs f.oid oidKeyUsage → f.values ≠ [] → ¬ (∃ bits, KeyUsageValues f.values bits) →
      CertificateRequestFault ctx cr .must Alert.decodeError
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

  RFC 8446 4.2.5:
    -  The Extended Key Usage extension in a certificate matches the
       request when all key purpose OIDs present in the request are also
       found in the Extended Key Usage certificate extension.  The
       special anyExtendedKeyUsage OID MUST NOT be used in the request.

  RFC 5280 4.2.1.12:
    ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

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
  | malformedExtendedKeyUsage (fs : List OidFilter) (f : OidFilter) :
      ctx.recog.recognized ExtType.oidFilters →
      ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → f ∈ fs →
      OidIs f.oid oidExtKeyUsage → f.values ≠ [] → ¬ (∃ oids, EkuValues f.values oids) →
      CertificateRequestFault ctx cr .must Alert.decodeError

/- RFC text (verbatim):
RFC 8446 4.6.2:
  A client that receives a CertificateRequest message without having
  sent the "post_handshake_auth" extension MUST send an
  "unexpected_message" fatal alert.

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
def ClientReceivesCertificateRequest (ctx : ClientCrCtx) (b : Bytes) :
    Outcome CertificateRequest → Prop := fun outcome =>
  Receive certificateRequestG.Parses (CertificateRequestFault ctx) b outcome ∧
    -- §4.6.2 explicitly says MUST send this fatal alert, unlike the
    -- conditional alert wording interpreted by §6.2.
    (outcome = .close → ¬ (ctx.phase = .post ∧
      ¬ HasExt ctx.sent.exts ExtType.postHandshakeAuth))

end Tls
end
