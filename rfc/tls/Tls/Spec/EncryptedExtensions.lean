import Tls.Spec.ClientHelloViews
import Tls.Spec.ExtensionBlockRules

section
namespace Tls

/-! ## §4.3.1 Receiving EncryptedExtensions (client) -/

/- RFC text (verbatim):
RFC 8446 4.3.1:
  In all handshakes, the server MUST send the EncryptedExtensions
  message immediately after the ServerHello message.  This is the first
  message that is encrypted under keys derived from the
  server_handshake_traffic_secret.

RFC 8446 4.3.1:
  The EncryptedExtensions message contains extensions that can be
  protected, i.e., any which are not needed to establish the
  cryptographic context but which are not associated with individual
  certificates.  The client MUST check EncryptedExtensions for the
  presence of any forbidden extensions and if any are found MUST abort
  the handshake with an "illegal_parameter" alert.
-/
/-- The client's view after the ServerHello. -/
structure ClientEeCtx where
  /- RFC text (verbatim):
  RFC 8446 4.2:
    The table below indicates the messages where a given extension may
    appear, using the following notation: CH (ClientHello),
    SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
    CR (CertificateRequest), NST (NewSessionTicket), and
    HRR (HelloRetryRequest).  If an implementation receives an extension
    which it recognizes and which is not specified for the message in
    which it appears, it MUST abort the handshake with an
    "illegal_parameter" alert.

  RFC 8446 4.2:
    Implementations MUST NOT send extension responses if the remote
    endpoint did not send the corresponding extension requests, with the
    exception of the "cookie" extension in the HelloRetryRequest.  Upon
    receiving such an extension, an endpoint MUST abort the handshake
    with an "unsupported_extension" alert.
  -/
  recog : Recognition
  /- RFC text (verbatim):
  RFC 8446 4.2:
    Implementations MUST NOT send extension responses if the remote
    endpoint did not send the corresponding extension requests, with the
    exception of the "cookie" extension in the HelloRetryRequest.  Upon
    receiving such an extension, an endpoint MUST abort the handshake
    with an "unsupported_extension" alert.
  -/
  sent : ClientHello
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    If the server supplies an "early_data" extension, the client MUST
    verify that the server's selected_identity is 0.  If any other value
    is returned, the client MUST abort the handshake with an
    "illegal_parameter" alert.

  RFC 8446 4.2.10:
    In order to accept early data, the server MUST have accepted a PSK
    cipher suite and selected the first key offered in the client's
    "pre_shared_key" extension.  In addition, it MUST verify that the
    following values are the same as those associated with the
    selected PSK:
  -/
  serverHello : ServerHello
  /- RFC text (verbatim):
  RFC 9001 8.2:
    The quic_transport_parameters extension is carried in the ClientHello
    and the EncryptedExtensions messages during the handshake.  Endpoints
    MUST send the quic_transport_parameters extension; endpoints that
    receive ClientHello or EncryptedExtensions messages without the
    quic_transport_parameters extension MUST close the connection with an
    error of type 0x016d (equivalent to a fatal TLS missing_extension
    alert, see Section 4.8).

  RFC 9001 8.2:
    Endpoints MUST NOT send this extension in a TLS connection that does
    not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
    fatal unsupported_extension alert MUST be sent by an implementation
    that supports this extension if the extension is received when the
    transport is not QUIC.
  -/
  /-- RFC 9001 §8.2: what carries this connection's handshake. -/
  transport : Transport
  /- RFC text (verbatim):
  RFC 9001 8.2:
    Endpoints MUST NOT send this extension in a TLS connection that does
    not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
    fatal unsupported_extension alert MUST be sent by an implementation
    that supports this extension if the extension is received when the
    transport is not QUIC.
  -/
  /-- RFC 9001 §8.2: the client implements quic_transport_parameters. -/
  quicCapable : Bool

/- RFC text (verbatim):
RFC 8446 4.3.1:
  The EncryptedExtensions message contains extensions that can be
  protected, i.e., any which are not needed to establish the
  cryptographic context but which are not associated with individual
  certificates.  The client MUST check EncryptedExtensions for the
  presence of any forbidden extensions and if any are found MUST abort
  the handshake with an "illegal_parameter" alert.

RFC 8446 4.3.1:
  struct {
      Extension extensions<0..2^16-1>;
  } EncryptedExtensions;
-/
/-- §4.3.1: "The client MUST check EncryptedExtensions for the presence of
any forbidden extensions and if any are found MUST abort the handshake with
an "illegal_parameter" alert." -/
inductive EncryptedExtensionsFault (ctx : ClientEeCtx) (es : List Extension) :
    Strength → UInt8 → Prop where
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

  RFC 8446 4.4.2:
    The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.

  RFC 7250 4.2:
    The client_certificate_type extension in the client hello indicates
    the certificate types the client is able to provide to the server,
    when requested using a certificate_request message.  If the TLS

    server wants to request a certificate from the client (via the
    certificate_request message), it MUST include the
    client_certificate_type extension in the server hello.  This
    client_certificate_type extension in the server hello then indicates
    the type of certificates the client is requested to provide in a
    subsequent certificate payload.  The value conveyed in the
    client_certificate_type extension MUST be selected from one of the
    values provided in the client_certificate_type extension sent in the
    client hello.  The server MUST also include a certificate_request
    payload in the server hello message.

  RFC 7250 4.2:
    The server_certificate_type extension in the client hello indicates
    the types of certificates the client is able to process when provided
    by the server in a subsequent certificate payload.  If the client
    hello indicates support of raw public keys in the
    server_certificate_type extension and the server chooses to use raw
    public keys, then the TLS server MUST place the SubjectPublicKeyInfo
    structure into the Certificate payload.  With the
    server_certificate_type extension in the server hello, the TLS server
    indicates the certificate type carried in the Certificate payload.
    This additional indication enables avoiding parsing ambiguities since
    the Certificate payload may contain either the X.509 certificate or a
    SubjectPublicKeyInfo structure.  Note that only a single value is
    permitted in the server_certificate_type extension when carried in
    the server hello.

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
  /-- §4.4.2 and RFC 7250 §4.2: a selected certificate type was offered,
  and OpenPGP is forbidden in TLS 1.3. -/
  | certificateType (ext : UInt16) (t : UInt8) :
      (ext = ExtType.clientCertificateType ∨ ext = ExtType.serverCertificateType) →
      ExtIs es ext certificateTypeG t →
      (t = CertificateType.openPgp ∨
        ¬ ∃ ts, ExtIs ctx.sent.exts ext certificateTypesG ts ∧ t ∈ ts) →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2:
    Implementations MUST NOT send extension responses if the remote
    endpoint did not send the corresponding extension requests, with the
    exception of the "cookie" extension in the HelloRetryRequest.  Upon
    receiving such an extension, an endpoint MUST abort the handshake
    with an "unsupported_extension" alert.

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
      ExtBlockFault ctx.recog .ee (some (extTypes ctx.sent.exts)) es s a →
      EncryptedExtensionsFault ctx es s a
  /- RFC text (verbatim):
  RFC 8446 4.3.1:
    The EncryptedExtensions message contains extensions that can be
    protected, i.e., any which are not needed to establish the
    cryptographic context but which are not associated with individual
    certificates.  The client MUST check EncryptedExtensions for the
    presence of any forbidden extensions and if any are found MUST abort
    the handshake with an "illegal_parameter" alert.
  -/
  /-- §4.3.1, unconditionally: "The client MUST check EncryptedExtensions
  for the presence of any forbidden extensions and if any are found MUST
  abort the handshake with an "illegal_parameter" alert." The forbidden
  extensions are those the §4.2 table lists but not for EncryptedExtensions.
  This holds whether or not the client recognizes the type or sent it. -/
  | forbidden (e : Extension) :
      e ∈ es → InTable e.etype → ¬ AllowedIn .ee e.etype →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    If the server supplies an "early_data" extension, the client MUST
    verify that the server's selected_identity is 0.  If any other value
    is returned, the client MUST abort the handshake with an
    "illegal_parameter" alert.
  -/
  /-- §4.2.11: "If the server supplies an "early_data" extension, the
  client MUST verify that the server's selected_identity is 0. If any other
  value is returned, the client MUST abort the handshake with an
  "illegal_parameter" alert." -/
  | earlyDataIdentity (i : UInt16) :
      HasExt es ExtType.earlyData →
      ExtIs ctx.serverHello.exts ExtType.preSharedKey preSharedKeySH i → i ≠ 0 →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
    In order to accept early data, the server MUST have accepted a PSK
    cipher suite and selected the first key offered in the client's
    "pre_shared_key" extension.  In addition, it MUST verify that the
    following values are the same as those associated with the
    selected PSK:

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
  /-- §4.2.10: "In order to accept early data, the server MUST have
  accepted a PSK cipher suite and selected the first key offered".
  Accepting early data without a PSK is semantically invalid (§6). -/
  | earlyDataWithoutPsk :
      HasExt es ExtType.earlyData → ¬ HasExt ctx.serverHello.exts ExtType.preSharedKey →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 7301 3.1:
    Servers that receive a ClientHello containing the
    "application_layer_protocol_negotiation" extension MAY return a
    suitable protocol selection response to the client.  The server will
    ignore any protocol name that it does not recognize.  A new
    ServerHello extension type
    ("application_layer_protocol_negotiation(16)") MAY be returned to the
    client within the extended ServerHello message.  The "extension_data"
    field of the ("application_layer_protocol_negotiation(16)") extension
    is structured the same as described above for the client
    "extension_data", except that the "ProtocolNameList" MUST contain
    exactly one "ProtocolName".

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
  /-- RFC 7301: the server's ProtocolNameList "MUST contain exactly one"
  (RFC 7301 §3.1) ProtocolName, and the server "will only select a protocol if
  the client supports it" (RFC 7301 §3.2). Otherwise semantically invalid
  (§6). -/
  | alpnCount (ns : List Bytes) :
      ExtIs es ExtType.alpn protocolNameListG ns → ns.length ≠ 1 →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 7301 3.2:
    It is expected that a server will have a list of protocols that it
    supports, in preference order, and will only select a protocol if the
    client supports it.  In that case, the server SHOULD select the most
    highly preferred protocol that it supports and that is also
    advertised by the client.  In the event that the server supports no
    protocols that the client advertises, then the server SHALL respond
    with a fatal "no_application_protocol" alert.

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
  | alpnNotOffered (n : Bytes) :
      AlpnSelected es n → ¬ OffersAlpn ctx.sent n →
      EncryptedExtensionsFault ctx es .must Alert.illegalParameter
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

  RFC 8701 3.1:
    *  A client MAY select one or more GREASE ALPN identifiers and
       advertise them in the "application_layer_protocol_negotiation"
       extension, if sent.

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
  /-- RFC 8701 §3.1: "Clients MUST reject GREASE values when negotiated by
  the server." A client may offer GREASE ALPN identifiers (§3.1), so
  `alpnNotOffered` does not cover them. No alert is named. -/
  | greaseAlpn (n : Bytes) (a : UInt8) :
      AlpnSelected es n → IsGreaseAlpn n →
      EncryptedExtensionsFault ctx es .must a
  /- RFC text (verbatim):
  RFC 9001 8.2:
    The quic_transport_parameters extension is carried in the ClientHello
    and the EncryptedExtensions messages during the handshake.  Endpoints
    MUST send the quic_transport_parameters extension; endpoints that
    receive ClientHello or EncryptedExtensions messages without the
    quic_transport_parameters extension MUST close the connection with an
    error of type 0x016d (equivalent to a fatal TLS missing_extension
    alert, see Section 4.8).

  RFC 9001 4.8:
    A TLS alert is converted into a QUIC connection error.  The
    AlertDescription value is added to 0x0100 to produce a QUIC error
    code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
    [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
    CONNECTION_CLOSE frame of type 0x1c.
  -/
  /-- RFC 9001 §8.2: endpoints "that receive ClientHello or
  EncryptedExtensions messages without the quic_transport_parameters
  extension MUST close the connection with an error of type 0x016d
  (equivalent to a fatal TLS missing_extension alert". -/
  | quicParametersMissing :
      ctx.transport = .quic → ¬ HasExt es ExtType.quicTransportParameters →
      EncryptedExtensionsFault ctx es .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 9001 8.2:
    Endpoints MUST NOT send this extension in a TLS connection that does
    not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
    fatal unsupported_extension alert MUST be sent by an implementation
    that supports this extension if the extension is received when the
    transport is not QUIC.
  -/
  /-- RFC 9001 §8.2: "A fatal unsupported_extension alert MUST be sent by
  an implementation that supports this extension if the extension is
  received when the transport is not QUIC." -/
  | quicParametersOnStream :
      ctx.transport = .stream → ctx.quicCapable = true →
      HasExt es ExtType.quicTransportParameters →
      EncryptedExtensionsFault ctx es .must Alert.unsupportedExtension

/- RFC text (verbatim):
RFC 8446 6:
  Note: TLS defines two generic alerts (see Section 6) to use upon
  failure to parse a message.  Peers which receive a message which
  cannot be parsed according to the syntax (e.g., have a length
  extending beyond the message boundary or contain an out-of-range
  length) MUST terminate the connection with a "decode_error" alert.
  Peers which receive a message which is syntactically correct but
  semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
  MUST terminate the connection with an "illegal_parameter" alert.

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

RFC 9001 8.2:
  The quic_transport_parameters extension is carried in the ClientHello
  and the EncryptedExtensions messages during the handshake.  Endpoints
  MUST send the quic_transport_parameters extension; endpoints that
  receive ClientHello or EncryptedExtensions messages without the
  quic_transport_parameters extension MUST close the connection with an
  error of type 0x016d (equivalent to a fatal TLS missing_extension
  alert, see Section 4.8).

RFC 9001 8.2:
  Endpoints MUST NOT send this extension in a TLS connection that does
  not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
  fatal unsupported_extension alert MUST be sent by an implementation
  that supports this extension if the extension is received when the
  transport is not QUIC.

RFC 9001 4.8:
  A TLS alert is converted into a QUIC connection error.  The
  AlertDescription value is added to 0x0100 to produce a QUIC error
  code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
  [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
  CONNECTION_CLOSE frame of type 0x1c.
-/
/-- A client receiving the bytes of an EncryptedExtensions body. As for
the ClientHello, RFC 9001 §8.2 requires the error to be sent when either
quic_transport_parameters rule fires, so closing without an alert is not
allowed then. -/
def ClientReceivesEncryptedExtensions (ctx : ClientEeCtx) (b : Bytes) :
    Outcome (List Extension) → Prop := fun outcome =>
  Receive encryptedExtensionsG.Parses (EncryptedExtensionsFault ctx) b outcome ∧
    (outcome = .close → ∀ es, encryptedExtensionsG.Parses b es →
      ¬ (ctx.transport = .quic ∧ ¬ HasExt es ExtType.quicTransportParameters) ∧
      ¬ (ctx.transport = .stream ∧ ctx.quicCapable = true ∧
        HasExt es ExtType.quicTransportParameters))

end Tls
end
