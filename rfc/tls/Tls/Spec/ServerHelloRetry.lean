import Tls.Spec.ClientHelloViews
import Tls.Spec.ExtensionBlockRules

section
namespace Tls

/-! ## §4.1.3, §4.1.4 Receiving a ServerHello or HelloRetryRequest (client) -/

/- RFC text (verbatim):
RFC 8446 4.1.3:
  The server will send this message in response to a ClientHello
  message to proceed with the handshake if it is able to negotiate an
  acceptable set of handshake parameters based on the ClientHello.

RFC 8446 4.1.4:
  Upon receipt of a HelloRetryRequest, the client MUST check the
  legacy_version, legacy_session_id_echo, cipher_suite, and
  legacy_compression_method as specified in Section 4.1.3 and then
  process the extensions, starting with determining the version using
  "supported_versions".  Clients MUST abort the handshake with an
  "illegal_parameter" alert if the HelloRetryRequest would not result
  in any change in the ClientHello.  If a client receives a second
  HelloRetryRequest in the same connection (i.e., where the ClientHello
  was itself in response to a HelloRetryRequest), it MUST abort the
  handshake with an "unexpected_message" alert.
-/
/-- The client's view when a server_hello message arrives. -/
structure ClientHelloCtx where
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
  RFC 8446 4.1.3:
    legacy_session_id_echo:  The contents of the client's
       legacy_session_id field.  Note that this field is echoed even if
       the client's value corresponded to a cached pre-TLS 1.3 session
       which the server has chosen not to resume.  A client which
       receives a legacy_session_id_echo field that does not match what
       it sent in the ClientHello MUST abort the handshake with an
       "illegal_parameter" alert.

  RFC 8446 4.1.3:
    cipher_suite:  The single cipher suite selected by the server from
       the list in ClientHello.cipher_suites.  A client which receives a
       cipher suite that was not offered MUST abort the handshake with an
       "illegal_parameter" alert.
  -/
  /-- The ClientHello this message answers. -/
  sent : ClientHello
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    Upon receipt of a HelloRetryRequest, the client MUST check the
    legacy_version, legacy_session_id_echo, cipher_suite, and
    legacy_compression_method as specified in Section 4.1.3 and then
    process the extensions, starting with determining the version using
    "supported_versions".  Clients MUST abort the handshake with an
    "illegal_parameter" alert if the HelloRetryRequest would not result
    in any change in the ClientHello.  If a client receives a second
    HelloRetryRequest in the same connection (i.e., where the ClientHello
    was itself in response to a HelloRetryRequest), it MUST abort the
    handshake with an "unexpected_message" alert.
  -/
  /-- The HelloRetryRequest received earlier on this connection, if any;
  then `sent` is the second ClientHello. -/
  retry : Option ServerHello
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    Each PSK is associated with a single Hash algorithm.  For PSKs
    established via the ticket mechanism (Section 4.6.1), this is the KDF
    Hash algorithm on the connection where the ticket was established.
    For externally established PSKs, the Hash algorithm MUST be set when

    the PSK is established or default to SHA-256 if no such algorithm is
    defined.  The server MUST ensure that it selects a compatible PSK
    (if any) and cipher suite.
  -/
  /-- The hash associated with each offered PSK, in identity order
  (§4.2.11: "Each PSK is associated with a single Hash algorithm"). -/
  pskHashes : List HashAlg

/- RFC text (verbatim):
RFC 8446 4.2.1:
  struct {
      select (Handshake.msg_type) {
          case client_hello:
               ProtocolVersion versions<2..254>;

          case server_hello: /* and HelloRetryRequest */
               ProtocolVersion selected_version;
      };
  } SupportedVersions;

RFC 8446 4.2.1:
  A server which negotiates a version of TLS prior to TLS 1.3 MUST set
  ServerHello.version and MUST NOT send the "supported_versions"
  extension.  A server which negotiates TLS 1.3 MUST respond by sending
  a "supported_versions" extension containing the selected version
  value (0x0304).  It MUST set the ServerHello.legacy_version field to
  0x0303 (TLS 1.2).  Clients MUST check for this extension prior to
  processing the rest of the ServerHello (although they will have to

  parse the ServerHello in order to read the extension).  If this
  extension is present, clients MUST ignore the
  ServerHello.legacy_version value and MUST use only the
  "supported_versions" extension to determine the selected version.  If
  the "supported_versions" extension in the ServerHello contains a
  version not offered by the client or contains a version prior to
  TLS 1.3, the client MUST abort the handshake with an
  "illegal_parameter" alert.
-/
/-- §4.2.1: the version a server selects. -/
def SelectedVersion (sh : ServerHello) (v : UInt16) : Prop :=
  ExtIs sh.exts ExtType.supportedVersions supportedVersionsSH v

/- RFC text (verbatim):
RFC 8446 4.1.4:
  The server will send this message in response to a ClientHello
  message if it is able to find an acceptable set of parameters but the
  ClientHello does not contain sufficient information to proceed with
  the handshake.  As discussed in Section 4.1.3, the HelloRetryRequest
  has the same format as a ServerHello message, and the legacy_version,
  legacy_session_id_echo, cipher_suite, and legacy_compression_method
  fields have the same meaning.  However, for convenience we discuss
  "HelloRetryRequest" throughout this document as if it were a distinct
  message.

RFC 8446 4.1.4:
  Upon receipt of a HelloRetryRequest, the client MUST check the
  legacy_version, legacy_session_id_echo, cipher_suite, and
  legacy_compression_method as specified in Section 4.1.3 and then
  process the extensions, starting with determining the version using
  "supported_versions".  Clients MUST abort the handshake with an
  "illegal_parameter" alert if the HelloRetryRequest would not result
  in any change in the ClientHello.  If a client receives a second
  HelloRetryRequest in the same connection (i.e., where the ClientHello
  was itself in response to a HelloRetryRequest), it MUST abort the
  handshake with an "unexpected_message" alert.
-/
/-- Rules shared by the ServerHello and the HelloRetryRequest: §4.1.4
"Upon receipt of a HelloRetryRequest, the client MUST check the
legacy_version, legacy_session_id_echo, cipher_suite, and
legacy_compression_method as specified in Section 4.1.3". -/
inductive HelloCommonFault (ctx : ClientHelloCtx) (sh : ServerHello) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 D.5:
    Implementations MUST NOT send a ClientHello.legacy_version or
    ServerHello.legacy_version set to 0x0300 or less.  Any endpoint
    receiving a Hello message with ClientHello.legacy_version or
    ServerHello.legacy_version set to 0x0300 MUST abort the handshake
    with a "protocol_version" alert.
  -/
  /-- Appendix D.5 (legacy_version 0x0300). -/
  | legacySsl3 :
      sh.legacyVersion = Version.ssl30 →
      HelloCommonFault ctx sh .must Alert.protocolVersion
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    legacy_session_id_echo:  The contents of the client's
       legacy_session_id field.  Note that this field is echoed even if
       the client's value corresponded to a cached pre-TLS 1.3 session
       which the server has chosen not to resume.  A client which
       receives a legacy_session_id_echo field that does not match what
       it sent in the ClientHello MUST abort the handshake with an
       "illegal_parameter" alert.
  -/
  /-- §4.1.3: "A client which receives a legacy_session_id_echo field that
  does not match what it sent in the ClientHello MUST abort the handshake
  with an "illegal_parameter" alert." -/
  | sessionIdEcho :
      sh.legacySessionIdEcho ≠ ctx.sent.legacySessionId →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    cipher_suite:  The single cipher suite selected by the server from
       the list in ClientHello.cipher_suites.  A client which receives a
       cipher suite that was not offered MUST abort the handshake with an
       "illegal_parameter" alert.

  RFC 8446 4.1.4:
    A client which receives a cipher suite that was not offered MUST
    abort the handshake.  Servers MUST ensure that they negotiate the
    same cipher suite when receiving a conformant updated ClientHello (if
    the server selects the cipher suite as the first step in the
    negotiation, then this will happen automatically).  Upon receiving
    the ServerHello, clients MUST check that the cipher suite supplied in
    the ServerHello is the same as that in the HelloRetryRequest and
    otherwise abort the handshake with an "illegal_parameter" alert.
  -/
  /-- §4.1.3: "A client which receives a cipher suite that was not offered
  MUST abort the handshake with an "illegal_parameter" alert." -/
  | suiteNotOffered :
      sh.cipherSuite ∉ ctx.sent.cipherSuites →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 B.4:
    Although TLS 1.3 uses the same cipher suite space as previous
    versions of TLS, TLS 1.3 cipher suites are defined differently, only
    specifying the symmetric ciphers, and cannot be used for TLS 1.2.
    Similarly, cipher suites for TLS 1.2 and lower cannot be used with
    TLS 1.3.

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
  /-- Appendix B.4: "cipher suites for TLS 1.2 and lower cannot be used
  with TLS 1.3". A TLS 1.3 hello naming one is semantically invalid (§6). -/
  | suiteNotTls13 :
      HasExt sh.exts ExtType.supportedVersions → suiteHash sh.cipherSuite = none →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    struct {
        ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
        Random random;
        opaque legacy_session_id_echo<0..32>;
        CipherSuite cipher_suite;
        uint8 legacy_compression_method = 0;
        Extension extensions<6..2^16-1>;
    } ServerHello;

  RFC 8446 4.1.3:
    legacy_compression_method:  A single byte which MUST have the
       value 0.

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
  /-- §4.1.3: "legacy_compression_method: A single byte which MUST have
  the value 0." Semantically invalid otherwise (§6). -/
  | compression :
      sh.legacyCompressionMethod ≠ 0 →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.1:
    A server which negotiates a version of TLS prior to TLS 1.3 MUST set
    ServerHello.version and MUST NOT send the "supported_versions"
    extension.  A server which negotiates TLS 1.3 MUST respond by sending
    a "supported_versions" extension containing the selected version
    value (0x0304).  It MUST set the ServerHello.legacy_version field to
    0x0303 (TLS 1.2).  Clients MUST check for this extension prior to
    processing the rest of the ServerHello (although they will have to

    parse the ServerHello in order to read the extension).  If this
    extension is present, clients MUST ignore the
    ServerHello.legacy_version value and MUST use only the
    "supported_versions" extension to determine the selected version.  If
    the "supported_versions" extension in the ServerHello contains a
    version not offered by the client or contains a version prior to
    TLS 1.3, the client MUST abort the handshake with an
    "illegal_parameter" alert.
  -/
  /-- §4.2.1: "If the "supported_versions" extension in the ServerHello
  contains a version not offered by the client or contains a version prior
  to TLS 1.3, the client MUST abort the handshake with an
  "illegal_parameter" alert." -/
  | badSelectedVersion (v : UInt16) :
      SelectedVersion sh v → (¬ OffersVersion ctx.sent v ∨ v.toNat < Version.tls13.toNat) →
      HelloCommonFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    struct {
        ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
        Random random;
        opaque legacy_session_id_echo<0..32>;
        CipherSuite cipher_suite;
        uint8 legacy_compression_method = 0;
        Extension extensions<6..2^16-1>;
    } ServerHello;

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
  /-- §4.1.3 `Extension extensions<6..2^16-1>` for a TLS 1.3 ServerHello
  (out-of-range length, §6). -/
  | extensionsTooShort :
      HasExt sh.exts ExtType.supportedVersions → (extBlockBytes sh.exts).length < 6 →
      HelloCommonFault ctx sh .must Alert.decodeError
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
    *  A client MAY select one or more GREASE version values and
       advertise them in the "supported_versions" extension, if sent.

  RFC 8446 4.2.1:
    A server which negotiates a version of TLS prior to TLS 1.3 MUST set
    ServerHello.version and MUST NOT send the "supported_versions"
    extension.  A server which negotiates TLS 1.3 MUST respond by sending
    a "supported_versions" extension containing the selected version
    value (0x0304).  It MUST set the ServerHello.legacy_version field to
    0x0303 (TLS 1.2).  Clients MUST check for this extension prior to
    processing the rest of the ServerHello (although they will have to

    parse the ServerHello in order to read the extension).  If this
    extension is present, clients MUST ignore the
    ServerHello.legacy_version value and MUST use only the
    "supported_versions" extension to determine the selected version.  If
    the "supported_versions" extension in the ServerHello contains a
    version not offered by the client or contains a version prior to
    TLS 1.3, the client MUST abort the handshake with an
    "illegal_parameter" alert.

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
  /-- RFC 8701 §3.1: the client "MUST fail the connection if a GREASE value
  appears in ... The "version" value in a ServerHello or
  HelloRetryRequest". In TLS 1.3 that value is the selected_version
  (§4.2.1: the client "MUST ignore the ServerHello.legacy_version value").
  A client may offer GREASE versions (§3.1), so `badSelectedVersion` does
  not cover them. No alert is named. -/
  | greaseVersion (v : UInt16) (a : UInt8) :
      SelectedVersion sh v → IsGrease v →
      HelloCommonFault ctx sh .must a

/- RFC text (verbatim):
RFC 8446 4.1.4:
  The server will send this message in response to a ClientHello
  message if it is able to find an acceptable set of parameters but the
  ClientHello does not contain sufficient information to proceed with
  the handshake.  As discussed in Section 4.1.3, the HelloRetryRequest
  has the same format as a ServerHello message, and the legacy_version,
  legacy_session_id_echo, cipher_suite, and legacy_compression_method
  fields have the same meaning.  However, for convenience we discuss
  "HelloRetryRequest" throughout this document as if it were a distinct
  message.

RFC 8446 4.1.4:
  The server's extensions MUST contain "supported_versions".
  Additionally, it SHOULD contain the minimal set of extensions
  necessary for the client to generate a correct ClientHello pair.  As
  with the ServerHello, a HelloRetryRequest MUST NOT contain any
  extensions that were not first offered by the client in its
  ClientHello, with the exception of optionally the "cookie" (see
  Section 4.2.2) extension.

RFC 8446 4.1.4:
  Upon receipt of a HelloRetryRequest, the client MUST check the
  legacy_version, legacy_session_id_echo, cipher_suite, and
  legacy_compression_method as specified in Section 4.1.3 and then
  process the extensions, starting with determining the version using
  "supported_versions".  Clients MUST abort the handshake with an
  "illegal_parameter" alert if the HelloRetryRequest would not result
  in any change in the ClientHello.  If a client receives a second
  HelloRetryRequest in the same connection (i.e., where the ClientHello
  was itself in response to a HelloRetryRequest), it MUST abort the
  handshake with an "unexpected_message" alert.

RFC 8446 4.1.4:
  Otherwise, the client MUST process all extensions in the
  HelloRetryRequest and send a second updated ClientHello.  The
  HelloRetryRequest extensions defined in this specification are:

  -  supported_versions (see Section 4.2.1)

  -  cookie (see Section 4.2.2)

  -  key_share (see Section 4.2.8)
-/
/-- §4.1.4: rules for a client receiving a HelloRetryRequest. -/
inductive RetryFault (ctx : ClientHelloCtx) (hrr : ServerHello) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    Upon receipt of a HelloRetryRequest, the client MUST check the
    legacy_version, legacy_session_id_echo, cipher_suite, and
    legacy_compression_method as specified in Section 4.1.3 and then
    process the extensions, starting with determining the version using
    "supported_versions".  Clients MUST abort the handshake with an
    "illegal_parameter" alert if the HelloRetryRequest would not result
    in any change in the ClientHello.  If a client receives a second
    HelloRetryRequest in the same connection (i.e., where the ClientHello
    was itself in response to a HelloRetryRequest), it MUST abort the
    handshake with an "unexpected_message" alert.
  -/
  | common {s a} : HelloCommonFault ctx hrr s a → RetryFault ctx hrr s a
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    Upon receipt of a HelloRetryRequest, the client MUST check the
    legacy_version, legacy_session_id_echo, cipher_suite, and
    legacy_compression_method as specified in Section 4.1.3 and then
    process the extensions, starting with determining the version using
    "supported_versions".  Clients MUST abort the handshake with an
    "illegal_parameter" alert if the HelloRetryRequest would not result
    in any change in the ClientHello.  If a client receives a second
    HelloRetryRequest in the same connection (i.e., where the ClientHello
    was itself in response to a HelloRetryRequest), it MUST abort the
    handshake with an "unexpected_message" alert.
  -/
  /-- §4.1.4: "If a client receives a second HelloRetryRequest in the same
  connection (i.e., where the ClientHello was itself in response to a
  HelloRetryRequest), it MUST abort the handshake with an
  "unexpected_message" alert." -/
  | second :
      ctx.retry.isSome →
      RetryFault ctx hrr .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    The server's extensions MUST contain "supported_versions".
    Additionally, it SHOULD contain the minimal set of extensions
    necessary for the client to generate a correct ClientHello pair.  As
    with the ServerHello, a HelloRetryRequest MUST NOT contain any
    extensions that were not first offered by the client in its
    ClientHello, with the exception of optionally the "cookie" (see
    Section 4.2.2) extension.

  RFC 8446 6.2:
    missing_extension:  Sent by endpoints that receive a handshake
       message not containing an extension that is mandatory to send for
       the offered TLS version or other negotiated parameters.

  RFC 8446 D.1:
    If the version chosen by the server is not supported by the client
    (or is not acceptable), the client MUST abort the handshake with a
    "protocol_version" alert.
  -/
  /-- §4.1.4: "The server's extensions MUST contain "supported_versions"."
  Missing, the hello lacks a mandatory extension (§6.2
  "missing_extension"); it also reads as a ServerHello for TLS 1.2 or
  older, which a TLS 1.3-only client rejects with "protocol_version"
  (Appendix D.1). -/
  | noSupportedVersions (a : UInt8) :
      ¬ HasExt hrr.exts ExtType.supportedVersions →
      (a = Alert.missingExtension ∨ a = Alert.protocolVersion) →
      RetryFault ctx hrr .must a
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    The server's extensions MUST contain "supported_versions".
    Additionally, it SHOULD contain the minimal set of extensions
    necessary for the client to generate a correct ClientHello pair.  As
    with the ServerHello, a HelloRetryRequest MUST NOT contain any
    extensions that were not first offered by the client in its
    ClientHello, with the exception of optionally the "cookie" (see
    Section 4.2.2) extension.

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
      ExtBlockFault ctx.recog .hrr (some (extTypes ctx.sent.exts)) hrr.exts s a →
      RetryFault ctx hrr s a
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    Upon receipt of a HelloRetryRequest, the client MUST check the
    legacy_version, legacy_session_id_echo, cipher_suite, and
    legacy_compression_method as specified in Section 4.1.3 and then
    process the extensions, starting with determining the version using
    "supported_versions".  Clients MUST abort the handshake with an
    "illegal_parameter" alert if the HelloRetryRequest would not result
    in any change in the ClientHello.  If a client receives a second
    HelloRetryRequest in the same connection (i.e., where the ClientHello
    was itself in response to a HelloRetryRequest), it MUST abort the
    handshake with an "unexpected_message" alert.

  RFC 8446 4.1.4:
    Otherwise, the client MUST process all extensions in the
    HelloRetryRequest and send a second updated ClientHello.  The
    HelloRetryRequest extensions defined in this specification are:

    -  supported_versions (see Section 4.2.1)

    -  cookie (see Section 4.2.2)

    -  key_share (see Section 4.2.8)

  RFC 8446 4.1.2:
    When a client first connects to a server, it is REQUIRED to send the
    ClientHello as its first TLS message.  The client will also send a
    ClientHello when the server has responded to its ClientHello with a
    HelloRetryRequest.  In that case, the client MUST send the same
    ClientHello without modification, except as follows:

    -  If a "key_share" extension was supplied in the HelloRetryRequest,
       replacing the list of shares with a list containing a single
       KeyShareEntry from the indicated group.

    -  Removing the "early_data" extension (Section 4.2.10) if one was
       present.  Early data is not permitted after a HelloRetryRequest.

    -  Including a "cookie" extension if one was provided in the
       HelloRetryRequest.

    -  Updating the "pre_shared_key" extension if present by recomputing
       the "obfuscated_ticket_age" and binder values and (optionally)
       removing any PSKs which are incompatible with the server's
       indicated cipher suite.

    -  Optionally adding, removing, or changing the length of the
       "padding" extension [RFC7685].

    -  Other modifications that may be allowed by an extension defined in
       the future and present in the HelloRetryRequest.
  -/
  /-- §4.1.4: "Clients MUST abort the handshake with an "illegal_parameter"
  alert if the HelloRetryRequest would not result in any change in the
  ClientHello." The HelloRetryRequest extensions that change the
  ClientHello are "key_share" (new share) and "cookie" (§4.1.2 list);
  "supported_versions" changes nothing. -/
  | noChange :
      ¬ HasExt hrr.exts ExtType.keyShare → ¬ HasExt hrr.exts ExtType.cookie →
      ¬ HasExt ctx.sent.exts ExtType.earlyData →
      ¬ HasExt ctx.sent.exts ExtType.preSharedKey →
      RetryFault ctx hrr .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.8:
    Upon receipt of this extension in a HelloRetryRequest, the client
    MUST verify that (1) the selected_group field corresponds to a group
    which was provided in the "supported_groups" extension in the
    original ClientHello and (2) the selected_group field does not
    correspond to a group which was provided in the "key_share" extension
    in the original ClientHello.  If either of these checks fails, then
    the client MUST abort the handshake with an "illegal_parameter"
    alert.  Otherwise, when sending the new ClientHello, the client MUST

    replace the original "key_share" extension with one containing only a
    new KeyShareEntry for the group indicated in the selected_group field
    of the triggering HelloRetryRequest.
  -/
  /-- §4.2.8: "the client MUST verify that (1) the selected_group field
  corresponds to a group which was provided in the "supported_groups"
  extension in the original ClientHello and (2) the selected_group field
  does not correspond to a group which was provided in the "key_share"
  extension in the original ClientHello. If either of these checks fails,
  then the client MUST abort the handshake with an "illegal_parameter"
  alert." -/
  | badSelectedGroup (g : UInt16) :
      ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
      (¬ InClientGroups ctx.sent g ∨ InClientShares ctx.sent g) →
      RetryFault ctx hrr .must Alert.illegalParameter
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
    *  A client MAY select one or more GREASE named group values and
       advertise them in the "supported_groups" extension, if sent.  It
       MAY also send KeyShareEntry values for a subset of those selected
       in the "key_share" extension.  For each of these, the
       "key_exchange" field MAY be any value.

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
  the server." A client may list GREASE groups in "supported_groups" without
  a share (§3.1), so `badSelectedGroup` does not cover a GREASE
  selected_group. No alert is named. -/
  | greaseGroup (g : UInt16) (a : UInt8) :
      ExtIs hrr.exts ExtType.keyShare keyShareHRR g → IsGrease g →
      RetryFault ctx hrr .must a

end Tls
end
