import Tls.Spec.ClientHelloContext
import Tls.Spec.ExtensionBlockRules
import Tls.Spec.KeyShares

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.1.2:
  cipher_suites:  A list of the symmetric cipher options supported by
     the client, specifically the record protection algorithm
     (including secret key length) and a hash to be used with HKDF, in
     descending order of client preference.  Values are defined in
     Appendix B.4.  If the list contains cipher suites that the server
     does not recognize, support, or wish to use, the server MUST
     ignore those cipher suites and process the remaining ones as
     usual.  If the client is attempting a PSK key establishment, it
     SHOULD advertise at least one cipher suite indicating a Hash
     associated with the PSK.

RFC 8446 4.1.2:
  extensions:  Clients request extended functionality from servers by
     sending data in the extensions field.  The actual "Extension"
     format is defined in Section 4.2.  In TLS 1.3, the use of certain
     extensions is mandatory, as functionality has moved into
     extensions to preserve ClientHello compatibility with previous
     versions of TLS.  Servers MUST ignore unrecognized extensions.

RFC 8446 4.2.1:
  If this extension is present in the ClientHello, servers MUST NOT use
  the ClientHello.legacy_version value for version negotiation and MUST
  use only the "supported_versions" extension to determine client
  preferences.  Servers MUST only select a version of TLS present in
  that extension and MUST ignore any unknown versions that are present
  in that extension.  Note that this mechanism makes it possible to
  negotiate a version prior to TLS 1.2 if one side supports a sparse
  range.  Implementations of TLS 1.3 which choose to support prior
  versions of TLS SHOULD support TLS 1.2.  Servers MUST be prepared to
  receive ClientHellos that include this extension but do not include
  0x0304 in the list of versions.

RFC 8446 9.3:
  -  A server receiving a ClientHello MUST correctly ignore all
     unrecognized cipher suites, extensions, and other parameters.
     Otherwise, it may fail to interoperate with newer clients.  In
     TLS 1.3, a client receiving a CertificateRequest or
     NewSessionTicket MUST also ignore all unrecognized extensions.
-/
/-- §4.1.2 and the sections it points to: rules for a server receiving a
ClientHello.

Two fields of a TLS 1.3 ClientHello are fixed by the RFC but are not
receiver checks here. `legacy_version` "MUST be set to 0x0303", but §4.2.1
says "If this extension is present in the ClientHello, servers MUST NOT use
the ClientHello.legacy_version value for version negotiation", so the only
rule on it is Appendix D.5's (0x0300). Offer lists (cipher suites, groups,
signature schemes, versions, PSK modes) may hold values the server does not
know; §3.5, §4.1.2, §4.2.1 and §9.3 make the server ignore those, and the
list order rules (SHA-1 schemes last, shares in group order) are sender
rules, except where §4.2.8 explicitly lets the server check. -/
inductive ClientHelloFault (ctx : ServerHelloCtx) (ch : ClientHello) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 D.5:
    Implementations MUST NOT send a ClientHello.legacy_version or
    ServerHello.legacy_version set to 0x0300 or less.  Any endpoint
    receiving a Hello message with ClientHello.legacy_version or
    ServerHello.legacy_version set to 0x0300 MUST abort the handshake
    with a "protocol_version" alert.
  -/
  /-- Appendix D.5: "Any endpoint receiving a Hello message with
  ClientHello.legacy_version or ServerHello.legacy_version set to 0x0300
  MUST abort the handshake with a "protocol_version" alert." -/
  | legacySsl3 :
      ch.legacyVersion = Version.ssl30 →
      ClientHelloFault ctx ch .must Alert.protocolVersion
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
    All versions of TLS allow an extensions field to optionally follow
    the compression_methods field.  TLS 1.3 ClientHello messages always
    contain extensions (minimally "supported_versions", otherwise, they
    will be interpreted as TLS 1.2 ClientHello messages).  However,
    TLS 1.3 servers might receive ClientHello messages without an
    extensions field from prior versions of TLS.  The presence of
    extensions can be detected by determining whether there are bytes
    following the compression_methods field at the end of the
    ClientHello.  Note that this method of detecting optional data
    differs from the normal TLS method of having a variable-length field,
    but it is used for compatibility with TLS before extensions were
    defined.  TLS 1.3 servers will need to perform this check first and
    only attempt to negotiate TLS 1.3 if the "supported_versions"
    extension is present.  If negotiating a version of TLS prior to 1.3,
    a server MUST check that the message either contains no data after
    legacy_compression_methods or that it contains a valid extensions
    block with no data following.  If not, then it MUST abort the
    handshake with a "decode_error" alert.

  RFC 8446 4.2.1:
    If this extension is present in the ClientHello, servers MUST NOT use
    the ClientHello.legacy_version value for version negotiation and MUST
    use only the "supported_versions" extension to determine client
    preferences.  Servers MUST only select a version of TLS present in
    that extension and MUST ignore any unknown versions that are present
    in that extension.  Note that this mechanism makes it possible to
    negotiate a version prior to TLS 1.2 if one side supports a sparse
    range.  Implementations of TLS 1.3 which choose to support prior
    versions of TLS SHOULD support TLS 1.2.  Servers MUST be prepared to
    receive ClientHellos that include this extension but do not include
    0x0304 in the list of versions.

  RFC 8446 D.2:
    A TLS server can also receive a ClientHello indicating a version
    number smaller than its highest supported version.  If the
    "supported_versions" extension is present, the server MUST negotiate
    using that extension as described in Section 4.2.1.  If the
    "supported_versions" extension is not present, the server MUST
    negotiate the minimum of ClientHello.legacy_version and TLS 1.2.  For
    example, if the server supports TLS 1.0, 1.1, and 1.2, and
    legacy_version is TLS 1.0, the server will proceed with a TLS 1.0
    ServerHello.  If the "supported_versions" extension is absent and the
    server only supports versions greater than
    ClientHello.legacy_version, the server MUST abort the handshake with
    a "protocol_version" alert.

  RFC 8446 6.2:
    protocol_version:  The protocol version the peer has attempted to
       negotiate is recognized but not supported (see Appendix D).
  -/
  /-- §4.2.1, §4.1.2, Appendix D.2: without "supported_versions" listing
  0x0304 the client is not offering TLS 1.3 (§4.1.2: TLS 1.3 servers "only
  attempt to negotiate TLS 1.3 if the "supported_versions" extension is
  present"; §4.2.1: "Servers MUST only select a version of TLS present in
  that extension"), and a TLS 1.3-only server has no version to offer:
  "protocol_version: The protocol version the peer has attempted to
  negotiate is recognized but not supported" (§6.2; Appendix D.2). -/
  | noTls13 :
      ¬ AttemptsTls13 ch →
      ClientHelloFault ctx ch .must Alert.protocolVersion
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
    struct {
        ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
        Random random;
        opaque legacy_session_id<0..32>;
        CipherSuite cipher_suites<2..2^16-2>;
        opaque legacy_compression_methods<1..2^8-1>;
        Extension extensions<8..2^16-1>;
    } ClientHello;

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
  /-- §4.1.2 `Extension extensions<8..2^16-1>` for a TLS 1.3 ClientHello:
  an out-of-range length (§6: decode_error). -/
  | extensionsTooShort :
      AttemptsTls13 ch → (extBlockBytes ch.exts).length < 8 →
      ClientHelloFault ctx ch .must Alert.decodeError
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
    legacy_compression_methods:  Versions of TLS before 1.3 supported
       compression with the list of supported compression methods being
       sent in this field.  For every TLS 1.3 ClientHello, this vector
       MUST contain exactly one byte, set to zero, which corresponds to
       the "null" compression method in prior versions of TLS.  If a
       TLS 1.3 ClientHello is received with any other value in this
       field, the server MUST abort the handshake with an
       "illegal_parameter" alert.  Note that TLS 1.3 servers might
       receive TLS 1.2 or prior ClientHellos which contain other
       compression methods and (if negotiating such a prior version) MUST
       follow the procedures for the appropriate prior version of TLS.
  -/
  /-- §4.1.2: "If a TLS 1.3 ClientHello is received with any other value
  in this field, the server MUST abort the handshake with an
  "illegal_parameter" alert." -/
  | compression :
      AttemptsTls13 ch → ch.legacyCompressionMethods ≠ [0] →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
    extensions:  Clients request extended functionality from servers by
       sending data in the extensions field.  The actual "Extension"
       format is defined in Section 4.2.  In TLS 1.3, the use of certain
       extensions is mandatory, as functionality has moved into
       extensions to preserve ClientHello compatibility with previous
       versions of TLS.  Servers MUST ignore unrecognized extensions.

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
  /-- §4.2: rules on the extension block. -/
  | block {s a} :
      ExtBlockFault ctx.recog .ch none ch.exts s a →
      ClientHelloFault ctx ch s a
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    The "pre_shared_key" extension MUST be the last extension in the
    ClientHello (this facilitates implementation as described below).
    Servers MUST check that it is the last extension and otherwise fail
    the handshake with an "illegal_parameter" alert.
  -/
  /-- §4.2.11: "Servers MUST check that it is the last extension and
  otherwise fail the handshake with an "illegal_parameter" alert." -/
  | pskNotLast :
      HasExt ch.exts ExtType.preSharedKey →
      (ch.exts.getLast?.map (·.etype)) ≠ some ExtType.preSharedKey →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.9:
    A client MUST provide a "psk_key_exchange_modes" extension if it
    offers a "pre_shared_key" extension.  If clients offer
    "pre_shared_key" without a "psk_key_exchange_modes" extension,
    servers MUST abort the handshake.  Servers MUST NOT select a key
    exchange mode that is not listed by the client.  This extension also
    restricts the modes for use with PSK resumption.  Servers SHOULD NOT
    send NewSessionTicket with tickets that are not compatible with the
    advertised modes; however, if a server does so, the impact will just
    be that the client's attempts at resumption fail.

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

  RFC 8446 6.2:
    missing_extension:  Sent by endpoints that receive a handshake
       message not containing an extension that is mandatory to send for
       the offered TLS version or other negotiated parameters.
  -/
  /-- §4.2.9: "If clients offer "pre_shared_key" without a
  "psk_key_exchange_modes" extension, servers MUST abort the handshake."
  No alert is named; §6.2 describes "missing_extension", the alert the
  server SHOULD send (`pskWithoutModesOtherAlert` for any other). -/
  | pskWithoutModes :
      HasExt ch.exts ExtType.preSharedKey → ¬ HasExt ch.exts ExtType.pskKeyExchangeModes →
      ClientHelloFault ctx ch .must Alert.missingExtension
  /- RFC text (verbatim):
RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.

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

RFC 8446 6.2:
   missing_extension:  Sent by endpoints that receive a handshake
      message not containing an extension that is mandatory to send for
      the offered TLS version or other negotiated parameters.
  -/
  /-- §4.2.9 with §6.2: the abort is a MUST, the alert only a SHOULD. Any
  other error alert conforms to the MUST rules, not to the SHOULD rules. -/
  | pskWithoutModesOtherAlert (a : UInt8) :
      HasExt ch.exts ExtType.preSharedKey → ¬ HasExt ch.exts ExtType.pskKeyExchangeModes →
      a ≠ Alert.missingExtension →
      ClientHelloFault ctx ch .shouldNot a
  /- RFC text (verbatim):
  RFC 8446 9.2:
    A client is considered to be attempting to negotiate using this
    specification if the ClientHello contains a "supported_versions"
    extension with 0x0304 contained in its body.  Such a ClientHello
    message MUST meet the following requirements:

  RFC 8446 9.2:
    -  If not containing a "pre_shared_key" extension, it MUST contain
       both a "signature_algorithms" extension and a "supported_groups"
       extension.

  RFC 8446 9.2:
    Servers receiving a ClientHello which does not conform to these
    requirements MUST abort the handshake with a "missing_extension"
    alert.
  -/
  /-- §9.2: "If not containing a "pre_shared_key" extension, it MUST
  contain both a "signature_algorithms" extension and a "supported_groups"
  extension." ... "Servers receiving a ClientHello which does not conform
  to these requirements MUST abort the handshake with a
  "missing_extension" alert." -/
  | missingSigOrGroups :
      AttemptsTls13 ch → ¬ HasExt ch.exts ExtType.preSharedKey →
      (¬ HasExt ch.exts ExtType.signatureAlgorithms ∨
        ¬ HasExt ch.exts ExtType.supportedGroups) →
      ClientHelloFault ctx ch .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 9.2:
    A client is considered to be attempting to negotiate using this
    specification if the ClientHello contains a "supported_versions"
    extension with 0x0304 contained in its body.  Such a ClientHello
    message MUST meet the following requirements:

  RFC 8446 9.2:
    -  If containing a "supported_groups" extension, it MUST also contain
       a "key_share" extension, and vice versa.  An empty
       KeyShare.client_shares vector is permitted.

  RFC 8446 9.2:
    Servers receiving a ClientHello which does not conform to these
    requirements MUST abort the handshake with a "missing_extension"
    alert.
  -/
  /-- §9.2: "If containing a "supported_groups" extension, it MUST also
  contain a "key_share" extension, and vice versa." -/
  | groupsSharesMismatch :
      AttemptsTls13 ch →
      (HasExt ch.exts ExtType.supportedGroups ↔ ¬ HasExt ch.exts ExtType.keyShare) →
      ClientHelloFault ctx ch .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
    When a PSK is used and early data is allowed for that PSK, the client
    can send Application Data in its first flight of messages.  If the
    client opts to do so, it MUST supply both the "pre_shared_key" and
    "early_data" extensions.

  RFC 8446 6.2:
    missing_extension:  Sent by endpoints that receive a handshake
       message not containing an extension that is mandatory to send for
       the offered TLS version or other negotiated parameters.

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
  /-- §4.2.10: a client sending early data "MUST supply both the
  "pre_shared_key" and "early_data" extensions". The hello lacks an
  extension mandatory for what it negotiates (§6.2 "missing_extension"),
  and is semantically invalid (§6 "illegal_parameter"). -/
  | earlyDataWithoutPsk (a : UInt8) :
      HasExt ch.exts ExtType.earlyData → ¬ HasExt ch.exts ExtType.preSharedKey →
      (a = Alert.missingExtension ∨ a = Alert.illegalParameter) →
      ClientHelloFault ctx ch .must a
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
  /-- RFC 9001 §8.2: "endpoints that receive ClientHello or
  EncryptedExtensions messages without the quic_transport_parameters
  extension MUST close the connection with an error of type 0x016d
  (equivalent to a fatal TLS missing_extension alert, see Section 4.8)",
  for a handshake carried by QUIC. -/
  | quicParametersMissing :
      ctx.transport = .quic → ¬ HasExt ch.exts ExtType.quicTransportParameters →
      ClientHelloFault ctx ch .must Alert.missingExtension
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
      HasExt ch.exts ExtType.quicTransportParameters →
      ClientHelloFault ctx ch .must Alert.unsupportedExtension
  /- RFC text (verbatim):
  RFC 8446 4.2.8:
    This vector MAY be empty if the client is requesting a
    HelloRetryRequest.  Each KeyShareEntry value MUST correspond to a
    group offered in the "supported_groups" extension and MUST appear in
    the same order.  However, the values MAY be a non-contiguous subset
    of the "supported_groups" extension and MAY omit the most preferred
    groups.  Such a situation could arise if the most preferred groups
    are new and unlikely to be supported in enough places to make
    pregenerating key shares for them efficient.

  RFC 8446 4.2.8:
    Clients can offer as many KeyShareEntry values as the number of
    supported groups it is offering, each representing a single set of
    key exchange parameters.  For instance, a client might offer shares
    for several elliptic curves or multiple FFDHE groups.  The
    key_exchange values for each KeyShareEntry MUST be generated
    independently.  Clients MUST NOT offer multiple KeyShareEntry values
    for the same group.  Clients MUST NOT offer any KeyShareEntry values
    for groups not listed in the client's "supported_groups" extension.
    Servers MAY check for violations of these rules and abort the
    handshake with an "illegal_parameter" alert if one is violated.
  -/
  /-- §4.2.8: "Clients MUST NOT offer multiple KeyShareEntry values for
  the same group. Clients MUST NOT offer any KeyShareEntry values for
  groups not listed in the client's "supported_groups" extension." and the
  order rule. "Servers MAY check for violations of these rules and abort
  the handshake with an "illegal_parameter" alert if one is violated." -/
  | shareRules (ks : List KeyShareEntry) (gs : List UInt16) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks →
      ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs →
      (¬ (ks.map (·.group)).Nodup ∨ ¬ SharesFollowGroups ks gs) →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.8:
    Clients can offer as many KeyShareEntry values as the number of
    supported groups it is offering, each representing a single set of
    key exchange parameters.  For instance, a client might offer shares
    for several elliptic curves or multiple FFDHE groups.  The
    key_exchange values for each KeyShareEntry MUST be generated
    independently.  Clients MUST NOT offer multiple KeyShareEntry values
    for the same group.  Clients MUST NOT offer any KeyShareEntry values
    for groups not listed in the client's "supported_groups" extension.
    Servers MAY check for violations of these rules and abort the
    handshake with an "illegal_parameter" alert if one is violated.
  -/
  /-- §4.2.8 (same "MAY check"), when "supported_groups" is absent: every
  share is for a group not listed. -/
  | sharesWithoutGroups (ks : List KeyShareEntry) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks → ks ≠ [] →
      ¬ HasExt ch.exts ExtType.supportedGroups →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.8.1:
    Peers MUST validate each other's public key Y by ensuring that 1 < Y
    < p-1.  This check ensures that the remote peer is properly behaved
    and isn't forcing the local system into a small subgroup.

  RFC 8446 4.2.8.2:
    For the curves secp256r1, secp384r1, and secp521r1, peers MUST
    validate each other's public value Q by ensuring that the point is a
    valid point on the elliptic curve.  The appropriate validation
    procedures are defined in Section 4.3.7 of [ECDSA] and alternatively
    in Section 5.6.2.3 of [KEYAGREEMENT].  This process consists of three
    steps: (1) verify that Q is not the point at infinity (O), (2) verify
    that for Q = (x, y) both integers x and y are in the correct
    interval, and (3) ensure that (x, y) is a correct solution to the
    elliptic curve equation.  For these curves, implementors do not need
    to verify membership in the correct subgroup.

  RFC 8446 4.2.8.2:
    For X25519 and X448, the contents of the public value are the byte
    string inputs and outputs of the corresponding functions defined in
    [RFC7748]: 32 bytes for X25519 and 56 bytes for X448.

  RFC 8446 6:
    Note: TLS defines two generic alerts (see Section 6) to use upon
    failure to parse a message.  Peers which receive a message which
    cannot be parsed according to the syntax (e.g., have a length
    extending beyond the message boundary or contain an out-of-range
    length) MUST terminate the connection with a "decode_error" alert.
    Peers which receive a message which is syntactically correct but
    semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
    MUST terminate the connection with an "illegal_parameter" alert.

  RFC 8446 4.2.8:
    If using (EC)DHE key establishment, servers offer exactly one
    KeyShareEntry in the ServerHello.  This value MUST be in the same
    group as the KeyShareEntry value offered by the client that the
    server has selected for the negotiated key exchange.  Servers
    MUST NOT send a KeyShareEntry for any group not indicated in the
    client's "supported_groups" extension and MUST NOT send a
    KeyShareEntry when using the "psk_ke" PskKeyExchangeMode.  If using
    (EC)DHE key establishment and a HelloRetryRequest containing a
    "key_share" extension was received by the client, the client MUST
    verify that the selected NamedGroup in the ServerHello is the same as
    that in the HelloRetryRequest.  If this check fails, the client MUST
    abort the handshake with an "illegal_parameter" alert.
  -/
  /-- §4.2.8.1 "Peers MUST validate each other's public key Y by ensuring
  that 1 < Y < p-1", §4.2.8.2 "peers MUST validate each other's public
  value Q by ensuring that the point is a valid point on the elliptic
  curve", and the X25519/X448 lengths; §6 gives "a DHE share of p - 1" as
  its example of "illegal_parameter". A server uses only the share of the
  group it selects, and which group that is is its choice (§4.2.8), so
  here, where that choice is not yet made, rejecting an invalid share is
  allowed. That the server never uses an invalid share, and so must abort
  when every choice open to it would, is stated by `ServerHelloOk`
  (`ClientShareValid`) and `ServerAbort.invalidShare`. `ShareValid` holds
  of any value for a group outside §4.2.7, so this fires only for groups
  the RFC defines. -/
  | invalidShare (ks : List KeyShareEntry) (e : KeyShareEntry) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks → e ∈ ks →
      ¬ ShareValid e.group e.keyExchange →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    binders:  A series of HMAC values, one for each value in the
       identities list and in the same order, computed as described
       below.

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
  /-- §4.2.11: binders are "one for each value in the identities list";
  a count mismatch is semantically invalid (§6). -/
  | binderCount (o : OfferedPsks) :
      OfferedPsksOf ch o → o.binders.length ≠ o.identities.length →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.2:
    When sending a HelloRetryRequest, the server MAY provide a "cookie"
    extension to the client (this is an exception to the usual rule that
    the only extensions that may be sent are those that appear in the
    ClientHello).  When sending the new ClientHello, the client MUST copy
    the contents of the extension received in the HelloRetryRequest into
    a "cookie" extension in the new ClientHello.  Clients MUST NOT use
    cookies in their initial ClientHello in subsequent connections.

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
  /-- §4.2.2: "Clients MUST NOT use cookies in their initial ClientHello in
  subsequent connections." A server that sent no HelloRetryRequest on this
  connection and keeps state sees a cookie it never issued. -/
  | unrequestedCookie :
      ctx.retry = none → ctx.stateless = false → HasExt ch.exts ExtType.cookie →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /- RFC text (verbatim):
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
  /-- §4.1.2: the second ClientHello must be the first one with only the
  listed changes; a server holding both sees any other change as a
  semantically invalid message (§6). The server can tell a removed PSK
  was compatible with its cipher suite only for an identity it knows, so
  from its view any other identity may have been removed. -/
  | badRetry (ch1 : ClientHello) (hrr : ServerHello) :
      ctx.retry = some (ch1, hrr) →
      ¬ RetryHelloOk
          (fun _ i => ∀ h, ctx.knownPskHash i.identity = some h →
            suiteHash hrr.cipherSuite ≠ some h)
          ch1 hrr ch →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 6066 3:
    The ServerNameList MUST NOT contain more than one name of the same
    name_type.  If the server understood the ClientHello extension but
    does not recognize the server name, the server SHOULD take one of two
    actions: either abort the handshake by sending a fatal-level
    unrecognized_name(112) alert or continue the handshake.  It is NOT
    RECOMMENDED to send a warning-level unrecognized_name(112) alert,
    because the client's behavior in response to warning-level alerts is
    unpredictable.  If there is a mismatch between the server name used
    by the client application and the server name of the credential
    chosen by the server, this mismatch will become apparent when the
    client application performs the server endpoint identification, at
    which point the client application will have to decide whether to
    proceed with the communication.  TLS implementations are encouraged
    to make information available to application callers about warning-
    level alerts that were received or sent during a TLS handshake.  Such
    information can be useful for diagnostic purposes.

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
  /-- RFC 6066 §3: "The ServerNameList MUST NOT contain more than one name
  of the same name_type." Semantically invalid (§6). -/
  | duplicateNameType (ns : List ServerName) :
      ExtIs ch.exts ExtType.serverName serverNameListG ns →
      ¬ (ns.map (·.nameType)).Nodup →
      ClientHelloFault ctx ch .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 6066 3:
    "HostName" contains the fully qualified DNS hostname of the server,
    as understood by the client.  The hostname is represented as a byte
    string using ASCII encoding without a trailing dot.  This allows the
    support of internationalized domain names through the use of A-labels
    defined in [RFC5890].  DNS hostnames are case-insensitive.  The
    algorithm to compare hostnames is described in [RFC5890], Section
    2.3.2.4.

  RFC 6066 3:
    Literal IPv4 and IPv6 addresses are not permitted in "HostName".

  RFC 6066 3:
    Currently, the only server names supported are DNS hostnames;
    however, this does not imply any dependency of TLS on DNS, and other
    name types may be added in the future (by an RFC that updates this
    document).  The data structure associated with the host_name NameType
    is a variable-length vector that begins with a 16-bit length.  For
    backward compatibility, all future data structures associated with
    new NameTypes MUST begin with a 16-bit length field.  TLS MAY treat
    provided server names as opaque data and pass the names and types to
    the application.
  -/
  /-- RFC 6066 §3: "Literal IPv4 and IPv6 addresses are not permitted in
  "HostName""; a HostName is an ASCII DNS hostname with no trailing dot.
  A malformed name is distinct from a valid name that is not configured
  on the server. RFC 6066 explicitly permits treating names as opaque
  data for the application, so this is an optional receiver check. -/
  | badHostName (ns : List ServerName) (n : ServerName) :
      ExtIs ch.exts ExtType.serverName serverNameListG ns → n ∈ ns →
      n.nameType = hostNameType →
      ¬ DnsHostName n.name →
      ClientHelloFault ctx ch .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 7685 3:
    The client MUST fill the padding extension completely with zero
    bytes, although the padding extension_data field may be empty.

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
  /-- RFC 7685 §3: "The client MUST fill the padding extension completely
  with zero bytes". A server that recognizes "padding" sees a non-zero
  byte as a semantically invalid field (§6). -/
  | paddingNotZero (e : Extension) :
      e ∈ ch.exts → e.etype = ExtType.padding → ctx.recog.recognized e.etype →
      ¬ PaddingBody e.data →
      ClientHelloFault ctx ch .must Alert.illegalParameter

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
/-- A server receiving the bytes of a ClientHello body. RFC 9001 §8.2
requires the error to be sent when either quic_transport_parameters rule
fires ("MUST close the connection with an error of type 0x016d", "A fatal
unsupported_extension alert MUST be sent"), so closing without an alert
is not allowed then, unlike the conditional alert wording of §6.2. -/
def ServerReceivesClientHello (ctx : ServerHelloCtx) (b : Bytes) :
    Outcome ClientHello → Prop := fun outcome =>
  Receive clientHelloG.Parses (ClientHelloFault ctx) b outcome ∧
    (outcome = .close → ∀ ch, clientHelloG.Parses b ch →
      ¬ (ctx.transport = .quic ∧ ¬ HasExt ch.exts ExtType.quicTransportParameters) ∧
      ¬ (ctx.transport = .stream ∧ ctx.quicCapable = true ∧
        HasExt ch.exts ExtType.quicTransportParameters))

end Tls
end
