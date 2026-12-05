import Tls.Spec.KeyShares
import Tls.Spec.ServerHelloRetry

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.1.3:
  Upon receiving a message with type server_hello, implementations MUST
  first examine the Random value and, if it matches this value, process
  it as described in Section 4.1.4).

RFC 8446 4.1.3:
  extensions:  A list of extensions.  The ServerHello MUST only include
     extensions which are required to establish the cryptographic
     context and negotiate the protocol version.  All TLS 1.3
     ServerHello messages MUST contain the "supported_versions"
     extension.  Current ServerHello messages additionally contain
     either the "pre_shared_key" extension or the "key_share"
     extension, or both (when using a PSK with (EC)DHE key
     establishment).  Other extensions (see Section 4.2) are sent
     separately in the EncryptedExtensions message.
-/
/-- §4.1.3: rules for a client receiving a ServerHello (Random not the
HelloRetryRequest value). -/
inductive ServerHelloFault (ctx : ClientHelloCtx) (sh : ServerHello) :
    Strength → UInt8 → Prop where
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

  RFC 8446 4.1.3:
    legacy_compression_method:  A single byte which MUST have the
       value 0.
  -/
  | common {s a} : HelloCommonFault ctx sh s a → ServerHelloFault ctx sh s a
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

  RFC 8446 D.1:
    If the version chosen by the server is not supported by the client
    (or is not acceptable), the client MUST abort the handshake with a
    "protocol_version" alert.
  -/
  /-- §4.2.1, Appendix D.1: without "supported_versions" the ServerHello
  selects TLS 1.2 or older ("A server which negotiates a version of TLS
  prior to TLS 1.3 ... MUST NOT send the "supported_versions" extension"),
  and "If the version chosen by the server is not supported by the client
  (or is not acceptable), the client MUST abort the handshake with a
  "protocol_version" alert." -/
  | olderVersion :
      ¬ HasExt sh.exts ExtType.supportedVersions →
      ServerHelloFault ctx sh .must Alert.protocolVersion
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    If negotiating TLS 1.2, TLS 1.3 servers MUST set the last 8 bytes of
    their Random value to the bytes:

      44 4F 57 4E 47 52 44 01

    If negotiating TLS 1.1 or below, TLS 1.3 servers MUST, and TLS 1.2
    servers SHOULD, set the last 8 bytes of their ServerHello.Random
    value to the bytes:

      44 4F 57 4E 47 52 44 00

    TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below
    MUST check that the last 8 bytes are not equal to either of these
    values.  TLS 1.2 clients SHOULD also check that the last 8 bytes are
    not equal to the second value if the ServerHello indicates TLS 1.1 or
    below.  If a match is found, the client MUST abort the handshake with
    an "illegal_parameter" alert.  This mechanism provides limited
    protection against downgrade attacks over and above what is provided
    by the Finished exchange: because the ServerKeyExchange, a message
    present in TLS 1.2 and below, includes a signature over both random
    values, it is not possible for an active attacker to modify the

    random values without detection as long as ephemeral ciphers are
    used.  It does not provide downgrade protection when static RSA
    is used.
  -/
  /-- §4.1.3: "TLS 1.3 clients receiving a ServerHello indicating TLS 1.2
  or below MUST check that the last 8 bytes are not equal to either of
  these values. ... If a match is found, the client MUST abort the
  handshake with an "illegal_parameter" alert." -/
  | downgradeSentinel :
      ¬ HasExt sh.exts ExtType.supportedVersions →
      (sh.random.drop 24 = downgradeTls12 ∨ sh.random.drop 24 = downgradeTls11) →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    extensions:  A list of extensions.  The ServerHello MUST only include
       extensions which are required to establish the cryptographic
       context and negotiate the protocol version.  All TLS 1.3
       ServerHello messages MUST contain the "supported_versions"
       extension.  Current ServerHello messages additionally contain
       either the "pre_shared_key" extension or the "key_share"
       extension, or both (when using a PSK with (EC)DHE key
       establishment).  Other extensions (see Section 4.2) are sent
       separately in the EncryptedExtensions message.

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
      ExtBlockFault ctx.recog .sh (some (extTypes ctx.sent.exts)) sh.exts s a →
      ServerHelloFault ctx sh s a
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
    The value of selected_version in the HelloRetryRequest
    "supported_versions" extension MUST be retained in the ServerHello,
    and a client MUST abort the handshake with an "illegal_parameter"
    alert if the value changes.
  -/
  /-- §4.1.4: "The value of selected_version in the HelloRetryRequest
  "supported_versions" extension MUST be retained in the ServerHello, and
  a client MUST abort the handshake with an "illegal_parameter" alert if
  the value changes." -/
  | versionChanged (hrr : ServerHello) (v w : UInt16) :
      ctx.retry = some hrr → SelectedVersion hrr v → SelectedVersion sh w → v ≠ w →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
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
  /-- §4.1.4: "clients MUST check that the cipher suite supplied in the
  ServerHello is the same as that in the HelloRetryRequest and otherwise
  abort the handshake with an "illegal_parameter" alert." -/
  | suiteChanged (hrr : ServerHello) :
      ctx.retry = some hrr → sh.cipherSuite ≠ hrr.cipherSuite →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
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
  /-- §4.2.8: "If using (EC)DHE key establishment and a HelloRetryRequest
  containing a "key_share" extension was received by the client, the
  client MUST verify that the selected NamedGroup in the ServerHello is the
  same as that in the HelloRetryRequest. If this check fails, the client
  MUST abort the handshake with an "illegal_parameter" alert." -/
  | groupChanged (hrr : ServerHello) (g : UInt16) (e : KeyShareEntry) :
      ctx.retry = some hrr → ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
      ExtIs sh.exts ExtType.keyShare keyShareSH e → e.group ≠ g →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    extensions:  A list of extensions.  The ServerHello MUST only include
       extensions which are required to establish the cryptographic
       context and negotiate the protocol version.  All TLS 1.3
       ServerHello messages MUST contain the "supported_versions"
       extension.  Current ServerHello messages additionally contain
       either the "pre_shared_key" extension or the "key_share"
       extension, or both (when using a PSK with (EC)DHE key
       establishment).  Other extensions (see Section 4.2) are sent
       separately in the EncryptedExtensions message.

  RFC 8446 6.2:
    missing_extension:  Sent by endpoints that receive a handshake
       message not containing an extension that is mandatory to send for
       the offered TLS version or other negotiated parameters.
  -/
  /-- §4.1.3: TLS 1.3 ServerHellos "contain either the "pre_shared_key"
  extension or the "key_share" extension, or both". Without either the
  hello lacks an extension mandatory for any key exchange (§6.2
  "missing_extension"). -/
  | noKeyExchange :
      HasExt sh.exts ExtType.supportedVersions →
      ¬ HasExt sh.exts ExtType.keyShare → ¬ HasExt sh.exts ExtType.preSharedKey →
      ServerHelloFault ctx sh .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 4.2.8:
    server_share:  A single KeyShareEntry value that is in the same group
       as one of the client's shares.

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
  /-- §4.2.8: the server share "MUST be in the same group as the
  KeyShareEntry value offered by the client that the server has selected";
  a share for a group the client sent no share for is semantically invalid
  (§6). -/
  | shareNotOffered (e : KeyShareEntry) :
      ExtIs sh.exts ExtType.keyShare keyShareSH e → ¬ InClientShares ctx.sent e.group →
      ServerHelloFault ctx sh .must Alert.illegalParameter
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
  -/
  /-- §4.2.8.1, §4.2.8.2: "Peers MUST validate each other's public key";
  §6 gives "a DHE share of p - 1" as its example of "illegal_parameter". -/
  | invalidShare (e : KeyShareEntry) :
      ExtIs sh.exts ExtType.keyShare keyShareSH e → ¬ ShareValid e.group e.keyExchange →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    selected_identity:  The server's chosen identity expressed as a
       (0-based) index into the identities in the client's list.

  RFC 8446 4.2.11:
    Clients MUST verify that the server's selected_identity is within the
    range supplied by the client, that the server selected a cipher suite
    indicating a Hash associated with the PSK, and that a server
    "key_share" extension is present if required by the ClientHello
    "psk_key_exchange_modes" extension.  If these values are not
    consistent, the client MUST abort the handshake with an
    "illegal_parameter" alert.
  -/
  /-- §4.2.11: "Clients MUST verify that the server's selected_identity is
  within the range supplied by the client, that the server selected a
  cipher suite indicating a Hash associated with the PSK, and that a server
  "key_share" extension is present if required by the ClientHello
  "psk_key_exchange_modes" extension. If these values are not consistent,
  the client MUST abort the handshake with an "illegal_parameter" alert." -/
  | pskIndex (i : UInt16) :
      ExtIs sh.exts ExtType.preSharedKey preSharedKeySH i →
      (∀ o, OfferedPsksOf ctx.sent o → o.identities.length ≤ i.toNat) →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    Each PSK is associated with a single Hash algorithm.  For PSKs
    established via the ticket mechanism (Section 4.6.1), this is the KDF
    Hash algorithm on the connection where the ticket was established.
    For externally established PSKs, the Hash algorithm MUST be set when

    the PSK is established or default to SHA-256 if no such algorithm is
    defined.  The server MUST ensure that it selects a compatible PSK
    (if any) and cipher suite.

  RFC 8446 4.2.11:
    Clients MUST verify that the server's selected_identity is within the
    range supplied by the client, that the server selected a cipher suite
    indicating a Hash associated with the PSK, and that a server
    "key_share" extension is present if required by the ClientHello
    "psk_key_exchange_modes" extension.  If these values are not
    consistent, the client MUST abort the handshake with an
    "illegal_parameter" alert.
  -/
  | pskHash (i : UInt16) (h : HashAlg) :
      ExtIs sh.exts ExtType.preSharedKey preSharedKeySH i →
      ctx.pskHashes[i.toNat]? = some h → suiteHash sh.cipherSuite ≠ some h →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    Clients MUST verify that the server's selected_identity is within the
    range supplied by the client, that the server selected a cipher suite
    indicating a Hash associated with the PSK, and that a server
    "key_share" extension is present if required by the ClientHello
    "psk_key_exchange_modes" extension.  If these values are not
    consistent, the client MUST abort the handshake with an
    "illegal_parameter" alert.

  RFC 8446 4.2.9:
    psk_dhe_ke:  PSK with (EC)DHE key establishment.  In this mode, the
       client and server MUST supply "key_share" values as described in
       Section 4.2.8.
  -/
  | pskNeedsShare :
      HasExt sh.exts ExtType.preSharedKey → ¬ HasExt sh.exts ExtType.keyShare →
      ¬ OffersPskMode ctx.sent PskMode.pskKe →
      ServerHelloFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.2.9:
    psk_ke:  PSK-only key establishment.  In this mode, the server
       MUST NOT supply a "key_share" value.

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
  /-- §4.2.9: "psk_ke: PSK-only key establishment. In this mode, the server
  MUST NOT supply a "key_share" value." A share with a PSK when the client
  listed only psk_ke is semantically invalid (§6). -/
  | pskShareNotAllowed :
      HasExt sh.exts ExtType.preSharedKey → HasExt sh.exts ExtType.keyShare →
      ¬ OffersPskMode ctx.sent PskMode.pskDheKe →
      ServerHelloFault ctx sh .must Alert.illegalParameter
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
  the server." A client may send a share for a GREASE group with any
  key_exchange (§3.1), so neither `shareNotOffered` nor `invalidShare`
  covers a server share in a GREASE group. No alert is named. -/
  | greaseGroup (e : KeyShareEntry) (a : UInt8) :
      ExtIs sh.exts ExtType.keyShare keyShareSH e → IsGrease e.group →
      ServerHelloFault ctx sh .must a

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
/-- §4.2.1: version negotiation is checked before the rest of ServerHello.
Parsing its outer structure is necessary to locate the extension. The
downgrade sentinel check still applies to older-version responses (§4.1.3). -/
inductive HelloVersionFault (ctx : ClientHelloCtx) (sh : ServerHello) :
    Strength → UInt8 → Prop where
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
  | malformed (d : Bytes) :
      findExt sh.exts ExtType.supportedVersions = some d →
      ¬ supportedVersionsSH.Valid d → HelloVersionFault ctx sh .must Alert.decodeError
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
  | selected (v : UInt16) :
      SelectedVersion sh v → (¬ OffersVersion ctx.sent v ∨ v.toNat < Version.tls13.toNat) →
      HelloVersionFault ctx sh .must Alert.illegalParameter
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

  RFC 8446 D.1:
    If the version chosen by the server is not supported by the client
    (or is not acceptable), the client MUST abort the handshake with a
    "protocol_version" alert.
  -/
  | absent :
      ¬ HasExt sh.exts ExtType.supportedVersions →
      HelloVersionFault ctx sh .must Alert.protocolVersion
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
  -/
  | retryAbsent :
      sh.IsRetry → ¬ HasExt sh.exts ExtType.supportedVersions →
      HelloVersionFault ctx sh .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 4.1.3:
    If negotiating TLS 1.2, TLS 1.3 servers MUST set the last 8 bytes of
    their Random value to the bytes:

      44 4F 57 4E 47 52 44 01

    If negotiating TLS 1.1 or below, TLS 1.3 servers MUST, and TLS 1.2
    servers SHOULD, set the last 8 bytes of their ServerHello.Random
    value to the bytes:

      44 4F 57 4E 47 52 44 00

    TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below
    MUST check that the last 8 bytes are not equal to either of these
    values.  TLS 1.2 clients SHOULD also check that the last 8 bytes are
    not equal to the second value if the ServerHello indicates TLS 1.1 or
    below.  If a match is found, the client MUST abort the handshake with
    an "illegal_parameter" alert.  This mechanism provides limited
    protection against downgrade attacks over and above what is provided
    by the Finished exchange: because the ServerKeyExchange, a message
    present in TLS 1.2 and below, includes a signature over both random
    values, it is not possible for an active attacker to modify the

    random values without detection as long as ephemeral ciphers are
    used.  It does not provide downgrade protection when static RSA
    is used.
  -/
  | downgrade :
      ¬ HasExt sh.exts ExtType.supportedVersions → ¬ sh.IsRetry →
      (sh.random.drop 24 = downgradeTls12 ∨ sh.random.drop 24 = downgradeTls11) →
      HelloVersionFault ctx sh .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 D.5:
    Implementations MUST NOT send a ClientHello.legacy_version or
    ServerHello.legacy_version set to 0x0300 or less.  Any endpoint
    receiving a Hello message with ClientHello.legacy_version or
    ServerHello.legacy_version set to 0x0300 MUST abort the handshake
    with a "protocol_version" alert.
  -/
  /-- Appendix D.5 explicitly rejects the SSL 3.0 hello value. -/
  | ssl3 : sh.legacyVersion = Version.ssl30 → HelloVersionFault ctx sh .must Alert.protocolVersion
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
  /-- RFC 8701 §3.1, as `HelloCommonFault.greaseVersion`. -/
  | grease (v : UInt16) (a : UInt8) :
      SelectedVersion sh v → IsGrease v → HelloVersionFault ctx sh .must a

/- RFC text (verbatim):
RFC 8446 4.1.3:
  Upon receiving a message with type server_hello, implementations MUST
  first examine the Random value and, if it matches this value, process
  it as described in Section 4.1.4).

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
/-- A client receiving the bytes of a server_hello body: §4.1.3 "Upon
receiving a message with type server_hello, implementations MUST first
examine the Random value and, if it matches this value, process it as
described in Section 4.1.4". -/
def ClientReceivesServerHello (ctx : ClientHelloCtx) (b : Bytes) :
    Outcome ServerHello → Prop :=
  Receive serverHelloG.Parses
    (fun sh s a => HelloVersionFault ctx sh s a ∨
      ((∀ error, ¬ HelloVersionFault ctx sh .must error) ∧
        ((sh.IsRetry ∧ RetryFault ctx sh s a) ∨
         (¬ sh.IsRetry ∧ ServerHelloFault ctx sh s a)))) b

end Tls
end
