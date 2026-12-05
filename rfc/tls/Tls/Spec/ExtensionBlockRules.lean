import Tls.Spec.ExtensionBodiesNameStatus
import Tls.Spec.ModesGreaseSentinels
import Tls.Spec.ReceiverOutcomes

section
namespace Tls

/-! ## §4.2 Rules on every extension block -/

/- RFC text (verbatim):
RFC 8446 4.2:
  struct {
      ExtensionType extension_type;
      opaque extension_data<0..2^16-1>;
  } Extension;

RFC 8446 4.1.2:
  struct {
      ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
      Random random;
      opaque legacy_session_id<0..32>;
      CipherSuite cipher_suites<2..2^16-2>;
      opaque legacy_compression_methods<1..2^8-1>;
      Extension extensions<8..2^16-1>;
  } ClientHello;
-/
/-- The bytes of an extension block, without its length field. -/
def extBlockBytes (es : List Extension) : Bytes := es.flatMap extensionG.enc

/- RFC text (verbatim):
RFC 8446 4.2:
  Extensions are generally structured in a request/response fashion,
  though some extensions are just indications with no corresponding
  response.  The client sends its extension requests in the ClientHello
  message, and the server sends its extension responses in the
  ServerHello, EncryptedExtensions, HelloRetryRequest, and Certificate
  messages.  The server sends extension requests in the
  CertificateRequest message which a client MAY respond to with a
  Certificate message.  The server MAY also send unsolicited extensions
  in the NewSessionTicket, though the client does not respond directly
  to these.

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

RFC 8446 4.1.2:
  extensions:  Clients request extended functionality from servers by
     sending data in the extensions field.  The actual "Extension"
     format is defined in Section 4.2.  In TLS 1.3, the use of certain
     extensions is mandatory, as functionality has moved into
     extensions to preserve ClientHello compatibility with previous
     versions of TLS.  Servers MUST ignore unrecognized extensions.

RFC 8446 4.3.2:
  extensions:  A set of extensions describing the parameters of the
     certificate being requested.  The "signature_algorithms" extension
     MUST be specified, and other extensions may optionally be included
     if defined for this message.  Clients MUST ignore unrecognized
     extensions.
-/
/-- §4.2, §6: rules on an extension block of message kind `k`. `offered`
is the list of extension types the peer sent in the matching request (the
ClientHello for ServerHello, HelloRetryRequest, EncryptedExtensions and the
server's Certificate; the CertificateRequest for the client's Certificate),
or `none` for messages that are not responses (ClientHello,
CertificateRequest, NewSessionTicket). -/
inductive ExtBlockFault (recog : Recognition) (k : MsgKind)
    (offered : Option (List UInt16)) (es : List Extension) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.2:
    When multiple extensions of different types are present, the
    extensions MAY appear in any order, with the exception of
    "pre_shared_key" (Section 4.2.11) which MUST be the last extension in
    the ClientHello (but can appear anywhere in the ServerHello
    extensions block).  There MUST NOT be more than one extension of the
    same type in a given extension block.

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
  /-- §4.2: "There MUST NOT be more than one extension of the same type in
  a given extension block." A violation is a syntactically correct but
  semantically invalid message (§6). -/
  | duplicate :
      ¬ NoDupExts es →
      ExtBlockFault recog k offered es .must Alert.illegalParameter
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
  -/
  /-- §4.2: "If an implementation receives an extension which it
  recognizes and which is not specified for the message in which it
  appears, it MUST abort the handshake with an illegal_parameter alert."
  An endpoint recognizes every extension type it sent itself in the
  request this message answers (`offered`), whatever its `Recognition`
  says, so such a type counts as recognized here. -/
  | notSpecifiedForMessage (e : Extension) :
      e ∈ es → InTable e.etype →
      (recog.recognized e.etype ∨ ∃ ts, offered = some ts ∧ e.etype ∈ ts) →
      ¬ AllowedIn k e.etype →
      ExtBlockFault recog k offered es .must Alert.illegalParameter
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
    decode_error:  A message could not be decoded because some field was
       out of the specified range or the length of the message was
       incorrect.  This alert is used for errors where the message does
       not conform to the formal protocol syntax.  This alert should
       never be observed in communication between proper implementations,
       except when messages were corrupted in the network.
  -/
  /-- §6: an extension body that does not parse by its grammar is a message
  that "cannot be parsed according to the syntax". As above, an in-scope
  type the endpoint sent itself is one it recognizes. -/
  | malformedBody (e : Extension) :
      e ∈ es →
      (recog.recognized e.etype ∨
        ∃ ts, offered = some ts ∧ e.etype ∈ ts ∧ InScope e.etype) →
      AllowedIn k e.etype →
      ¬ ExtBodyValid k e.etype e.data →
      ExtBlockFault recog k offered es .must Alert.decodeError
  /- RFC text (verbatim):
  RFC 8446 4.2:
    Implementations MUST NOT send extension responses if the remote
    endpoint did not send the corresponding extension requests, with the
    exception of the "cookie" extension in the HelloRetryRequest.  Upon
    receiving such an extension, an endpoint MUST abort the handshake
    with an "unsupported_extension" alert.

  RFC 8446 6.2:
    unsupported_extension:  Sent by endpoints receiving any handshake
       message containing an extension known to be prohibited for
       inclusion in the given handshake message, or including any
       extensions in a ServerHello or Certificate not first offered in
       the corresponding ClientHello or CertificateRequest.
  -/
  /-- §4.2: "Implementations MUST NOT send extension responses if the
  remote endpoint did not send the corresponding extension requests, with
  the exception of the "cookie" extension in the HelloRetryRequest. Upon
  receiving such an extension, an endpoint MUST abort the handshake with an
  unsupported_extension alert." -/
  | unsolicited (ts : List UInt16) (e : Extension) :
      offered = some ts → e ∈ es → e.etype ∉ ts →
      ¬ (k = .hrr ∧ e.etype = ExtType.cookie) →
      ExtBlockFault recog k offered es .must Alert.unsupportedExtension
  /- RFC text (verbatim):
  RFC 8446 4.4.2.1:
    Note: The status_request_v2 extension [RFC6961] is deprecated.
    TLS 1.3 servers MUST NOT act upon its presence or information in it
    when processing ClientHello messages; in particular, they MUST NOT
    send the status_request_v2 extension in the EncryptedExtensions,
    CertificateRequest, or Certificate messages.  TLS 1.3 servers MUST be
    able to process ClientHello messages that include it, as it MAY be
    sent by clients that wish to use it in earlier protocol versions.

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
  /-- §4.4.2.1: TLS 1.3 servers "MUST NOT send the status_request_v2
  extension in the EncryptedExtensions, CertificateRequest, or Certificate
  messages". A client receiving it there has a semantically invalid
  message (§6). -/
  | statusRequestV2 (e : Extension) :
      (k = .ee ∨ k = .cr ∨ k = .ct) → e ∈ es → e.etype = ExtType.statusRequestV2 →
      ExtBlockFault recog k offered es .must Alert.illegalParameter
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

  RFC 8701 3.1:
    *  A client MAY select one or more GREASE extension values and
       advertise them as extensions with varying length and contents.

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
  /-- RFC 8701: "the client MUST fail the connection if a GREASE value
  appears in any of the following: ... Any ServerHello extension ... Any
  HelloRetryRequest, EncryptedExtensions, or Certificate extension in TLS
  1.3" (RFC 8701 §3.1); "the server MUST fail the connection if a GREASE
  value appears in any of the following: ... Any Certificate extension in
  TLS 1.3" (RFC 8701 §4.1).
  This holds even when the receiver sent that GREASE type itself (§3.1, §4.1
  let it), where the §4.2 unsolicited rule would not fire. RFC 8701 names no
  alert, so any error alert may be sent (§6.2 of RFC 8446). -/
  | grease (e : Extension) (a : UInt8) :
      (k = .sh ∨ k = .hrr ∨ k = .ee ∨ k = .ct) → e ∈ es → IsGrease e.etype →
      ExtBlockFault recog k offered es .must a

end Tls
end
