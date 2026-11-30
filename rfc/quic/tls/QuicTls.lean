import Quic.Witnesses.Fixtures
import Tls.Witnesses.Fixtures

/-!
# TLS over QUIC (RFC 9001 sections 4.2, 4.4, 4.6.1, 4.8 and 8)

The rules RFC 9001 sets on the TLS handshake a QUIC endpoint runs, over the
TLS 1.3 messages of `TlsProtoSpec` (rfc/tls). The quic_transport_parameters
extension of RFC 9001 8.2 is stated in `TlsProtoSpec` (`Transport`,
`QuicExt`, `ClientHelloFault.quicParametersMissing`); RFC 9001 6's ban on TLS
KeyUpdate is `QuicSpec.FrameViolation.tlsKeyUpdate`; CRYPTO frames in 0-RTT
packets (RFC 9001 8.3) are `QuicSpec.FrameViolation.notPermitted`.
-/

namespace QuicSpec.TlsRules

open QuicSpec

/- RFC 9001 §4.8, verbatim:

   A TLS alert is converted into a QUIC connection error.  The
   AlertDescription value is added to 0x0100 to produce a QUIC error
   code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
   [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
   CONNECTION_CLOSE frame of type 0x1c.
-/
/-- RFC 9001 4.8: "A TLS alert is converted into a QUIC connection error. The
AlertDescription value is added to 0x0100 to produce a QUIC error code from
the range reserved for CRYPTO_ERROR". -/
def alertError (alert : UInt8) : TransportError := .cryptoError alert.toNat

/- RFC 9001 §4.2, verbatim:

   Clients MUST NOT offer TLS versions older than 1.3.  A badly
   configured TLS implementation could negotiate TLS 1.2 or another
   older version of TLS.  An endpoint MUST terminate the connection if a
   version of TLS older than 1.3 is negotiated.
-/
/-- RFC 9001 4.2: "Clients MUST NOT offer TLS versions older than 1.3." A
ClientHello offers the versions of its supported_versions extension (RFC
8446 4.2.1); without that extension it offers its legacy_version, which RFC
8446 4.1.2 fixes at TLS 1.2, so the extension must be present. -/
def ClientHelloVersionsOk (ch : Tls.ClientHello) : Prop :=
  ∃ vs, Tls.ExtIs ch.exts Tls.ExtType.supportedVersions Tls.supportedVersionsCH vs ∧
    ∀ v ∈ vs, ¬ (Tls.Version.ssl30 ≤ v ∧ v < Tls.Version.tls13)

/- RFC 9001 §4.2, verbatim:

   Clients MUST NOT offer TLS versions older than 1.3.  A badly
   configured TLS implementation could negotiate TLS 1.2 or another
   older version of TLS.  An endpoint MUST terminate the connection if a
   version of TLS older than 1.3 is negotiated.
-/
/-- RFC 9001 4.2: "An endpoint MUST terminate the connection if a version of
TLS older than 1.3 is negotiated." The version a ServerHello selects (RFC
8446 4.2.1, `SelectedVersion`), or its legacy_version without the
extension. -/
def OlderVersionNegotiated (sh : Tls.ServerHello) : Prop :=
  (∃ v, Tls.SelectedVersion sh v ∧ v < Tls.Version.tls13) ∨
  ((¬ ∃ v, Tls.SelectedVersion sh v) ∧ sh.legacyVersion < Tls.Version.tls13)

/- RFC 9001 §4.4, verbatim:

   A client MUST authenticate the identity of the server.  This
   typically involves verification that the identity of the server is
   included in a certificate and that the certificate is issued by a
   trusted entity (see for example [RFC2818]).
-/
/-- RFC 9001 4.4: "A client MUST authenticate the identity of the server."
`authenticated`: the TLS layer verified the server's identity (RFC 8446
4.4.2.4); the client completes only then. -/
def ClientCompletionOk (authenticated completed : Bool) : Prop :=
  completed = true → authenticated = true

/- RFC 9001 §4.4, verbatim:

   A server MUST NOT use post-handshake client authentication (as
   defined in Section 4.6.2 of [TLS13]) because the multiplexing offered
   by QUIC prevents clients from correlating the certificate request
   with the application-level event that triggered it (see
   [HTTP2-TLS13]).  More specifically, servers MUST NOT send post-
   handshake TLS CertificateRequest messages, and clients MUST treat
   receipt of such messages as a connection error of type
   PROTOCOL_VIOLATION.
-/
/-- RFC 9001 4.4: "servers MUST NOT send post-handshake TLS
CertificateRequest messages, and clients MUST treat receipt of such messages
as a connection error of type PROTOCOL_VIOLATION." `msgType` is the type of
a handshake message sent after the handshake completed. -/
def PostHandshakeSendOk (role : Role) (msgType : UInt8) : Prop :=
  role = .server → msgType ≠ Tls.HsType.certificateRequest

/- RFC 9001 §4.4, verbatim:

   A server MUST NOT use post-handshake client authentication (as
   defined in Section 4.6.2 of [TLS13]) because the multiplexing offered
   by QUIC prevents clients from correlating the certificate request
   with the application-level event that triggered it (see
   [HTTP2-TLS13]).  More specifically, servers MUST NOT send post-
   handshake TLS CertificateRequest messages, and clients MUST treat
   receipt of such messages as a connection error of type
   PROTOCOL_VIOLATION.
-/
def PostHandshakeReceiveError (role : Role) (msgType : UInt8) : Option TransportError :=
  if role = .client ∧ msgType = Tls.HsType.certificateRequest then some .protocolViolation
  else none

/- RFC 9001 §4.6.1, verbatim:

   Servers MUST NOT send the early_data extension with a
   max_early_data_size field set to any value other than 0xffffffff.  A
   client MUST treat receipt of a NewSessionTicket that contains an
   early_data extension with any other value as a connection error of
   type PROTOCOL_VIOLATION.
-/
/-- RFC 9001 4.6.1: "Servers MUST NOT send the early_data extension with a
max_early_data_size field set to any value other than 0xffffffff. A client
MUST treat receipt of a NewSessionTicket that contains an early_data
extension with any other value as a connection error of type
PROTOCOL_VIOLATION." -/
def TicketEarlyDataOk (nst : Tls.NewSessionTicket) : Prop :=
  ∀ n, Tls.ExtIs nst.extensions Tls.ExtType.earlyData Tls.earlyDataNST n → n = 0xffffffff

/- RFC 9001 §4.6.1, verbatim:

   Servers MUST NOT send the early_data extension with a
   max_early_data_size field set to any value other than 0xffffffff.  A
   client MUST treat receipt of a NewSessionTicket that contains an
   early_data extension with any other value as a connection error of
   type PROTOCOL_VIOLATION.
-/
def TicketEarlyDataError (nst : Tls.NewSessionTicket) : Prop :=
  ∃ n, Tls.ExtIs nst.extensions Tls.ExtType.earlyData Tls.earlyDataNST n ∧ n ≠ 0xffffffff

/- RFC 9001 §8.1, verbatim:

   When using ALPN, endpoints MUST immediately close a connection (see
   Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
   alert (QUIC error code 0x0178; see Section 4.8) if an application
   protocol is not negotiated.  While [ALPN] only specifies that servers
   use this alert, QUIC clients MUST use error 0x0178 to terminate a
   connection when ALPN negotiation fails.

   An application protocol MAY restrict the QUIC versions that it can
   operate over.  Servers MUST select an application protocol compatible
   with the QUIC version that the client has selected.  The server MUST
   treat the inability to select a compatible application protocol as a
   connection error of type 0x0178 (no_application_protocol).
   Similarly, a client MUST treat the selection of an incompatible
   application protocol by a server as a connection error of type
   0x0178.
-/
/-- RFC 9001 8.1: "When using ALPN, endpoints MUST immediately close a
connection ... with a no_application_protocol TLS alert (QUIC error code
0x0178; see Section 4.8) if an application protocol is not negotiated.
While [ALPN] only specifies that servers use this alert, QUIC clients MUST
use error 0x0178 to terminate a connection when ALPN negotiation fails."
"Servers MUST select an application protocol compatible with the QUIC
version that the client has selected. The server MUST treat the inability
to select a compatible application protocol as a connection error of type
0x0178 (no_application_protocol). Similarly, a client MUST treat the
selection of an incompatible application protocol by a server as a
connection error of type 0x0178." `negotiated`: the application protocol
ALPN selected; `compatible p`: `p` operates over the QUIC version in use. -/
def AlpnOutcomeOk (negotiated : Option Tls.Bytes) (compatible : Tls.Bytes → Prop)
    (closeWith : Option TransportError) : Prop :=
  ((negotiated = none ∨ ∃ p, negotiated = some p ∧ ¬ compatible p) →
    closeWith = some (alertError Tls.Alert.noApplicationProtocol)) ∧
  (closeWith = some (alertError Tls.Alert.noApplicationProtocol) →
    negotiated = none ∨ ∃ p, negotiated = some p ∧ ¬ compatible p)

/- RFC 9001 §8.1, verbatim:

   When using ALPN, endpoints MUST immediately close a connection (see
   Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
   alert (QUIC error code 0x0178; see Section 4.8) if an application
   protocol is not negotiated.  While [ALPN] only specifies that servers
   use this alert, QUIC clients MUST use error 0x0178 to terminate a
   connection when ALPN negotiation fails.
-/
/- RFC 9001 §4.8, verbatim:

   A TLS alert is converted into a QUIC connection error.  The
   AlertDescription value is added to 0x0100 to produce a QUIC error
   code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
   [QUIC-TRANSPORT].  The resulting value is sent in a QUIC
   CONNECTION_CLOSE frame of type 0x1c.
-/
theorem no_application_protocol_code :
    (alertError Tls.Alert.noApplicationProtocol).code = 0x0178 := by decide

/- RFC 9001 §8.2, verbatim:

   The quic_transport_parameters extension is carried in the ClientHello
   and the EncryptedExtensions messages during the handshake.  Endpoints
   MUST send the quic_transport_parameters extension; endpoints that
   receive ClientHello or EncryptedExtensions messages without the
   quic_transport_parameters extension MUST close the connection with an
   error of type 0x016d (equivalent to a fatal TLS missing_extension
   alert, see Section 4.8).
-/
/-- RFC 9001 8.2: endpoints "that receive ClientHello or EncryptedExtensions
messages without the quic_transport_parameters extension MUST close the
connection with an error of type 0x016d (equivalent to a fatal TLS
missing_extension alert, see Section 4.8)." -/
theorem missing_extension_code :
    (alertError Tls.Alert.missingExtension).code = 0x016d := by decide

/- RFC 9001 §8.3, verbatim:

   Clients MUST NOT send the EndOfEarlyData message.  A server MUST
   treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
   error of type PROTOCOL_VIOLATION.
-/
/-- RFC 9001 8.3: "Clients MUST NOT send the EndOfEarlyData message." -/
def ClientMessageOk (msgType : UInt8) : Prop := msgType ≠ Tls.HsType.endOfEarlyData

/- RFC 9001 §8.4, verbatim:

   Appendix D.4 of [TLS13] describes an alteration to the TLS 1.3
   handshake as a workaround for bugs in some middleboxes.  The TLS 1.3
   middlebox compatibility mode involves setting the legacy_session_id
   field to a 32-byte value in the ClientHello and ServerHello, then
   sending a change_cipher_spec record.  Both field and record carry no
   semantic content and are ignored.

   This mode has no use in QUIC as it only applies to middleboxes that
   interfere with TLS over TCP.  QUIC also provides no means to carry a
   change_cipher_spec record.  A client MUST NOT request the use of the
   TLS 1.3 compatibility mode.  A server SHOULD treat the receipt of a
   TLS ClientHello with a non-empty legacy_session_id field as a
   connection error of type PROTOCOL_VIOLATION.
-/
/-- RFC 9001 8.4: "A client MUST NOT request the use of the TLS 1.3
compatibility mode." The mode is requested by "setting the legacy_session_id
field to a 32-byte value in the ClientHello"; a QUIC client sends it
empty. -/
def ClientHelloSessionIdOk (ch : Tls.ClientHello) : Prop := ch.legacySessionId = []

/- RFC 9001 §8.4, verbatim:

   This mode has no use in QUIC as it only applies to middleboxes that
   interfere with TLS over TCP.  QUIC also provides no means to carry a
   change_cipher_spec record.  A client MUST NOT request the use of the
   TLS 1.3 compatibility mode.  A server SHOULD treat the receipt of a
   TLS ClientHello with a non-empty legacy_session_id field as a
   connection error of type PROTOCOL_VIOLATION.
-/
/-- RFC 9001 8.4: "A server SHOULD treat the receipt of a TLS ClientHello
with a non-empty legacy_session_id field as a connection error of type
PROTOCOL_VIOLATION." -/
def SessionIdErrorRecommended (ch : Tls.ClientHello) (closeWith : Option TransportError) : Prop :=
  ch.legacySessionId ≠ [] → closeWith = some .protocolViolation

/- RFC 9001 §4.5, verbatim:

   Session resumption allows servers to link activity on the original
   connection with the resumed connection, which might be a privacy
   issue for clients.  Clients can choose not to enable resumption to
   avoid creating this correlation.  Clients SHOULD NOT reuse tickets as
   that allows entities other than the server to correlate connections;
   see Appendix C.4 of [TLS13].
-/
/-- RFC 9001 4.5: "Clients SHOULD NOT reuse tickets as that allows entities
other than the server to correlate connections". `offered`: the session
tickets a client offered, one per connection attempt, oldest first. -/
def TicketsNotReusedRecommended (offered : List Tls.Bytes) : Prop := offered.Nodup

/- RFC 9001 §5.3, verbatim:

   QUIC can use any of the cipher suites defined in [TLS13] with the
   exception of TLS_AES_128_CCM_8_SHA256.  A cipher suite MUST NOT be
   negotiated unless a header protection scheme is defined for the
   cipher suite.  This document defines a header protection scheme for
   all cipher suites defined in [TLS13] aside from
   TLS_AES_128_CCM_8_SHA256.  These cipher suites have a 16-byte
   authentication tag and produce an output 16 bytes larger than their
   input.
-/
/-- RFC 9001 5.3: "QUIC can use any of the cipher suites defined in [TLS13]
with the exception of TLS_AES_128_CCM_8_SHA256. A cipher suite MUST NOT be
negotiated unless a header protection scheme is defined for the cipher
suite." This document defines header protection for TLS_AES_128_GCM_SHA256
(0x1301), TLS_AES_256_GCM_SHA384 (0x1302), TLS_CHACHA20_POLY1305_SHA256
(0x1303) and TLS_AES_128_CCM_SHA256 (0x1304) (RFC 9001 5.4.3, 5.4.4), not for
TLS_AES_128_CCM_8_SHA256 (0x1305). -/
def NegotiatedSuiteOk (suite : UInt16) : Prop :=
  suite = 0x1301 ∨ suite = 0x1302 ∨ suite = 0x1303 ∨ suite = 0x1304

/- RFC 9001 §5.3, verbatim:

   An endpoint MUST NOT reject a ClientHello that offers a cipher suite
   that it does not support, or it would be impossible to deploy a new
   cipher suite.  This also applies to TLS_AES_128_CCM_8_SHA256.
-/
/-- RFC 9001 5.3: "An endpoint MUST NOT reject a ClientHello that offers a
cipher suite that it does not support, or it would be impossible to deploy a
new cipher suite. This also applies to TLS_AES_128_CCM_8_SHA256." A server
that accepts a ClientHello accepts it with unsupported suites added:
`accepts`, its decision on a ClientHello; `supported`, the suites it
supports. -/
def UnsupportedSuitesNotRejected (supported : UInt16 → Bool) (accepts : Tls.ClientHello → Bool) :
    Prop :=
  ∀ ch, accepts { ch with cipherSuites := ch.cipherSuites.filter supported } = true →
    accepts ch = true

end QuicSpec.TlsRules
