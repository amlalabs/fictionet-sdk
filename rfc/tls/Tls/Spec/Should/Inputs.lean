import Tls.Spec.HandshakeMessages
import Tls.Spec.RecordContext
import X509.Spec.OcspResponse

section
namespace Tls

/-! ## Inputs the SHOULD rules refer to -/

/- No RFC rule: facts the SHOULD rules refer to that no TLS message carries; each field has its RFC text -/
/-- Facts a SHOULD rule refers to that the TLS messages do not carry. -/
structure ShouldInputs where
  /- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The "server_name" [RFC6066] and "certificate_authorities"
      extensions are used to guide certificate selection.  As servers
      MAY require the presence of the "server_name" extension, clients
      SHOULD send this extension, when applicable.

RFC 6066 3:
   It is RECOMMENDED that clients include an extension of type
   "server_name" in the client hello whenever they locate a server by a
   supported name type.
  -/
  /-- The DNS host name by which the client located the server, if any. -/
  locatedBy : Option Bytes
  /- RFC text (verbatim):
RFC 6066 3:
   If an application negotiates a server name using an application
   protocol and then upgrades to TLS, and if a server_name extension is
   sent, then the extension SHOULD contain the same name that was
   negotiated in the application protocol.  If the server_name is
   established in the TLS session handshake, the client SHOULD NOT
   attempt to request a different server name at the application layer.
  -/
  /-- A server name the application negotiated before upgrading to TLS. -/
  applicationName : Option Bytes
  /- RFC text (verbatim):
RFC 8446 4.2.11:
   In TLS versions prior to TLS 1.3, the Server Name Identification
   (SNI) value was intended to be associated with the session (Section 3
   of [RFC6066]), with the server being required to enforce that the SNI
   value associated with the session matches the one specified in the
   resumption handshake.  However, in reality the implementations were
   not consistent on which of two supplied SNI values they would use,
   leading to the consistency requirement being de facto enforced by the
   clients.  In TLS 1.3, the SNI value is always explicitly specified in
   the resumption handshake, and there is no need for the server to
   associate an SNI value with the ticket.  Clients, however, SHOULD
   store the SNI with the PSK to fulfill the requirements of
   Section 4.6.1.

RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
  -/
  /-- The SNI stored with the PSK offered at each identity index (the host
  name of the original connection, `none` inside when it sent none); the
  outer `none` when the client stored none. -/
  storedSni : Nat → Option (Option Bytes)
  /- RFC text (verbatim):
RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
  -/
  /-- An indication, "externally or by any other means", that the PSK at
  this index may resume with a different SNI value. -/
  otherSniIndicated : Nat → Bool
  /- RFC text (verbatim):
RFC 6962 3.3.1:
   Clients that support the extension SHOULD send a ClientHello
   extension with the appropriate type and empty "extension_data".
  -/
  /-- The client supports the signed_certificate_timestamp extension. -/
  supportsSct : Bool
  /- RFC text (verbatim):
RFC 8446 4.2.7:
   As of TLS 1.3, servers are permitted to send the "supported_groups"
   extension to the client.  Clients MUST NOT act upon any information
   found in "supported_groups" prior to successful completion of the
   handshake but MAY use the information learned from a successfully
   completed handshake to change what groups they use in their
   "key_share" extension in subsequent connections.  If the server has a
   group it prefers to the ones in the "key_share" extension but is
   still willing to accept the ClientHello, it SHOULD send
   "supported_groups" to update the client's view of its preferences;
   this extension SHOULD contain all groups the server supports,
   regardless of whether they are currently supported by the client.
  -/
  /-- The server's group preference: `prefers g h` when it prefers `g` to
  `h`. -/
  prefers : UInt16 → UInt16 → Prop
  /- RFC text (verbatim):
RFC 8446 4.1.4:
   The server's extensions MUST contain "supported_versions".
   Additionally, it SHOULD contain the minimal set of extensions
   necessary for the client to generate a correct ClientHello pair.  As
   with the ServerHello, a HelloRetryRequest MUST NOT contain any
   extensions that were not first offered by the client in its
   ClientHello, with the exception of optionally the "cookie" (see
   Section 4.2.2) extension.
  -/
  /-- The server needs the client to return a cookie to complete the retry. -/
  needsCookie : Bool
  /- RFC text (verbatim):
RFC 8446 4.2.11:
   Implementor's note: When session resumption is the primary use case
   of PSKs, the most straightforward way to implement the PSK/cipher
   suite matching requirements is to negotiate the cipher suite first
   and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
   not in the PSK database or encrypted with an unknown key) SHOULD
   simply be ignored.  If no acceptable PSKs are found, the server
   SHOULD perform a non-PSK handshake if possible.  If backward
   compatibility is important, client-provided, externally established
   PSKs SHOULD influence cipher suite selection.
  -/
  /-- Backward compatibility is important to the server. -/
  compatImportant : Bool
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
  -/
  /-- The PSK key exchange modes the server can resume each ticket with. -/
  ticketModes : NewSessionTicket → List UInt8
  /- RFC text (verbatim):
RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
  -/
  /-- The server's limit, in seconds, on the total lifetime of keying
  material first derived from a non-PSK handshake. -/
  lifetimeLimitSec : Nat
  /- RFC text (verbatim):
RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
  -/
  /-- The age, in seconds, of the keying material a ticket extends when the
  ticket is issued (time since its original non-PSK handshake). -/
  materialAgeSec : NewSessionTicket → Nat
  /- RFC text (verbatim):
RFC 8446 8.2:
   When implementations are freshly started, they SHOULD reject 0-RTT as
   long as any portion of their recording window overlaps the startup
   time.  Otherwise, they run the risk of accepting replays which were
   originally sent during that period.
  -/
  /-- The server's startup time, in milliseconds on its clock. -/
  startupMs : Nat
  /- RFC text (verbatim):
RFC 8446 8.2:
   When implementations are freshly started, they SHOULD reject 0-RTT as
   long as any portion of their recording window overlaps the startup
   time.  Otherwise, they run the risk of accepting replays which were
   originally sent during that period.
  -/
  /-- The server's ClientHello recording window, as the first and last
  millisecond it covers, at each time on its clock. -/
  recordingWindow : Nat → Nat × Nat
  /- RFC text (verbatim):
RFC 6066 8:
   Servers that receive a client hello containing the "status_request"
   extension MAY return a suitable certificate status response to the
   client along with their certificate.  If OCSP is requested, they
   SHOULD use the information contained in the extension when selecting
   an OCSP responder and SHOULD include request_extensions in the OCSP
   request.
  -/
  /-- The OCSP request the server made to obtain the status it staples: the
  ResponderID of the responder it asked and the extensions of its request. -/
  ocspFetch : Option (Bytes × List X509Spec.Extension)
  /- RFC text (verbatim):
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
  -/
  /-- The CertificateEntry extension types that apply to an entire chain. -/
  appliesToChain : UInt16 → Prop
  /- RFC text (verbatim):
RFC 5280 6.1:
      (a)  for all x in {1, ..., n-1}, the subject of certificate x is
           the issuer of certificate x+1;
  -/
  /-- Distinguished-name matching (RFC 5280 section 7.1). -/
  nameMatching : X509Spec.NameMatching
  /- RFC text (verbatim):
RFC 5280 6.1.3:
         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.
  -/
  /-- Certificate signature verification: algorithm, issuer key, signed
  bytes, signature. -/
  verify : X509Spec.AlgorithmIdentifier → X509Spec.SubjectPublicKeyInfo → Bytes → List Bool → Prop
  /- RFC text (verbatim):
RFC 8446 5.5:
   There are cryptographic limits on the amount of plaintext which can
   be safely encrypted under a given set of keys.  [AEAD-LIMITS]
   provides an analysis of these limits under the assumption that the
   underlying primitive (AES or ChaCha20) has no weaknesses.
   Implementations SHOULD do a key update as described in Section 4.6.3
   prior to reaching these limits.
  -/
  /-- The cipher suite each traffic key was derived for. -/
  keySuite : TrafficKey → UInt16
  /- RFC text (verbatim):
RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
  -/
  /-- The number of connections the server expects a client might use. -/
  ticketsExpected : Nat
  /- RFC text (verbatim):
RFC 8446 7.2:
   Once client_/server_application_traffic_secret_N+1 and its associated
   traffic keys have been computed, implementations SHOULD delete
   client_/server_application_traffic_secret_N and its associated
   traffic keys.
  -/
  /-- The application traffic secret of each direction (`true`: the
  server's) and generation, with its traffic keys. -/
  applicationMaterial : Bool → Nat → List Bytes

end Tls
end
