import Tls.Spec.ServerHelloOk

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.3.1:
   In all handshakes, the server MUST send the EncryptedExtensions
   message immediately after the ServerHello message.  This is the first
   message that is encrypted under keys derived from the
   server_handshake_traffic_secret.

   The EncryptedExtensions message contains extensions that can be
   protected, i.e., any which are not needed to establish the
   cryptographic context but which are not associated with individual
   certificates.  The client MUST check EncryptedExtensions for the
   presence of any forbidden extensions and if any are found MUST abort
   the handshake with an "illegal_parameter" alert.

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

RFC 8446 4.4.2.1:
   Note: The status_request_v2 extension [RFC6961] is deprecated.
   TLS 1.3 servers MUST NOT act upon its presence or information in it
   when processing ClientHello messages; in particular, they MUST NOT
   send the status_request_v2 extension in the EncryptedExtensions,
   CertificateRequest, or Certificate messages.  TLS 1.3 servers MUST be
   able to process ClientHello messages that include it, as it MAY be
   sent by clients that wish to use it in earlier protocol versions.

RFC 8446 4.2.10:
   A server which receives an "early_data" extension MUST behave in one
   of three ways:

   -  Ignore the extension and return a regular 1-RTT response.  The
      server then skips past early data by attempting to deprotect
      received records using the handshake traffic key, discarding
      records which fail deprotection (up to the configured
      max_early_data_size).  Once a record is deprotected successfully,
      it is treated as the start of the client's second flight and the
      server proceeds as with an ordinary 1-RTT handshake.

   -  Request that the client send another ClientHello by responding
      with a HelloRetryRequest.  A client MUST NOT include the
      "early_data" extension in its followup ClientHello.  The server
      then ignores early data by skipping all records with an external
      content type of "application_data" (indicating that they are
      encrypted), up to the configured max_early_data_size.

   -  Return its own "early_data" extension in EncryptedExtensions,
      indicating that it intends to process the early data.  It is not
      possible for the server to accept only a subset of the early data
      messages.  Even though the server sends a message accepting early
      data, the actual early data itself may already be in flight by the
      time the server generates this message.

RFC 8446 4.2.10:
   In order to accept early data, the server MUST have accepted a PSK
   cipher suite and selected the first key offered in the client's
   "pre_shared_key" extension.  In addition, it MUST verify that the
   following values are the same as those associated with the
   selected PSK:

   -  The TLS version number

   -  The selected cipher suite

   -  The selected ALPN [RFC7301] protocol, if any

   These requirements are a superset of those needed to perform a 1-RTT
   handshake using the PSK in question.  For externally established
   PSKs, the associated values are those provisioned along with the key.
   For PSKs established via a NewSessionTicket message, the associated
   values are those negotiated in the connection during which the ticket
   was established.

RFC 8446 4.2.10:
   If any of these checks fail, the server MUST NOT respond with the
   extension and must discard all the first-flight data using one of the
   first two mechanisms listed above (thus falling back to 1-RTT or
   2-RTT).  If the client attempts a 0-RTT handshake but the server
   rejects it, the server will generally not have the 0-RTT record
   protection keys and must instead use trial decryption (either with
   the 1-RTT handshake keys or by looking for a cleartext ClientHello in
   the case of a HelloRetryRequest) to find the first non-0-RTT message.

RFC 8446 8:
   In addition to the direct effects of replays, there is a class of
   attacks where even operations normally considered idempotent could be
   exploited by a large number of replays (timing attacks, resource
   limit exhaustion and others, as described in Appendix E.5).  Those
   can be mitigated by ensuring that every 0-RTT payload can be replayed
   only a limited number of times.  The server MUST ensure that any
   instance of it (be it a machine, a thread, or any other entity within
   the relevant serving infrastructure) would accept 0-RTT for the same
   0-RTT handshake at most once; this limits the number of replays to
   the number of server instances in the deployment.  Such a guarantee
   can be accomplished by locally recording data from recently received
   ClientHellos and rejecting repeats, or by any other method that

   provides the same or a stronger guarantee.  The "at most once per
   server instance" guarantee is a minimum requirement; servers SHOULD
   limit 0-RTT replays further when feasible.

RFC 8446 8.2:
   If the expected_arrival_time is in the window, then the server checks
   to see if it has recorded a matching ClientHello.  If one is found,
   it either aborts the handshake with an "illegal_parameter" alert or
   accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
   found, then it accepts 0-RTT and then stores the ClientHello for as
   long as the expected_arrival_time is inside the window.  Servers MAY
   also implement data stores with false positives, such as Bloom
   filters, in which case they MUST respond to apparent replay by
   rejecting 0-RTT but MUST NOT abort the handshake.

RFC 6066 3:
   A server that receives a client hello containing the "server_name"
   extension MAY use the information contained in the extension to guide
   its selection of an appropriate certificate to return to the client,
   and/or other aspects of security policy.  In this event, the server
   SHALL include an extension of type "server_name" in the (extended)
   server hello.  The "extension_data" field of this extension SHALL be
   empty.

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

RFC 7301 3.2:
   It is expected that a server will have a list of protocols that it
   supports, in preference order, and will only select a protocol if the
   client supports it.  In that case, the server SHOULD select the most
   highly preferred protocol that it supports and that is also
   advertised by the client.  In the event that the server supports no
   protocols that the client advertises, then the server SHALL respond
   with a fatal "no_application_protocol" alert.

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

RFC 8701 3.2:
   When processing a ClientHello, servers MUST NOT treat GREASE values
   differently from any unknown value.  Servers MUST NOT negotiate any
   GREASE value when offered in a ClientHello.  Servers MUST correctly
   ignore unknown values in a ClientHello and attempt to negotiate with
   one of the remaining parameters.  (There may not be any known
   parameters remaining, in which case parameter negotiation will fail.)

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

   If the server does not send a certificate_request payload (for
   example, because client authentication happens at the application
   layer or no client authentication is required) or none of the
   certificates supported by the client (as indicated in the
   client_certificate_type extension in the client hello) match the
   server-supported certificate types, then the client_certificate_type
   payload in the server hello MUST be omitted.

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

RFC 7250 4.2:
   If the server receives a client hello that contains the
   client_certificate_type extension and/or the server_certificate_type
   extension, then three outcomes are possible:

   1.  The server does not support the extension defined in this
       document.  In this case, the server returns the server hello
       without the extensions defined in this document.

   2.  The server supports the extension defined in this document, but
       it does not have any certificate type in common with the client.
       Then, the server terminates the session with a fatal alert of
       type "unsupported_certificate".

   3.  The server supports the extensions defined in this document and
       has at least one certificate type in common with the client.  In
       this case, the processing rules described below are followed.

RFC 8446 4.2:
   | client_certificate_type [RFC7250]                |      CH, EE |
   |                                                  |             |
   | server_certificate_type [RFC7250]                |      CH, EE |
-/
/-- §4.3.1, RFC 6066 §3, RFC 7301 §3: the EncryptedExtensions a server
sends. `k` is its key choice, `alpn` the protocol it selected (if any),
`earlyData` whether it accepts 0-RTT. RFC 7250 §4.2's "server hello" is
EncryptedExtensions in TLS 1.3 (§4.2 table: both certificate type
extensions are "CH, EE"): a server that does not support an extension
returns none; a server that requests a client certificate
(`pol.requestsClientCertificate`) and has a client certificate type in
common with the client includes client_certificate_type, with a type both
support; otherwise it omits it. -/
def EncryptedExtensionsOk (pol : ServerPolicy) (ch : ClientHello) (suite : UInt16)
    (k : KeyChoice) (alpn : Option Bytes) (earlyData : Bool) (es : List Extension) : Prop :=
  encryptedExtensionsG.syn es ∧ NoDupExts es ∧
  -- §4.4.2 and RFC 7250 §4.2: certificate type selections must be offered.
  (∀ ext t, (ext = ExtType.clientCertificateType ∨ ext = ExtType.serverCertificateType) →
    ExtIs es ext certificateTypeG t →
    (t = CertificateType.x509 ∨ t = CertificateType.rawPublicKey) ∧
      ∃ ts, ExtIs ch.exts ext certificateTypesG ts ∧ t ∈ ts) ∧
  -- RFC 7250 §4.2 outcome 1: "the server returns the server hello without
  -- the extensions defined in this document".
  (pol.clientCertificateTypes = none → ¬ HasExt es ExtType.clientCertificateType) ∧
  (pol.serverCertificateTypes = none → ¬ HasExt es ExtType.serverCertificateType) ∧
  -- RFC 7250 §4.2: "If the TLS server wants to request a certificate from
  -- the client (via the certificate_request message), it MUST include the
  -- client_certificate_type extension"; it "MUST be omitted" when the
  -- server sends no certificate_request "or none of the certificates
  -- supported by the client ... match the server-supported certificate
  -- types"; the value is one the server supports.
  (∀ ts sup, ExtIs ch.exts ExtType.clientCertificateType certificateTypesG ts →
    pol.clientCertificateTypes = some sup →
    ((pol.requestsClientCertificate = true ∧ ∃ t ∈ ts, t ∈ sup) →
      ∃ t, ExtIs es ExtType.clientCertificateType certificateTypeG t ∧ t ∈ sup) ∧
    ((pol.requestsClientCertificate = false ∨ ∀ t ∈ ts, t ∉ sup) →
      ¬ HasExt es ExtType.clientCertificateType)) ∧
  -- RFC 6066 §3: a server using the client's server_name to select its
  -- certificate or security policy SHALL include a server_name extension in
  -- the (extended) server hello, with empty extension_data. In TLS 1.3 that
  -- reply is in EncryptedExtensions (RFC 8446 §4.2 table: server_name is CH,
  -- EE); the empty body is `serverNameEE` through the rule below.
  (pol.usesSni ch = true → HasExt es ExtType.serverName) ∧
  -- §4.2: only responses to extensions the client sent, and only those
  -- the EE column allows; §4.4.2.1 never "status_request_v2"; RFC 9001
  -- §8.2 quic_transport_parameters over QUIC.
  (∀ e ∈ es, e.etype ∈ extTypes ch.exts ∧ ExtSendOk pol.transport .ee e) ∧
  (pol.transport = .quic ↔ HasExt es ExtType.quicTransportParameters) ∧
  -- RFC 7301 §3.1: exactly one protocol, one the client advertised and
  -- the server supports (§3.2); RFC 8701 §3.2 "Servers MUST NOT negotiate
  -- any GREASE value when offered in a ClientHello."
  (match alpn with
   | some n => AlpnSelected es n ∧ OffersAlpn ch n ∧ n ∈ pol.alpn ∧ ¬ IsGreaseAlpn n
   | none => ¬ HasExt es ExtType.alpn) ∧
  -- §4.2.10 "In order to accept early data, the server MUST have accepted
  -- a PSK cipher suite and selected the first key offered in the client's
  -- "pre_shared_key" extension. In addition, it MUST verify that the
  -- following values are the same as those associated with the selected
  -- PSK"; "If any of these checks fail, the server MUST NOT respond with
  -- the extension".
  (earlyData = true ↔ HasExt es ExtType.earlyData) ∧
  (earlyData = true →
    -- §8 "The server MUST ensure that any instance of it ... would accept
    -- 0-RTT for the same 0-RTT handshake at most once"; §8.2 servers "MUST
    -- respond to apparent replay by rejecting 0-RTT".
    ¬ pol.replay.apparent ch ∧
    HasExt ch.exts ExtType.earlyData ∧ k.psk? = some 0 ∧ pol.earlyDataParamsMatch suite alpn ∧
    ∃ p o identity info, pol.earlyDataOrigin = some p ∧ OfferedPsksOf ch o ∧
      o.identities.head? = some identity ∧ identity.identity = p.identity ∧
      p.info = some info ∧ pol.pskHash 0 = some info.1)

end Tls
end
