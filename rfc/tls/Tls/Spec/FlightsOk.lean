import Tls.Spec.ExtensionBodiesNameStatus
import Tls.Spec.Finished

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.4.4:
   The key used to compute the Finished message is computed from the
   Base Key defined in Section 4.4 using HKDF (see Section 7.1).
   Specifically:

   finished_key =
       HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)

   Structure of this message:

      struct {
          opaque verify_data[Hash.length];
      } Finished;

   The verify_data value is computed as follows:

      verify_data =
          HMAC(finished_key,
               Transcript-Hash(Handshake Context,
                               Certificate*, CertificateVerify*))

      * Only included if present.

   HMAC [RFC2104] uses the Hash algorithm for the handshake.  As noted
   above, the HMAC input can generally be implemented by a running hash,
   i.e., just the handshake hash at this point.

   In previous versions of TLS, the verify_data was always 12 octets
   long.  In TLS 1.3, it is the size of the HMAC output for the Hash
   used for the handshake.
-/
/-- §4.4.4: a Finished carries exactly the verify_data §4.4.4 fixes for
its side, Base Key and transcript (`FinishedCtx.expected`). -/
def FinishedOk (ctx : FinishedCtx) (v : Bytes) : Prop :=
  (finishedG ctx.alg).syn v ∧ v = ctx.expected

/- RFC text (verbatim):
RFC 8446 4.6.1:
   ticket_lifetime:  Indicates the lifetime in seconds as a 32-bit
      unsigned integer in network byte order from the time of ticket
      issuance.  Servers MUST NOT use any value greater than
      604800 seconds (7 days).  The value of zero indicates that the
      ticket should be discarded immediately.  Clients MUST NOT cache
      tickets for longer than 7 days, regardless of the ticket_lifetime,
      and MAY delete tickets earlier based on local policy.  A server
      MAY treat a ticket as valid for a shorter period of time than what
      is stated in the ticket_lifetime.

RFC 8446 4.6.1:
   ticket_age_add:  A securely generated, random 32-bit value that is
      used to obscure the age of the ticket that the client includes in
      the "pre_shared_key" extension.  The client-side ticket age is
      added to this value modulo 2^32 to obtain the value that is
      transmitted by the client.  The server MUST generate a fresh value
      for each ticket it sends.

RFC 8446 4.6.1:
   ticket_nonce:  A per-ticket value that is unique across all tickets
      issued on this connection.

RFC 8446 4.6.1:
   extensions:  A set of extension values for the ticket.  The
      "Extension" format is defined in Section 4.2.  Clients MUST ignore
      unrecognized extensions.

RFC 8446 4.6.1:
   The sole extension currently defined for NewSessionTicket is
   "early_data", indicating that the ticket may be used to send 0-RTT
   data (Section 4.2.10).  It contains the following value:

   max_early_data_size:  The maximum amount of 0-RTT data that the
      client is allowed to send when using this ticket, in bytes.  Only
      Application Data payload (i.e., plaintext but not padding or the
      inner content type byte) is counted.  A server receiving more than
      max_early_data_size bytes of 0-RTT data SHOULD terminate the
      connection with an "unexpected_message" alert.  Note that servers
      that reject early data due to lack of cryptographic material will
      be unable to differentiate padding from content, so clients
      SHOULD NOT depend on being able to send large quantities of
      padding in early data records.

RFC 8446 4.2:
   The table below indicates the messages where a given extension may
   appear, using the following notation: CH (ClientHello),
   SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
   CR (CertificateRequest), NST (NewSessionTicket), and
   HRR (HelloRetryRequest).  If an implementation receives an extension
   which it recognizes and which is not specified for the message in
   which it appears, it MUST abort the handshake with an
   "illegal_parameter" alert.

RFC 8701 4.1:
   When sending a NewSessionTicket message in TLS 1.3, a server MAY
   select one or more GREASE extension values and advertise them as
   extensions with varying length and contents.
-/
/-- §4.6.1: a NewSessionTicket. `earlierNonces` are the ticket_nonce
values of earlier tickets on this connection. -/
def NewSessionTicketOk (earlierNonces : List Bytes) (t : NewSessionTicket) : Prop :=
  newSessionTicketG.syn t ∧ NoDupExts t.extensions ∧
  -- "Servers MUST NOT use any value greater than 604800 seconds"
  t.ticketLifetime.toNat ≤ 604800 ∧
  -- "A per-ticket value that is unique across all tickets issued on this
  -- connection."
  t.ticketNonce ∉ earlierNonces ∧
  -- §4.2 table; RFC 8701 §4.1 "When sending a NewSessionTicket message in
  -- TLS 1.3, a server MAY select one or more GREASE extension values and
  -- advertise them as extensions with varying length and contents."
  (∀ e ∈ t.extensions, (AllowedIn .nst e.etype ∧
    (InScope e.etype → ExtBodyValid .nst e.etype e.data)) ∨ IsGrease e.etype)

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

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

RFC 8446 4.5:
   If the server sent an "early_data" extension in EncryptedExtensions,
   the client MUST send an EndOfEarlyData message after receiving the
   server Finished.  If the server does not send an "early_data"
   extension in EncryptedExtensions, then the client MUST NOT send an
   EndOfEarlyData message.  This message indicates that all 0-RTT
   application_data messages, if any, have been transmitted and that the

   following records are protected under handshake traffic keys.
   Servers MUST NOT send this message, and clients receiving it MUST
   terminate the connection with an "unexpected_message" alert.  This
   message is encrypted under keys derived from the
   client_early_traffic_secret.

RFC 8446 4.4.2:
   The server MUST send a Certificate message whenever the agreed-upon
   key exchange method uses certificates for authentication (this
   includes all key exchange methods defined in this document
   except PSK).

   The client MUST send a Certificate message if and only if the server
   has requested client authentication via a CertificateRequest message
   (Section 4.3.2).  If the server requests client authentication but no
   suitable certificate is available, the client MUST send a Certificate
   message containing no certificates (i.e., with the "certificate_list"
   field having length 0).  A Finished message MUST be sent regardless
   of whether the Certificate message is empty.

RFC 8446 4.4.3:
   This message is used to provide explicit proof that an endpoint
   possesses the private key corresponding to its certificate.  The
   CertificateVerify message also provides integrity for the handshake
   up to this point.  Servers MUST send this message when authenticating
   via a certificate.  Clients MUST send this message whenever
   authenticating via a certificate (i.e., when the Certificate message
   is non-empty).  When sent, this message MUST appear immediately after
   the Certificate message and immediately prior to the Finished
   message.

RFC 9001 8.2:
   Negotiating the quic_transport_parameters extension causes the
   EndOfEarlyData to be removed; see Section 8.3.

RFC 9001 8.3:
   The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
   rely on this message to mark the end of 0-RTT data or to signal the
   change to Handshake keys.

   Clients MUST NOT send the EndOfEarlyData message.  A server MUST
   treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
   error of type PROTOCOL_VIOLATION.
-/
/-- The handshake messages a client sends in the main handshake, in order
(§2, §4.4.1, §4.4.2, §4.4.3, §4.5): ClientHello; a second ClientHello after
a HelloRetryRequest; EndOfEarlyData "If the server sent an "early_data"
extension in EncryptedExtensions" (and "MUST NOT" otherwise), except over
QUIC (`quic`: quic_transport_parameters was negotiated), where "Clients
MUST NOT send the EndOfEarlyData message" (RFC 9001 §8.3); Certificate
(RFC 8446 §4.4.2) "if and only if the server has requested client
authentication"; CertificateVerify when the Certificate is non-empty;
Finished (RFC 8446 §4.4.2) "regardless of whether the Certificate message
is empty". -/
def ClientFlight (retried earlyAccepted quic certRequested certNonEmpty : Bool) : List UInt8 :=
  [HsType.clientHello] ++
  (if retried then [HsType.clientHello] else []) ++
  (if earlyAccepted && !quic then [HsType.endOfEarlyData] else []) ++
  (if certRequested then
    [HsType.certificate] ++ (if certNonEmpty then [HsType.certificateVerify] else [])
   else []) ++
  [HsType.finished]

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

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

RFC 8446 4.3.2:
   A server which is authenticating with a certificate MAY optionally
   request a certificate from the client.  This message, if sent, MUST
   follow EncryptedExtensions.

RFC 8446 4.4.2:
   The server MUST send a Certificate message whenever the agreed-upon
   key exchange method uses certificates for authentication (this
   includes all key exchange methods defined in this document
   except PSK).

   The client MUST send a Certificate message if and only if the server
   has requested client authentication via a CertificateRequest message
   (Section 4.3.2).  If the server requests client authentication but no
   suitable certificate is available, the client MUST send a Certificate
   message containing no certificates (i.e., with the "certificate_list"
   field having length 0).  A Finished message MUST be sent regardless
   of whether the Certificate message is empty.

RFC 8446 4.4.3:
   This message is used to provide explicit proof that an endpoint
   possesses the private key corresponding to its certificate.  The
   CertificateVerify message also provides integrity for the handshake
   up to this point.  Servers MUST send this message when authenticating
   via a certificate.  Clients MUST send this message whenever
   authenticating via a certificate (i.e., when the Certificate message
   is non-empty).  When sent, this message MUST appear immediately after
   the Certificate message and immediately prior to the Finished
   message.

RFC 8446 4.2.11.3:
   Clients are permitted to "stream" 0-RTT data until they receive the
   server's Finished, only then sending the EndOfEarlyData message,
   followed by the rest of the handshake.  In order to avoid deadlocks,
   when accepting "early_data", servers MUST process the client's
   ClientHello and then immediately send their flight of messages,
   rather than waiting for the client's EndOfEarlyData message before
   sending its ServerHello.
-/
/-- The handshake messages a server sends in the main handshake, in order
(§2, §4.3.1 EncryptedExtensions "immediately after the ServerHello",
§4.3.2 CertificateRequest "MUST follow EncryptedExtensions", §4.4.2 "The
server MUST send a Certificate message whenever the agreed-upon key
exchange method uses certificates", §4.4.3 "Servers MUST send this message
when authenticating via a certificate"). -/
def ServerFlight (retried certAuth certRequested : Bool) : List UInt8 :=
  (if retried then [HsType.serverHello] else []) ++
  [HsType.serverHello, HsType.encryptedExtensions] ++
  (if certRequested then [HsType.certificateRequest] else []) ++
  (if certAuth then [HsType.certificate, HsType.certificateVerify] else []) ++
  [HsType.finished]

/- RFC text (verbatim):
RFC 8446 4.6.2:
   When the client has sent the "post_handshake_auth" extension (see
   Section 4.2.6), a server MAY request client authentication at any
   time after the handshake has completed by sending a
   CertificateRequest message.  The client MUST respond with the
   appropriate Authentication messages (see Section 4.4).  If the client
   chooses to authenticate, it MUST send Certificate, CertificateVerify,

   and Finished.  If it declines, it MUST send a Certificate message
   containing no certificates followed by Finished.  All of the client's
   messages for a given response MUST appear consecutively on the wire
   with no intervening messages of other types.
-/
/-- §4.6.2: a client's answer to a post-handshake CertificateRequest:
"If the client chooses to authenticate, it MUST send Certificate,
CertificateVerify, and Finished. If it declines, it MUST send a Certificate
message containing no certificates followed by Finished." -/
def PostAuthResponse (authenticates : Bool) : List UInt8 :=
  if authenticates then [HsType.certificate, HsType.certificateVerify, HsType.finished]
  else [HsType.certificate, HsType.finished]

/- RFC text (verbatim):
RFC 8446 4.6:
   TLS also allows other messages to be sent after the main handshake.
   These messages use a handshake content type and are encrypted under
   the appropriate application traffic key.

RFC 8446 4.6.1:
   At any time after the server has received the client Finished
   message, it MAY send a NewSessionTicket message.  This message
   creates a unique association between the ticket value and a secret
   PSK derived from the resumption master secret (see Section 7).

RFC 8446 4.6.2:
   When the client has sent the "post_handshake_auth" extension (see
   Section 4.2.6), a server MAY request client authentication at any
   time after the handshake has completed by sending a
   CertificateRequest message.  The client MUST respond with the
   appropriate Authentication messages (see Section 4.4).  If the client
   chooses to authenticate, it MUST send Certificate, CertificateVerify,

   and Finished.  If it declines, it MUST send a Certificate message
   containing no certificates followed by Finished.  All of the client's
   messages for a given response MUST appear consecutively on the wire
   with no intervening messages of other types.

RFC 8446 4.6.3:
   The KeyUpdate handshake message is used to indicate that the sender
   is updating its sending cryptographic keys.  This message can be sent
   by either peer after it has sent a Finished message.  Implementations
   that receive a KeyUpdate message prior to receiving a Finished
   message MUST terminate the connection with an "unexpected_message"
   alert.  After sending a KeyUpdate message, the sender SHALL send all
   its traffic using the next generation of keys, computed as described
   in Section 7.2.  Upon receiving a KeyUpdate, the receiver MUST update
   its receiving keys.

RFC 8446 4.5:
   If the server sent an "early_data" extension in EncryptedExtensions,
   the client MUST send an EndOfEarlyData message after receiving the
   server Finished.  If the server does not send an "early_data"
   extension in EncryptedExtensions, then the client MUST NOT send an
   EndOfEarlyData message.  This message indicates that all 0-RTT
   application_data messages, if any, have been transmitted and that the

   following records are protected under handshake traffic keys.
   Servers MUST NOT send this message, and clients receiving it MUST
   terminate the connection with an "unexpected_message" alert.  This
   message is encrypted under keys derived from the
   client_early_traffic_secret.
-/
/-- The handshake message types each side may send after the main
handshake (§4.6): a server sends NewSessionTicket (§4.6.1 "At any time
after the server has received the client Finished message, it MAY send a
NewSessionTicket message"), KeyUpdate (§4.6.3) and CertificateRequest
(§4.6.2); a client sends KeyUpdate and its answer to a CertificateRequest
(`PostAuthResponse`). EndOfEarlyData is never sent by a server (§4.5
"Servers MUST NOT send this message"). -/
def PostHandshakeSendable (fromServer : Bool) (t : UInt8) : Prop :=
  if fromServer then
    t = HsType.newSessionTicket ∨ t = HsType.keyUpdate ∨ t = HsType.certificateRequest
  else
    t = HsType.keyUpdate ∨ t = HsType.certificate ∨ t = HsType.certificateVerify ∨
    t = HsType.finished

end Tls
end
