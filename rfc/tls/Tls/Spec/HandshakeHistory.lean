import Tls.Spec.SignatureVerify
import Tls.Spec.Transcript

section
namespace Tls

/-! ## Binding message checks to the connection transcript

The per-message relations above are useful independently, but their
contexts are not independent choices in a connection. The following
relations bind them to the actual completed messages. Cryptographic
primitives and certificate facts remain inputs; the selected certificate,
hash, key generation, hello and transcript do not. -/

/- RFC text (verbatim):
RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.

RFC 8446 4.4.2:
  certificate_request_context:  If this message is in response to a
     CertificateRequest, the value of certificate_request_context in
     that message.  Otherwise (in the case of server authentication),
     this field SHALL be zero length.
-/
/-- A completed handshake message in the connection's processing history.
The sender is explicit because certificate and Finished message types are
shared by both directions (§4.4). -/
structure HandshakeEvent where
  /- No RFC rule: the sender of a message; no rule of its own -/
  fromServer : Bool
  /- No RFC rule: the typed message; no rule of its own -/
  body : Body

/- RFC text (verbatim):
RFC 8446 4.4.1:
   Many of the cryptographic computations in TLS make use of a
   transcript hash.  This value is computed by hashing the concatenation
   of each included handshake message, including the handshake message
   header carrying the handshake message type and length fields, but not
   including record layer headers.  I.e.,

    Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)

   As an exception to this general rule, when the server responds to a
   ClientHello with a HelloRetryRequest, the value of ClientHello1 is
   replaced with a special synthetic handshake message of handshake type
   "message_hash" containing Hash(ClientHello1).  I.e.,

  Transcript-Hash(ClientHello1, HelloRetryRequest, ... Mn) =
      Hash(message_hash ||        /* Handshake type */
           00 00 Hash.length  ||  /* Handshake message length (bytes) */
           Hash(ClientHello1) ||  /* Hash of ClientHello1 */
           HelloRetryRequest  || ... || Mn)
-/
/-- §4: the typed body's complete handshake encoding. -/
def HandshakeEvent.message (e : HandshakeEvent) : Handshake :=
  ⟨e.body.msgType, e.body.enc⟩

/- RFC text (verbatim):
RFC 8446 4.4.1:
   Many of the cryptographic computations in TLS make use of a
   transcript hash.  This value is computed by hashing the concatenation
   of each included handshake message, including the handshake message
   header carrying the handshake message type and length fields, but not
   including record layer headers.  I.e.,

    Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)

   As an exception to this general rule, when the server responds to a
   ClientHello with a HelloRetryRequest, the value of ClientHello1 is
   replaced with a special synthetic handshake message of handshake type
   "message_hash" containing Hash(ClientHello1).  I.e.,

  Transcript-Hash(ClientHello1, HelloRetryRequest, ... Mn) =
      Hash(message_hash ||        /* Handshake type */
           00 00 Hash.length  ||  /* Handshake message length (bytes) */
           Hash(ClientHello1) ||  /* Hash of ClientHello1 */
           HelloRetryRequest  || ... || Mn)

RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.
-/
/-- §4.4.1: preserve the exact completed handshake messages in order. -/
def historyMessages (history : List HandshakeEvent) : List Handshake :=
  history.map HandshakeEvent.message

/- RFC text (verbatim):
RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.
-/
/-- §4.1.2: the first and optional retried client hello. -/
def historyClientHellos (history : List HandshakeEvent) : List ClientHello :=
  history.filterMap fun e => match e.fromServer, e.body with
    | false, .clientHello ch => some ch
    | _, _ => none

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C

RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.
-/
/-- §4.1.3, §4.1.4: server hellos, including the distinguished retry. -/
def historyServerHellos (history : List HandshakeEvent) : List ServerHello :=
  history.filterMap fun e => match e.fromServer, e.body with
    | true, .serverHello sh => some sh
    | _, _ => none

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
/-- §4.3.2, §4.6.2: requests that determine response contexts and offers. -/
def historyRequests (history : List HandshakeEvent) : List CertificateRequest :=
  history.filterMap fun e => match e.fromServer, e.body with
    | true, .certificateRequest cr => some cr
    | _, _ => none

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
-/
/-- §4.4.2, §4.4.3: certificates actually sent by the signature's sender. -/
def historyCertificates (fromServer : Bool) (history : List HandshakeEvent) : List Certificate :=
  history.filterMap fun e => match e.body with
    | .certificate c => if e.fromServer == fromServer then some c else none
    | _ => none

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

RFC 8446 4.4.2:
  certificate_request_context:  If this message is in response to a
     CertificateRequest, the value of certificate_request_context in
     that message.  Otherwise (in the case of server authentication),
     this field SHALL be zero length.
-/
/-- §4.6.2: remove a request when its Certificate response begins. -/
def outstandingRequests : List HandshakeEvent → List CertificateRequest
  | [] => []
  | e :: rest =>
    let before := outstandingRequests rest
    match e.fromServer, e.body with
    | true, .certificateRequest cr =>
      if (historyCertificates false rest).any (fun c => c.context == cr.context)
      then before else cr :: before
    | _, _ => before

/- RFC text (verbatim):
RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.

RFC 8446 4.4.1:
  In general, implementations can implement the transcript by keeping a
  running transcript hash value based on the negotiated hash.  Note,
  however, that subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake.
-/
/-- §4.4.1: the main transcript ends with the client's first Finished.
Post-handshake requests and responses never enter this prefix. -/
def mainHistory : List HandshakeEvent → List HandshakeEvent
  | [] => []
  | e :: rest =>
    if e.body.msgType == HsType.keyUpdate || e.body.msgType == HsType.newSessionTicket
    then mainHistory rest
    else e :: (if !e.fromServer && e.body.msgType == HsType.finished then [] else mainHistory rest)

/- RFC text (verbatim):
RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.

RFC 8446 4.4.1:
  In general, implementations can implement the transcript by keeping a
  running transcript hash value based on the negotiated hash.  Note,
  however, that subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake.
-/
/-- §4.4.1: the client's first Finished completes the main handshake. -/
def MainComplete (history : List HandshakeEvent) : Prop :=
  ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.finished

/- RFC text (verbatim):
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
-/
/-- §4.6.3: completed updates determine the direction's key generation. -/
def historyKeyUpdates (fromServer : Bool) (history : List HandshakeEvent) : Nat :=
  (history.filter fun e => e.fromServer == fromServer &&
    e.body.msgType == HsType.keyUpdate).length

/- RFC text (verbatim):
RFC 8446 4.4:
  The computations for the Authentication messages all uniformly take
  the following inputs:

  -  The certificate and signing key to be used.

  -  A Handshake Context consisting of the set of messages to be
     included in the transcript hash.

  -  A Base Key to be used to compute a MAC key.

  Based on these inputs, the messages then contain:

  Certificate:  The certificate to be used for authentication, and any
     supporting certificates in the chain.  Note that certificate-based
     client authentication is not available in PSK handshake flows
     (including 0-RTT).

  CertificateVerify:  A signature over the value
     Transcript-Hash(Handshake Context, Certificate).

  Finished:  A MAC over the value Transcript-Hash(Handshake Context,
     Certificate, CertificateVerify) using a MAC key derived from the
     Base Key.

  The following table defines the Handshake Context and MAC Base Key
  for each scenario:

  +-----------+-------------------------+-----------------------------+
  | Mode      | Handshake Context       | Base Key                    |
  +-----------+-------------------------+-----------------------------+
  | Server    | ClientHello ... later   | server_handshake_traffic_   |
  |           | of EncryptedExtensions/ | secret                      |
  |           | CertificateRequest      |                             |
  |           |                         |                             |
  | Client    | ClientHello ... later   | client_handshake_traffic_   |
  |           | of server               | secret                      |
  |           | Finished/EndOfEarlyData |                             |
  |           |                         |                             |
  | Post-     | ClientHello ... client  | client_application_traffic_ |
  | Handshake | Finished +              | secret_N                    |
  |           | CertificateRequest      |                             |
  +-----------+-------------------------+-----------------------------+

RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.

RFC 8446 4.4.1:
  In general, implementations can implement the transcript by keeping a
  running transcript hash value based on the negotiated hash.  Note,
  however, that subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake.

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
/-- §4.4, §4.4.1: the context is the actual prefix of this connection.
For a post-handshake response it uses the main handshake, the request
identified by the Certificate context, and exactly this response's client
messages. Other responses and server messages are excluded. -/
def AuthContext.Bound (fromServer : Bool) (history : List HandshakeEvent)
    (context : AuthContext) : Prop :=
  (¬ MainComplete history ∧ context = .main (historyMessages (mainHistory history))) ∨
  (MainComplete history ∧ fromServer = false ∧
    ∃ j c cr, history[j]? = some ⟨false, .certificate c⟩ ∧
      MainComplete (history.take j) ∧
      cr ∈ outstandingRequests (history.take j) ∧ c.context = cr.context ∧
      (∀ e ∈ history.drop j, e.fromServer = false →
        e.body.msgType = HsType.certificate ∨ e.body.msgType = HsType.certificateVerify) ∧
      context = .post (historyMessages (mainHistory history))
        ⟨HsType.certificateRequest, certificateRequestG.enc cr⟩
        (historyMessages ((history.drop j).filter fun e => !e.fromServer)))

end Tls
end
