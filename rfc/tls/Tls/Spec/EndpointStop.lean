import Tls.Spec.RfcExamples

section
namespace Tls

/-! ## Where an endpoint may stop

`RuntimeTraceOk` judges every prefix of a run, and a prefix may end anywhere:
it says what may come next, not that anything comes. RFC 8446 also requires
actions: the server's answer to a ClientHello and the rest of its flight, the
client's second ClientHello after a HelloRetryRequest, the client's
EndOfEarlyData, Certificate, CertificateVerify and Finished, the client's
response to a post-handshake CertificateRequest, and the close after a fatal
error. `RuntimeStopOk` states those duties: an endpoint's run may stop (it
waits for its peer with nothing to do, or it is done) only after events at
which it owes nothing (`RuntimeStep.owes`).
-/

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 4.1.1:
  If the server does not select a PSK, then the first three of these
  options are entirely orthogonal: the server independently selects a
  cipher suite, an (EC)DHE group and key share for key establishment,
  and a signature algorithm/certificate pair to authenticate itself to
  the client.  If there is no overlap between the received
  "supported_groups" and the groups supported by the server, then the
  server MUST abort the handshake with a "handshake_failure" or an
  "insufficient_security" alert.

RFC 8446 4.1.1:
  If the server selects an (EC)DHE group and the client did not offer a
  compatible "key_share" extension in the initial ClientHello, the
  server MUST respond with a HelloRetryRequest (Section 4.1.4) message.

RFC 8446 4.1.1:
  If the server is unable to negotiate a supported set of parameters
  (i.e., there is no overlap between the client and server parameters),
  it MUST abort the handshake with either a "handshake_failure" or
  "insufficient_security" fatal alert (see Section 6).

RFC 8446 4.1.3:
  The server will send this message in response to a ClientHello
  message to proceed with the handshake if it is able to negotiate an
  acceptable set of handshake parameters based on the ClientHello.

RFC 8446 4.2.11.3:
  Clients are permitted to "stream" 0-RTT data until they receive the
  server's Finished, only then sending the EndOfEarlyData message,
  followed by the rest of the handshake.  In order to avoid deadlocks,
  when accepting "early_data", servers MUST process the client's
  ClientHello and then immediately send their flight of messages,
  rather than waiting for the client's EndOfEarlyData message before
  sending its ServerHello.

RFC 8446 4.1.2:
  When a client first connects to a server, it is REQUIRED to send the
  ClientHello as its first TLS message.  The client will also send a
  ClientHello when the server has responded to its ClientHello with a
  HelloRetryRequest.  In that case, the client MUST send the same
  ClientHello without modification, except as follows:

RFC 8446 4.3.1:
  In all handshakes, the server MUST send the EncryptedExtensions
  message immediately after the ServerHello message.  This is the first
  message that is encrypted under keys derived from the
  server_handshake_traffic_secret.

RFC 8446 4.4:
  As discussed in Section 2, TLS generally uses a common set of
  messages for authentication, key confirmation, and handshake
  integrity: Certificate, CertificateVerify, and Finished.  (The PSK
  binders also perform key confirmation, in a similar fashion.)  These
  three messages are always sent as the last messages in their
  handshake flight.  The Certificate and CertificateVerify messages are
  only sent under certain circumstances, as defined below.  The
  Finished message is always sent as part of the Authentication Block.
  These messages are encrypted under keys derived from the
  [sender]_handshake_traffic_secret.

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
  Servers MUST send this message when authenticating
  via a certificate.  Clients MUST send this message whenever
  authenticating via a certificate (i.e., when the Certificate message
  is non-empty).  When sent, this message MUST appear immediately after
  the Certificate message and immediately prior to the Finished
  message.

RFC 8446 4.5:
  If the server sent an "early_data" extension in EncryptedExtensions,
  the client MUST send an EndOfEarlyData message after receiving the
  server Finished.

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
/-- The next handshake message is one the local endpoint (the server when
`fromServer`) owes, in the progress `s` reached by the messages so far:
* the server, from the ClientHello it received up to its Finished: its
  ServerHello or HelloRetryRequest (4.1.1, 4.1.3, 4.2.11.3),
  EncryptedExtensions "immediately after the ServerHello" (4.3.1), its
  Certificate and CertificateVerify when authenticating with a certificate
  (4.4.2, 4.4.3), and its Finished, "always sent as part of the
  Authentication Block" (4.4);
* the client, after a HelloRetryRequest: its second ClientHello (4.1.2);
  after the server Finished: its EndOfEarlyData when the server accepted
  early data (4.5), its Certificate when one was requested (4.4.2), its
  CertificateVerify after a non-empty Certificate (4.4.3), and its Finished
  (4.4.2 "A Finished message MUST be sent regardless");
* the client, after the handshake: the response to each post-handshake
  CertificateRequest not yet answered, and the rest of a response begun
  (4.6.2).
Before its first ClientHello a client owes nothing: RFC 8446 leaves when to
connect to the application. Which message is allowed is
`HandshakeProgress.Next`; an endpoint may instead fail (Section 6.2), which
`RuntimeStep.owes` then turns into a duty to close. -/
def HandshakeProgress.Owes (fromServer : Bool) (s : HandshakeProgress) : Prop :=
  match s.stage with
  | .clientHello => fromServer = false ∧ s.retried = true
  | .serverHello | .encryptedExtensions | .certificateOrRequest | .serverCertificate
  | .serverVerify | .serverFinished => fromServer = true
  | .endOfEarlyData | .clientCertificate | .clientVerify | .clientFinished => fromServer = false
  | .connected => fromServer = false ∧ s.post ≠ .idle []

/- RFC text (verbatim):
RFC 8446 6.2:
  Error handling in TLS is very simple.  When an error is detected, the
  detecting party sends a message to its peer.  Upon transmission or
  receipt of a fatal alert message, both parties MUST immediately close
  the connection.

RFC 8446 6.2:
  Whenever an implementation encounters a fatal error condition, it
  SHOULD send an appropriate fatal alert and MUST close the connection
  without sending or receiving any additional data.
-/
/-- What an endpoint that has not closed its write side still owes after
the runtime steps `tr`: the close, once the connection failed (6.2), and
otherwise the next handshake message when it is the endpoint's to send
(`HandshakeProgress.Owes`), in the progress its completed messages reach.
An endpoint that has closed can send nothing more, so owes nothing. -/
def RuntimeStep.owes (fromServer : Bool) (tr : List RuntimeStep) : Prop :=
  (∀ step ∈ tr, step.event ≠ .closeWrite) ∧
  ((∃ step ∈ tr, step.event.Fails) ∨
    ∃ s, HandshakeHistory (runtimeHistory tr) s ∧ s.Owes fromServer)

/-- An endpoint's run on one connection may stop after `tr`: its steps
follow the rules, and it owes nothing (`RuntimeStep.owes`). -/
def RuntimeStopOk (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) : Prop :=
  RuntimeTraceOk fromServer transportContinues client tr ∧ ¬ RuntimeStep.owes fromServer tr


end Tls

end
