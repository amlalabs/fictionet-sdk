import Tls.Spec.HandshakeReceivers

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.

RFC 8446 4.6.1:
  At any time after the server has received the client Finished
  message, it MAY send a NewSessionTicket message.  This message
  creates a unique association between the ticket value and a secret
  PSK derived from the resumption master secret (see Section 7).

RFC 8446 4.6.1:
  Note: Although the resumption master secret depends on the client's
  second flight, a server which does not request client authentication
  MAY compute the remainder of the transcript independently and then
  send a NewSessionTicket immediately upon sending its Finished rather
  than waiting for the client Finished.  This might be appropriate in
  cases where the client is expected to open multiple TLS connections
  in parallel and would benefit from the reduced overhead of a
  resumption handshake, for example.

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
/-- §4: messages occur in the mandated order. Decisions are read from the
actual hello and extension bytes; they are not independent flight flags.
Server tickets and key updates may precede client Finished as permitted
by §4.6.1 and §4.6.3. -/
inductive HandshakeProgress.Next : HandshakeProgress → HandshakeEvent → HandshakeProgress → Prop where
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 4.2.6:
    The "post_handshake_auth" extension is used to indicate that a client
    is willing to perform post-handshake authentication (Section 4.6.2).
    Servers MUST NOT send a post-handshake CertificateRequest to clients
    which do not offer this extension.  Servers MUST NOT send this
    extension.
  -/
  | clientHello (s : HandshakeProgress) (ch : ClientHello) (post : Bool) :
      s.stage = .clientHello → (post = true ↔ HasExt ch.exts ExtType.postHandshakeAuth) →
      HandshakeProgress.Next s ⟨false, .clientHello ch⟩
        { s with stage := .serverHello, postAuth := post }
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  | retry (s : HandshakeProgress) (sh : ServerHello) :
      s.stage = .serverHello → s.retried = false → sh.IsRetry →
      HandshakeProgress.Next s ⟨true, .serverHello sh⟩
        { s with stage := .clientHello, retried := true }
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  | serverHello (s : HandshakeProgress) (sh : ServerHello) (psk : Bool) :
      s.stage = .serverHello → ¬ sh.IsRetry →
      (psk = true ↔ HasExt sh.exts ExtType.preSharedKey) →
      HandshakeProgress.Next s ⟨true, .serverHello sh⟩
        { s with stage := .encryptedExtensions, psk := psk }
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.

  RFC 9001 8.2:
    Negotiating the quic_transport_parameters extension causes the
    EndOfEarlyData to be removed; see Section 8.3.
  -/
  | encryptedExtensions (s : HandshakeProgress) (ee : List Extension) (early quic : Bool) :
      s.stage = .encryptedExtensions → (early = true ↔ HasExt ee ExtType.earlyData) →
      (quic = true ↔ HasExt ee ExtType.quicTransportParameters) →
      HandshakeProgress.Next s ⟨true, .encryptedExtensions ee⟩
        { s with stage := (if s.psk then .serverFinished else .certificateOrRequest),
                 earlyAccepted := early, quic := quic }
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  | request (s : HandshakeProgress) (cr : CertificateRequest) :
      s.stage = .certificateOrRequest →
      HandshakeProgress.Next s ⟨true, .certificateRequest cr⟩
        { s with stage := .serverCertificate, certRequested := true }
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.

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
  | serverCertificate (s : HandshakeProgress) (c : Certificate) :
      (s.stage = .certificateOrRequest ∨ s.stage = .serverCertificate) →
      HandshakeProgress.Next s ⟨true, .certificate c⟩ { s with stage := .serverVerify }
  /- RFC text (verbatim):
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
  | serverVerify (s : HandshakeProgress) (cv : CertificateVerify) :
      s.stage = .serverVerify →
      HandshakeProgress.Next s ⟨true, .certificateVerify cv⟩ { s with stage := .serverFinished }
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.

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
  | serverFinished (s : HandshakeProgress) (v : Bytes) :
      s.stage = .serverFinished →
      HandshakeProgress.Next s ⟨true, .finished v⟩ { s with stage := s.afterServerFinished }
  /- RFC text (verbatim):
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

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  | endOfEarlyData (s : HandshakeProgress) :
      s.stage = .endOfEarlyData →
      HandshakeProgress.Next s ⟨false, .endOfEarlyData⟩
        { s with stage := if s.certRequested then .clientCertificate else .clientFinished }
  /- RFC text (verbatim):
  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.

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
  | clientCertificate (s : HandshakeProgress) (c : Certificate) :
      s.stage = .clientCertificate →
      HandshakeProgress.Next s ⟨false, .certificate c⟩
        { s with stage := if c.certificateList.isEmpty then .clientFinished else .clientVerify }
  /- RFC text (verbatim):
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
  | clientVerify (s : HandshakeProgress) (cv : CertificateVerify) :
      s.stage = .clientVerify →
      HandshakeProgress.Next s ⟨false, .certificateVerify cv⟩ { s with stage := .clientFinished }
  /- RFC text (verbatim):
  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  | clientFinished (s : HandshakeProgress) (v : Bytes) :
      s.stage = .clientFinished →
      HandshakeProgress.Next s ⟨false, .finished v⟩ { s with stage := .connected }
  /- RFC text (verbatim):
  RFC 8446 4.6.1:
    At any time after the server has received the client Finished
    message, it MAY send a NewSessionTicket message.  This message
    creates a unique association between the ticket value and a secret
    PSK derived from the resumption master secret (see Section 7).

  RFC 8446 4.6.1:
    Note: Although the resumption master secret depends on the client's
    second flight, a server which does not request client authentication
    MAY compute the remainder of the transcript independently and then
    send a NewSessionTicket immediately upon sending its Finished rather
    than waiting for the client Finished.  This might be appropriate in
    cases where the client is expected to open multiple TLS connections
    in parallel and would benefit from the reduced overhead of a
    resumption handshake, for example.
  -/
  | ticket (s : HandshakeProgress) (t : NewSessionTicket) :
      (s.stage = .connected ∨ (s.serverFinished ∧ s.certRequested = false)) →
      HandshakeProgress.Next s ⟨true, .newSessionTicket t⟩ s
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
  | serverKeyUpdate (s : HandshakeProgress) (r : UInt8) :
      s.serverFinished → HandshakeProgress.Next s ⟨true, .keyUpdate r⟩ s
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
  | clientKeyUpdate (s : HandshakeProgress) (r : UInt8) (outstanding : List Bytes) :
      s.stage = .connected → s.post = .idle outstanding →
      HandshakeProgress.Next s ⟨false, .keyUpdate r⟩ s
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

  RFC 8446 4.2.6:
    The "post_handshake_auth" extension is used to indicate that a client
    is willing to perform post-handshake authentication (Section 4.6.2).
    Servers MUST NOT send a post-handshake CertificateRequest to clients
    which do not offer this extension.  Servers MUST NOT send this
    extension.
  -/
  | postRequest (s : HandshakeProgress) (cr : CertificateRequest) :
      s.stage = .connected → s.postAuth = true →
      HandshakeProgress.Next s ⟨true, .certificateRequest cr⟩
        { s with post := s.post.request cr.context }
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

  RFC 8446 4.4.2:
    certificate_request_context:  If this message is in response to a
       CertificateRequest, the value of certificate_request_context in
       that message.  Otherwise (in the case of server authentication),
       this field SHALL be zero length.
  -/
  | postCertificate (s : HandshakeProgress) (c : Certificate) (outstanding : List Bytes) :
      s.stage = .connected → s.post = .idle outstanding → c.context ∈ outstanding →
      HandshakeProgress.Next s ⟨false, .certificate c⟩
        { s with post := .gotCertificate (outstanding.erase c.context) (!c.certificateList.isEmpty) }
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
  | postVerify (s : HandshakeProgress) (cv : CertificateVerify) (outstanding : List Bytes) :
      s.stage = .connected → s.post = .gotCertificate outstanding true →
      HandshakeProgress.Next s ⟨false, .certificateVerify cv⟩
        { s with post := .gotVerify outstanding }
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
  | postFinished (s : HandshakeProgress) (v : Bytes) (outstanding : List Bytes) :
      s.stage = .connected →
      (s.post = .gotCertificate outstanding false ∨ s.post = .gotVerify outstanding) →
      HandshakeProgress.Next s ⟨false, .finished v⟩ { s with post := .idle outstanding }

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.
-/
/-- §4, §4.4.1: state is obtained by replaying the actual messages from the start
of the connection. Arbitrary state and KeyUpdate counters are not inputs. -/
inductive HandshakeHistory : List HandshakeEvent → HandshakeProgress → Prop where
  /- No RFC rule: the empty history before the first message -/
  | start : HandshakeHistory [] {}
  /- RFC text (verbatim):
  RFC 8446 4:
    Protocol messages MUST be sent in the order defined in Section 4.4.1
    and shown in the diagrams in Section 2.  A peer which receives a
    handshake message in an unexpected order MUST abort the handshake
    with an "unexpected_message" alert.
  -/
  | step (history : List HandshakeEvent) (s next : HandshakeProgress) (e : HandshakeEvent) :
      HandshakeHistory history s → s.Next e next → HandshakeHistory (history ++ [e]) next

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.
-/
/-- §4: permissible next types are derived from the completed message history. -/
def HistoryExpects (history : List HandshakeEvent) (fromServer : Bool) (t : UInt8) : Prop :=
  ∃ s next b, HandshakeHistory history s ∧ b.msgType = t ∧ s.Next ⟨fromServer, b⟩ next

/- RFC text (verbatim):
RFC 8446 4.6.2:
  A client that receives a CertificateRequest message without having
  sent the "post_handshake_auth" extension MUST send an
  "unexpected_message" fatal alert.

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
/-- §4.6.2 explicitly requires sending an alert for an unoffered
post-handshake authentication request; it is stronger than the usual
instruction to terminate with an alert if one is sent (§6.2). -/
def RequiredPostAuthAlert (history : List HandshakeEvent) (fromServer : Bool)
    (m : Handshake) : Prop :=
  fromServer = true ∧ MainComplete history ∧ m.msgType = HsType.certificateRequest ∧
    ¬ ∃ ch, (historyClientHellos history).head? = some ch ∧ HasExt ch.exts ExtType.postHandshakeAuth

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 4.6.2:
  A client that receives a CertificateRequest message without having
  sent the "post_handshake_auth" extension MUST send an
  "unexpected_message" fatal alert.

RFC 8446 6.2:
  Error handling in TLS is very simple.  When an error is detected, the
  detecting party sends a message to its peer.  Upon transmission or
  receipt of a fatal alert message, both parties MUST immediately close
  the connection.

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
/-- The connection-level entry point for a handshake check: dispatch is
fixed and its context must describe the actual connection history. Header
errors remain rejectable even when no body can be parsed (§4, §6). -/
def ReceiveBoundHandshake (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (fromServer : Bool) (m : Handshake) : Outcome Body → Prop
  | .accept b => ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧
      receiver.Bound env history fromServer ∧
      (∃ s next, HandshakeHistory history s ∧ s.Next ⟨fromServer, b⟩ next) ∧
      (∀ ctx c, receiver = .certificate ctx → b = .certificate c →
        ctx.chain = env.chainResult ctx.certificateType c) ∧
      ReceiveHandshake (HistoryExpects history fromServer)
        (fun _ bytes => receiver.receives bytes) m (.accept b)
  | .reject a => Alert.IsError a ∧
      (RequiredPostAuthAlert history fromServer m → a = Alert.unexpectedMessage) ∧
      ((∃ s, HeaderFault (HistoryExpects history fromServer) m.msgType s a) ∨
        ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧ receiver.Bound env history fromServer ∧
          (∀ ctx c, receiver = .certificate ctx → certificateG.Parses m.body c →
            ctx.chain = env.chainResult ctx.certificateType c) ∧
          receiver.receives m.body (.reject a))
  | .close => ¬ RequiredPostAuthAlert history fromServer m ∧
      ((∃ s a, HeaderFault (HistoryExpects history fromServer) m.msgType s a) ∨
      ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧ receiver.Bound env history fromServer ∧
        (∀ ctx c, receiver = .certificate ctx → certificateG.Parses m.body c →
          ctx.chain = env.chainResult ctx.certificateType c) ∧
        receiver.receives m.body .close)

end Tls
end
