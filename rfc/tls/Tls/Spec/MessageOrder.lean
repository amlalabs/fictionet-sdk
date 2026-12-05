import Tls.Spec.HandshakeMessages
import Tls.Spec.ReceiverOutcomes

section
namespace Tls

/-! ## Handshake message order (§2, §4, §4.4.1, §4.5, §4.6) -/

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

RFC 8446 2:
   Figure 1 below shows the basic full TLS handshake:

       Client                                           Server

Key  ^ ClientHello
Exch | + key_share*
     | + signature_algorithms*
     | + psk_key_exchange_modes*
     v + pre_shared_key*       -------->
                                                  ServerHello  ^ Key
                                                 + key_share*  | Exch
                                            + pre_shared_key*  v
                                        {EncryptedExtensions}  ^  Server
                                        {CertificateRequest*}  v  Params
                                               {Certificate*}  ^
                                         {CertificateVerify*}  | Auth
                                                   {Finished}  v
                               <--------  [Application Data*]
     ^ {Certificate*}
Auth | {CertificateVerify*}
     v {Finished}              -------->
       [Application Data]      <------->  [Application Data]

              +  Indicates noteworthy extensions sent in the
                 previously noted message.

              *  Indicates optional or situation-dependent
                 messages/extensions that are not always sent.

              {} Indicates messages protected using keys
                 derived from a [sender]_handshake_traffic_secret.

              [] Indicates messages protected using keys
                 derived from [sender]_application_traffic_secret_N.

               Figure 1: Message Flow for Full TLS Handshake

RFC 8446 2.1:
        Client                                               Server

        ClientHello
        + key_share             -------->
                                                  HelloRetryRequest
                                <--------               + key_share
        ClientHello
        + key_share             -------->
                                                        ServerHello
                                                        + key_share
                                              {EncryptedExtensions}
                                              {CertificateRequest*}
                                                     {Certificate*}
                                               {CertificateVerify*}
                                                         {Finished}
                                <--------       [Application Data*]
        {Certificate*}
        {CertificateVerify*}
        {Finished}              -------->
        [Application Data]      <------->        [Application Data]

             Figure 2: Message Flow for a Full Handshake with
                           Mismatched Parameters

RFC 8446 2.2:
   Figure 3 shows a pair of handshakes in which the first handshake
   establishes a PSK and the second handshake uses it:

          Client                                               Server

   Initial Handshake:
          ClientHello
          + key_share               -------->
                                                          ServerHello
                                                          + key_share
                                                {EncryptedExtensions}
                                                {CertificateRequest*}
                                                       {Certificate*}
                                                 {CertificateVerify*}
                                                           {Finished}
                                    <--------     [Application Data*]
          {Certificate*}
          {CertificateVerify*}
          {Finished}                -------->
                                    <--------      [NewSessionTicket]
          [Application Data]        <------->      [Application Data]

   Subsequent Handshake:
          ClientHello
          + key_share*
          + pre_shared_key          -------->
                                                          ServerHello
                                                     + pre_shared_key
                                                         + key_share*
                                                {EncryptedExtensions}
                                                           {Finished}
                                    <--------     [Application Data*]
          {Finished}                -------->
          [Application Data]        <------->      [Application Data]

               Figure 3: Message Flow for Resumption and PSK

   As the server is authenticating via a PSK, it does not send a
   Certificate or a CertificateVerify message.  When a client offers
   resumption via a PSK, it SHOULD also supply a "key_share" extension
   to the server to allow the server to decline resumption and fall back
   to a full handshake, if needed.  The server responds with a
   "pre_shared_key" extension to negotiate the use of PSK key
   establishment and can (as shown here) respond with a "key_share"
   extension to do (EC)DHE key establishment, thus providing forward
   secrecy.

RFC 8446 2.3:
         Client                                               Server

         ClientHello
         + early_data
         + key_share*
         + psk_key_exchange_modes
         + pre_shared_key
         (Application Data*)     -------->
                                                         ServerHello
                                                    + pre_shared_key
                                                        + key_share*
                                               {EncryptedExtensions}
                                                       + early_data*
                                                          {Finished}
                                 <--------       [Application Data*]
         (EndOfEarlyData)
         {Finished}              -------->
         [Application Data]      <------->        [Application Data]

               +  Indicates noteworthy extensions sent in the
                  previously noted message.

               *  Indicates optional or situation-dependent
                  messages/extensions that are not always sent.

               () Indicates messages protected using keys
                  derived from a client_early_traffic_secret.

               {} Indicates messages protected using keys
                  derived from a [sender]_handshake_traffic_secret.

               [] Indicates messages protected using keys
                  derived from [sender]_application_traffic_secret_N.

               Figure 4: Message Flow for a 0-RTT Handshake
-/
/-- The client's receive states. -/
inductive ClientState where
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
     The server will send this message in response to a ClientHello
     message if it is able to find an acceptable set of parameters but the
     ClientHello does not contain sufficient information to proceed with
     the handshake.  As discussed in Section 4.1.3, the HelloRetryRequest
     has the same format as a ServerHello message, and the legacy_version,
     legacy_session_id_echo, cipher_suite, and legacy_compression_method
     fields have the same meaning.  However, for convenience we discuss
     "HelloRetryRequest" throughout this document as if it were a distinct
     message.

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
  /-- Waiting for ServerHello or HelloRetryRequest; `retried` after a
  HelloRetryRequest. -/
  | waitServerHello (retried : Bool)
  /- RFC text (verbatim):
  RFC 8446 4.3.1:
     In all handshakes, the server MUST send the EncryptedExtensions
     message immediately after the ServerHello message.  This is the first
     message that is encrypted under keys derived from the
     server_handshake_traffic_secret.
  -/
  | waitEncryptedExtensions (psk : Bool)
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
     A server which is authenticating with a certificate MAY optionally
     request a certificate from the client.  This message, if sent, MUST
     follow EncryptedExtensions.

  RFC 8446 4.4.2:
     The server MUST send a Certificate message whenever the agreed-upon
     key exchange method uses certificates for authentication (this
     includes all key exchange methods defined in this document
     except PSK).
  -/
  /-- Certificate-authenticated: CertificateRequest or Certificate next. -/
  | waitCertOrRequest
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     The server MUST send a Certificate message whenever the agreed-upon
     key exchange method uses certificates for authentication (this
     includes all key exchange methods defined in this document
     except PSK).
  -/
  | waitCertificate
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
  | waitCertificateVerify
  /- RFC text (verbatim):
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
  -/
  | waitFinished
  /- RFC text (verbatim):
  RFC 8446 4.2.6:
     The "post_handshake_auth" extension is used to indicate that a client
     is willing to perform post-handshake authentication (Section 4.6.2).
     Servers MUST NOT send a post-handshake CertificateRequest to clients
     which do not offer this extension.  Servers MUST NOT send this
     extension.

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

  RFC 8446 4.6.1:
     At any time after the server has received the client Finished
     message, it MAY send a NewSessionTicket message.  This message
     creates a unique association between the ticket value and a secret
     PSK derived from the resumption master secret (see Section 7).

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
  /-- Handshake done; `postAuth` is whether the client sent
  "post_handshake_auth". -/
  | connected (postAuth : Bool)

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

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

RFC 8446 4.6.1:
   At any time after the server has received the client Finished
   message, it MAY send a NewSessionTicket message.  This message
   creates a unique association between the ticket value and a secret
   PSK derived from the resumption master secret (see Section 7).

RFC 8446 4.6.2:
   A client that receives a CertificateRequest message without having
   sent the "post_handshake_auth" extension MUST send an
   "unexpected_message" fatal alert.

RFC 8446 4.3.2:
   Servers which are authenticating with a PSK MUST NOT send the
   CertificateRequest message in the main handshake, though they MAY
   send it in post-handshake authentication (see Section 4.6.2) provided
   that the client has sent the "post_handshake_auth" extension (see
   Section 4.2.6).
-/
/-- The handshake types a client accepts in each state. Every other type
gets "unexpected_message" (§4: "A peer which receives a handshake message
in an unexpected order MUST abort the handshake with an
"unexpected_message" alert"). This includes end_of_early_data, which
"clients receiving it MUST terminate the connection with an
"unexpected_message" alert" (§4.5), key_update before the server Finished
(§4.6.3: "Implementations that receive a KeyUpdate message prior to
receiving a Finished message MUST terminate the connection with an
"unexpected_message" alert"), and new_session_ticket before it (§4.6.1). -/
def ClientExpects : ClientState → UInt8 → Prop
  | .waitServerHello _, t => t = HsType.serverHello
  | .waitEncryptedExtensions _, t => t = HsType.encryptedExtensions
  | .waitCertOrRequest, t => t = HsType.certificateRequest ∨ t = HsType.certificate
  | .waitCertificate, t => t = HsType.certificate
  | .waitCertificateVerify, t => t = HsType.certificateVerify
  | .waitFinished, t => t = HsType.finished
  | .connected postAuth, t =>
    t = HsType.newSessionTicket ∨ t = HsType.keyUpdate ∨
    (postAuth = true ∧ t = HsType.certificateRequest)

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

RFC 8446 4.6.2:
   Note: Because client authentication could involve prompting the user,
   servers MUST be prepared for some delay, including receiving an
   arbitrary number of other messages between sending the
   CertificateRequest and receiving a response.  In addition, clients
   which receive multiple CertificateRequests in close succession MAY
   respond to them in a different order than they were received (the
   certificate_request_context value allows the server to disambiguate
   the responses).
-/
/-- Where the server is in the client's response to a post-handshake
CertificateRequest (§4.6.2: "All of the client's messages for a given
response MUST appear consecutively on the wire with no intervening messages
of other types"). -/
inductive PostAuth where
  /- RFC text (verbatim):
  RFC 8446 4.6.2:
     Note: Because client authentication could involve prompting the user,
     servers MUST be prepared for some delay, including receiving an
     arbitrary number of other messages between sending the
     CertificateRequest and receiving a response.  In addition, clients
     which receive multiple CertificateRequests in close succession MAY
     respond to them in a different order than they were received (the
     certificate_request_context value allows the server to disambiguate
     the responses).
  -/
  /-- No response in progress; `outstanding` lists the contexts of
  CertificateRequests not yet answered. -/
  | idle (outstanding : List Bytes)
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
  /-- A Certificate arrived; `nonEmpty` says a CertificateVerify follows. -/
  | gotCertificate (outstanding : List Bytes) (nonEmpty : Bool)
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
  | gotVerify (outstanding : List Bytes)

/- RFC text (verbatim):
RFC 8446 4.6.2:
   Note: Because client authentication could involve prompting the user,
   servers MUST be prepared for some delay, including receiving an
   arbitrary number of other messages between sending the
   CertificateRequest and receiving a response.  In addition, clients
   which receive multiple CertificateRequests in close succession MAY
   respond to them in a different order than they were received (the
   certificate_request_context value allows the server to disambiguate
   the responses).
-/
/-- §4.6.2: the server sent a post-handshake CertificateRequest with this
certificate_request_context; the client now owes an answer to it. The
server may send one while an answer to an earlier one is arriving, so
every state records it ("clients which receive multiple
CertificateRequests in close succession MAY respond to them in a
different order than they are received"). -/
def PostAuth.request (context : Bytes) : PostAuth → PostAuth
  | .idle o => .idle (o ++ [context])
  | .gotCertificate o n => .gotCertificate (o ++ [context]) n
  | .gotVerify o => .gotVerify (o ++ [context])

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

RFC 8446 2:
   Figure 1 below shows the basic full TLS handshake:

       Client                                           Server

Key  ^ ClientHello
Exch | + key_share*
     | + signature_algorithms*
     | + psk_key_exchange_modes*
     v + pre_shared_key*       -------->
                                                  ServerHello  ^ Key
                                                 + key_share*  | Exch
                                            + pre_shared_key*  v
                                        {EncryptedExtensions}  ^  Server
                                        {CertificateRequest*}  v  Params
                                               {Certificate*}  ^
                                         {CertificateVerify*}  | Auth
                                                   {Finished}  v
                               <--------  [Application Data*]
     ^ {Certificate*}
Auth | {CertificateVerify*}
     v {Finished}              -------->
       [Application Data]      <------->  [Application Data]

              +  Indicates noteworthy extensions sent in the
                 previously noted message.

              *  Indicates optional or situation-dependent
                 messages/extensions that are not always sent.

              {} Indicates messages protected using keys
                 derived from a [sender]_handshake_traffic_secret.

              [] Indicates messages protected using keys
                 derived from [sender]_application_traffic_secret_N.

               Figure 1: Message Flow for Full TLS Handshake

RFC 8446 2.1:
        Client                                               Server

        ClientHello
        + key_share             -------->
                                                  HelloRetryRequest
                                <--------               + key_share
        ClientHello
        + key_share             -------->
                                                        ServerHello
                                                        + key_share
                                              {EncryptedExtensions}
                                              {CertificateRequest*}
                                                     {Certificate*}
                                               {CertificateVerify*}
                                                         {Finished}
                                <--------       [Application Data*]
        {Certificate*}
        {CertificateVerify*}
        {Finished}              -------->
        [Application Data]      <------->        [Application Data]

             Figure 2: Message Flow for a Full Handshake with
                           Mismatched Parameters

RFC 8446 2.3:
         Client                                               Server

         ClientHello
         + early_data
         + key_share*
         + psk_key_exchange_modes
         + pre_shared_key
         (Application Data*)     -------->
                                                         ServerHello
                                                    + pre_shared_key
                                                        + key_share*
                                               {EncryptedExtensions}
                                                       + early_data*
                                                          {Finished}
                                 <--------       [Application Data*]
         (EndOfEarlyData)
         {Finished}              -------->
         [Application Data]      <------->        [Application Data]

               +  Indicates noteworthy extensions sent in the
                  previously noted message.

               *  Indicates optional or situation-dependent
                  messages/extensions that are not always sent.

               () Indicates messages protected using keys
                  derived from a client_early_traffic_secret.

               {} Indicates messages protected using keys
                  derived from a [sender]_handshake_traffic_secret.

               [] Indicates messages protected using keys
                  derived from [sender]_application_traffic_secret_N.

               Figure 4: Message Flow for a 0-RTT Handshake
-/
/-- The server's receive states. -/
inductive ServerState where
  /- RFC text (verbatim):
  RFC 8446 4.1.4:
     The server will send this message in response to a ClientHello
     message if it is able to find an acceptable set of parameters but the
     ClientHello does not contain sufficient information to proceed with
     the handshake.  As discussed in Section 4.1.3, the HelloRetryRequest
     has the same format as a ServerHello message, and the legacy_version,
     legacy_session_id_echo, cipher_suite, and legacy_compression_method
     fields have the same meaning.  However, for convenience we discuss
     "HelloRetryRequest" throughout this document as if it were a distinct
     message.

  RFC 8446 4.1.2:
     Because TLS 1.3 forbids renegotiation, if a server has negotiated
     TLS 1.3 and receives a ClientHello at any other time, it MUST
     terminate the connection with an "unexpected_message" alert.
  -/
  | waitClientHello (retried : Bool)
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

  RFC 8446 4.2.10:
     0-RTT messages sent in the first flight have the same (encrypted)
     content types as messages of the same type sent in other flights
     (handshake and application_data) but are protected under different
     keys.  After receiving the server's Finished message, if the server
     has accepted early data, an EndOfEarlyData message will be sent to
     indicate the key change.  This message will be encrypted with the
     0-RTT traffic keys.

  RFC 8446 4.2.11.3:
     Clients are permitted to "stream" 0-RTT data until they receive the
     server's Finished, only then sending the EndOfEarlyData message,
     followed by the rest of the handshake.  In order to avoid deadlocks,
     when accepting "early_data", servers MUST process the client's
     ClientHello and then immediately send their flight of messages,
     rather than waiting for the client's EndOfEarlyData message before
     sending its ServerHello.
  -/
  /-- The server accepted 0-RTT without QUIC: early application data, then
  EndOfEarlyData (§4.5; over QUIC there is none, RFC 9001 §8.3:
  `HandshakeProgress.afterServerFinished` never leads to it). `certRequested` is whether it sent
  a CertificateRequest. -/
  | waitEndOfEarlyData (certRequested : Bool)
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     The client MUST send a Certificate message if and only if the server
     has requested client authentication via a CertificateRequest message
     (Section 4.3.2).  If the server requests client authentication but no
     suitable certificate is available, the client MUST send a Certificate
     message containing no certificates (i.e., with the "certificate_list"
     field having length 0).  A Finished message MUST be sent regardless
     of whether the Certificate message is empty.
  -/
  | waitClientCertificate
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
  | waitClientCertificateVerify
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     The client MUST send a Certificate message if and only if the server
     has requested client authentication via a CertificateRequest message
     (Section 4.3.2).  If the server requests client authentication but no
     suitable certificate is available, the client MUST send a Certificate
     message containing no certificates (i.e., with the "certificate_list"
     field having length 0).  A Finished message MUST be sent regardless
     of whether the Certificate message is empty.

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
  -/
  | waitClientFinished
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
  | connected (post : PostAuth)

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

RFC 8446 4.1.2:
   Because TLS 1.3 forbids renegotiation, if a server has negotiated
   TLS 1.3 and receives a ClientHello at any other time, it MUST
   terminate the connection with an "unexpected_message" alert.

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
/-- The handshake types a server accepts in each state; every other type
gets "unexpected_message" (§4). A ClientHello after the handshake is one of
them (§4.1.2: "if a server has negotiated TLS 1.3 and receives a
ClientHello at any other time, it MUST terminate the connection with an
"unexpected_message" alert"), as are server-only messages (§4.5: "Servers
MUST NOT send this message" is the client side; ServerHello,
EncryptedExtensions, CertificateRequest and NewSessionTicket are never sent
by a client). -/
def ServerExpects : ServerState → UInt8 → Prop
  | .waitClientHello _, t => t = HsType.clientHello
  | .waitEndOfEarlyData _, t => t = HsType.endOfEarlyData
  | .waitClientCertificate, t => t = HsType.certificate
  | .waitClientCertificateVerify, t => t = HsType.certificateVerify
  | .waitClientFinished, t => t = HsType.finished
  | .connected (.idle outstanding), t =>
    t = HsType.keyUpdate ∨ (outstanding ≠ [] ∧ t = HsType.certificate)
  | .connected (.gotCertificate _ nonEmpty), t =>
    (nonEmpty = true ∧ t = HsType.certificateVerify) ∨
    (nonEmpty = false ∧ t = HsType.finished)
  | .connected (.gotVerify _), t => t = HsType.finished

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

RFC 8446 4:
      enum {
          client_hello(1),
          server_hello(2),
          new_session_ticket(4),
          end_of_early_data(5),
          encrypted_extensions(8),
          certificate(11),
          certificate_request(13),
          certificate_verify(15),
          finished(20),
          key_update(24),
          message_hash(254),
          (255)
      } HandshakeType;

      struct {
          HandshakeType msg_type;    /* handshake type */
          uint24 length;             /* remaining bytes in message */
          select (Handshake.msg_type) {
              case client_hello:          ClientHello;
              case server_hello:          ServerHello;
              case end_of_early_data:     EndOfEarlyData;
              case encrypted_extensions:  EncryptedExtensions;
              case certificate_request:   CertificateRequest;
              case certificate:           Certificate;
              case certificate_verify:    CertificateVerify;
              case finished:              Finished;
              case new_session_ticket:    NewSessionTicket;
              case key_update:            KeyUpdate;
          };
      } Handshake;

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
/-- §4, §6: rules on the handshake header of a received message, before
its body: the type must be one §4 defines and one the state expects. An
unknown type is both unexpected (§4) and "an invalid enum" (§6, whose
example for "illegal_parameter"); either alert is allowed. -/
inductive HeaderFault (expects : UInt8 → Prop) (t : UInt8) : Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4:
        enum {
            client_hello(1),
            server_hello(2),
            new_session_ticket(4),
            end_of_early_data(5),
            encrypted_extensions(8),
            certificate(11),
            certificate_request(13),
            certificate_verify(15),
            finished(20),
            key_update(24),
            message_hash(254),
            (255)
        } HandshakeType;

        struct {
            HandshakeType msg_type;    /* handshake type */
            uint24 length;             /* remaining bytes in message */
            select (Handshake.msg_type) {
                case client_hello:          ClientHello;
                case server_hello:          ServerHello;
                case end_of_early_data:     EndOfEarlyData;
                case encrypted_extensions:  EncryptedExtensions;
                case certificate_request:   CertificateRequest;
                case certificate:           Certificate;
                case certificate_verify:    CertificateVerify;
                case finished:              Finished;
                case new_session_ticket:    NewSessionTicket;
                case key_update:            KeyUpdate;
            };
        } Handshake;

  RFC 8446 4:
     Protocol messages MUST be sent in the order defined in Section 4.4.1
     and shown in the diagrams in Section 2.  A peer which receives a
     handshake message in an unexpected order MUST abort the handshake
     with an "unexpected_message" alert.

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
  | unknownType (a : UInt8) :
      ¬ KnownHsType t → (a = Alert.unexpectedMessage ∨ a = Alert.illegalParameter) →
      HeaderFault expects t .must a
  /- RFC text (verbatim):
  RFC 8446 4:
     Protocol messages MUST be sent in the order defined in Section 4.4.1
     and shown in the diagrams in Section 2.  A peer which receives a
     handshake message in an unexpected order MUST abort the handshake
     with an "unexpected_message" alert.

  RFC 8446 6.2:
     unexpected_message:  An inappropriate message (e.g., the wrong
        handshake message, premature Application Data, etc.) was received.
        This alert should never be observed in communication between
        proper implementations.
  -/
  | unexpected :
      KnownHsType t → ¬ expects t →
      HeaderFault expects t .must Alert.unexpectedMessage

/- RFC text (verbatim):
RFC 8446 4:
   Protocol messages MUST be sent in the order defined in Section 4.4.1
   and shown in the diagrams in Section 2.  A peer which receives a
   handshake message in an unexpected order MUST abort the handshake
   with an "unexpected_message" alert.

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
-/
/-- A complete received handshake message: the header rules first, then
the body by its type (`bodyOutcome` is the per-message `Receive…` relation
for the body bytes, chosen by the type). The receiver may reject for any
fault of the header or the body; it may accept only if the header is
expected and the body is accepted. -/
def ReceiveHandshake (expects : UInt8 → Prop)
    (bodyOutcome : UInt8 → Bytes → Outcome Body → Prop) (m : Handshake) :
    Outcome Body → Prop
  | .accept b => handshakeG.syn m ∧ (∃ h, BodyParses h m.msgType m.body b) ∧
      expects m.msgType ∧ KnownHsType m.msgType ∧ bodyOutcome m.msgType m.body (.accept b)
  | .reject a => Alert.IsError a ∧
      ((∃ s, HeaderFault expects m.msgType s a) ∨ bodyOutcome m.msgType m.body (.reject a))
  | .close => (∃ s a, HeaderFault expects m.msgType s a) ∨ bodyOutcome m.msgType m.body .close

end Tls
end
