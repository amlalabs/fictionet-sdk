import Tls.Spec.CertificateSendOk
import Tls.Spec.FlightsOk
import Tls.Spec.ReceivePolicy
import Tls.Spec.ServerReply

section
namespace Tls

/-- §4–§6: the successful read path of a connection, binding both directions'
wire bytes, reassembly, message contexts, key generations and sequence
numbers. A record the receiver rejects (`ReceiveRecord` with a `reject` or
`close` outcome) may only be the last one read (§6.2); a handshake message
it rejects is judged by `ReceiveBoundHandshake`. `after` and `afterMessages` are the records and
completed messages the local endpoint sent after its last read (§4: a
client's ClientHello, a server's flight, a reply), held to the same sender
rules as the records sent before each read. -/
def AcceptedReceiveRunOk (env : HandshakeEnvironment) (policy : ReceivePolicy)
    (fromServer : Bool) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (run : List ReceiveFrame) (maxEarlyData : Option UInt32 := none)
    (after : List SendEv := []) (afterMessages : List HandshakeEvent := []) : Prop :=
  let sent := sentRecordsThrough run run.length ++ after
  let history := receiveRunHistory run ++ afterMessages
  policy.statelessServer = env.statelessServer ∧
  ∃ content outgoing earlyOffered,
  (earlyOffered = true ↔ fromServer = true ∧ HistoryEarlyOffered history) ∧
  SentRecordsWitnessOk (!fromServer) earlyOffered encrypt iv sent content outgoing ∧
  (∀ limit, maxEarlyData = some limit →
    ((List.range sent.length).foldl (fun total j =>
      match sent[j]? with
      | some (.record .early .appData _) => total + (content j).length
      | _ => total) 0) ≤ limit.toNat) ∧
  (fromServer = false → ∀ ch first,
    (historyClientHellos history).head? = some ch →
    outgoing.head? = some first →
    let records := sentRecordSlices sent content
    (∃ j, j < records.length ∧
      (((records.take j).filterMap fun r => match r with
        | .handshake bytes => some bytes | .other _ => none).flatten.length =
          (handshakeG.enc first).length)) →
    ServerCompatCcsOk ch first records) ∧
  ReadRunOk rc (fun i => runReadKey run i fromServer) (run.map (·.record)) ∧
  -- The records sent after the last read.
  SentSegmentOk fromServer earlyOffered sent content (sentRecordsThrough run run.length).length
    (sentMessagesThrough run run.length) (receiveRunHistory run) after afterMessages ∧
  ∀ i f, run[i]? = some f →
    ReceiveContextBound policy fromServer run i f ∧
    (∃ s, HandshakeHistory (frameHistory run i) s) ∧
    SentSegmentOk fromServer earlyOffered sent content (sentRecordsThrough run i).length
      (sentMessagesThrough run i)
      ((run.take i).flatMap fun prior => prior.sentMessages ++ prior.received)
      f.sentRecords f.sentMessages ∧
    ReceiveRecord f.record.ctx rc f.record.wire f.outcome ∧
    (∀ j e, f.received[j]? = some e → e.fromServer = fromServer ∧
      ReceiveBoundHandshake env (frameHistory run i ++ f.received.take j) fromServer
        e.message (.accept e.body)) ∧
    (match f.outcome with
     | .drop => f.received = [] ∧ f.pending = framePending run i
     | .deliver t bytes =>
       -- §6.1 "Any data received after a closure alert has been received
       -- MUST be ignored." The record-layer rules above still apply.
       (PeerClosing run i ∧ t ≠ ContentType.alert →
         f.received = [] ∧ f.pending = framePending run i) ∧
       (¬ (PeerClosing run i ∧ t ≠ ContentType.alert) →
         if t = ContentType.handshake then
           StreamSplits (framePending run i ++ bytes) (historyMessages f.received) f.pending ∧
           (∀ j e, f.received[j]? = some e → MustEndRecord e.body.msgType →
             j + 1 = f.received.length ∧ f.pending = [])
         else f.received = [] ∧ f.pending = [] ∧
           (t = ContentType.applicationData →
             HistoryAllowsApplication (frameHistory run i) fromServer ∨
             (fromServer = false ∧ f.record.ctx.readKey = .early ∧
               HistoryEarlyOffered (frameHistory run i) ∧
                 HistoryEarlyAccepted (receiveRunHistory run))))
     -- §6.2 "Whenever an implementation encounters a fatal error
     -- condition, it SHOULD send an appropriate fatal alert and MUST close
     -- the connection without sending or receiving any additional data":
     -- a rejected record is the last one read, completes no message, and
     -- after it the endpoint sends no handshake message and no record but
     -- the alert; a `close` outcome closes without one.
     | .reject _ =>
       i + 1 = run.length ∧ f.received = [] ∧ afterMessages = [] ∧
       ∀ ev ∈ after, ∀ key c wire, ev = .record key c wire → c = .alert
     | .close => i + 1 = run.length ∧ f.received = [] ∧ afterMessages = [] ∧ after = [])

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C
-/
/-- §4.1.4: the actual retry, if any, in the preceding history. -/
def historyRetry (history : List HandshakeEvent) : Option ServerHello :=
  (historyServerHellos history).find? fun sh => sh.random == helloRetryRequestRandom

/- RFC text (verbatim):
RFC 8446 4.2.11.2:
  The PSK binder value forms a binding between a PSK and the current
  handshake, as well as a binding between the handshake in which the
  PSK was generated (if via a NewSessionTicket message) and the current
  handshake.  Each entry in the binders list is computed as an HMAC
  over a transcript hash (see Section 4.4.1) containing a partial
  ClientHello up to and including the PreSharedKeyExtension.identities
  field.  That is, it includes all of the ClientHello but not the
  binders list itself.  The length fields for the message (including
  the overall length, the length of the extensions block, and the
  length of the "pre_shared_key" extension) are all set as if binders
  of the correct lengths were present.

RFC 8446 4.2.11.2:
  The PskBinderEntry is computed in the same way as the Finished
  message (Section 4.4.4) but with the BaseKey being the binder_key
  derived via the key schedule from the corresponding PSK which is
  being offered (see Section 7.1).

RFC 8446 4.2.11.2:
  If the handshake includes a HelloRetryRequest, the initial
  ClientHello and HelloRetryRequest are included in the transcript
  along with the new ClientHello.  For instance, if the client sends
  ClientHello1, its binder will be computed over:

     Transcript-Hash(Truncate(ClientHello1))

  Where Truncate() removes the binders list from the ClientHello.

  If the server responds with a HelloRetryRequest and the client then
  sends ClientHello2, its binder will be computed over:

     Transcript-Hash(ClientHello1,
                     HelloRetryRequest,
                     Truncate(ClientHello2))

  The full ClientHello1/ClientHello2 is included in all other handshake
  hash computations.  Note that in the first flight,
  Truncate(ClientHello1) is hashed directly, but in the second flight,
  ClientHello1 is hashed and then reinjected as a "message_hash"
  message, as described in Section 4.4.1.

RFC 8446 4.2.10:
  For PSKs provisioned via NewSessionTicket, a server MUST validate
  that the ticket age for the selected PSK identity (computed by
  subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
  modulo 2^32) is within a small tolerance of the time since the ticket
  was issued (see Section 8).  If it is not, the server SHOULD proceed
  with the handshake but reject 0-RTT, and SHOULD NOT take any other
  action that assumes that this ClientHello is fresh.

RFC 8446 4.1.2:
  -  Updating the "pre_shared_key" extension if present by recomputing
     the "obfuscated_ticket_age" and binder values and (optionally)
     removing any PSKs which are incompatible with the server's
     indicated cipher suite.

RFC 8446 8.3:
  In order to implement this mechanism, a server needs to store the
  time that the server generated the session ticket, offset by an
  estimate of the round-trip time between client and server.  I.e.,

      adjusted_creation_time = creation_time + estimated_RTT

  This value can be encoded in the ticket, thus avoiding the need to
  keep state for each outstanding ticket.  The server can determine the
  client's view of the age of the ticket by subtracting the ticket's
  "ticket_age_add" value from the "obfuscated_ticket_age" parameter in
  the client's "pre_shared_key" extension.  The server can determine
  the expected_arrival_time of the ClientHello as:

    expected_arrival_time = adjusted_creation_time + clients_ticket_age

  When a new ClientHello is received, the expected_arrival_time is then
  compared against the current server wall clock time and if they
  differ by more than a certain amount, 0-RTT is rejected, though the
  1-RTT handshake can be allowed to complete.

RFC 8446 9.2:
  In the absence of an application profile standard specifying
  otherwise, a TLS-compliant application MUST implement the following
  TLS extensions:

RFC 8446 4.4.2.2:
  If the server cannot produce a certificate chain that is signed only
  via the indicated supported algorithms, then it SHOULD continue the
  handshake by sending the client a certificate chain of its choice
  that may include algorithms that are not known to be supported by the
  client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
  algorithm in general, but MAY do so if the client's advertisement
  permits it, and MUST NOT do so otherwise.
-/
/-- §4.2.11.2: a server's PSK indices and binder transcript name actual
identities and actual preceding messages, with fixed connection primitives.
§4.2.10, §4.2.11.1, §8.3: a resumption PSK's elapsed time is measured from
its stored issue time to when the server answers this ClientHello. After a
HelloRetryRequest the server answers ClientHello2 later than ClientHello1,
and the client recomputed its ticket ages for it (§4.1.2), so the elapsed
time is per ClientHello, not fixed for the connection. §9.2: the server
recognizes the extensions its implementation implements. §4.4.2.2: whether
the server can produce a chain signed only via the client's algorithms is
judged on the certificates its Certificate message is checked against. -/
def ServerPolicy.Bound (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (ch : ClientHello) (pol : ServerPolicy) : Prop :=
  pol.fns = env.hashFns ∧ env.recognition true = pol.impl.extensions ∧
  pol.certFacts = env.facts ∧
  (∀ o, OfferedPsksOf ch o → ∀ (i : Nat) (identity : PskIdentity),
    o.identities[i]? = some identity →
      pol.pskHash i = env.knownPskHash identity.identity ∧
      pol.pskTicket i = (env.knownPskTicket identity.identity).map
        (fun stored => (stored.1, pol.answeredAt - stored.2)) ∧
      pol.binderKey i = env.binderKey identity.identity) ∧
  (match historyRetry history with
   | none => pol.prior = none
   | some hrr => ∃ first, (historyClientHellos history).head? = some first ∧
       pol.prior = some (clientHelloMsg first, serverHelloMsg hrr))

/- RFC text (verbatim):
RFC 8446 4.2.11.2:
  The PskBinderEntry is computed in the same way as the Finished
  message (Section 4.4.4) but with the BaseKey being the binder_key
  derived via the key schedule from the corresponding PSK which is
  being offered (see Section 7.1).

RFC 8446 4.2.11:
  Each PSK is associated with a single Hash algorithm.  For PSKs
  established via the ticket mechanism (Section 4.6.1), this is the KDF
  Hash algorithm on the connection where the ticket was established.
  For externally established PSKs, the Hash algorithm MUST be set when
  the PSK is established or default to SHA-256 if no such algorithm is
  defined.  The server MUST ensure that it selects a compatible PSK
  (if any) and cipher suite.

RFC 8446 9.2:
  In the absence of an application profile standard specifying
  otherwise, a TLS-compliant application MUST implement the following
  TLS extensions:
-/
/-- §4.2.11.2: the client's index-based binder interface uses the key of
the PSK identity in that index, not an unrelated freely chosen key. §9.2:
the client recognizes the extensions its implementation implements. -/
def ClientPolicy.Bound (env : HandshakeEnvironment) (client : ClientPolicy) : Prop :=
  client.fns = env.hashFns ∧ env.recognition false = client.impl.extensions ∧
  ∀ (i : Nat) (origin : PskOrigin), client.pskOrigins[i]? = some origin →
    client.binderKey i = env.binderKey origin.identity ∧
    ∀ info, origin.info = some info → env.clientPskHash origin.identity = info.1

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 4.4.3:
  If the CertificateVerify message is sent by a server, the signature
  algorithm MUST be one offered in the client's "signature_algorithms"
  extension unless no valid certificate chain can be produced without
  unsupported algorithms (see Section 4.2.3).

RFC 8446 4.4.3:
  If sent by a client, the signature algorithm used in the signature
  MUST be one of those present in the supported_signature_algorithms
  field of the "signature_algorithms" extension in the
  CertificateRequest message.

RFC 8446 4.4.2:
  certificate_request_context:  If this message is in response to a
     CertificateRequest, the value of certificate_request_context in
     that message.  Otherwise (in the case of server authentication),
     this field SHALL be zero length.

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

RFC 8446 4.6.1:
  ticket_nonce:  A per-ticket value that is unique across all tickets
     issued on this connection.

RFC 8446 4.6.3:
  request_update:  Indicates whether the recipient of the KeyUpdate
     should respond with its own KeyUpdate.  If an implementation
     receives any other value, it MUST terminate the connection with an
     "illegal_parameter" alert.

RFC 8446 4.3.2:
  A server which is authenticating with a certificate MAY optionally
  request a certificate from the client.  This message, if sent, MUST
  follow EncryptedExtensions.

RFC 7250 4.2:
   If the TLS
   server wants to request a certificate from the client (via the
   certificate_request message), it MUST include the
   client_certificate_type extension in the server hello.

RFC 7250 4.2:
   If the server does not send a certificate_request payload (for
   example, because client authentication happens at the application
   layer or no client authentication is required) or none of the
   certificates supported by the client (as indicated in the
   client_certificate_type extension in the client hello) match the
   server-supported certificate types, then the client_certificate_type
   payload in the server hello MUST be omitted.
-/
/-- §4.1–§4.6: sender checks dispatched on the actual outgoing body.
`serverFor` describes the server's fixed policy and PSK knowledge for its
answer to the first ClientHello (`false`) and, after a HelloRetryRequest,
to the second (`true`), keyed by whether the history holds a retry (§4.1.4:
the two hellos may share their bytes, so the hello cannot be the key); its
transcript and identity-indexed keys are checked against
the connection. The actual EncryptedExtensions, when sent, must agree with
the actual ServerHello through `ServerReplyOk`. -/
def SentHandshakeEventOk (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (ages : Nat → Nat)
    (history : List HandshakeEvent) (e : HandshakeEvent) : Prop :=
  (∃ s next, HandshakeHistory history s ∧ s.Next e next) ∧
  match e.body with
  | .clientHello ch =>
    client.Bound env ∧
    (match historyRetry history with
     | none => ClientHelloOk client ch
     | some hrr => ∃ first, (historyClientHellos history).head? = some first ∧
         SecondClientHelloOk client ages first hrr ch)
  | .serverHello sh =>
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧
      (serverFor (historyRetry history).isSome).Bound env history ch ∧
      ((sh.IsRetry ∧
          ServerReplyOk (serverFor (historyRetry history).isSome) (historyRetry history) ch
            (.retry sh)) ∨
       (¬ sh.IsRetry ∧ ∃ ee,
         ServerReplyOk (serverFor (historyRetry history).isSome) (historyRetry history) ch (.hello sh ee)))
  | .encryptedExtensions ee =>
    ∃ ch sh, (historyClientHellos history).getLast? = some ch ∧
      (historyServerHellos history).getLast? = some sh ∧ ¬ sh.IsRetry ∧
      (serverFor (historyRetry history).isSome).Bound env history ch ∧
      ServerReplyOk (serverFor (historyRetry history).isSome) (historyRetry history) ch (.hello sh ee)
  | .certificateRequest cr =>
    (∃ ctx, (HandshakeReceiver.certificateRequest ctx).Bound env history true ∧
      CertificateRequestOk ctx.sent ctx.phase ctx.pskAuth ctx.earlierContexts cr) ∧
    -- §4.3.2, RFC 7250 §4.2: a main-handshake CertificateRequest is the one
    -- `ServerPolicy.requestsClientCertificate` announced to
    -- `EncryptedExtensionsOk`.
    (¬ MainComplete history → (serverFor (historyRetry history).isSome).requestsClientCertificate = true)
  | .certificate c =>
    ∃ own certificateType ee,
      (c.certificateList = [] ∨ own ∈ env.ownCertificates e.fromServer) ∧
      (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
      NegotiatedCertificateType ee e.fromServer certificateType ∧
      (if e.fromServer then
        ∃ ch advertised, (historyClientHellos history).getLast? = some ch ∧
          ServerCertificateOk ch env.facts own advertised c certificateType
       else ∃ cr ∈ outstandingRequests history, cr.context = c.context ∧
          ClientCertificateOk cr env.facts own c certificateType)
  | .certificateVerify cv =>
    ∃ ctx fallback extensions,
      (HandshakeReceiver.certificateVerify ctx).Bound env history e.fromServer ∧
      HistorySignatureSource e.fromServer history extensions ∧
      CertificateVerifyOk e.fromServer ctx.offered fallback ctx.keyCompatible ctx.sigVerify
        ctx.hash ctx.context cv env.facts extensions
  | .finished v =>
    (∃ ctx, (HandshakeReceiver.finished ctx).Bound env history e.fromServer ∧ FinishedOk ctx v) ∧
    -- §4.3.2, RFC 7250 §4.2: a server flight that ends without a
    -- CertificateRequest is one whose policy did not request a client
    -- certificate.
    (e.fromServer = true → ¬ MainComplete history → historyRequests history = [] →
      (serverFor (historyRetry history).isSome).requestsClientCertificate = false)
  | .newSessionTicket ticket =>
    NewSessionTicketOk (history.filterMap fun prior => match prior.fromServer, prior.body with
      | true, .newSessionTicket t => some t.ticketNonce
      | _, _ => none) ticket
  | .keyUpdate r => r = KeyUpdateRequest.updateNotRequested ∨ r = KeyUpdateRequest.updateRequested
  | .endOfEarlyData => True

/- RFC text (verbatim):
RFC 8446 4.2.10:
  The parameters for the 0-RTT data (version, symmetric cipher suite,
  Application-Layer Protocol Negotiation (ALPN) [RFC7301] protocol,
  etc.) are those associated with the PSK in use.  For externally
  provisioned PSKs, the associated values are those provisioned along
  with the key.  For PSKs established via a NewSessionTicket message,
  the associated values are those which were negotiated in the
  connection which established the PSK.  The PSK used to encrypt the
  early data MUST be the first PSK listed in the client's
  "pre_shared_key" extension.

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

RFC 8446 7.3:
  [sender] denotes the sending side.  The value of Secret for each
  record type is shown in the table below.

      +-------------------+---------------------------------------+
      | Record Type       | Secret                                |
      +-------------------+---------------------------------------+
      | 0-RTT Application | client_early_traffic_secret           |
      |                   |                                       |
      | Handshake         | [sender]_handshake_traffic_secret     |
      |                   |                                       |
      | Application Data  | [sender]_application_traffic_secret_N |
      +-------------------+---------------------------------------+
-/
/-- §4.2.10: every early record uses the first identity's traffic material
and stored cipher suite. The §7 derivation is external, but selecting its
input identity and suite is a TLS handshake requirement. -/
def EarlyTrafficBound (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (fromServer : Bool) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (run : List ReceiveFrame) (after : List SendEv := [])
    (afterMessages : List HandshakeEvent := []) : Prop :=
  ((∃ content wire, SendEv.record .early content wire ∈ sentRecordsThrough run run.length ++ after) →
    fromServer = true ∧ ∃ ch identity suite alpn limit,
      (historyClientHellos (receiveRunHistory run ++ afterMessages)).head? = some ch ∧
      ClientEarlyDataOk client ch identity suite alpn limit ∧
      env.earlyParameters identity = some (suite, alpn) ∧
      encrypt .early = env.earlyEncrypt identity suite ∧ iv .early = env.earlyIv identity suite) ∧
  ((∃ f ∈ run, f.record.ctx.readKey = .early) →
    fromServer = false ∧ ∃ ch o first suite alpn limit p,
      (historyClientHellos (receiveRunHistory run)).head? = some ch ∧
      OfferedPsksOf ch o ∧ o.identities.head? = some first ∧
      (serverFor false).earlyDataOrigin = some p ∧ p.identity = first.identity ∧
      p.EarlyParameters suite alpn limit ∧ env.earlyParameters first.identity = some (suite, alpn) ∧
      rc.decrypt .early = env.earlyDecrypt first.identity suite ∧
      rc.iv .early = env.earlyIv first.identity suite)

end Tls
end
