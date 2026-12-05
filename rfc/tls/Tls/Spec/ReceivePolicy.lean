import Tls.Spec.HandshakeNext
import Tls.Spec.ReceiveFrames
import Tls.Spec.SentRecords

section
namespace Tls

/- RFC text (verbatim):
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

RFC 8446 4.2.2:
  When a server is operating statelessly, it may receive an unprotected
  record of type change_cipher_spec between the first and second
  ClientHello (see Section 5).  Since the server is not storing any
  state, this will appear as if it were the first message to be
  received.  Servers operating statelessly MUST ignore these records.
-/
/-- The configured bound on discarding rejected early ciphertext, and the
server's stateless retry mode (§4.2.2, §4.2.10). These are configuration,
not independent flags chosen afresh for each received record. -/
structure ReceivePolicy where
  /- RFC text (verbatim):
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
  -/
  maxSkippedEarlyBytes : Nat
  /- RFC text (verbatim):
  RFC 8446 4.2.2:
    When a server is operating statelessly, it may receive an unprotected
    record of type change_cipher_spec between the first and second
    ClientHello (see Section 5).  Since the server is not storing any
    state, this will appear as if it were the first message to be
    received.  Servers operating statelessly MUST ignore these records.
  -/
  statelessServer : Bool

/- RFC text (verbatim):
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
-/
/-- §4.2.10: count discarded ciphertext against the configured skipping bound. -/
def skippedEarlyBytes (run : List ReceiveFrame) : Nat :=
  run.foldl (fun total f => match f.outcome with
    | .drop => if f.record.wire.head? == some ContentType.applicationData
      then total + (f.record.wire.length - 5) else total
    | _ => total) 0

/- RFC text (verbatim):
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
-/
/-- A successful handshake-key deprotection ends trial decryption even if
the first message is fragmented and not yet complete (§4.2.10). -/
def HandshakeDeprotected (run : List ReceiveFrame) : Prop :=
  ∃ f ∈ run, f.record.ctx.readKey = .handshake ∧ f.record.deprotected = true

/- RFC text (verbatim):
RFC 8446 5:
  An implementation may receive an unencrypted record of type
  change_cipher_spec consisting of the single byte value 0x01 at any
  time after the first ClientHello message has been sent or received
  and before the peer's Finished message has been received and MUST
  simply drop it without further processing.  Note that this record may
  appear at a point at the handshake where the implementation is
  expecting protected records, and so it is necessary to detect this
  condition prior to attempting to deprotect the record.  An
  implementation which receives any other change_cipher_spec value or
  which receives a protected change_cipher_spec record MUST abort the
  handshake with an "unexpected_message" alert.  If an implementation
  detects a change_cipher_spec record received before the first
  ClientHello message or after the peer's Finished message, it MUST be
  treated as an unexpected record type (though stateless servers may
  not be able to distinguish these cases from allowed cases).

RFC 8446 4.2.2:
  When a server is operating statelessly, it may receive an unprotected
  record of type change_cipher_spec between the first and second
  ClientHello (see Section 5).  Since the server is not storing any
  state, this will appear as if it were the first message to be
  received.  Servers operating statelessly MUST ignore these records.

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
  If any of these checks fail, the server MUST NOT respond with the
  extension and must discard all the first-flight data using one of the
  first two mechanisms listed above (thus falling back to 1-RTT or
  2-RTT).  If the client attempts a 0-RTT handshake but the server
  rejects it, the server will generally not have the 0-RTT record
  protection keys and must instead use trial decryption (either with
  the 1-RTT handshake keys or by looking for a cleartext ClientHello in
  the case of a HelloRetryRequest) to find the first non-0-RTT message.

RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.
-/
/-- §4.2.10, §5: skipping, protection and CCS windows follow the actual run. -/
def ReceiveContextBound (policy : ReceivePolicy) (fromServer : Bool)
    (run : List ReceiveFrame) (i : Nat) (f : ReceiveFrame) : Prop :=
  let history := frameHistory run i
  let ciphertextBytes := f.record.wire.length - 5
  f.record.ctx.readKey = runReadKey run i fromServer ∧
  (f.record.ctx.ccsWindow = true ↔
    historyClientHellos history ≠ [] ∧ ¬ HistoryFinished history fromServer) ∧
  (f.record.ctx.statelessServerStart = true ↔
    fromServer = false ∧ policy.statelessServer = true ∧ historyClientHellos history = []) ∧
  (f.record.ctx.handshakePending = true ↔ framePending run i ≠ []) ∧
  (f.record.ctx.skippingEarlyFailures = true ↔
    fromServer = false ∧ HistoryEarlyOffered history ∧
    (∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ receiveRunHistory run ∧
      ¬ HasExt ee ExtType.earlyData) ∧
    runReadKey run i fromServer = .handshake ∧
    ¬ HandshakeDeprotected (run.take i) ∧
    skippedEarlyBytes (run.take i) + ciphertextBytes ≤ policy.maxSkippedEarlyBytes) ∧
  (f.record.ctx.skippingEarlyCiphertext = true ↔
    fromServer = false ∧ HistoryEarlyOffered history ∧
    (∃ hrr ∈ historyServerHellos (receiveRunHistory run), hrr.IsRetry) ∧
    (historyClientHellos history).length = 1 ∧
    skippedEarlyBytes (run.take i) + ciphertextBytes ≤ policy.maxSkippedEarlyBytes)

/- RFC text (verbatim):
RFC 8446 2:
  At this point, the handshake is complete, and the client and server
  derive the keying material required by the record layer to exchange
  application-layer data protected through authenticated encryption.
  Application Data MUST NOT be sent prior to sending the Finished
  message, except as specified in Section 2.3.  Note that while the
  server may send Application Data prior to receiving the client's
  Authentication messages, any data sent at that point is, of course,
  being sent to an unauthenticated peer.

RFC 8446 4.4.4:
  Once a side has sent its Finished message and has received and
  validated the Finished message from its peer, it may begin to send
  and receive Application Data over the connection.  There are two
  settings in which it is permitted to send data prior to receiving the
  peer's Finished:

  1.  Clients sending 0-RTT data as described in Section 4.2.10.

  2.  Servers MAY send data after sending their first flight, but
      because the handshake is not yet complete, they have no assurance
      of either the peer's identity or its liveness (i.e., the
      ClientHello might have been replayed).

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

RFC 9001 8.3:
  The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
  rely on this message to mark the end of 0-RTT data or to signal the
  change to Handshake keys.

  Clients MUST NOT send the EndOfEarlyData message.  A server MUST
  treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
  error of type PROTOCOL_VIOLATION.
-/
/-- §4.4.4, §4.5 and §4.6.2: application data follows the actual
handshake state. A post-handshake authentication response cannot contain
intervening client application records. Accepted 0-RTT data ends at
EndOfEarlyData (§4.5) only without QUIC; over QUIC, which does not rely on
EndOfEarlyData "to mark the end of 0-RTT data" (RFC 9001 §8.3), it ends
with the main handshake here. The client's own sending stops earlier, when
it receives the server's Finished (§4.2.11.3, `TraceOk`, `RecordKeyOk`). -/
def HistoryAllowsApplication (history : List HandshakeEvent) (fromServer : Bool) : Prop :=
  ∃ s, HandshakeHistory history s ∧
    (if fromServer then s.serverFinished else
      (s.stage = .connected ∧ ∃ outstanding, s.post = .idle outstanding) ∨
      (HistoryEarlyAccepted history ∧ ¬ MainComplete history ∧
        (HistoryQuic history ∨
          ¬ ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.endOfEarlyData)))

/- RFC text (verbatim):
RFC 8446 Appendix D.4:
  -  The server sends a dummy change_cipher_spec record immediately
     after its first handshake message.  This may either be after a
     ServerHello or a HelloRetryRequest.

RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.
-/
/-- §5.1, Appendix D.4: actual record slices used to check placement of
the server's compatibility CCS after its first complete handshake message. -/
def sentRecordSlices (tr : List SendEv) (content : Nat → Bytes) : List SentRecord :=
  tr.zipIdx.filterMap fun (ev, i) => match (ev : SendEv) with
    | .record _ (.handshake _) _ => some (SentRecord.handshake (content i))
    | .record _ c _ => some (SentRecord.other c.ctype)
    | _ => none

/- RFC text (verbatim):
RFC 8446 4.6.3:
  If the request_update field is set to "update_requested", then the
  receiver MUST send a KeyUpdate of its own with request_update set to
  "update_not_requested" prior to sending its next Application Data
  record.  This mechanism allows either side to force an update to the
  entire connection, but causes an implementation which receives
  multiple KeyUpdates while it is silent to respond with a single
  update.  Note that implementations may receive an arbitrary number of
  messages between sending a KeyUpdate with request_update set to
  "update_requested" and receiving the peer's KeyUpdate, because those
  messages may already be in flight.  However, because send and receive
  keys are derived from independent traffic secrets, retaining the
  receive traffic secret does not threaten the forward secrecy of data
  sent before the sender changed keys.
-/
/-- §4.6.3: each peer update request has a later local update-not-requested
before the next outgoing application record. Several requests may share
one response, as the RFC permits. -/
def HistoryKeyUpdateResponses (localServer : Bool) (history : List HandshakeEvent) : Prop :=
  ∀ (i : Nat), history[i]? = some ⟨!localServer, .keyUpdate KeyUpdateRequest.updateRequested⟩ →
    ∃ j, i < j ∧ history[j]? = some ⟨localServer, .keyUpdate KeyUpdateRequest.updateNotRequested⟩

/- RFC text (verbatim):
RFC 8446 6.1:
  close_notify:  This alert notifies the recipient that the sender will
     not send any more messages on this connection.  Any data received
     after a closure alert has been received MUST be ignored.

RFC 8446 6.1:
  Either party MAY initiate a close of its write side of the connection
  by sending a "close_notify" alert.  Any data received after a closure
  alert has been received MUST be ignored.  If a transport-level close
  is received prior to a "close_notify", the receiver cannot know that
  all the data that was sent has been received.
-/
/-- §6.1: a closure alert was delivered by a frame before frame `i`. -/
def PeerClosing (run : List ReceiveFrame) (i : Nat) : Prop :=
  ∃ j f a, j < i ∧ run[j]? = some f ∧
    f.outcome = .deliver ContentType.alert (alertG.enc a) ∧ Alert.IsClosure a.description

/- RFC text (verbatim):
RFC 8446 4.2.10:
  If the server chooses to accept the "early_data" extension, then it
  MUST comply with the same error-handling requirements specified for
  all records when processing early data records.  Specifically, if the
  server fails to decrypt a 0-RTT record following an accepted
  "early_data" extension, it MUST terminate the connection with a
  "bad_record_mac" alert as per Section 5.2.

RFC 8446 4.6.1:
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

RFC 8446 Appendix D.4:
  When put together, these changes make the TLS 1.3 handshake resemble
  TLS 1.2 session resumption, which improves the chance of successfully
  connecting through middleboxes.  This "compatibility mode" is
  partially negotiated: the client can opt to provide a session ID or
  not, and the server has to echo it.  Either side can send
  change_cipher_spec at any time during the handshake, as they must be
  ignored by the peer, but if the client sends a non-empty session ID,
  the server MUST send the change_cipher_spec as described in this
  appendix.

RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.

RFC 8446 4.6.3:
  If the request_update field is set to "update_requested", then the
  receiver MUST send a KeyUpdate of its own with request_update set to
  "update_not_requested" prior to sending its next Application Data
  record.  This mechanism allows either side to force an update to the
  entire connection, but causes an implementation which receives
  multiple KeyUpdates while it is silent to respond with a single
  update.  Note that implementations may receive an arbitrary number of
  messages between sending a KeyUpdate with request_update set to
  "update_requested" and receiving the peer's KeyUpdate, because those
  messages may already be in flight.  However, because send and receive
  keys are derived from independent traffic secrets, retaining the
  receive traffic secret does not threaten the forward secrecy of data
  sent before the sender changed keys.

RFC 8446 6.1:
  Either party MAY initiate a close of its write side of the connection
  by sending a "close_notify" alert.  Any data received after a closure
  alert has been received MUST be ignored.  If a transport-level close
  is received prior to a "close_notify", the receiver cannot know that
  all the data that was sent has been received.

RFC 8446 2:
  At this point, the handshake is complete, and the client and server
  derive the keying material required by the record layer to exchange
  application-layer data protected through authenticated encryption.
  Application Data MUST NOT be sent prior to sending the Finished
  message, except as specified in Section 2.3.  Note that while the
  server may send Application Data prior to receiving the client's
  Authentication messages, any data sent at that point is, of course,
  being sent to an unauthenticated peer.

RFC 8446 4.4.4:
  Once a side has sent its Finished message and has received and
  validated the Finished message from its peer, it may begin to send
  and receive Application Data over the connection.  There are two
  settings in which it is permitted to send data prior to receiving the
  peer's Finished:

  1.  Clients sending 0-RTT data as described in Section 4.2.10.

  2.  Servers MAY send data after sending their first flight, but
      because the handshake is not yet complete, they have no assurance
      of either the peer's identity or its liveness (i.e., the
      ClientHello might have been replayed).

RFC 8446 6:
  TLS provides an Alert content type to indicate closure information
  and errors.  Like other messages, alert messages are encrypted as
  specified by the current connection state.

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
/-- §4, §5.1, §6: the records and completed messages the local endpoint
(`!fromServer`) sent in one stretch between two reads, or after the last
read. `sent` is every record the endpoint sent in the run, `content` their
plaintexts; the stretch starts at record `offset`, after the messages
`sentBefore` it sent earlier, and after the message log `prior` in both
directions. Its messages are the endpoint's own; each Application Data
record follows the handshake rules on Application Data and KeyUpdate
responses for the messages completed before it; every received server
decision is observed before the next record a client sends; and the
handshake bytes sent through the stretch split into the messages sent
through it. -/
def SentSegmentOk (fromServer earlyOffered : Bool) (sent : List SendEv) (content : Nat → Bytes)
    (offset : Nat) (sentBefore prior : List HandshakeEvent) (records : List SendEv)
    (messages : List HandshakeEvent) : Prop :=
  let heard := prior ++ messages
  (∀ e ∈ messages, e.fromServer = !fromServer) ∧
  (∀ (j : Nat) key wire, records[j]? = some (.record key .appData wire) →
    ∃ k pending, k ≤ messages.length ∧
      StreamSplits (sentHandshakeBytes sent content (offset + j))
        (historyMessages (sentBefore ++ messages.take k)) pending ∧
      let before := prior ++ messages.take k
      (HistoryAllowsApplication before (!fromServer) ∨
        (fromServer = true ∧ key = .early ∧ earlyOffered = true)) ∧
      HistoryKeyUpdateResponses (!fromServer) before) ∧
  (∀ notification ∈ records, match notification with
    | .record _ _ _ => True
    | .recvServerHello => fromServer = true ∧
      ∃ sh ∈ historyServerHellos heard, ¬ sh.IsRetry
    | .recvRetry => fromServer = true ∧
      ∃ sh ∈ historyServerHellos heard, sh.IsRetry
    | .recvEncryptedExtensions accepted quic => fromServer = true ∧
      ∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ heard ∧
        (accepted = true ↔ HasExt ee ExtType.earlyData) ∧
        (quic = true ↔ HasExt ee ExtType.quicTransportParameters)
    | .recvServerFinished => fromServer = true ∧
      ∃ v, (⟨true, .finished v⟩ : HandshakeEvent) ∈ heard) ∧
  -- §4.2.10, §4.5 and §6: key selection observes every received server
  -- decision before the next outgoing record, including alerts.
  (fromServer = true → ∀ (j : Nat) key kind wire,
    records[j]? = some (.record key kind wire) →
    let before := offset + j
    ((∃ sh ∈ historyServerHellos heard, ¬ sh.IsRetry) →
      HappenedBefore sent before .recvServerHello) ∧
    ((∃ sh ∈ historyServerHellos heard, sh.IsRetry) →
      HappenedBefore sent before .recvRetry) ∧
    (∀ accepted quic : Bool,
      (∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ heard ∧
        (accepted = true ↔ HasExt ee ExtType.earlyData) ∧
        (quic = true ↔ HasExt ee ExtType.quicTransportParameters)) →
      HappenedBefore sent before (.recvEncryptedExtensions accepted quic)) ∧
    ((∃ v, (⟨true, .finished v⟩ : HandshakeEvent) ∈ heard) →
      HappenedBefore sent before .recvServerFinished)) ∧
  (∃ pending, StreamSplits (sentHandshakeBytes sent content (offset + records.length))
    (historyMessages (sentBefore ++ messages)) pending)

end Tls
end
