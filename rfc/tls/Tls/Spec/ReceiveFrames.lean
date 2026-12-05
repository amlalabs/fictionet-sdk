import Tls.Spec.HandshakeHistory
import Tls.Spec.ReceiveRecord
import Tls.Spec.SendEvents

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 5:
  The TLS record protocol takes messages to be transmitted, fragments
  the data into manageable blocks, protects the records, and transmits
  the result.  Received data is verified, decrypted, reassembled, and
  then delivered to higher-level clients.

  TLS records are typed, which allows multiple higher-level protocols
  to be multiplexed over the same record layer.  This document
  specifies four content types: handshake, application_data, alert, and
  change_cipher_spec.  The change_cipher_spec record is used only for
  compatibility purposes (see Appendix D.4).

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
/-- §4, §5.1: a record read by one endpoint, together with the records it sent since
the previous read. Message lists contain only messages completed by these
records; their correspondence to wire bytes is checked below. -/
structure ReceiveFrame where
  sentRecords : List SendEv
  sentMessages : List HandshakeEvent
  record : ReadRec
  outcome : RecordOutcome
  received : List HandshakeEvent
  pending : Bytes

/- No RFC rule: the records sent before a frame; a helper -/
/-- §5: the actual outgoing record prefix preceding a receive frame. -/
def sentRecordsThrough (run : List ReceiveFrame) (n : Nat) : List SendEv :=
  (run.take n).flatMap (·.sentRecords)

/- No RFC rule: the messages sent before a frame; a helper -/
/-- §4, §5.1: messages completed by the outgoing record prefix. -/
def sentMessagesThrough (run : List ReceiveFrame) (n : Nat) : List HandshakeEvent :=
  (run.take n).flatMap (·.sentMessages)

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
/-- §4.4.1: all completed messages before this incoming record is processed. -/
def frameHistory (run : List ReceiveFrame) (i : Nat) : List HandshakeEvent :=
  ((run.take i).flatMap fun f => f.sentMessages ++ f.received) ++
    ((run[i]?).map (·.sentMessages)).getD []

/- RFC text (verbatim):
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
/-- §5.1: preserve an incomplete handshake across successive records. -/
def framePending (run : List ReceiveFrame) (i : Nat) : Bytes :=
  if i = 0 then [] else ((run[i - 1]?).map (·.pending)).getD []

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
/-- §4, §4.4.1: the completed message log in both directions. -/
def receiveRunHistory (run : List ReceiveFrame) : List HandshakeEvent :=
  run.flatMap fun f => f.sentMessages ++ f.received

/- RFC text (verbatim):
RFC 8446 4.4.4:
  Any records following a Finished message MUST be encrypted under the
  appropriate application traffic key as described in Section 7.2.  In
  particular, this includes any alerts sent by the server in response
  to client Certificate and CertificateVerify messages.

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
-/
/-- §4.4.4: a completed Finished fixes the direction's transition to application keys. -/
def HistoryFinished (history : List HandshakeEvent) (fromServer : Bool) : Prop :=
  ∃ e ∈ history, e.fromServer = fromServer ∧ e.body.msgType = HsType.finished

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
/-- §4.2.10: acceptance is the server's actual early_data extension. -/
def HistoryEarlyAccepted (history : List HandshakeEvent) : Prop :=
  ∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
    HasExt ee ExtType.earlyData

/- RFC text (verbatim):
RFC 9001 8.2:
  The quic_transport_parameters extension is carried in the ClientHello
  and the EncryptedExtensions messages during the handshake.  Endpoints
  MUST send the quic_transport_parameters extension; endpoints that
  receive ClientHello or EncryptedExtensions messages without the
  quic_transport_parameters extension MUST close the connection with an
  error of type 0x016d (equivalent to a fatal TLS missing_extension
  alert, see Section 4.8).

RFC 9001 8.2:
  Negotiating the quic_transport_parameters extension causes the
  EndOfEarlyData to be removed; see Section 8.3.
-/
/-- RFC 9001 §8.2: quic_transport_parameters was negotiated: it is in the
server's actual EncryptedExtensions. -/
def HistoryQuic (history : List HandshakeEvent) : Prop :=
  ∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
    HasExt ee ExtType.quicTransportParameters

/- RFC text (verbatim):
RFC 8446 4.2.10:
  When a PSK is used and early data is allowed for that PSK, the client
  can send Application Data in its first flight of messages.  If the
  client opts to do so, it MUST supply both the "pre_shared_key" and
  "early_data" extensions.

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
/-- §4.2.10: the first ClientHello determines whether early data was offered. -/
def HistoryEarlyOffered (history : List HandshakeEvent) : Prop :=
  ∃ ch, (historyClientHellos history).head? = some ch ∧ HasExt ch.exts ExtType.earlyData

/- RFC text (verbatim):
RFC 8446 4.4.4:
  Any records following a Finished message MUST be encrypted under the
  appropriate application traffic key as described in Section 7.2.  In
  particular, this includes any alerts sent by the server in response
  to client Certificate and CertificateVerify messages.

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

RFC 9001 8.3:
  The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
  rely on this message to mark the end of 0-RTT data or to signal the
  change to Handshake keys.

  Clients MUST NOT send the EndOfEarlyData message.  A server MUST
  treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
  error of type PROTOCOL_VIOLATION.
-/
/-- §4.4.4, §4.5 and §4.6.3: the read key is fixed by completed messages,
including the actual number of peer KeyUpdates. The client's early key
stays in use until EndOfEarlyData only without QUIC: over QUIC there is no
EndOfEarlyData and the client's handshake messages are read under its
handshake key (RFC 9001 §8.3). -/
noncomputable def historyReadKey (history : List HandshakeEvent) (fromServer : Bool) : TrafficKey := by
  classical
  exact if HistoryFinished history fromServer then .application (historyKeyUpdates fromServer history)
    else if ¬ ∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry then .plaintext
    else if fromServer then .handshake
    else if HistoryEarlyAccepted history ∧ ¬ HistoryQuic history ∧
      ¬ ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.endOfEarlyData
    then .early else .handshake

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

RFC 8446 4.2.10:
  If any of these checks fail, the server MUST NOT respond with the
  extension and must discard all the first-flight data using one of the
  first two mechanisms listed above (thus falling back to 1-RTT or
  2-RTT).  If the client attempts a 0-RTT handshake but the server
  rejects it, the server will generally not have the 0-RTT record
  protection keys and must instead use trial decryption (either with
  the 1-RTT handshake keys or by looking for a cleartext ClientHello in
  the case of a HelloRetryRequest) to find the first non-0-RTT message.

RFC 8446 4.2.11.3:
  Clients are permitted to "stream" 0-RTT data until they receive the
  server's Finished, only then sending the EndOfEarlyData message,
  followed by the rest of the handshake.  In order to avoid deadlocks,
  when accepting "early_data", servers MUST process the client's
  ClientHello and then immediately send their flight of messages,
  rather than waiting for the client's EndOfEarlyData message before
  sending its ServerHello.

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

RFC 9001 8.3:
  The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
  rely on this message to mark the end of 0-RTT data or to signal the
  change to Handshake keys.

  Clients MUST NOT send the EndOfEarlyData message.  A server MUST
  treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
  error of type PROTOCOL_VIOLATION.
-/
/-- §4.2.10, §4.2.11.3: a server can select its first flight and process early records before
writing that flight. For such schedules the selected reply is witnessed
by the actual outgoing messages in the run. This introduces no independent
early-acceptance flag and does not require transmit and receive processing
to occur in lockstep. A retry still waits for a plaintext second hello.
The early key until EndOfEarlyData applies only without QUIC (RFC 9001
§8.3: no EndOfEarlyData, and QUIC does not rely on it "to signal the change
to Handshake keys"). -/
noncomputable def runReadKey (run : List ReceiveFrame) (i : Nat) (fromServer : Bool) : TrafficKey := by
  classical
  let history := frameHistory run i
  let chosen := receiveRunHistory run
  exact if fromServer then historyReadKey history true
    else if HistoryFinished history false then .application (historyKeyUpdates false history)
    else if historyClientHellos history = [] then .plaintext
    else if (∃ sh ∈ historyServerHellos chosen, sh.IsRetry) ∧
      (historyClientHellos history).length = 1 then .plaintext
    else if HistoryEarlyAccepted chosen ∧ ¬ HistoryQuic chosen ∧
      ¬ ∃ e ∈ history, e.fromServer = false ∧ e.body.msgType = HsType.endOfEarlyData
    then .early
    else if ∃ sh ∈ historyServerHellos chosen, ¬ sh.IsRetry then .handshake
    else .plaintext

end Tls
end
