import Tls.Spec.Alerts
import Tls.Spec.ClientPolicy
import Tls.Spec.HandshakeNext
import Tls.Spec.ReceiveFrames

section
namespace Tls

/-! ## RFC examples

### Stateless retry and fragmented ClientHello

RFC 8446 sections 4.2.2 and 5 require dropping valid unprotected CCS even
while a stateless server is reassembling a ClientHello without saved history.
-/

namespace StatelessCcsExample

/- No RFC rule: an example value -/
def context : RecordCtx :=
  ⟨.plaintext, 0, false, true, true, false, false⟩

/- No RFC rule: an example value -/
def record : TLSPlaintext := ⟨ContentType.changeCipherSpec, 0x0303, [0x01]⟩

/- No RFC rule: an example value -/
def fragment : ReceiveFrame :=
  ⟨[], [], ⟨{ context with handshakePending := false },
    tlsPlaintextG.enc ⟨ContentType.handshake, 0x0303, [0x01]⟩, false⟩,
    .deliver ContentType.handshake [0x01], [], [0x01]⟩

/- No RFC rule: an example value -/
def dropped : ReceiveFrame :=
  ⟨[], [], ⟨context, tlsPlaintextG.enc record, false⟩, .drop, [], [0x01]⟩

end StatelessCcsExample
end Tls

namespace Tls

/- RFC text (verbatim):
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

RFC 8446 4.2.10:
  A TLS implementation SHOULD NOT automatically resend early data;
  applications are in a better position to decide when retransmission
  is appropriate.  A TLS implementation MUST NOT automatically resend
  early data unless the negotiated connection selects the same ALPN
  protocol.
-/
/-- §4.2.10: ALPN is either the single negotiated protocol or absent. -/
def NegotiatedAlpn (es : List Extension) (alpn : Option Bytes) : Prop :=
  (alpn = none ∧ ¬ HasExt es ExtType.alpn) ∨
    ∃ «name», alpn = some «name» ∧ AlpnSelected es «name»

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

RFC 8446 4.2.10:
  A TLS implementation SHOULD NOT automatically resend early data;
  applications are in a better position to decide when retransmission
  is appropriate.  A TLS implementation MUST NOT automatically resend
  early data unless the negotiated connection selects the same ALPN
  protocol.

RFC 8446 4.6.1:
  On resumption, if reporting an SNI value to the calling application,
  implementations MUST use the value sent in the resumption ClientHello
  rather than the value sent in the previous session.  Note that if a
  server implementation declines all PSK identities with different SNI
  values, these two values are always the same.

RFC 8446 6.1:
  If the application protocol using TLS provides that any data may be
  carried over the underlying transport after the TLS connection is
  closed, the TLS implementation MUST receive a "close_notify" alert
  before indicating end-of-data to the application layer.  No part of
  this standard should be taken to dictate the manner in which a usage
  profile for TLS manages its data transport, including when
  connections are opened or closed.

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

RFC 8446 6:
  Error alerts indicate abortive closure of the connection (see
  Section 6.2).  Upon receiving an error alert, the TLS implementation
  SHOULD indicate an error to the application and MUST NOT allow any
  further data to be sent or received on the connection.  Servers and
  clients MUST forget the secret values and keys established in failed
  connections, with the exception of the PSKs associated with session
  tickets, which SHOULD be discarded if possible.
-/
/-- §4.2.7, §4.2.10, §4.6.1 and §6: observable API and storage events,
in addition to completed wire messages. A receive handshake event means
the message was verified, not merely buffered from the transport. -/
inductive RuntimeEvent where
  /- No RFC rule: a completed handshake message; no rule of its own -/
  | handshake (message : HandshakeEvent)
  /- No RFC rule: an API event; the rules are in `RuntimeTraceOk` -/
  | sendApplicationData (content : Bytes)
  /- No RFC rule: an API event; the rules are in `RuntimeTraceOk` -/
  | receiveApplicationData
  /- RFC text (verbatim):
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
  -/
  | deliverApplicationData (receivedAt : Nat)
  /- No RFC rule: an API event; the rules are in `RuntimeTraceOk` -/
  | sendAlert (message : AlertMsg)
  /- No RFC rule: an API event; the rules are in `RuntimeTraceOk` -/
  | receiveAlert (message : AlertMsg)
  /- RFC text (verbatim):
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
  | fatalError
  /- RFC text (verbatim):
  RFC 8446 6.1:
    Each party MUST send a "close_notify" alert before closing its write
    side of the connection, unless it has already sent some error alert.
    This does not have any effect on its read side of the connection.
    Note that this is a change from versions of TLS prior to TLS 1.3 in
    which implementations were required to react to a "close_notify" by
    discarding pending writes and sending an immediate "close_notify"
    alert of their own.  That previous requirement could cause truncation
    in the read side.  Both parties need not wait to receive a
    "close_notify" alert before closing their read side of the
    connection, though doing so would introduce the possibility of
    truncation.
  -/
  | closeWrite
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
  | usePeerSupportedGroups
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
    If the server rejects the "early_data" extension, the client
    application MAY opt to retransmit the Application Data previously
    sent in early data once the handshake has been completed.  Note that
    automatic retransmission of early data could result in incorrect
    assumptions regarding the status of the connection.  For instance,
    when the negotiated connection selects a different ALPN protocol from
    what was used for the early data, an application might need to
    construct different messages.  Similarly, if early data assumes
    anything about the connection state, it might be sent in error after
    the handshake completes.

  RFC 8446 4.2.10:
    A TLS implementation SHOULD NOT automatically resend early data;
    applications are in a better position to decide when retransmission
    is appropriate.  A TLS implementation MUST NOT automatically resend
    early data unless the negotiated connection selects the same ALPN
    protocol.
  -/
  | automaticallyResendEarlyData
  /- RFC text (verbatim):
  RFC 8446 4.6.1:
    On resumption, if reporting an SNI value to the calling application,
    implementations MUST use the value sent in the resumption ClientHello
    rather than the value sent in the previous session.  Note that if a
    server implementation declines all PSK identities with different SNI
    values, these two values are always the same.
  -/
  | reportServerName («name» : Option Bytes)
  /- RFC text (verbatim):
  RFC 8446 6.1:
    If the application protocol using TLS provides that any data may be
    carried over the underlying transport after the TLS connection is
    closed, the TLS implementation MUST receive a "close_notify" alert
    before indicating end-of-data to the application layer.  No part of
    this standard should be taken to dictate the manner in which a usage
    profile for TLS manages its data transport, including when
    connections are opened or closed.
  -/
  | indicateEndOfData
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
  -/
  | cacheTicket (ticket : NewSessionTicket) (ageMs : Nat)
  /- RFC text (verbatim):
RFC 8446 6:
   Error alerts indicate abortive closure of the connection (see
   Section 6.2).  Upon receiving an error alert, the TLS implementation
   SHOULD indicate an error to the application and MUST NOT allow any
   further data to be sent or received on the connection.  Servers and
   clients MUST forget the secret values and keys established in failed
   connections, with the exception of the PSKs associated with session
   tickets, which SHOULD be discarded if possible.
  -/
  /-- §6: the implementation indicates an error to the application. -/
  | indicateError
  /- RFC text (verbatim):
RFC 8446 6:
   Error alerts indicate abortive closure of the connection (see
   Section 6.2).  Upon receiving an error alert, the TLS implementation
   SHOULD indicate an error to the application and MUST NOT allow any
   further data to be sent or received on the connection.  Servers and
   clients MUST forget the secret values and keys established in failed
   connections, with the exception of the PSKs associated with session
   tickets, which SHOULD be discarded if possible.
  -/
  /-- §6: the implementation discards the PSK of a cached ticket. -/
  | discardTicket (ticket : NewSessionTicket)

/- RFC text (verbatim):
RFC 8446 6:
  Error alerts indicate abortive closure of the connection (see
  Section 6.2).  Upon receiving an error alert, the TLS implementation
  SHOULD indicate an error to the application and MUST NOT allow any
  further data to be sent or received on the connection.  Servers and
  clients MUST forget the secret values and keys established in failed
  connections, with the exception of the PSKs associated with session
  tickets, which SHOULD be discarded if possible.
-/
/-- §6: the retained connection secrets after each operation are an
observation of implementation state. Ticket PSKs are separate: their
disposal on failure is only a SHOULD. -/
structure RuntimeStep where
  /- No RFC rule: the observed event; no rule of its own -/
  event : RuntimeEvent
  /- RFC text (verbatim):
  RFC 8446 6:
    Error alerts indicate abortive closure of the connection (see
    Section 6.2).  Upon receiving an error alert, the TLS implementation
    SHOULD indicate an error to the application and MUST NOT allow any
    further data to be sent or received on the connection.  Servers and
    clients MUST forget the secret values and keys established in failed
    connections, with the exception of the PSKs associated with session
    tickets, which SHOULD be discarded if possible.
  -/
  retainedConnectionSecrets : List Bytes

/- No RFC rule: the completed messages of a runtime trace; a helper -/
/-- §4.4.1: completed messages preceding an API operation. -/
def runtimeHistory (tr : List RuntimeStep) : List HandshakeEvent :=
  tr.filterMap fun step => match step.event with
    | .handshake message => some message
    | _ => none

/- RFC text (verbatim):
RFC 8446 6:
  Error alerts indicate abortive closure of the connection (see
  Section 6.2).  Upon receiving an error alert, the TLS implementation
  SHOULD indicate an error to the application and MUST NOT allow any
  further data to be sent or received on the connection.  Servers and
  clients MUST forget the secret values and keys established in failed
  connections, with the exception of the PSKs associated with session
  tickets, which SHOULD be discarded if possible.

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
/-- §6.2: failure is detected locally or communicated by an error alert. -/
def RuntimeEvent.Fails : RuntimeEvent → Prop
  | .fatalError => True
  | .sendAlert a | .receiveAlert a => Alert.IsError a.description
  | _ => False

/- No RFC rule: projects a runtime event to a wire event; the rules are in `TraceOk` -/
/-- §6 and §4.6.3: the wire-visible projection used by TraceOk. -/
def RuntimeEvent.wireEvent (fromServer : Bool) : RuntimeEvent → Option Ev
  | .handshake e =>
    let request := match e.body with | .keyUpdate r => some r | _ => none
    if e.fromServer == fromServer then some (.sendHandshake e.body.msgType request)
    else match e.body with
      | .serverHello sh =>
        if sh.random == helloRetryRequestRandom then some .recvRetry
        else some (.recvHandshake HsType.serverHello none)
      | _ => some (.recvHandshake e.body.msgType request)
  | .sendApplicationData b => some (.sendApplicationData b.length)
  | .receiveApplicationData => some .recvApplicationData
  | .deliverApplicationData receivedAt => some (.deliver receivedAt)
  | .sendAlert a => some (.sendAlert a)
  | .receiveAlert a => some (.recvAlert a)
  | .fatalError => some .fatalError
  | .closeWrite => some .closeWrite
  | _ => none

/- No RFC rule: projects a runtime trace to wire events; the rules are in `TraceOk` -/
/-- §6.1: translate delivery references when API-only events are removed
from the wire-event projection. -/
def runtimeWireEvents (fromServer : Bool) (tr : List RuntimeStep) : List Ev :=
  tr.filterMap fun step => match step.event with
    | .deliverApplicationData receivedAt =>
      some (.deliver ((tr.take receivedAt).filterMap
        fun prior => prior.event.wireEvent fromServer).length)
    | e => e.wireEvent fromServer

/- RFC text (verbatim):
RFC 8446 6:
  Error alerts indicate abortive closure of the connection (see
  Section 6.2).  Upon receiving an error alert, the TLS implementation
  SHOULD indicate an error to the application and MUST NOT allow any
  further data to be sent or received on the connection.  Servers and
  clients MUST forget the secret values and keys established in failed
  connections, with the exception of the PSKs associated with session
  tickets, which SHOULD be discarded if possible.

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

RFC 8446 6.1:
  Either party MAY initiate a close of its write side of the connection
  by sending a "close_notify" alert.  Any data received after a closure
  alert has been received MUST be ignored.  If a transport-level close
  is received prior to a "close_notify", the receiver cannot know that
  all the data that was sent has been received.

RFC 8446 4.2.10:
  If the server rejects the "early_data" extension, the client
  application MAY opt to retransmit the Application Data previously
  sent in early data once the handshake has been completed.  Note that
  automatic retransmission of early data could result in incorrect
  assumptions regarding the status of the connection.  For instance,
  when the negotiated connection selects a different ALPN protocol from
  what was used for the early data, an application might need to
  construct different messages.  Similarly, if early data assumes
  anything about the connection state, it might be sent in error after
  the handshake completes.

RFC 8446 4.2.10:
  A TLS implementation SHOULD NOT automatically resend early data;
  applications are in a better position to decide when retransmission
  is appropriate.  A TLS implementation MUST NOT automatically resend
  early data unless the negotiated connection selects the same ALPN
  protocol.

RFC 8446 4.6.1:
  On resumption, if reporting an SNI value to the calling application,
  implementations MUST use the value sent in the resumption ClientHello
  rather than the value sent in the previous session.  Note that if a
  server implementation declines all PSK identities with different SNI
  values, these two values are always the same.

RFC 8446 6.1:
  If the application protocol using TLS provides that any data may be
  carried over the underlying transport after the TLS connection is
  closed, the TLS implementation MUST receive a "close_notify" alert
  before indicating end-of-data to the application layer.  No part of
  this standard should be taken to dictate the manner in which a usage
  profile for TLS manages its data transport, including when
  connections are opened or closed.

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

RFC 8446 4.2.11.3:
  Clients are permitted to "stream" 0-RTT data until they receive the
  server's Finished, only then sending the EndOfEarlyData message,
  followed by the rest of the handshake.  In order to avoid deadlocks,
  when accepting "early_data", servers MUST process the client's
  ClientHello and then immediately send their flight of messages,
  rather than waiting for the client's EndOfEarlyData message before
  sending its ServerHello.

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

RFC 8446 4.2.10:
  When a PSK is used and early data is allowed for that PSK, the client
  can send Application Data in its first flight of messages.  If the
  client opts to do so, it MUST supply both the "pre_shared_key" and
  "early_data" extensions.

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

RFC 8446 8:
   The first class of attack can be prevented by sharing state to
   guarantee that the 0-RTT data is accepted at most once.  Servers
   SHOULD provide that level of replay safety by implementing one of the
   methods described in this section or by equivalent means.  It is
   understood, however, that due to operational concerns not all
   deployments will maintain state at that level.  Therefore, in normal
   operation, clients will not know which, if any, of these mechanisms
   servers actually implement and hence MUST only send early data which
   they deem safe to be replayed.
-/
/-- §4.2.7, §4.2.10, §4.2.11.3, §4.5, §4.6.1, §6 and §8: requirements
that cannot be expressed by a message grammar. The ClientHello and EE
inputs below are obtained from the actual preceding message history.
`client` supplies the stored PSK provenance for a client endpoint, and the
application data it deems safe to be replayed (`ClientPolicy.replaySafe`). -/
def RuntimeTraceOk (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) : Prop :=
  (∀ i step, tr[i]? = some step →
    let history := runtimeHistory (tr.take i)
    -- §6: forget secrets at failure, and never retain them afterwards.
    ((∃ prior ∈ tr.take (i + 1), prior.event.Fails) →
      step.retainedConnectionSecrets = []) ∧
    -- §8: a client "MUST only send early data which they deem safe to be
    -- replayed". Application data a client sends before its own Finished
    -- is early data (§2: "Application Data MUST NOT be sent prior to
    -- sending the Finished message, except as specified in Section 2.3").
    (∀ content, step.event = .sendApplicationData content → fromServer = false →
      (¬ ∃ v, (⟨false, .finished v⟩ : HandshakeEvent) ∈ history) → client.replaySafe content) ∧
    -- §4.2.7: a client takes no action on the server's supported_groups
    -- before completion; the RFC gives no such rule for a server.
    (step.event = .usePeerSupportedGroups → fromServer = false → MainComplete history) ∧
    -- Delivered data is data received earlier. §4.4.4 "Once a side has
    -- sent its Finished message and has received and validated the
    -- Finished message from its peer, it may begin to send and receive
    -- Application Data" is a permission; it sets no time before which
    -- received data must be held back from the application. Which
    -- Application Data records may be received at all is the record
    -- layer's rule (`AppDataFault.premature`, `AcceptedReceiveRunOk`).
    (∀ receivedAt, step.event = .deliverApplicationData receivedAt →
      receivedAt < i ∧
      (∃ prior, tr[receivedAt]? = some prior ∧ prior.event = .receiveApplicationData)) ∧
    -- §6.1: subsequent incoming handshake messages are ignored after
    -- closure, rather than entering the verified handshake history.
    (∀ prior ∈ tr.take i, ∀ a, prior.event = .receiveAlert a → Alert.IsClosure a.description →
      ∀ e, step.event = .handshake e → e.fromServer = fromServer) ∧
    -- §4.2.10: retransmission requires the same negotiated ALPN and a
    -- completed handshake. The old ALPN comes from the first PSK.
    (step.event = .automaticallyResendEarlyData →
      fromServer = false ∧ MainComplete history ∧
      ∃ ch p suite alpn limit es,
        (historyClientHellos history).head? = some ch ∧
        client.pskOrigins.head? = some p ∧
        ClientEarlyDataOk client ch p.identity suite alpn limit ∧
        ⟨true, .encryptedExtensions es⟩ ∈ history ∧ NegotiatedAlpn es alpn) ∧
    -- §4.6.1: report the resumption ClientHello's SNI, never the old one.
    (∀ «name», step.event = .reportServerName «name» →
      (∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry ∧ HasExt sh.exts ExtType.preSharedKey) →
      ∃ ch, (historyClientHellos history).getLast? = some ch ∧ ch.ServerName «name») ∧
    -- §6.1: transport reuse needs close_notify before an end-of-data indication.
    (step.event = .indicateEndOfData → transportContinues = true →
      ∃ prior ∈ tr.take i, ∃ a, prior.event = .receiveAlert a ∧ a.description = Alert.closeNotify) ∧
    -- §4.6.1: cache no ticket longer than seven days. The zero-lifetime
    -- discard text is advisory; PskOfferOk separately enforces use lifetime.
    (∀ ticket age, step.event = .cacheTicket ticket age →
      age ≤ 604800 * 1000) ∧
    -- §4.5: the client sends EndOfEarlyData only after verifying server Finished.
    (step.event = .handshake ⟨false, .endOfEarlyData⟩ →
      ∃ v, ⟨true, .finished v⟩ ∈ history) ∧
    -- §4.2.11.3: the server does not wait for EndOfEarlyData to send its flight.
    (fromServer = true → step.event = .handshake ⟨false, .endOfEarlyData⟩ →
      ∃ v, ⟨true, .finished v⟩ ∈ history) ∧
    -- §4.6.1 permits precomputed tickets after the server Finished when
    -- the main handshake did not request client authentication.
    (∀ ticket, step.event = .handshake ⟨true, .newSessionTicket ticket⟩ →
      (∃ v, ⟨true, .finished v⟩ ∈ history) ∧
      (MainComplete history ∨ historyRequests history = []))) ∧
  -- §4 "Protocol messages MUST be sent in the order defined in Section
  -- 4.4.1 and shown in the diagrams in Section 2", and a message received
  -- out of that order is aborted, never verified: the completed messages,
  -- sent and received, follow the handshake order.
  (∃ s, HandshakeHistory (runtimeHistory tr) s) ∧
  -- §2 and §4.6.3: use the actual offered early-data flag and ticket limit
  -- for application-data and KeyUpdate obligations.
  (∃ early limit,
    (early = true ↔ fromServer = false ∧
      ∃ ch, (historyClientHellos (runtimeHistory tr)).head? = some ch ∧
        HasExt ch.exts ExtType.earlyData) ∧
    (early = false → limit = none) ∧
    (early = true → ∃ ch identity suite alpn,
      (historyClientHellos (runtimeHistory tr)).head? = some ch ∧
      ClientEarlyDataOk client ch identity suite alpn limit) ∧
    TraceOk early limit (runtimeWireEvents fromServer tr))

/- RFC text (verbatim):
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
/-- §6.2: a completed execution must actually close after a fatal error.
RuntimeTraceOk admits prefixes, so cannot alone express this liveness rule. -/
def RuntimeTerminatedOk (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) : Prop :=
  RuntimeTraceOk fromServer transportContinues client tr ∧
  (∃ last : RuntimeStep, tr.getLast? = some last ∧ last.event = .closeWrite) ∧
  ∀ (i : Nat) (step : RuntimeStep), tr[i]? = some step → step.event.Fails →
    ∃ (j : Nat) (later : RuntimeStep), i < j ∧ tr[j]? = some later ∧ later.event = .closeWrite

end Tls
end
