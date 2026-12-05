import Tls.Spec.AlertErrorCodes
import Tls.Spec.ModesGreaseSentinels
import Tls.Spec.VersionAndTypes

section
namespace Tls

/-! ## §6 Alerts -/

/- RFC text (verbatim):
RFC 8446 6:
  struct {
      AlertLevel level;
      AlertDescription description;
  } Alert;

RFC 8446 6:
  enum { warning(1), fatal(2), (255) } AlertLevel;

RFC 8446 6:
  Alert messages convey a description of the alert and a legacy field
  that conveyed the severity level of the message in previous versions
  of TLS.  Alerts are divided into two classes: closure alerts and
  error alerts.  In TLS 1.3, the severity is implicit in the type of
  alert being sent, and the "level" field can safely be ignored.  The
  "close_notify" alert is used to indicate orderly closure of one
  direction of the connection.  Upon receiving such an alert, the TLS
  implementation SHOULD indicate end-of-data to the application.
-/
/-- §6 `Alert`: `AlertLevel level; AlertDescription description`. -/
structure AlertMsg where
  /- RFC text (verbatim):
  RFC 8446 6:
    enum { warning(1), fatal(2), (255) } AlertLevel;

  RFC 8446 6:
    Alert messages convey a description of the alert and a legacy field
    that conveyed the severity level of the message in previous versions
    of TLS.  Alerts are divided into two classes: closure alerts and
    error alerts.  In TLS 1.3, the severity is implicit in the type of
    alert being sent, and the "level" field can safely be ignored.  The
    "close_notify" alert is used to indicate orderly closure of one
    direction of the connection.  Upon receiving such an alert, the TLS
    implementation SHOULD indicate end-of-data to the application.

  RFC 8446 6:
    All the alerts listed in Section 6.2 MUST be sent with
    AlertLevel=fatal and MUST be treated as error alerts when received
    regardless of the AlertLevel in the message.  Unknown Alert types
    MUST be treated as error alerts.
  -/
  level : UInt8
  /- RFC text (verbatim):
  RFC 8446 6:
    enum {
        close_notify(0),
        unexpected_message(10),
        bad_record_mac(20),
        record_overflow(22),
        handshake_failure(40),
        bad_certificate(42),
        unsupported_certificate(43),
        certificate_revoked(44),
        certificate_expired(45),
        certificate_unknown(46),
        illegal_parameter(47),
        unknown_ca(48),
        access_denied(49),
        decode_error(50),
        decrypt_error(51),
        protocol_version(70),
        insufficient_security(71),
        internal_error(80),
        inappropriate_fallback(86),
        user_canceled(90),
        missing_extension(109),
        unsupported_extension(110),
        unrecognized_name(112),
        bad_certificate_status_response(113),
        unknown_psk_identity(115),
        certificate_required(116),
        no_application_protocol(120),
        (255)
    } AlertDescription;
  -/
  description : UInt8

/- RFC text (verbatim):
RFC 8446 6:
  struct {
      AlertLevel level;
      AlertDescription description;
  } Alert;
-/
def alertG : Grammar AlertMsg where
  enc a := [a.level, a.description]
  syn _ := True

/- RFC text (verbatim):
RFC 8446 6:
  Alert messages convey a description of the alert and a legacy field
  that conveyed the severity level of the message in previous versions
  of TLS.  Alerts are divided into two classes: closure alerts and
  error alerts.  In TLS 1.3, the severity is implicit in the type of
  alert being sent, and the "level" field can safely be ignored.  The
  "close_notify" alert is used to indicate orderly closure of one
  direction of the connection.  Upon receiving such an alert, the TLS
  implementation SHOULD indicate end-of-data to the application.

RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.
-/
/-- §6: what a received alert means. "In TLS 1.3, the severity is implicit
in the type of alert being sent, and the "level" field can safely be
ignored." -/
inductive AlertMeaning where
  /- RFC text (verbatim):
  RFC 8446 6.1:
    close_notify:  This alert notifies the recipient that the sender will
       not send any more messages on this connection.  Any data received
       after a closure alert has been received MUST be ignored.

  RFC 8446 6:
    Alert messages convey a description of the alert and a legacy field
    that conveyed the severity level of the message in previous versions
    of TLS.  Alerts are divided into two classes: closure alerts and
    error alerts.  In TLS 1.3, the severity is implicit in the type of
    alert being sent, and the "level" field can safely be ignored.  The
    "close_notify" alert is used to indicate orderly closure of one
    direction of the connection.  Upon receiving such an alert, the TLS
    implementation SHOULD indicate end-of-data to the application.
  -/
  /-- §6.1 close_notify: "the sender will not send any more messages on
  this connection". -/
  | closeNotify
  /- RFC text (verbatim):
  RFC 8446 6.1:
    user_canceled:  This alert notifies the recipient that the sender is
       canceling the handshake for some reason unrelated to a protocol
       failure.  If a user cancels an operation after the handshake is
       complete, just closing the connection by sending a "close_notify"
       is more appropriate.  This alert SHOULD be followed by a
       "close_notify".  This alert generally has AlertLevel=warning.
  -/
  /-- §6.1 user_canceled: a closure alert canceling the handshake. -/
  | userCanceled
  /- RFC text (verbatim):
  RFC 8446 6:
    Error alerts indicate abortive closure of the connection (see
    Section 6.2).  Upon receiving an error alert, the TLS implementation
    SHOULD indicate an error to the application and MUST NOT allow any
    further data to be sent or received on the connection.  Servers and
    clients MUST forget the secret values and keys established in failed
    connections, with the exception of the PSKs associated with session
    tickets, which SHOULD be discarded if possible.

  RFC 8446 6:
    All the alerts listed in Section 6.2 MUST be sent with
    AlertLevel=fatal and MUST be treated as error alerts when received
    regardless of the AlertLevel in the message.  Unknown Alert types
    MUST be treated as error alerts.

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
  /-- §6: "All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message. Unknown Alert types MUST be
  treated as error alerts." -/
  | error (description : UInt8)

/- RFC text (verbatim):
RFC 8446 6:
  Alert messages convey a description of the alert and a legacy field
  that conveyed the severity level of the message in previous versions
  of TLS.  Alerts are divided into two classes: closure alerts and
  error alerts.  In TLS 1.3, the severity is implicit in the type of
  alert being sent, and the "level" field can safely be ignored.  The
  "close_notify" alert is used to indicate orderly closure of one
  direction of the connection.  Upon receiving such an alert, the TLS
  implementation SHOULD indicate end-of-data to the application.

RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.

RFC 8446 6.1:
  close_notify:  This alert notifies the recipient that the sender will
     not send any more messages on this connection.  Any data received
     after a closure alert has been received MUST be ignored.

RFC 8446 6.1:
  user_canceled:  This alert notifies the recipient that the sender is
     canceling the handshake for some reason unrelated to a protocol
     failure.  If a user cancels an operation after the handshake is
     complete, just closing the connection by sending a "close_notify"
     is more appropriate.  This alert SHOULD be followed by a
     "close_notify".  This alert generally has AlertLevel=warning.
-/
/-- The meaning of a received alert, a function of the description only. -/
def alertMeaning (a : AlertMsg) : AlertMeaning :=
  if a.description = Alert.closeNotify then .closeNotify
  else if a.description = Alert.userCanceled then .userCanceled
  else .error a.description

/- RFC text (verbatim):
RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.

RFC 8446 6:
  enum { warning(1), fatal(2), (255) } AlertLevel;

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
/-- §6, §6.2: what a sender may put in an alert. -/
def AlertSendOk (a : AlertMsg) : Prop :=
  -- §6 "All the alerts listed in Section 6.2 MUST be sent with
  -- AlertLevel=fatal"
  (a.description ∈ Alert.ListedInErrorSection → a.level = AlertLevel.fatal) ∧
  -- AlertLevel has two values (§6 `enum { warning(1), fatal(2), (255) }`).
  (a.level = AlertLevel.warning ∨ a.level = AlertLevel.fatal)

/- No RFC rule: the vocabulary of an endpoint's events; the rules over them are in TraceOk -/
/-- One endpoint's events, in order, for the connection-level rules. -/
inductive Ev where
  /- No RFC rule: an event (sent a handshake message); the rules are in TraceOk -/
  /-- Sent a handshake message of this type (KeyUpdate carries its
  request). -/
  | sendHandshake (t : UInt8) (keyUpdateRequest : Option UInt8)
  /- No RFC rule: an event (sent one Application Data record); the rules are in TraceOk -/
  /-- Sent one Application Data record whose payload (the content, without
  padding or the inner content type byte) is `len` bytes. -/
  | sendApplicationData (len : Nat)
  /- No RFC rule: an event (sent an alert); the rules are in TraceOk and AlertSendOk -/
  | sendAlert (a : AlertMsg)
  /- No RFC rule: an event (closed the write side); the rules are in TraceOk -/
  /-- Closed the write side of the transport. -/
  | closeWrite
  /- No RFC rule: an event (received a handshake message); the rules are in TraceOk -/
  /-- Received a handshake message; a HelloRetryRequest is `recvRetry`. -/
  | recvHandshake (t : UInt8) (keyUpdateRequest : Option UInt8)
  /- No RFC rule: an event (received a HelloRetryRequest); the rules are in TraceOk -/
  /-- Received a HelloRetryRequest (§4.1.4). -/
  | recvRetry
  /- No RFC rule: an event (received Application Data); the rules are in TraceOk -/
  | recvApplicationData
  /- No RFC rule: an event (received an alert); the rules are in TraceOk -/
  | recvAlert (a : AlertMsg)
  /- No RFC rule: an event (gave received data to the application); the rules are in TraceOk -/
  /-- §6.1: give data received at this event index to the application.
  The index distinguishes buffered earlier data from data after closure. -/
  | deliver (receivedAt : Nat)
  /- No RFC rule: an event (met a fatal error condition); the rules are in TraceOk -/
  /-- Met a fatal error condition (§6.2), with or without an alert to
  follow. -/
  | fatalError

/- No RFC rule: classifies events as sends, a helper of TraceOk -/
def Ev.IsSend : Ev → Prop
  | .sendHandshake _ _ | .sendApplicationData _ | .sendAlert _ => True
  | _ => False

/- RFC text (verbatim):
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

RFC 8446 2:
  At this point, the handshake is complete, and the client and server
  derive the keying material required by the record layer to exchange
  application-layer data protected through authenticated encryption.
  Application Data MUST NOT be sent prior to sending the Finished
  message, except as specified in Section 2.3.  Note that while the
  server may send Application Data prior to receiving the client's
  Authentication messages, any data sent at that point is, of course,
  being sent to an unauthenticated peer.

RFC 8446 2.3:
  When clients and servers share a PSK (either obtained externally or
  via a previous handshake), TLS 1.3 allows clients to send data on the
  first flight ("early data").  The client uses the PSK to authenticate
  the server and to encrypt the early data.

  As shown in Figure 4, the 0-RTT data is just added to the 1-RTT
  handshake in the first flight.  The rest of the handshake uses the
  same messages as for a 1-RTT handshake with PSK resumption.
-/
/-- The Application Data payload bytes an endpoint sends before its own
Finished: for a client, its 0-RTT data (§2.3; the other rules of `TraceOk`
allow no other application data before the Finished). -/
def earlyAppDataBytes : List Ev → Nat
  | [] => 0
  | .sendHandshake t _ :: rest => if t = HsType.finished then 0 else earlyAppDataBytes rest
  | .sendApplicationData n :: rest => n + earlyAppDataBytes rest
  | _ :: rest => earlyAppDataBytes rest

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

RFC 8446 6:
  Error alerts indicate abortive closure of the connection (see
  Section 6.2).  Upon receiving an error alert, the TLS implementation
  SHOULD indicate an error to the application and MUST NOT allow any
  further data to be sent or received on the connection.  Servers and
  clients MUST forget the secret values and keys established in failed
  connections, with the exception of the PSKs associated with session
  tickets, which SHOULD be discarded if possible.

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

RFC 8446 6:
  All the alerts listed in Section 6.2 MUST be sent with
  AlertLevel=fatal and MUST be treated as error alerts when received
  regardless of the AlertLevel in the message.  Unknown Alert types
  MUST be treated as error alerts.

RFC 8446 2:
  At this point, the handshake is complete, and the client and server
  derive the keying material required by the record layer to exchange
  application-layer data protected through authenticated encryption.
  Application Data MUST NOT be sent prior to sending the Finished
  message, except as specified in Section 2.3.  Note that while the
  server may send Application Data prior to receiving the client's
  Authentication messages, any data sent at that point is, of course,
  being sent to an unauthenticated peer.

RFC 8446 2.3:
  When clients and servers share a PSK (either obtained externally or
  via a previous handshake), TLS 1.3 allows clients to send data on the
  first flight ("early data").  The client uses the PSK to authenticate
  the server and to encrypt the early data.

  As shown in Figure 4, the 0-RTT data is just added to the 1-RTT
  handshake in the first flight.  The rest of the handshake uses the
  same messages as for a 1-RTT handshake with PSK resumption.

RFC 8446 4.2.10:
  When a PSK is used and early data is allowed for that PSK, the client
  can send Application Data in its first flight of messages.  If the
  client opts to do so, it MUST supply both the "pre_shared_key" and
  "early_data" extensions.

RFC 8446 4.2.10:
  0-RTT messages sent in the first flight have the same (encrypted)
  content types as messages of the same type sent in other flights
  (handshake and application_data) but are protected under different
  keys.  After receiving the server's Finished message, if the server
  has accepted early data, an EndOfEarlyData message will be sent to
  indicate the key change.  This message will be encrypted with the
  0-RTT traffic keys.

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

RFC 8446 4.6.3:
     enum {
         update_not_requested(0), update_requested(1), (255)
     } KeyUpdateRequest;

     struct {
         KeyUpdateRequest request_update;
     } KeyUpdate;

  request_update:  Indicates whether the recipient of the KeyUpdate
     should respond with its own KeyUpdate.  If an implementation
     receives any other value, it MUST terminate the connection with an
     "illegal_parameter" alert.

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

RFC 8446 4.2.11.3:
   Clients are permitted to "stream" 0-RTT data until they receive the
   server's Finished, only then sending the EndOfEarlyData message,
   followed by the rest of the handshake.  In order to avoid deadlocks,
   when accepting "early_data", servers MUST process the client's
   ClientHello and then immediately send their flight of messages,
   rather than waiting for the client's EndOfEarlyData message before
   sending its ServerHello.

RFC 9001 8.3:
   The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
   rely on this message to mark the end of 0-RTT data or to signal the
   change to Handshake keys.

   Clients MUST NOT send the EndOfEarlyData message.  A server MUST
   treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
   error of type PROTOCOL_VIOLATION.

RFC 9001 5.6:
   A client that receives an indication that its 0-RTT data has been
   accepted by a server can send 0-RTT data until it receives all of the
   server's handshake messages.  A client SHOULD stop sending 0-RTT data
   if it receives an indication that 0-RTT data has been rejected.
-/
/-- The connection-level rules of §2, §4.4.4, §4.5, §4.6.3, §6, §6.1 and
§6.2 over an endpoint's event sequence. `earlyDataOffered` is whether this
endpoint is a client whose first ClientHello carried "early_data" (§2.3,
§4.2.10). A server needs no such flag: it sends its Finished in its first
flight and "MAY send data after sending their first flight" (§4.4.4), which
is after its Finished. `maxEarlyData` is, for a client sending 0-RTT data
with a PSK from a NewSessionTicket, that ticket's max_early_data_size
(§4.2.10: "The PSK used to encrypt the early data MUST be the first PSK
listed in the client's "pre_shared_key" extension"); `none` otherwise
(RFC 8446 sets this limit only through a ticket). -/
def TraceOk (earlyDataOffered : Bool) (maxEarlyData : Option UInt32) (tr : List Ev) : Prop :=
  -- §6.2 "Upon transmission or receipt of a fatal alert message, both
  -- parties MUST immediately close the connection"; "MUST close the
  -- connection without sending or receiving any additional data".
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.sendAlert a) → Alert.IsError a.description →
    ∀ e : Ev, tr[j]? = some e → e = .closeWrite) ∧
  -- §6 "Upon receiving an error alert, the TLS implementation ... MUST NOT
  -- allow any further data to be sent or received on the connection."
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.recvAlert a) → Alert.IsError a.description →
    ∀ e : Ev, tr[j]? = some e → e = .closeWrite) ∧
  -- §6.1 close_notify: "the sender will not send any more messages on this
  -- connection".
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.sendAlert a) → a.description = Alert.closeNotify →
    ∀ e : Ev, tr[j]? = some e → ¬ e.IsSend) ∧
  -- §6.1 "Each party MUST send a "close_notify" alert before closing its
  -- write side of the connection, unless it has already sent some error
  -- alert." A party that received an error alert closes at once without
  -- sending anything (§6.2 "Upon transmission or receipt of a fatal alert
  -- message, both parties MUST immediately close the connection", §6
  -- "MUST NOT allow any further data to be sent").
  -- §6.2 "Whenever an implementation encounters a fatal error condition,
  -- it SHOULD send an appropriate fatal alert and MUST close the
  -- connection", so after a fatal error closing without an alert is
  -- allowed too.
  (∀ j : Nat, tr[j]? = some .closeWrite →
    (∃ i, i < j ∧ tr[i]? = some .fatalError) ∨
    ∃ i a, i < j ∧
      ((tr[i]? = some (.sendAlert a) ∧
        (a.description = Alert.closeNotify ∨ Alert.IsError a.description)) ∨
       (tr[i]? = some (.recvAlert a) ∧ Alert.IsError a.description))) ∧
  -- §6.2 after a fatal error the implementation "MUST close the
  -- connection without sending or receiving any additional data": at most
  -- the error alert, then the close.
  (∀ (i j : Nat), i < j → tr[i]? = some .fatalError → ∀ e : Ev, tr[j]? = some e →
    e = .closeWrite ∨ ∃ a, e = .sendAlert a ∧ Alert.IsError a.description) ∧
  -- §6.1 "Any data received after a closure alert has been received MUST
  -- be ignored."
  (∀ (i j receivedAt : Nat) (a : AlertMsg), i < j →
    tr[i]? = some (.recvAlert a) → Alert.IsClosure a.description →
    tr[j]? = some (.deliver receivedAt) → receivedAt < i) ∧
  (∀ (j receivedAt : Nat), tr[j]? = some (.deliver receivedAt) →
    receivedAt < j ∧ tr[receivedAt]? = some .recvApplicationData) ∧
  -- §6 alert contents.
  (∀ (i : Nat) (a : AlertMsg), tr[i]? = some (.sendAlert a) → AlertSendOk a) ∧
  -- §2: "Application Data MUST NOT be sent prior to sending the Finished
  -- message, except as specified in Section 2.3." The 0-RTT exception
  -- covers data "in its first flight" (§2.3) after the first ClientHello,
  -- and ends: at EndOfEarlyData, which "indicates that all 0-RTT
  -- application_data messages, if any, have been transmitted" (§4.5), and
  -- at a HelloRetryRequest, after which "A client MUST NOT include the
  -- "early_data" extension in its followup ClientHello" (§4.2.10), so no
  -- 0-RTT is offered any more. RFC 8446 §4.2.11.3: clients are permitted to
  -- stream 0-RTT data until they receive the server's Finished, so it
  -- also ends there, whether the server accepted 0-RTT or not; over QUIC,
  -- which has no EndOfEarlyData (RFC 9001 §8.3), this is the end.
  (∀ (j len : Nat), tr[j]? = some (.sendApplicationData len) →
    (∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.finished none)) ∨
    (earlyDataOffered = true ∧
      (∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.clientHello none)) ∧
      (∀ i, i < j → tr[i]? ≠ some (.sendHandshake HsType.endOfEarlyData none)) ∧
      (∀ i, i < j → tr[i]? ≠ some (.recvHandshake HsType.finished none)) ∧
      (∀ i, i < j → tr[i]? ≠ some .recvRetry))) ∧
  -- §4.6.1 max_early_data_size: "The maximum amount of 0-RTT data that the
  -- client is allowed to send when using this ticket, in bytes. Only
  -- Application Data payload (i.e., plaintext but not padding or the inner
  -- content type byte) is counted."
  (∀ m : UInt32, maxEarlyData = some m → earlyAppDataBytes tr ≤ m.toNat) ∧
  -- §4.6.3 "This message can be sent by either peer after it has sent a
  -- Finished message."
  (∀ (j : Nat) (r : Option UInt8), tr[j]? = some (.sendHandshake HsType.keyUpdate r) →
    ∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.finished none)) ∧
  -- §4.6.3 "If the request_update field is set to "update_requested", then
  -- the receiver MUST send a KeyUpdate of its own with request_update set
  -- to "update_not_requested" prior to sending its next Application Data
  -- record."
  (∀ i j : Nat, i < j →
    tr[i]? = some (.recvHandshake HsType.keyUpdate (some KeyUpdateRequest.updateRequested)) →
    ∀ len, tr[j]? = some (.sendApplicationData len) →
    ∃ k, i < k ∧ k < j ∧
      tr[k]? = some (.sendHandshake HsType.keyUpdate (some KeyUpdateRequest.updateNotRequested))) ∧
  -- §4.6.3 a KeyUpdate sent carries one of the two defined values.
  (∀ (i : Nat) (t r : UInt8), tr[i]? = some (.sendHandshake t (some r)) → t = HsType.keyUpdate ∧
    (r = KeyUpdateRequest.updateNotRequested ∨ r = KeyUpdateRequest.updateRequested)) ∧
  (∀ i : Nat, tr[i]? = some (.sendHandshake HsType.keyUpdate none) → False)

end Tls
end
