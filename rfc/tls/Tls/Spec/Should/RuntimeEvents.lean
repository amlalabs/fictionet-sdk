import Tls.Spec.RfcExamples
import Tls.Spec.Should.Inputs

section
namespace Tls

/-! ## Runtime events -/

/- RFC text (verbatim):
RFC 8446 4.2.10:
   A TLS implementation SHOULD NOT automatically resend early data;
   applications are in a better position to decide when retransmission
   is appropriate.  A TLS implementation MUST NOT automatically resend
   early data unless the negotiated connection selects the same ALPN
   protocol.
-/
/-- §4.2.10: no automatic resending of early data. -/
def NoAutomaticResendShould (tr : List RuntimeStep) : Prop :=
  ∀ step ∈ tr, step.event ≠ .automaticallyResendEarlyData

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
/-- §6.2: between a fatal error and the close, an error alert is sent. -/
def FatalAlertShould (tr : List RuntimeStep) : Prop :=
  ∀ (i j : Nat) a b, i < j → tr[i]? = some a → a.event = .fatalError →
    tr[j]? = some b → b.event = .closeWrite →
    ∃ (k : Nat), ∃ c m, i < k ∧ k < j ∧ tr[k]? = some c ∧ c.event = .sendAlert m ∧
      Alert.IsError m.description

/- RFC text (verbatim):
RFC 8446 7.2:
   Once client_/server_application_traffic_secret_N+1 and its associated
   traffic keys have been computed, implementations SHOULD delete
   client_/server_application_traffic_secret_N and its associated
   traffic keys.
-/
/-- §7.2: once a direction's application traffic secret of generation
N+1 is computed (after its N+1-th KeyUpdate), generation N's secret and
keys (`applicationMaterial`) are not retained. -/
def ApplicationSecretDeletionShould (applicationMaterial : Bool → Nat → List Bytes)
    (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step, tr[i]? = some step → ∀ (direction : Bool) (n : Nat),
    n < historyKeyUpdates direction (runtimeHistory (tr.take (i + 1))) →
    ∀ x ∈ applicationMaterial direction n, x ∉ step.retainedConnectionSecrets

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
-/
/-- §6: a received close_notify is later indicated as end-of-data. -/
def EndOfDataShould (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step a, tr[i]? = some step → step.event = .receiveAlert a →
    a.description = Alert.closeNotify →
    ∃ (j : Nat), ∃ later, i < j ∧ tr[j]? = some later ∧ later.event = .indicateEndOfData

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
/-- §6: a received error alert is later indicated as an error. -/
def ErrorIndicationShould (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step a, tr[i]? = some step → step.event = .receiveAlert a →
    Alert.IsError a.description →
    ∃ (j : Nat), ∃ later, i < j ∧ tr[j]? = some later ∧ later.event = .indicateError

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
/-- §6: in a failed connection the PSKs of the tickets it cached are
discarded after the failure. -/
def TicketDiscardShould (tr : List RuntimeStep) : Prop :=
  ∀ (i f : Nat) cached failed t age, tr[i]? = some cached → cached.event = .cacheTicket t age →
    tr[f]? = some failed → failed.event.Fails →
    ∃ (j : Nat), ∃ later, i < j ∧ f < j ∧ tr[j]? = some later ∧ later.event = .discardTicket t

/- RFC text (verbatim):
RFC 8446 6.1:
   user_canceled:  This alert notifies the recipient that the sender is
      canceling the handshake for some reason unrelated to a protocol
      failure.  If a user cancels an operation after the handshake is
      complete, just closing the connection by sending a "close_notify"
      is more appropriate.  This alert SHOULD be followed by a
      "close_notify".  This alert generally has AlertLevel=warning.
-/
/-- §6.1: a sent user_canceled is followed by a sent close_notify. -/
def UserCanceledShould (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step a, tr[i]? = some step → step.event = .sendAlert a →
    a.description = Alert.userCanceled →
    ∃ (j : Nat), ∃ later b, i < j ∧ tr[j]? = some later ∧ later.event = .sendAlert b ∧
      b.description = Alert.closeNotify

/- No RFC rule: the NewSessionTickets a server sent in a run. -/
def ticketsSent (tr : List RuntimeStep) : Nat :=
  (tr.filter fun step => match step.event with
    | .handshake ⟨true, .newSessionTicket _⟩ => true
    | _ => false).length

/- RFC text (verbatim):
RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
-/
/-- Appendix C.4: a server issues new tickets with every completed
connection, at least as many as the connections a client might use. -/
def TicketIssuanceShould (fromServer : Bool) (ticketsExpected : Nat) (tr : List RuntimeStep) :
    Prop :=
  fromServer = true → MainComplete (runtimeHistory tr) →
    1 ≤ ticketsSent tr ∧ ticketsExpected ≤ ticketsSent tr

/- RFC text (verbatim):
RFC 8446 4.2.10:
   A TLS implementation SHOULD NOT automatically resend early data;
   applications are in a better position to decide when retransmission
   is appropriate.  A TLS implementation MUST NOT automatically resend
   early data unless the negotiated connection selects the same ALPN
   protocol.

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

RFC 8446 7.2:
   Once client_/server_application_traffic_secret_N+1 and its associated
   traffic keys have been computed, implementations SHOULD delete
   client_/server_application_traffic_secret_N and its associated
   traffic keys.
-/
/-- A runtime trace (any prefix) conforming to the SHOULD rules. -/
def RuntimeTraceShould (fromServer transportContinues : Bool) (client : ClientPolicy)
    (inp : ShouldInputs) (tr : List RuntimeStep) : Prop :=
  RuntimeTraceOk fromServer transportContinues client tr ∧
  NoAutomaticResendShould tr ∧ FatalAlertShould tr ∧
  ApplicationSecretDeletionShould inp.applicationMaterial tr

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
   Error alerts indicate abortive closure of the connection (see
   Section 6.2).  Upon receiving an error alert, the TLS implementation
   SHOULD indicate an error to the application and MUST NOT allow any
   further data to be sent or received on the connection.  Servers and
   clients MUST forget the secret values and keys established in failed
   connections, with the exception of the PSKs associated with session
   tickets, which SHOULD be discarded if possible.

RFC 8446 6.1:
   user_canceled:  This alert notifies the recipient that the sender is
      canceling the handshake for some reason unrelated to a protocol
      failure.  If a user cancels an operation after the handshake is
      complete, just closing the connection by sending a "close_notify"
      is more appropriate.  This alert SHOULD be followed by a
      "close_notify".  This alert generally has AlertLevel=warning.

RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
-/
/-- A completed execution conforming to the SHOULD rules. -/
def RuntimeTerminatedShould (fromServer transportContinues : Bool) (client : ClientPolicy)
    (inp : ShouldInputs) (tr : List RuntimeStep) : Prop :=
  RuntimeTerminatedOk fromServer transportContinues client tr ∧
  RuntimeTraceShould fromServer transportContinues client inp tr ∧
  EndOfDataShould tr ∧ ErrorIndicationShould tr ∧ TicketDiscardShould tr ∧
  UserCanceledShould tr ∧ TicketIssuanceShould fromServer inp.ticketsExpected tr

end Tls
end
