import TcpProtoSpec.Endpoint.ApplicationReports

/-! # RECEIVE once the connection has ended

The octets TCP acknowledged are the application's: the end of the connection
does not take them away. RECEIVE gives them in CLOSED too, and then says how
the connection ended. `UserCallsStateOk` and `RefusedOk` state it with the
definitions here. -/

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.6.1, verbatim:

  The normal TCP close sequence delivers buffered data reliably in both
  directions.
-/

/- RFC 9293 §3.6, verbatim:

  Users must keep reading connections they close for sending until the TCP
  implementation indicates there is no more data.
-/

/- RFC 9293 §3.6, verbatim:

  If the local TCP connection is closed by the remote side due to a FIN
  or RST received from the remote side, then the local application MUST
  be informed whether it closed normally or was aborted (MUST-12).
-/

/- RFC 9293 §3.10.7.4, second check, verbatim:

  If the RST bit is set, then any outstanding RECEIVEs and
  SEND should receive "reset" responses.  All segment queues
  should be flushed.
-/

/-- The application gave up what it had not read: its ABORT ("This command
causes all pending SENDs and RECEIVES to be aborted, the TCB to be removed",
RFC 9293 §3.9.1.6), resource management's abort (`Entry.reclaimed`), or the
release of the connection's name. -/
def Entry.discards : Entry Message → Bool
  | .user _ .abort | .user _ .release | .reclaimed _ => true
  | _ => false

/-- The connection has ended and its application still holds it: a RECEIVE is
answered from what was received, however the connection ended. -/
def heldAfterEnd (tr : List (Entry Message)) : Bool :=
  ended (proj tr) && !tr.any Entry.discards

/-- Every octet acknowledged to the peer (`rcvdData`) was given to the
application. -/
def allReceived (a : Agreed) (tr : List (Entry Message)) : Prop :=
  (receivedStream tr).length = rcvdData a (proj tr)

instance (a : Agreed) (tr : List (Entry Message)) : Decidable (allReceived a tr) := by
  unfold allReceived; infer_instance

/-- `e` is how a connection with the protocol log `p` ended without the
peer's FIN, as a RECEIVE after the last octet says it (MUST-12: aborted).

* A reset by the peer, or this side's reset for a SYN in the window
  (§3.10.7.4): "connection reset". Before this side's SYN was acknowledged
  also "connection refused" (§3.10.7.4 says it in SYN-RECEIVED; SYN-SENT is
  read the same way, see `rfc/tcp/DEVIATIONS.md`).
* A timeout (§3.8.3 (c), §3.8.4, §3.10.8): "connection aborted due to user
  timeout".
* A hard ICMP error on an opening connection (§3.9.2.2): "connection refused".
* An abort the application did not ask for (`AbortCloseOk`): any of them, the
  refusal only before the SYN was acknowledged.

None for the application's own CLOSE in LISTEN or SYN-SENT. -/
def endsWith (a : Agreed) (p : List Event) (e : CallError) : Bool :=
  (withPrefix p).any fun pe =>
    let refusedHere := e == .connectionRefused && !(sndState a pe.1).synAcked
    match pe.2 with
    | .received r => r.d.action == .reset && (e == .connectionReset || refusedHere)
    | .sent _ => awaitingRstClose pe.1 && (e == .connectionReset || refusedHere)
    | .closed _ .timeout => e == .connectionTimedOut
    | .closed _ (.hardIcmp _) => e == .connectionRefused
    | .closed _ .abort => e == .connectionReset || e == .connectionTimedOut || refusedHere
    | _ => false

/-- The errors that say how a connection ended. -/
def CallError.isEnd : CallError → Bool
  | .connectionReset | .connectionRefused | .connectionTimedOut => true
  | _ => false

/-- A RECEIVE after the end, refused with `e`: every octet acknowledged was
given first, the peer's FIN was not received (else the answer is "error:
connection closing", the normal close), `e` is how the connection ended, and
no earlier RECEIVE was told another end. -/
def EndReportOk (a : Agreed) (tr : List (Entry Message)) (e : CallError) : Prop :=
  heldAfterEnd tr = true ∧ allReceived a tr ∧ (peerFinSeq a (proj tr)).isNone = true ∧
  endsWith a (proj tr) e = true ∧
  (tr.all fun x => match x with
    | .refused _ (.receive _) e' => !e'.isEnd || e' == e
    | _ => true) = true

instance (a : Agreed) (tr : List (Entry Message)) (e : CallError) : Decidable (EndReportOk a tr e) := by
  unfold EndReportOk; infer_instance

/-- "error: connection does not exist" to a RECEIVE after the end: only where
the application gave the connection up, or where nothing is left to say: every
octet acknowledged was given, no FIN was received, and the application's own
CLOSE deleted the connection. -/
def NothingLeft (a : Agreed) (tr : List (Entry Message)) : Prop :=
  heldAfterEnd tr = true →
    allReceived a tr ∧ (peerFinSeq a (proj tr)).isNone = true ∧
    (endsWith a (proj tr) .connectionReset || endsWith a (proj tr) .connectionRefused ||
      endsWith a (proj tr) .connectionTimedOut) = false

instance (a : Agreed) (tr : List (Entry Message)) : Decidable (NothingLeft a tr) := by
  unfold NothingLeft; infer_instance

end TcpProtoSpec
