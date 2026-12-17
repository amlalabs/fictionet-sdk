import TcpProtoSpec.TcpAuditR3Witnesses.Core

/-! # Witnesses for RECEIVE once the connection has ended

One connection takes two octets from the peer, acknowledges them and does not
read them; then it ends, and the application makes its RECEIVE calls.

* What TCP did before: "connection does not exist" once the connection was
  CLOSED, or the reset itself with the octets thrown away. `RefusedOk` refuses
  each of those logs.
* What it does now: the octets, then the end, the same every time.
  `UserCallsStateOk`, `RefusedOk` and `ReceiveDataOk` accept it. -/

namespace TcpProtoSpec.ReceiveAfterEndWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

private def opened : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none),
   .sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore]

/-- Data and the peer's FIN, our CLOSE, our FIN and its ACK: LAST-ACK to
CLOSED, the two octets unread. -/
private def bothClosed : List (Entry Unit) :=
  opened ++ [.received (mkRx 15 5001 1001 fAckFin 5001 (data := [65, 66])) rMore, .user 20 .close,
    .sent (mkTx 21 1001 5004 fAckFin) sMore,
    .received (mkRx 22 5004 1002 fAck 5004) rMore,
    .wire (.closed 22 .finished), .report 22 .closedNormally]

private def twoOctets : List (Entry Unit) :=
  [.received (mkRx 15 5001 1001 fAck 5001 (data := [65, 66])) rMore,
   .sent (mkTx 16 1001 5003 fAck) sMore]

/-- Data, then the peer's reset. -/
private def wasReset : List (Entry Unit) :=
  opened ++ twoOctets ++
    [.received (mkRx 20 5003 0 fRst 5003 (action := .reset)) rMore, .report 20 .aborted]

/-- Data, then a timeout. -/
private def timedOut : List (Entry Unit) :=
  opened ++ twoOctets ++ [.wire (.closed 200000 .timeout), .report 200000 .aborted]

/-- Data, then the application's ABORT. -/
private def wasAborted : List (Entry Unit) :=
  opened ++ twoOctets ++
    [.user 20 .abort, .sent (mkTx 20 1001 0 fRst) sMore, .wire (.closed 20 .abort)]

private def read (t : Nat) : Entry Unit := .user t (.receive [65, 66])

private def told (t : Nat) (e : CallError) : Entry Unit := .refused t (.receive []) e

/-- The RECEIVE rules on `tr`. -/
private def Accepted (tr : List (Entry Unit)) : Prop :=
  UserCallsStateOk agreed tr ∧ RefusedOk net agreed tr ∧ ReceiveDataOk agreed tr

/-- Checks each entry of a log written out with `defs`. -/
local macro "each_entry" "[" defs:ident,* "]" : tactic =>
  `(tactic| (
    simp only [Accepted, UserCallsStateOk, RefusedOk, ReceiveDataOk, read, told, opened, twoOctets,
      $[$defs:ident],*, List.cons_append, List.nil_append, prefixes, prefixesAux, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros <;> first | trivial | decide +kernel))

/-- The log's last call was refused, or taken, against the rule. -/
local macro "last_entry" : tactic =>
  `(tactic| (
    intro ok
    have last := ok _ (by
      rw [prefixes_append_singleton, List.mem_append, List.mem_singleton]
      exact Or.inr rfl)
    dsimp only [told, read] at last
    revert last
    decide +kernel))

/-! ## Both sides closed -/

/-- Now: the octets, then the normal close, each time. -/
theorem both_closed_then_read_accepted :
    Accepted (bothClosed ++ [read 23, told 24 .connectionClosing, told 25 .connectionClosing]) := by
  each_entry [bothClosed]

/-- Before: the octets acknowledged were gone. -/
theorem both_closed_octets_lost_rejected :
    ¬ RefusedOk net agreed (bothClosed ++ [told 23 .connectionDoesNotExist]) := by
  last_entry

/-- The end is not told while octets wait. -/
theorem both_closed_end_before_octets_rejected :
    ¬ RefusedOk net agreed (bothClosed ++ [told 23 .connectionClosing]) := by
  last_entry

/-- Before: once everything was read, the normal close turned into an error. -/
theorem both_closed_end_changes_rejected :
    ¬ RefusedOk net agreed ((bothClosed ++ [read 23, told 24 .connectionClosing]) ++
      [told 25 .connectionDoesNotExist]) := by
  last_entry

/-! ## The peer's reset -/

/-- Now: the octets, then the reset, each time. -/
theorem reset_then_read_accepted :
    Accepted (wasReset ++ [read 21, told 22 .connectionReset, told 23 .connectionReset]) := by
  each_entry [wasReset]

/-- Before: the reset threw the octets away. -/
theorem reset_octets_lost_rejected :
    ¬ RefusedOk net agreed (wasReset ++ [told 21 .connectionReset]) ∧
    ¬ RefusedOk net agreed (wasReset ++ [told 21 .connectionDoesNotExist]) := by
  constructor <;> last_entry

/-- The end is the one that happened, and stays it. -/
theorem reset_told_otherwise_rejected :
    ¬ RefusedOk net agreed ((wasReset ++ [read 21]) ++ [told 22 .connectionClosing]) ∧
    ¬ RefusedOk net agreed ((wasReset ++ [read 21]) ++ [told 22 .connectionTimedOut]) ∧
    ¬ RefusedOk net agreed ((wasReset ++ [read 21]) ++ [told 22 .connectionDoesNotExist]) ∧
    ¬ RefusedOk net agreed ((wasReset ++ [read 21, told 22 .connectionReset]) ++
      [told 23 .connectionDoesNotExist]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> last_entry

/-! ## A timeout -/

/-- Now: the octets, then the timeout, each time. -/
theorem timeout_then_read_accepted :
    Accepted (timedOut ++
      [read 200001, told 200002 .connectionTimedOut, told 200003 .connectionTimedOut]) := by
  each_entry [timedOut]

/-- Before: the timeout threw the octets away. -/
theorem timeout_octets_lost_rejected :
    ¬ RefusedOk net agreed (timedOut ++ [told 200001 .connectionDoesNotExist]) ∧
    ¬ RefusedOk net agreed (timedOut ++ [told 200001 .connectionTimedOut]) := by
  constructor <;> last_entry

/-! ## The application's own ABORT -/

/-- An ABORT discards at once: nothing is left to read or to say. -/
theorem abort_discards_accepted :
    Accepted (wasAborted ++ [told 21 .connectionDoesNotExist]) := by
  each_entry [wasAborted]

/-- After it no RECEIVE is taken. -/
theorem read_after_abort_rejected :
    ¬ UserCallsStateOk agreed (wasAborted ++ [read 21]) := by
  last_entry

/-! ## A connection refused before it opened -/

/-- The peer's reset answers our SYN. -/
private def wasRefused : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none), .sent openSyn sMore,
   .received (mkRx 10 0 1001 (fRst + fAck) 0 (action := .reset)) rMore, .report 10 .aborted]

theorem refused_connect_accepted :
    Accepted (wasRefused ++ [told 11 .connectionRefused, told 12 .connectionRefused]) := by
  each_entry [wasRefused]

/-- A connection that was open was not refused. -/
theorem refused_after_open_rejected :
    ¬ RefusedOk net agreed ((wasReset ++ [read 21]) ++ [told 22 .connectionRefused]) := by
  last_entry

end TcpProtoSpec.ReceiveAfterEndWitnesses
