import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Rfc.ArriveFinToTimeWait
import TcpLayer.Lemmas.Scoreboard

/-! # Phase 3 (close): CLOSING -> TIME-WAIT on the ACK of our FIN

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment."

The Rust (`after_ack`, `State::Closing`) calls `enter_time_wait(now)` and
returns `Step::Go`, so the segment then runs the rest of the ESTABLISHED
processing in TIME-WAIT. `arrive_ack_with_sync_total_spec` gives the row it
leaves: TIME-WAIT, `timers.time_wait = min (now + 2 MSL) FAR` and
`reopen.tw_at_far = decide (now + 2 MSL = FAR)`.

`closing_ack_timeWait`: a CLOSING row's log (`RowMatchesInc.state_sync`)
with the arrival `x` at the row's time, whose ACK acknowledges our FIN, is
in TIME-WAIT (and no longer CLOSING or LAST-ACK), and that row meets
`NotBeforeInv.time_wait_exact` against the log `p ++ [.received x]`: the
TIME-WAIT anchor is `x.t` (`closing_to_timeWait`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveRfc

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingTw

/-- The log of a CLOSING row: `closing` holds on it. -/
theorem closing_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .Closing) :
    closing inc.agreed inc.proto = true := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have h := (hm.state_sync hft).2.1
  rw [hst] at h
  exact h

/-- **CLOSING -> TIME-WAIT** (RFC 9293 §3.10.7.4): the log after the
arrival is in TIME-WAIT with its anchor at the arrival, and the row the
Rust leaves meets `time_wait_exact` against it. -/
theorem closing_ack_timeWait {B E : Type} (a : Agreed) (p : List Event) (x : Rx)
    (c c' : conn.Conn B E)
    (hcl : closing a p = true)
    (hofa : ourFinAcked a (p ++ [.received x]) = true)
    (hxt : x.t = c.now.val)
    (htw : c'.timers.time_wait.val = min (c.now.val + 2 * mslMs) seq.FAR.val)
    (hfar : c'.incarnation.tw_at_far = decide (c.now.val + 2 * mslMs = seq.FAR.val)) :
    timeWait a (p ++ [.received x]) = true ∧
    closing a (p ++ [.received x]) = false ∧
    lastAck a (p ++ [.received x]) = false ∧
    twAnchor a (p ++ [.received x]) = x.t ∧
    c'.timers.time_wait.val = min (twAnchor a (p ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
    c'.incarnation.tw_at_far = decide (twAnchor a (p ++ [.received x]) + 2 * mslMs = seq.FAR.val) := by
  obtain ⟨htw', hcl', hla', hanc⟩ := closing_to_timeWait a p x hcl hofa
  refine ⟨htw', hcl', hla', hanc, ?_, ?_⟩
  · rw [hanc, hxt]; exact htw
  · rw [hanc, hxt]; exact hfar

#print axioms TcpLayerTopCloseArriveClosingTw.closing_ack_timeWait

end TcpLayerTopCloseArriveClosingTw
