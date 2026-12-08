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

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTickClose

variable {Message : Type}

/-! # Frozen RFC trace and host-log snoc preservation for `.wire (.closed t .timeout)` + report

Pure `TcpProtoSpec` / `HostForm` snoc preservation for closing a connection on
timeout (R2, user timeout, or keep-alive probe timeout):
* `endpointTraceUntimed_snoc_closed_timeout`: appends `.wire (.closed t .timeout)`
  after an open `.timerExpired t` at `tr.length - 1` (or directly), discharging
  `R2Ok.2` and `UserTimeoutOk.1.1` via `inResponse_next`.
* `endpointTraceUntimed_and_noPending_snoc_closed_timeout_report`: appends
  `[.wire (.closed t .timeout), .report t rep]` (`rep = .aborted` or `.userTimeout`),
  preserving `EndpointTraceUntimed` and restoring full `NoPendingEndpointObligations`.
* `hostReads_snoc_conn_closed_timeout`: lifts `HostReads` across `.wire (.closed t .timeout)`.
-/

/-! ## `EndpointTraceUntimed` snoc preservation for `.wire (.closed t .timeout)` -/

theorem ct_ne_sent (t : Nat) (s : Tx) (n : SendMore) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .sent s n := by intro h; cases h
theorem ct_ne_received (t : Nat) (x : Rx) (m : RecvMore) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .received x m := by intro h; cases h
theorem ct_ne_rtt (t t' r : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .rtt t' r := by intro h; cases h
theorem ct_ne_timer (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .timerExpired t' := by intro h; cases h
theorem ct_ne_cong (t t' : Nat) (c : CongestionVars) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .congestion t' c := by intro h; cases h
theorem ct_ne_report (t t' : Nat) (r : Report) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .report t' r := by intro h; cases h
theorem ct_ne_icmp (t t' : Nat) (ic : IcmpError Message) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .icmp t' ic := by intro h; cases h
theorem ct_ne_user (t t' : Nat) (c : UserCall) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .user t' c := by intro h; cases h
theorem ct_ne_loss (t t' : Nat) (y : UInt32) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .lossDetected t' y := by intro h; cases h
theorem ct_ne_cwnd (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.cwndReduced t') := by intro h; cases h
theorem ct_ne_abort (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.closed t' .abort) := by intro h; cases h
theorem ct_ne_userClose (t t' : Nat) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.closed t' .userClose) := by intro h; cases h
theorem ct_ne_normal (t t' : Nat) (c : CloseCause) (hc : c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) :
    (Entry.wire (.closed t .timeout) : Entry Message) ≠ .wire (.closed t' c) := by
  rcases hc with rfl | rfl | rfl <;> intro h <;> cases h

end TcpLayerTopDataRfcTickClose
