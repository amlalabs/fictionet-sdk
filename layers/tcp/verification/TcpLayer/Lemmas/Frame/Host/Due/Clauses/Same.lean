import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopFrameHostDue

/-! # Clause frames for the changed slot of `NotBeforeInv` and `DueInv`

`ChangedNotBefore` and `ChangedDue` (`TcpLayerTopFrameHostDue`) are the clauses of
`NotBeforeInv` and `DueInv` for the slot a host step changes. This module states
each clause on its own (`NBClause`, `DClause`), lists what it reads of the row
(`Part`s and `TPart`s) and of the log, and proves the frame theorems in the style
of `rowMatchesInc_frame`: a step that keeps what a clause reads keeps the clause,
so the step proves only the clauses that read what it changes.

* `NBClause.holds` / `DClause.holds`: each clause, word for word as in
  `ChangedNotBefore` / `ChangedDue`, over the slot's activity `act`, the host
  clock, the call log, the record id `nm`, the row and the record's last log.
* `changedNotBefore_iff`, `changedDue_iff`: the structures are the clauses.
* `NotBeforeInv.slotClauses`, `DueInv.slotClauses`: the clauses of a slot before
  the step.
* `NBClause.frame`, `DClause.frame`: one clause kept when its reads are kept.
* `notBefore_frame`, `due_frame` (tactics `nb_rest`, `due_rest`): the frame
  theorems. The step's activity implies the old one, the clock does not go back,
  the call log only grows, and the record id is the same.
-/

/-! ## Row fields read by the slot clauses and not a `Part` -/

/-- A row field read by a slot clause of `NotBeforeInv` or `DueInv` and by no
field of `RowMatchesInc`. `owes` and the ECN hold are read only as flags that
the clauses need set, so a step keeps them when it does not clear them.
`firstSynAck` and `synRetry` (the retry clock, the SYN limit and the
retransmission count) are what a held SYN,ACK retry reads beyond the `Part`s
(`SynAckHeld.frame_reads`). -/
inductive TPart where
  | persist | timeWait | idleTimer | wake | keepAliveAt | userTimeoutAt | rttConfig
  | keepAliveIntvlMs
  | owes | coldDeferred | ecnHold | reset
  | firstSynAck | synRetry
  deriving DecidableEq, Repr

/-- `row'` keeps part `p` of `row`. -/
def TPart.Same {Bf Rn : Type} : TPart → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .persist, r, r' => r'.timers.persist = r.timers.persist
  | .timeWait, r, r' => r'.timers.time_wait = r.timers.time_wait ∧ r'.tw_at_far = r.tw_at_far
  | .idleTimer, r, r' => r'.timers.idle = r.timers.idle
  | .wake, r, r' => r'.timers.wake = r.timers.wake
  | .keepAliveAt, r, r' => r'.keep_alive_at = r.keep_alive_at
  | .userTimeoutAt, r, r' => r'.user_timeout_at = r.user_timeout_at
  | .rttConfig, r, r' => r'.rtt_config = r.rtt_config
  | .keepAliveIntvlMs, r, r' => r'.settings.keep_alive_intvl_ms = r.settings.keep_alive_intvl_ms
  | .owes, r, r' => r.owes = true → r'.owes = true
  | .coldDeferred, r, r' =>
    (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)
  | .ecnHold, r, r' => r.ecn.timer_hold = true → r'.ecn.timer_hold = true
  | .reset, r, r' => r'.reset = r.reset
  | .firstSynAck, r, r' => r'.send_cold.first_syn_ack = r.send_cold.first_syn_ack
  | .synRetry, r, r' =>
    r'.retrans.retry_since = r.retrans.retry_since ∧ r'.retrans.r2_syn_ms = r.retrans.r2_syn_ms ∧
    r'.retrans.retransmissions = r.retrans.retransmissions

end TcpLayerTopFrameHostDue
