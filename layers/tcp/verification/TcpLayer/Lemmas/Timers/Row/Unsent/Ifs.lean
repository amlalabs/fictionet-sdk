import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Data.Cong
import TcpLayer.Lemmas.Data.Kept
import TcpLayer.Lemmas.Timers.Progress
/-! # Phase 4: `Layer.unsent` on `Prepared.Row` (`timerRowUnsent`)

Proves `HostLinkMtuZero` base/step preservation (`Tcp.new` and layer/host
transitions), `refused_chosen_row_eq_unsent_chosen` (`HostLinkMtuZero` makes
`icmp.Conn.path_mtu(..., 0, 0, 0)` a no-op so `Layer.unsent` on `Prepared.Row`
always enters `unsent_chosen`), `prepare_row_origin`, `write_total_of_built`,
and `sent_total_of_built` / `unsent_row_step`.
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersRowUnsentIfs`: if-then-else on a proved condition
- `TcpLayerTopTimersRowUnsentLinkMtuZero`: HostLinkMtuZero kept by every step of the timer pass
- `TcpLayerTopTimersRowUnsentPrepareOrigin`: the cold IP fields and the origin of prepare_row
- `TcpLayerTopTimersRowUnsentWriteTotal`: write total from a built segment
- `TcpLayerTopTimersRowUnsentSent`: output.Conn.sent total from a built segment: resend_waits, resent, the tail, the rearm and every step (one module: the steps restate each other's matches)
- `TcpLayerTopTimersRowUnsentTextBound`: the planned text fits the unsent bytes
- `TcpLayerTopTimersRowUnsentPlanSource`: the plan source through the offer and the choose loops, and prepare_row_buf_bound
- `TcpLayerTopTimersRowUnsentSynNoSynAck`: a planned SYN row carries no SYN,ACK
- `TcpLayerTopTimersRowUnsentRowWritten`: the unsent row is written
- `TcpLayerTopTimersRowUnsentSentStatic`: what sent keeps of the static send state
- `TcpLayerTopTimersRowUnsentUnsentRel`: UnsentSentCond and TcpTopRel kept by an unsent row (one module: they share the net notation's match)
- `TcpLayerTopTimersRowUnsentTimerRowUnsent`: timerRowUnsent_of_cond
-/

/-! # TcpLayerTopTimersRowUnsent: if-then-else on a proved condition -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)

open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)

open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)

open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)

open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)

open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

theorem if_true' {α : Type _} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by
  split
  · rfl
  · exact False.elim (‹¬ c› hc)

theorem if_false' {α : Type _} {c : Prop} [Decidable c] (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split
  · exact False.elim (hc ‹_›)
  · rfl

end TcpLayerTopTimersRowUnsent
