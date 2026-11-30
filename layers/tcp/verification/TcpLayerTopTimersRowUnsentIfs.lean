import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersBurstSentSentFacts
import TcpLayerTopTimersTickRow
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersEmitRow
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersRowEmit
import TcpLayerTopHandshakeConnOps
import TcpLayerTopTimersSendRfc
import TcpLayerTopTimersSendEndpoint
import TcpLayerTopTimersReset
import TcpLayerTopDataRing
import TcpLayerTopFrame
import TcpLayerTopFrameHost
import TcpLayerTopFrameHostDue
import TcpLayerTopDataRelOnTime
import TcpLayerTopHandshakeIcmpSpecs
import TcpLayerTopHandshakeHostLog
import TcpLayerTopDataCong
import TcpLayerTopDataKept
import TcpLayerTopTimersProgress
import TcpLayerTopRecoverable

/-! # TcpLayerTopTimersRowUnsent: if-then-else on a proved condition -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val stepped_clock)

open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)

open TcpLayerTopTimersBurst (unsentAfterSent refused_after_sent_eq rowAtClock_same rowAtClock_result_same)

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
