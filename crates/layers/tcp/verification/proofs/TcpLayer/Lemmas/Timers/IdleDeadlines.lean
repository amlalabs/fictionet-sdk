import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil

/-! # The two idle deadlines, case by case -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopInv

open Classical in
/-- The keep-alive deadline: off, or the interval and an RTO past the last keep-alives. -/
theorem keepAliveDeadline_eq {B E : Type} (row : conn.Conn B E) :
    keepAliveDeadline row =
      if row.settings.keep_alive_ms ≠ seq.FAR ∧ TcpEffect.KeepAliveReady row ∧
          row.incarnation.keep_alive_owed = .No then
        let byProbe := if 0 < row.incarnation.probes_unanswered.val then
          max (min (row.incarnation.last_heard.val + TcpEffect.fullMs row.settings.keep_alive_ms.val) seq.FAR.val)
            (min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs (max row.settings.keep_alive_intvl_ms.val
              (min row.incarnation.rtt.rto.val seq.FAR.val))) seq.FAR.val)
          else min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs row.settings.keep_alive_ms.val) seq.FAR.val
        if row.incarnation.last_keep_alive = seq.FAR then byProbe
        else max byProbe (min (row.incarnation.last_keep_alive.val +
          TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
      else seq.FAR.val := by
  unfold keepAliveDeadline TcpEffect.KeepAliveReady TcpEffect.KeepAliveEligible
  simp only [conn.Conn.keep_alive_ms, conn.Conn.state, conn.Conn.send, conn.Conn.keep_alive_owed,
    conn.Conn.keep_alive_from, conn.Conn.last_heard, conn.Conn.probes_unanswered,
    conn.Conn.last_keep_alive, conn.Conn.rtt]
  by_cases interval : row.settings.keep_alive_ms = seq.FAR
  · simp [interval]
  by_cases flat : row.incarnation.send.max = row.incarnation.send.una
  · cases row.incarnation.state <;> cases row.incarnation.keep_alive_owed <;>
      cases TcpEffect.probing row <;> simp [interval, flat]
  · simp [flat]

/-- The user timeout deadline of a connection that is not in TIME-WAIT. -/
theorem userTimeoutDeadline_of_hasFourTuple {B E : Type} (row : conn.Conn B E)
    (hft : HasFourTuple row.incarnation.state) (hntw : row.incarnation.state ≠ conn.State.TimeWait) :
    userTimeoutDeadline row =
      if row.settings.user_timeout_ms = seq.FAR then seq.FAR.val
      else if row.incarnation.send.window = 0#u64 ∧
          TcpEffect.resendAnswered row = true ∧
          (row.incarnation.send.una == row.incarnation.send.iss) = false
      then seq.FAR.val
      else if TcpEffect.undelivered row = true
      then
        if TcpEffect.halfOpenPassive row = true then
          if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
          else if TcpEffect.resendLeft row then min (row.incarnation.retrans.retry_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
            else max (min (row.incarnation.retrans.retry_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
              (TcpEffect.resendUntil row).val
        else min ((TcpEffect.undeliveredSince row).val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val ∧
          TcpEffect.probing row = false
      then max (min (row.incarnation.idle_timeout_from.val + row.settings.user_timeout_ms.val) seq.FAR.val)
               (min (row.incarnation.keep_alive_from.val + TcpEffect.fullMs (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val)
      else seq.FAR.val := by
  unfold userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.send,
    conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.retrans,
    conn.Conn.probes_unanswered, conn.Conn.keep_alive_from, conn.Conn.rtt]
  cases hs : row.incarnation.state with
  | Closed | Listen => simp [hs, HasFourTuple] at hft
  | TimeWait => exact absurd hs hntw
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [Bool.false_eq_true, or_false]

end TcpLayerTopInv
