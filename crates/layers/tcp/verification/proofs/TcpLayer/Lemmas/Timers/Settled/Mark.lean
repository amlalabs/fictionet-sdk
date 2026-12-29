import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Late.ClosedRow
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.RowStops
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Lemmas.Timers.Settled.Settled

/-! # A tick marks no connection

The mark says that a segment waits for the layer below to take it, so only a segment that is put off sets it. A tick of
a connection without the mark leaves it without the mark (`Unmarked.of_tick`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerLate TcpLayerTopTimersBurstRows

set_option autoImplicit false

namespace TcpLayerSettled

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

private theorem Unmarked.of_arm_idle (run : alive.Conn.arm_idle iR iM eR eM row = ok out) (clear : Unmarked row) :
    Unmarked out := by
  rw [arm_idle_eq] at run
  exact Library.ok_inj run ▸ clear

private theorem Unmarked.of_idle_due (run : alive.Conn.idle_due iR iM eR eM row now = ok (false, out))
    (clear : Unmarked row) : Unmarked out := by
  cases (idle_due_effect iR iM eR eM row now _).mp run with
  | quiet => exact clear
  | rearm _ _ _ _ arm | answered _ _ _ _ arm =>
    cases arm with
    | noKeepAlive _ arm => exact clear.of_arm_idle arm
    | keepAlive _ keep arm =>
      refine .of_arm_idle arm ?_
      cases (keep_alive_due_effect iR iM eR eM row now _).mp keep <;> exact clear

private theorem Unmarked.of_backoff {syn : Bool}
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) (clear : Unmarked row) : Unmarked out := by
  have armed (t rto) : Unmarked (backoffArmed row now syn t rto) := by
    change (backoffColdMask row).val &&& _ = 0
    unfold backoffColdMask
    split
    · exact cold_clear _
    · exact clear
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => exact armed _ _
  | idle_quiet _ _ _ arm _ => exact (armed _ _).of_arm_idle arm
  | idle_keep_alive _ _ _ first _ owe second =>
    refine .of_arm_idle second ?_
    have clear := (armed _ _).of_arm_idle first
    cases (owe_keep_alive_effect iR iM eR eM _ now _).mp owe <;> exact clear

private theorem Unmarked.of_timeout (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out)
    (clear : Unmarked row) : Unmarked out := by
  have counted : Unmarked (TcpLayerRetransmitTimeout.advised
      (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row))) :=
    ((TcpLayerRetransmitTimeout.advised_bit _ _ (by simp only [conn.COLD_RX_eq, conn.COLD_DEFERRED_eq]; decide)).trans
      (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred _)).trans clear
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen _ _ _ opening _ listen => exact (Stopped.of_listen (row := TcpLayerRetransmitTimeout.advised _) opening listen).clear
  | close _ _ _ _ _ _ _ _ close => exact (Stopped.of_close close).clear
  | waitingFirst cancel _ _ _ backoff =>
    rw [conn.Conn.clear_limited_transmit_eq] at cancel
    cases Library.ok_inj cancel
    exact counted.of_backoff backoff
  | retransmit cancel _ _ _ _ _ _ refresh _ _ _ rearm =>
    rw [conn.Conn.clear_limited_transmit_eq] at cancel
    cases Library.ok_inj cancel
    have clear := (refresh_cold_mask_spec iR iM eR eM _ _ refresh).2.trans counted
    cases rearm with
    | keep _ => exact clear
    | arm _ arm => exact .of_arm_idle arm (cold_clear _)

private theorem Unmarked.of_tail (run : TickTailRun iR iM eR eM row now out) (clear : Unmarked row) : Unmarked out := by
  cases run with
  | not_due _ _ settle | persist_due _ _ _ _ settle =>
    rw [settle_eq] at settle
    cases Library.ok_inj settle
    exact clear
  | probing _ _ probes tail =>
    cases tail with
    | early => exact clear
    | ended _ timeout =>
      obtain ⟨-, -, count⟩ | ⟨goesOn, -⟩ := probe_timeout_cases probes timeout
      · cases count with
        | listen _ _ opening _ listen => exact (Stopped.of_listen (row := TcpLayerRetransmitTimeout.advised _) opening listen).clear
        | close _ _ _ _ _ _ _ close => exact (Stopped.of_close close).clear
      · cases goesOn
    | owed _ timeout =>
      obtain ⟨ended, -⟩ | ⟨-, -, rfl⟩ := probe_timeout_cases probes timeout
      · cases ended
      exact (timedOut_bit _ _ (by simp only [conn.COLD_RX_eq, conn.COLD_DEFERRED_eq]; decide)).trans clear

theorem Unmarked.of_tick (run : output.Conn.tick iR iM eR eM row now = ok out) (clear : Unmarked row) : Unmarked out := by
  cases tick_to_run iR iM eR eM run with
  | quiet => exact clear
  | time_wait_close _ _ close => exact (Stopped.of_close close).clear
  | fin_wait_2_deleted _ _ _ delete =>
    rw [flush_and_close_eq] at delete
    exact (Stopped.of_close delete).clear
  | idle_closed _ _ _ idle => exact (closed_idle idle).elim fun _ close => (Stopped.of_close close).clear
  | timers _ _ _ idle retrans tail =>
    refine .of_tail tail ?_
    have first : Unmarked _ := .of_idle_due idle clear
    cases retrans with
    | not_due => exact first
    | timeout _ _ timeout => exact first.of_timeout timeout
    | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
      exact (refresh_cold_mask_spec iR iM eR eM _ _ refresh).2.trans first
    | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
      exact .of_timeout timeout ((refresh_cold_mask_spec iR iM eR eM _ _ refresh).2.trans first)

end TcpLayerSettled
