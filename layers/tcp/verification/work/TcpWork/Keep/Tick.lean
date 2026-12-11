import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.Tick
import TcpWork.Keep.Alive
import TcpWork.Keep.EndTimeWait
import TcpWork.Keep.ListenAgain
import TcpWork.Keep.RefreshColdMask
import TcpWork.Keep.ClearLimitedTransmit

/-! # A row's tick

`output.Conn.tick` (`TcpEffect.TickRun`) closes a row whose TIME-WAIT or
FIN-WAIT-2 ran out, runs the idle timers, and on a retransmission timeout
(`TcpLayerRetransmitTimeout.RetransmitTimeoutRun`) gives up (back to LISTEN,
or closed), backs off for a first segment, or empties the scoreboard and
goes back to SND.UNA. None of it grows a table or moves SND.MAX past
SND.UNA. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerRetransmitTimeout in
theorem shrinks_backoff_waiting_first {self out : conn.Conn B E} {now : Std.U64} {syn : Bool}
    (h : _root_.fictionet_layer_tcp.output.Conn.backoff_waiting_first i1 i2 i3 i4 self now syn =
      ok out) : Shrinks self out := by
  cases (TcpEffect.backoff_waiting_first_effect i1 i2 i3 i4 self now syn out).mp h with
  | idle_off => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  | idle_quiet _ _ _ arm1 =>
    exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_arm_idle arm1)
  | idle_keep_alive _ _ _ arm1 _ ka arm2 =>
    exact (((Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_arm_idle arm1)).trans
      (shrinks_owe_keep_alive ka)).trans (shrinks_arm_idle arm2)

open TcpLayerRetransmitTimeout in
theorem shrinks_retransmit_timeout {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.retransmit_timeout i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  have pre : ∀ c, _root_.fictionet_layer_tcp.conn.Conn.clear_limited_transmit i1 i2 i3 i4
      (retransmitCancelled self) = ok c → Shrinks self (advised c) := fun c hc =>
    ((Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_clear_limited_transmit hc)).trans
      (Shrinks.of_eq rfl rfl rfl rfl rfl rfl)
  cases (retransmit_timeout_effect i1 i2 i3 i4 self now out).mp h with
  | listen clear _ _ _ _ listen =>
    exact (pre _ clear).trans (shrinks_passive_back_to_listen listen)
  | close clear _ _ _ _ _ _ earlyClear sackedClear closeRow =>
    rw [TcpEffect.runs_clear_eq] at earlyClear sackedClear
    obtain rfl := Library.ok_inj earlyClear
    obtain rfl := Library.ok_inj sackedClear
    refine ((pre _ clear).trans (Shrinks.of_le ?_ ?_ (Nat.le_refl _) rfl rfl rfl)).trans
      (shrinks_close_row closeRow) <;> simp [TcpEffect.timedOutRow, TcpEffect.discardedRow]
  | waitingFirst clear _ _ _ backoff =>
    exact (pre _ clear).trans (shrinks_backoff_waiting_first backoff)
  | retransmit clear _ _ _ sackedClear _ _ _ refresh =>
    rw [TcpEffect.runs_clear_eq] at sackedClear
    obtain rfl := Library.ok_inj sackedClear
    refine (((pre _ clear).trans (Shrinks.of_le ?_ (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl)).trans
      (shrinks_refresh_cold_mask refresh)).trans (Shrinks.of_eq rfl rfl rfl rfl rfl rfl)
    simp [cutRow]

theorem shrinks_tick_retrans {self out : conn.Conn B E} {now : Std.U64}
    (h : TcpEffect.TickRetransRun i1 i2 i3 i4 self now out) : Shrinks self out := by
  cases h with
  | not_due => exact Shrinks.refl _
  | timeout _ _ timeout => exact shrinks_retransmit_timeout timeout
  | ecn_hold_none _ _ _ _ refresh =>
    exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_refresh_cold_mask refresh)
  | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
    exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_refresh_cold_mask refresh)
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    exact ((Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_refresh_cold_mask refresh)).trans
      (shrinks_retransmit_timeout timeout)

theorem shrinks_tick {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.tick i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.tick_effect i1 i2 i3 i4 self now out).mp h with
  | quiet => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  | time_wait_close _ _ close =>
    exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_close_row close)
  | fin_wait_2_deleted _ _ _ delete =>
    exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_discard_and_close delete)
  | idle_closed _ _ _ idle =>
    exact (Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_idle_due idle)
  | timers _ _ _ idle retrans tail =>
    cases tail
    exact (((Shrinks.of_eq rfl rfl rfl rfl rfl rfl).trans (shrinks_idle_due idle)).trans
      (shrinks_tick_retrans retrans)).trans (Shrinks.of_eq rfl rfl rfl rfl rfl rfl)

theorem output.Conn.backoff_waiting_first.keep {self : conn.Conn B E} {now : Std.U64}
    {syn : Bool} {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.backoff_waiting_first i1 i2 i3 i4 self now syn).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_backoff_waiting_first
    ((output.Conn.backoff_waiting_first.erase i1 i2 i3 i4 self now syn out).mpr ⟨c, h⟩)

theorem output.Conn.retransmit_timeout.keep {self : conn.Conn B E} {now : Std.U64}
    {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.retransmit_timeout i1 i2 i3 i4 self now).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_retransmit_timeout
    ((output.Conn.retransmit_timeout.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

theorem output.Conn.tick.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E}
    {c : Nat} (h : (output.Conn.tick i1 i2 i3 i4 self now).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_tick ((output.Conn.tick.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
