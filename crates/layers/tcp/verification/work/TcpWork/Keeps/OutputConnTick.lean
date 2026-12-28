import FictionetLayerTcpCounted.output_Conn_tick
import TcpLayer.Effect.Output.Tick
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AliveConnFlushAndClose
import TcpWork.Keeps.AliveConnIdleDue
import TcpWork.Keeps.ArriveConnCloseRow
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.OutputConnProbeTimeout
import TcpWork.Keeps.OutputConnRetransmitTimeout

/-! # What `output.Conn.tick` keeps of the row

A tick closes a row whose TIME-WAIT or FIN-WAIT-2 ran out, runs the idle
timers, on a retransmission timeout runs `output.Conn.retransmit_timeout`, and
on a timeout of the probes `output.Conn.probe_timeout`. It grows no table and
raises no open span: `shrinks_tick` reads it off the steps of the tick
(`TcpEffect.tick_effect`), and `output.Conn.tick.keeps` states it of the twin. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_tick_retransmit {self out : conn.Conn B E} {now : Std.U64}
    (run : TcpEffect.TickRetransRun i1 i2 i3 i4 self now out) : Shrinks self out := by
  cases run with
  | not_due => exact Shrinks.refl _
  | timeout _ _ timeout => exact shrinks_retransmit_timeout timeout
  | ecn_hold_none _ _ _ _ refresh => exact .of_same (shrinks_refresh_cold_mask refresh) rfl rfl rfl rfl rfl rfl
  | ecn_hold_deferred_wait _ _ _ _ _ refresh => exact .of_same (shrinks_refresh_cold_mask refresh) rfl rfl rfl rfl rfl rfl
  | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
    exact .of_same ((shrinks_refresh_cold_mask refresh).trans (shrinks_retransmit_timeout timeout)) rfl rfl rfl rfl rfl rfl

theorem shrinks_tick_tail {self out : conn.Conn B E} {now : Std.U64}
    (run : TcpEffect.TickTailRun i1 i2 i3 i4 self now out) : Shrinks self out := by
  cases run with
  | not_due | persist_due => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  | probing _ _ _ tail =>
    cases tail with
    | early => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
    | ended _ timeout => exact .of_same (shrinks_probe_timeout timeout) rfl rfl rfl rfl rfl rfl
    | owed _ timeout =>
      exact .of_same ((shrinks_probe_timeout timeout).trans (.of_eq rfl rfl rfl rfl rfl rfl)) rfl rfl rfl rfl rfl rfl

theorem shrinks_tick {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.tick i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.tick_effect i1 i2 i3 i4 self now out).mp h with
  | quiet => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  | time_wait_close _ _ close => exact .of_same (shrinks_close_row close) rfl rfl rfl rfl rfl rfl
  | fin_wait_2_deleted _ _ _ delete => exact .of_same (shrinks_flush_and_close delete) rfl rfl rfl rfl rfl rfl
  | idle_closed _ _ _ idle => exact .of_same (shrinks_idle_due idle) rfl rfl rfl rfl rfl rfl
  | timers _ _ _ idle retransmit tail =>
    exact .of_same (((shrinks_idle_due idle).trans (shrinks_tick_retransmit retransmit)).trans
      (shrinks_tick_tail tail)) rfl rfl rfl rfl rfl rfl

theorem output.Conn.tick.keeps (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (now : Std.U64) (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.tick i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out :=
  shrinks_tick ((output.Conn.tick.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
