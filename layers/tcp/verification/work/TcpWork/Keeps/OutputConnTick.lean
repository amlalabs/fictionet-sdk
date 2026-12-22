import FictionetLayerTcpCounted.output_Conn_fin_unsent
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.ConnConnEndTimeWait
import TcpWork.Keeps.AliveConnFlushAndClose
import TcpWork.Keeps.AliveConnIdleDue
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.OutputConnRetransmitTimeout
import FictionetLayerTcpCounted.output_Conn_tick
import FictionetLayerTcpCounted.output_Conn_waits

/-! # What `output.Conn.tick` keeps of the row

A tick closes a row whose TIME-WAIT or FIN-WAIT-2 ran out, runs the idle
timers, and on a retransmission timeout runs `output.Conn.retransmit_timeout`.
It grows no table and raises no open span: `output.Conn.tick.keeps` reads it
off the twin's run (`keep_walk`), and `shrinks_tick` states it of the
translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.tick.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.tick coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now).run = ok (out, c)) :
    Shrinks self out := by
  unfold output.Conn.tick at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_tick {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.tick i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (output.Conn.tick.erase i1 i2 i3 i4 self now out).mp h
  exact output.Conn.tick.keeps _ _ _ _ self now out c hc

end fictionet_layer_tcp.Counted
