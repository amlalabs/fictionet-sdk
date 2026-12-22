import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.AliveConnOweKeepAlive
import FictionetLayerTcpCounted.output_Conn_retransmit_timeout

/-! # What `output.Conn.backoff_waiting_first` keeps of the row

It backs off a first segment and runs the idle timers. It grows no table and
raises no open span: `output.Conn.backoff_waiting_first.keeps` reads it off
the twin's run (`keep_walk`), and `shrinks_backoff_waiting_first` states it of
the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.backoff_waiting_first.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64) (syn : Bool)
    (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.backoff_waiting_first coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now syn).run = ok (out, c)) :
    Shrinks self out := by
  unfold output.Conn.backoff_waiting_first at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_backoff_waiting_first {self out : conn.Conn B E} {now : Std.U64} {syn : Bool}
    (h : _root_.fictionet_layer_tcp.output.Conn.backoff_waiting_first i1 i2 i3 i4 self now syn =
      ok out) : Shrinks self out := by
  obtain ⟨c, hc⟩ := (output.Conn.backoff_waiting_first.erase i1 i2 i3 i4 self now syn out).mp h
  exact output.Conn.backoff_waiting_first.keeps _ _ _ _ self now syn out c hc

end fictionet_layer_tcp.Counted
