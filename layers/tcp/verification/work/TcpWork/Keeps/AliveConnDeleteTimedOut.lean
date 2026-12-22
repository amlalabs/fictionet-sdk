import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AliveConnFlushAndClose
import FictionetLayerTcpCounted.alive_Conn_delete_timed_out
import FictionetLayerTcpCounted.alive_Conn_flush_and_close
import FictionetLayerTcpCounted.arrive_Conn_close_row

/-! # What `alive.Conn.delete_timed_out` keeps of the row

It empties the row's queues and closes it. It grows no table and raises no
open span: `alive.Conn.delete_timed_out.keeps` reads it off the twin's run
(`keep_walk`), and `shrinks_delete_timed_out` states it of the translated
function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.delete_timed_out.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (report : conn.CloseReport)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.delete_timed_out coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self report).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.delete_timed_out at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_delete_timed_out {self out : conn.Conn B E} {report : conn.CloseReport}
    (h : _root_.fictionet_layer_tcp.alive.Conn.delete_timed_out i1 i2 i3 i4 self report = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (alive.Conn.delete_timed_out.erase i1 i2 i3 i4 self report out).mp h
  exact alive.Conn.delete_timed_out.keeps _ _ _ _ self report out c hc

end fictionet_layer_tcp.Counted
