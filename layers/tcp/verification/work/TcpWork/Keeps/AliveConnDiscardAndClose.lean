import FictionetLayerTcpCounted.conn_Timers_NONE
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AssembleRunsClear
import TcpWork.Keeps.ArriveConnCloseRow

/-! # What `alive.Conn.discard_and_close` keeps of the row

It empties the row's queues and closes it. It grows no table and raises no
open span: `alive.Conn.discard_and_close.keeps` reads it off the twin's run
(`keep_walk`), and `shrinks_discard_and_close` states it of the translated
function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.discard_and_close.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.discard_and_close coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.discard_and_close at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_discard_and_close {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.discard_and_close i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (alive.Conn.discard_and_close.erase i1 i2 i3 i4 self out).mp h
  exact alive.Conn.discard_and_close.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
