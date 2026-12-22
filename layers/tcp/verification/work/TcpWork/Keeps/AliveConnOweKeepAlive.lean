import FictionetLayerTcpCounted.alive_Conn_owe_keep_alive
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import FictionetLayerTcpCounted.alive_Conn_idle_due
import FictionetLayerTcpCounted.alive_Conn_keep_alive_due

/-! # What `alive.Conn.owe_keep_alive` keeps of the row

It owes a keep-alive and nothing a plan reads. It grows no table and raises no
open span: `alive.Conn.owe_keep_alive.keeps` reads it off the twin's run
(`keep_walk`), and `shrinks_owe_keep_alive` states it of the translated
function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.owe_keep_alive.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.owe_keep_alive coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.owe_keep_alive at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_owe_keep_alive {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.alive.Conn.owe_keep_alive i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (alive.Conn.owe_keep_alive.erase i1 i2 i3 i4 self now out).mp h
  exact alive.Conn.owe_keep_alive.keeps _ _ _ _ self now out c hc

end fictionet_layer_tcp.Counted
