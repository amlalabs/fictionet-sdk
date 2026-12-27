import FictionetLayerTcpCounted.alive_Conn_keep_alive_eligible
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import FictionetLayerTcpCounted.alive_Conn_arm_idle
import FictionetLayerTcpCounted.alive_Conn_start_idle

/-! # What `alive.Conn.arm_idle` keeps of the row

It arms the idle timer and nothing a plan reads. It grows no table and raises
no open span: `alive.Conn.arm_idle.keeps` reads it off the twin's run
(`keep_walk`), and `shrinks_arm_idle` states it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.arm_idle.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.arm_idle coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.arm_idle at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_arm_idle {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.arm_idle i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (alive.Conn.arm_idle.erase i1 i2 i3 i4 self out).mp h
  exact alive.Conn.arm_idle.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
