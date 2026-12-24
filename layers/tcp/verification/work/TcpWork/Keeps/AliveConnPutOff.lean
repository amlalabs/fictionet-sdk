import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AliveConnArmIdle
import FictionetLayerTcpCounted.alive_Conn_put_off

/-! # What `alive.Conn.put_off` keeps of the row

It sets or takes the mark of a segment put off and arms the idle timer, which
no plan reads. It grows no table and raises no open span:
`alive.Conn.put_off.keeps` reads it off the twin's run (`keep_walk`), and
`shrinks_put_off` states it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.put_off.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (waits : Bool) (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.put_off coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self waits).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.put_off at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_put_off {self out : conn.Conn B E} {waits : Bool}
    (h : _root_.fictionet_layer_tcp.alive.Conn.put_off i1 i2 i3 i4 self waits = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (alive.Conn.put_off.erase i1 i2 i3 i4 self waits out).mp h
  exact alive.Conn.put_off.keeps _ _ _ _ self waits out c hc

end fictionet_layer_tcp.Counted
