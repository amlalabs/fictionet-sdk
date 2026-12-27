import FictionetLayerTcpCounted.conn_Conn_tx_tsval
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import FictionetLayerTcpCounted.user_Conn_queue_active_reset

/-! # What `user.Conn.queue_active_reset` keeps of the row

It queues an active reset and nothing a plan reads. It grows no table and
raises no open span: `user.Conn.queue_active_reset.keeps` reads it off the
twin's run (`keep_walk`), and `shrinks_queue_active_reset` states it of the
translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem user.Conn.queue_active_reset.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (user.Conn.queue_active_reset coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold user.Conn.queue_active_reset at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_queue_active_reset {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.queue_active_reset i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (user.Conn.queue_active_reset.erase i1 i2 i3 i4 self out).mp h
  exact user.Conn.queue_active_reset.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
