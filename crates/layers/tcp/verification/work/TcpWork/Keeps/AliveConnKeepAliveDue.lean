import FictionetLayerTcpCounted.alive_Conn_owe_keep_alive
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.UserConnQueueActiveReset
import TcpWork.Keeps.AliveConnDeleteTimedOut
import TcpWork.Keeps.AliveConnOweKeepAlive
import FictionetLayerTcpCounted.alive_Conn_idle_due
import FictionetLayerTcpCounted.alive_Conn_keep_alive_due

/-! # What `alive.Conn.keep_alive_due` keeps of the row

It owes a keep-alive, or gives up: queues a reset and deletes the row. It
grows no table and raises no open span: `alive.Conn.keep_alive_due.keeps`
reads it off the twin's run (`keep_walk`), and `shrinks_keep_alive_due` states
it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.keep_alive_due.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : Bool × (conn.Conn B E)) (c : Nat)
    (h : (alive.Conn.keep_alive_due coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now).run = ok (out, c)) :
    Shrinks self out.2 := by
  unfold alive.Conn.keep_alive_due at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_keep_alive_due {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.keep_alive_due i1 i2 i3 i4 self now = ok p) :
    Shrinks self p.2 := by
  obtain ⟨c, hc⟩ := (alive.Conn.keep_alive_due.erase i1 i2 i3 i4 self now p).mp h
  exact alive.Conn.keep_alive_due.keeps _ _ _ _ self now p c hc

end fictionet_layer_tcp.Counted
