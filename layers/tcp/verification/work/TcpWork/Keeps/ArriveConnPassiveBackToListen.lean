import FictionetLayerTcpCounted.arrive_Conn_listen_again
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.ArriveConnListenAgain
import FictionetLayerTcpCounted.arrive_Conn_arrive_text
import FictionetLayerTcpCounted.arrive_Conn_passive_back_to_listen
import FictionetLayerTcpCounted.arrive_Conn_reset

/-! # What `arrive.Conn.passive_back_to_listen` keeps of the row

It goes back to LISTEN and reports what it abandoned. It grows no table and
raises no open span: `arrive.Conn.passive_back_to_listen.keeps` reads it off
the twin's run (`keep_walk`), and `shrinks_passive_back_to_listen` states it
of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.passive_back_to_listen.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.passive_back_to_listen coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold arrive.Conn.passive_back_to_listen at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_passive_back_to_listen {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.passive_back_to_listen i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (arrive.Conn.passive_back_to_listen.erase i1 i2 i3 i4 self out).mp h
  exact arrive.Conn.passive_back_to_listen.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
