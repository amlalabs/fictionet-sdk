import FictionetLayerTcpCounted.arrive_Conn_listen_again
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.FlightFlightClear
import TcpWork.Keeps.AssembleRunsClear
import FictionetLayerTcpCounted.arrive_Conn_arrive_text
import FictionetLayerTcpCounted.arrive_Conn_passive_back_to_listen
import FictionetLayerTcpCounted.arrive_Conn_reset

/-! # What `arrive.Conn.listen_again` keeps of the row

It empties the row's queues and flight and puts it in LISTEN, which plans no
open span. It grows no table and raises no open span:
`arrive.Conn.listen_again.keeps` reads it off the twin's run (`keep_walk`),
and `shrinks_listen_again` states it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.listen_again.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.listen_again coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold arrive.Conn.listen_again at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_listen_again {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.listen_again i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (arrive.Conn.listen_again.erase i1 i2 i3 i4 self out).mp h
  exact arrive.Conn.listen_again.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
