import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.FlightFlightClear
import FictionetLayerTcpCounted.alive_Conn_delete_timed_out
import FictionetLayerTcpCounted.alive_Conn_flush_and_close
import FictionetLayerTcpCounted.arrive_Conn_close_row

/-! # What `arrive.Conn.close_row` keeps of the row

It moves the row to CLOSED, which plans no open span, and clears its flight.
It grows no table and raises no open span: `arrive.Conn.close_row.keeps` reads
it off the twin's run (`keep_walk`), and `shrinks_close_row` states it of the
translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.close_row.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.close_row coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold arrive.Conn.close_row at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_close_row {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.close_row i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (arrive.Conn.close_row.erase i1 i2 i3 i4 self out).mp h
  exact arrive.Conn.close_row.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
