import FictionetLayerTcpCounted.conn_Conn_clear_limited_transmit
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks

/-! # What `conn.Conn.clear_limited_transmit` keeps of the row

It clears the limited-transmit marks and nothing a plan reads. It grows no
table and raises no open span: `conn.Conn.clear_limited_transmit.keeps` reads
it off the twin's run (`keep_walk`), and `shrinks_clear_limited_transmit`
states it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem conn.Conn.clear_limited_transmit.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (conn.Conn.clear_limited_transmit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Shrinks self out := by
  unfold conn.Conn.clear_limited_transmit at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_clear_limited_transmit {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.clear_limited_transmit i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (conn.Conn.clear_limited_transmit.erase i1 i2 i3 i4 self out).mp h
  exact conn.Conn.clear_limited_transmit.keeps _ _ _ _ self out c hc

end fictionet_layer_tcp.Counted
