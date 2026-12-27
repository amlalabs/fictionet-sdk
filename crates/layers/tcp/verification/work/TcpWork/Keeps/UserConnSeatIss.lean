import FictionetLayerTcpCounted.user_Conn_seat_iss
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks

/-! # What `user.Conn.seat_iss` keeps of the row

It puts SND.UNA and SND.MAX at the ISS, so no octet is outstanding after it,
and keeps the tables. It grows no table and raises no open span:
`user.Conn.seat_iss.keeps` reads it off the twin's run (`keep_walk`), and
`shrinks_seat_iss` states it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem user.Conn.seat_iss.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (iss : Std.U32)
    (out : conn.Conn B E) (c : Nat)
    (h : (user.Conn.seat_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self iss).run = ok (out, c)) :
    Shrinks self out := by
  unfold user.Conn.seat_iss at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_seat_iss {self out : conn.Conn B E} {iss : Std.U32}
    (h : _root_.fictionet_layer_tcp.user.Conn.seat_iss i1 i2 i3 i4 self iss = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (user.Conn.seat_iss.erase i1 i2 i3 i4 self iss out).mp h
  exact user.Conn.seat_iss.keeps _ _ _ _ self iss out c hc

end fictionet_layer_tcp.Counted
