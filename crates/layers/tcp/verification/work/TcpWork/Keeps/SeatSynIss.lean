import FictionetLayerTcpCounted.seat_syn_iss
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.UserConnSeatIss
import FictionetLayerTcpCounted.arrive_row_with
import FictionetLayerTcpCounted.arrive_row_with_mtu

/-! # What `seat_syn_iss` keeps of the row

It seats the ISS (`user.Conn.seat_iss`). It grows no table and raises no open
span: `seat_syn_iss.keeps` reads it off the twin's run (`keep_walk`), and
`shrinks_seat_syn_iss` states it of the translated function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem seat_syn_iss.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) {micros : Std.U64}
  (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key micros now).run = ok (out, c)) :
    Shrinks row out := by
  unfold seat_syn_iss at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_seat_syn_iss {row out : conn.Conn B E} {key : Array Std.U8 32#usize} {micros : Std.U64}
    {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.seat_syn_iss i1 i2 i3 i4 row key micros now = ok out) :
    Shrinks row out := by
  obtain ⟨c, hc⟩ := (seat_syn_iss.erase i1 i2 i3 i4 row key micros now out).mp h
  exact seat_syn_iss.keeps _ _ _ _ row key now out c hc

end fictionet_layer_tcp.Counted
