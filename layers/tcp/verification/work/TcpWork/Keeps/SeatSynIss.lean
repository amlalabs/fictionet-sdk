import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.seat_syn_iss
import TcpWork.Keeps.UserConnSeatIss

/-! # What `seat_syn_iss` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem seat_syn_iss.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize)
  (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key now).run = ok (out, c)) :
    Grows row out 0 0 0 := by
  have hbase : Base row := trivial
  unfold seat_syn_iss at h
  explore_keep h

end fictionet_layer_tcp.Counted
