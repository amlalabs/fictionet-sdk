import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_cap_successive_loss

/-! # What `arrive.Conn.cap_successive_loss` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.cap_successive_loss.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (una : Std.U64) (prev_cwnd : Std.U64)
  (prev_ssthresh : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.cap_successive_loss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una prev_cwnd prev_ssthresh).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.cap_successive_loss at h
  explore_keep h

end fictionet_layer_tcp.Counted
