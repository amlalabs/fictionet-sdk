import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_ack_of_syn
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # What `arrive.Conn.ack_of_syn` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.ack_of_syn.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg_seq : Std.U32) (offered : Std.U64)
  (ack : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.ack_of_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg_seq offered ack).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.ack_of_syn at h
  explore_keep h

end fictionet_layer_tcp.Counted
