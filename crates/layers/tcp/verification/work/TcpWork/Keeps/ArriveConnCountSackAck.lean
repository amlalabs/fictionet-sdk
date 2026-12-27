import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_count_sack_ack
import TcpWork.Keeps.ConnConnEndLimitedCredit
import TcpWork.Keeps.ArriveConnAllowLimitedTransmit
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # What `arrive.Conn.count_sack_ack` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.count_sack_ack.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ece_block : Bool) (new_sack : Bool)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.count_sack_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block new_sack).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.count_sack_ack at h
  explore_keep h

end fictionet_layer_tcp.Counted
