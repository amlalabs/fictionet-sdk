import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_enter_sack_recovery
import TcpWork.Keeps.ArriveConnCountSackAck
import TcpWork.Keeps.ArriveConnCapSuccessiveLoss
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Keeps.ArriveConnInitRecoveryBudget
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # What `arrive.Conn.enter_sack_recovery` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.enter_sack_recovery.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ece_block : Bool)
  (advancing_ack : Bool) (new_sack : Bool)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.enter_sack_recovery coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block advancing_ack new_sack).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.enter_sack_recovery at h
  explore_keep h

end fictionet_layer_tcp.Counted
