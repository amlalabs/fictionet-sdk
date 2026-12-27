import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_retry_passive_syn
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.ArriveConnEcnOff
import TcpWork.Keeps.ConnConnInvalidAckPaced
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # What `arrive.Conn.retry_passive_syn` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.retry_passive_syn.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (lifted_seq : Std.U64) (paws : Bool) (unsent : Bool)
    (out : (Option arrive.Reply) × (conn.Conn B E)) (c : Nat)
    (h : (arrive.Conn.retry_passive_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg lifted_seq paws unsent).run = ok (out, c)) :
    Grows self out.2 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.retry_passive_syn at h
  explore_keep h

end fictionet_layer_tcp.Counted
