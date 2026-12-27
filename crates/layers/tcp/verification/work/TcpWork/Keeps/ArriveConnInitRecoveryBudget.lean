import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_init_recovery_budget

/-! # What `arrive.Conn.init_recovery_budget` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.init_recovery_budget.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (flight : Std.U64) (una : Std.U64)
  (next : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.init_recovery_budget coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self flight una next).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.init_recovery_budget at h
  explore_keep h

end fictionet_layer_tcp.Counted
