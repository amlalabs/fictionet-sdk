import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_record_sack_recent_loop

/-! # What `arrive.Conn.record_sack_recent` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.record_sack_recent.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (start : Std.U64) («end» : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.record_sack_recent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self start «end»).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.record_sack_recent at h
  explore_keep h

end fictionet_layer_tcp.Counted
