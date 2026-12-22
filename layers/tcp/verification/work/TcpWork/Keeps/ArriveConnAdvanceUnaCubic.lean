import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.congestion_icbrt_loop
import FictionetLayerTcpCounted.arrive_Conn_advance_una_cubic

/-! # What `arrive.Conn.advance_una_cubic` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.advance_una_cubic.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ack : Std.U64) (acked : Std.U64)
  (next : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.advance_una_cubic coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack acked next).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.advance_una_cubic at h
  explore_keep h

end fictionet_layer_tcp.Counted
