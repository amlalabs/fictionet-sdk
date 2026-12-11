import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.congestion_MIN_RTT_THRESH

/-! # What `arrive.Conn.observe_rtt` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.observe_rtt.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
  (observation : fictionet_core.rtt.TcpSample)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.observe_rtt coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self observation).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.observe_rtt at h
  explore_keep h

end fictionet_layer_tcp.Counted
