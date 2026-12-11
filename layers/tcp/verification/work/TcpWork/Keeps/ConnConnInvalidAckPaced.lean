import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.conn_INVALID_RATELIMIT_MS

/-! # What `conn.Conn.invalid_ack_paced` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem conn.Conn.invalid_ack_paced.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (length : Std.U64)
    (out : Bool × (conn.Conn B E)) (c : Nat)
    (h : (conn.Conn.invalid_ack_paced coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self length).run = ok (out, c)) :
    Grows self out.2 0 0 0 := by
  have hbase : Base self := trivial
  unfold conn.Conn.invalid_ack_paced at h
  explore_keep h

end fictionet_layer_tcp.Counted
