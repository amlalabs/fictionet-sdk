import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.congestion_LARGEST_WINDOW
import TcpWork.Keeps.ConnConnRefreshColdMask
import FictionetLayerTcpCounted.arrive_Conn_agree

/-! # What `arrive.Conn.agree` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.agree.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (mss : Option Std.U16)
  (window_scale : Option Std.U8) (stamps : Option (Std.U32 × Std.U32))
  (sack_permitted : fictionet_proto_tcp.segment.Permitted)
  (offered_shift : Std.U8)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.agree coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale stamps sack_permitted offered_shift).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.agree at h
  explore_keep h

end fictionet_layer_tcp.Counted
