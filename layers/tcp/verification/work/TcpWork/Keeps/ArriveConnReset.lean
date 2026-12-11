import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_returns_to_listen
import TcpWork.Keeps.ArriveConnPassiveBackToListen
import TcpWork.Keeps.ArriveConnCloseRow
import TcpWork.Keeps.AssembleRunsClear
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # What `arrive.Conn.reset` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.reset.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.reset coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.reset at h
  explore_keep h

end fictionet_layer_tcp.Counted
