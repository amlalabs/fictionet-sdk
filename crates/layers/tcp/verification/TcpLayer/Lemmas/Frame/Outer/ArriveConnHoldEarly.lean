import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnRecordSackRecent
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.ArriveConnWriteUncovered

/-! # `arrive.Conn.hold_early` keeps the row's bound address and listener port

A successful run of `arrive.Conn.hold_early` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_hold_early_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    («at» : Std.Usize)
    (text : Std.Usize)
    (bytes : Slice Std.U8)
    (position : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.hold_early coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» text bytes position) id := by
  unfold arrive.Conn.hold_early
  outer_run [arrive_Conn_record_sack_recent_out, conn_Conn_refresh_cold_mask_out, arrive_Conn_write_uncovered_out]

end TcpLayerOuter
