import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `arrive.Conn.agree` keeps the row's bound address and listener port

A successful run of `arrive.Conn.agree` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_agree_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (mss : Option Std.U16) (window_scale : Option Std.U8) (stamps : Option (Std.U32 × Std.U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : Std.U8)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.agree coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale stamps sack_permitted offered_shift) id := by
  unfold arrive.Conn.agree
  outer_run [conn_Conn_refresh_cold_mask_out]

end TcpLayerOuter
