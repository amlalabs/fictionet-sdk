import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnEpRoundCheck
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.OutputConnSkipSacked

/-! # `arrive.Conn.ingest_sack_blocks` keeps the row's bound address and listener port

A successful run of `arrive.Conn.ingest_sack_blocks` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_ingest_sack_blocks_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : Std.U8)
    (inspect_new : Bool)
    (new_una : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.ingest_sack_blocks coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self sack sack_len inspect_new new_una) Prod.snd := by
  unfold arrive.Conn.ingest_sack_blocks
  outer_run [arrive_Conn_ep_round_check_out, output_Conn_skip_sacked_out, conn_Conn_refresh_cold_mask_out]

end TcpLayerOuter
