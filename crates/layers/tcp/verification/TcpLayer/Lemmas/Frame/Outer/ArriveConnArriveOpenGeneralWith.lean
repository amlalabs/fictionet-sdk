import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveReset
import TcpLayer.Lemmas.Frame.Outer.ArriveConnRetryPassiveSyn
import TcpLayer.Lemmas.Frame.Outer.ConnConnInvalidAckPaced
import TcpLayer.Lemmas.Frame.Outer.ArriveConnCrossingSynAckArrived
import TcpLayer.Lemmas.Frame.Outer.ArriveConnTimeWaitAgain
import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveOpenSyn
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAckBeforeSynAck
import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveAckWith
import TcpLayer.Lemmas.Frame.Outer.AliveConnHeard
import TcpLayer.Lemmas.Frame.Outer.ArriveConnNoteTimestamp
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveText
import TcpLayer.Lemmas.Frame.Outer.ArriveConnSynAckEcn

/-! # `arrive.Conn.arrive_open_general_with` keeps the row's bound address and listener port

A successful run of `arrive.Conn.arrive_open_general_with` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_arrive_open_general_with_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (bytes : Slice Std.U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : Std.U8)
    (ce : Bool)
    {b : conn.Bound} {l : Option Std.U16} {n : Std.U64} (h : Has b l none n self) :
    Out b l none n (arrive.Conn.arrive_open_general_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes sack sack_len ce) Prod.snd := by
  unfold arrive.Conn.arrive_open_general_with
  outer_run [arrive_Conn_arrive_reset_out, arrive_Conn_retry_passive_syn_out, conn_Conn_invalid_ack_paced_out, arrive_Conn_crossing_syn_ack_arrived_out, arrive_Conn_time_wait_again_out, arrive_Conn_arrive_open_syn_out, arrive_Conn_ack_before_syn_ack_out, arrive_Conn_arrive_ack_with_out, alive_Conn_heard_out, arrive_Conn_note_timestamp_out, conn_Conn_refresh_cold_mask_out, arrive_Conn_syn_ack_ecn_out, arrive_Conn_arrive_text_out]

end TcpLayerOuter
