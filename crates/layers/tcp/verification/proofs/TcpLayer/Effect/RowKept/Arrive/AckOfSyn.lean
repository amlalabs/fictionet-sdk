import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::ack_of_syn` keeps its row (`RowKept`)

A run of `arrive.Conn.ack_of_syn` on the row `self` answers a row `r` with
`RowKept r self`, read through `ack_of_syn_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.ack_of_syn»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg_seq : Std.U32}
    {offered : Std.U64}
    {ack : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.ack_of_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg_seq offered ack = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.ack_of_syn_effect

end TcpRowKept
