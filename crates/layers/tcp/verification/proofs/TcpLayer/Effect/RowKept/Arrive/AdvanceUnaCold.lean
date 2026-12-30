import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.AdvanceUnaCold
import TcpLayer.Effect.RowKept.Arrive.AdvanceUnaCubic
import TcpLayer.Effect.RowKept.Arrive.EpRoundAck
import TcpLayer.Effect.RowKept.Arrive.FinishFastRecovery
import TcpLayer.Effect.RowKept.Arrive.RecoveryAcked
import TcpLayer.Effect.RowKept.Arrive.SampleFromAck
import TcpLayer.Effect.RowKept.Conn.ClearLimitedTransmit
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::advance_una_cold` keeps its row (`RowKept`)

A run of `arrive.Conn.advance_una_cold` on the row `self` answers a row `r` with
`RowKept r self`, read through `advance_una_cold_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.advance_una_cold»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {una : Std.U64}
    {ack : Std.U64}
    {acked : Std.U64}
    {stamps : Option (Std.U32 × Std.U32)}
    {ece_block : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.advance_una_cold coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una ack acked stamps ece_block = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.advance_una_cold_effect

end TcpRowKept
