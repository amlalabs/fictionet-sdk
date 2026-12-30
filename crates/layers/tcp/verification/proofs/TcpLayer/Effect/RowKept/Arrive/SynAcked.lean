import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.SynAcked
import TcpLayer.Effect.RowKept.Alive.ArmIdle
import TcpLayer.Effect.RowKept.Arrive.SampleFromAck
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Conn.SetRetransmit

/-! # `arrive::Conn::syn_acked` keeps its row (`RowKept`)

A run of `arrive.Conn.syn_acked` on the row `self` answers a row `r` with
`RowKept r self`, read through `syn_acked_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.syn_acked»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.syn_acked coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg = ok r) (past : ¬ Opening self) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  have kept : RowKept coreconvertAsMutESliceRunInst { seat with acks := True } r self := by
    kept_read _root_.TcpEffect.syn_acked_effect
  exact kept.of_acks fun opens => (past opens).elim

end TcpRowKept
