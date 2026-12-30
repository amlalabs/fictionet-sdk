import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.CapSuccessiveLoss

/-! # `arrive::Conn::cap_successive_loss` keeps its row (`RowKept`)

A run of `arrive.Conn.cap_successive_loss` on the row `self` answers a row `r` with
`RowKept r self`, read through `cap_successive_loss_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.cap_successive_loss»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {una : Std.U64}
    {prev_cwnd : Std.U64}
    {prev_ssthresh : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.cap_successive_loss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una prev_cwnd prev_ssthresh = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.cap_successive_loss_effect

end TcpRowKept
