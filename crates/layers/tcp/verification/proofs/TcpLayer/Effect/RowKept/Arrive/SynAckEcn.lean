import TcpLayer.Effect.RowKept.Arrive.EcnOff
import TcpLayer.Effect.Arrive.SynAckEcn

/-! # `arrive::Conn::syn_ack_ecn` keeps its row (`RowKept`)

A run of `arrive.Conn.syn_ack_ecn` on the row `self` answers a row `r` with
`RowKept r self`, read through `syn_ack_ecn_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.syn_ack_ecn»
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
    (h : _root_.fictionet_layer_tcp.arrive.Conn.syn_ack_ecn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.syn_ack_ecn_effect

end TcpRowKept
