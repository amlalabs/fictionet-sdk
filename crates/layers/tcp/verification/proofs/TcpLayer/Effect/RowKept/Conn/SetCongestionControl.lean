import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Conn.SetCongestionControl
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `conn::Conn::set_congestion_control` keeps its row (`RowKept`)

A run of `conn.Conn.set_congestion_control` on the row `self` answers a row `r` with
`RowKept r self`, read through `conn.Conn.set_congestion_control_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.conn.Conn.set_congestion_control»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {algorithm : congestion.Algorithm}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_congestion_control coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self algorithm = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.fictionet_layer_tcp.conn.Conn.set_congestion_control_effect

end TcpRowKept
