import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Icmp.PathMtu

/-! # `icmp::Conn::path_mtu` keeps its row (`RowKept`)

A run of `icmp.Conn.path_mtu` on the row `self` answers a row `r` with
`RowKept r self`, read through `path_mtu_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.icmp.Conn.path_mtu»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {mtu : Std.U32}
    {quoted_total_len : Std.U16}
    {quoted_ihl_bytes : Std.U16}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.icmp.Conn.path_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mtu quoted_total_len quoted_ihl_bytes = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.path_mtu_effect

end TcpRowKept
