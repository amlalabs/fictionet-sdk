import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Conn.SetHopLimit
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `conn::Conn::set_hop_limit` keeps its row (`RowKept`)

A run of `conn.Conn.set_hop_limit` on the row `self` answers a row `r` with
`RowKept r self`, read through `conn.Conn.set_hop_limit_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.conn.Conn.set_hop_limit»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {hop_limit : Option Std.U8}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_hop_limit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self hop_limit = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  cases (_root_.fictionet_layer_tcp.conn.Conn.set_hop_limit_effect _ _ _ _ _ _ _ _).mp h with
  | zero => exact .same rfl rfl rfl
  | accepted valid refresh =>
    exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh).trans
      ⟨rfl, .same rfl rfl, fun plain => { plain with lives := valid }, rfl, .same rfl⟩

end TcpRowKept
