import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.Arrive.ArriveText

/-! # `arrive::Conn::hold_fin` keeps its row (`RowKept`)

Read from its outcomes (`TcpLayerTier1.hold_fin_cases`): each keeps the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.hold_fin» {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E} {at_ : U64} {r : conn.Conn B E}
    (h : arrive.Conn.hold_fin iR iM eR eM self at_ = ok r) :
    RowKept eM seat r self := by
  rcases TcpLayerTier1.hold_fin_cases iR iM eR eM self r at_ h with
    rfl | ⟨_, _, rfl, -⟩ | ⟨_, _, h, -, -⟩ <;> (kept_facts; kept_close)

end TcpRowKept
