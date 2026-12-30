import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.RowKept.Alive.DeleteTimedOut

/-! # `end_half_open` keeps its row (`RowKept`) -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.alive.Conn.end_half_open» {B E : Type} {seat : Seat} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {row left : conn.Conn B E} {now : U64} {ended : Bool}
    (h : alive.Conn.end_half_open iR iM eR eM row now = ok (ended, left)) : RowKept eM seat left row := by
  kept_read _root_.TcpEffect.end_half_open_eq

end TcpRowKept
