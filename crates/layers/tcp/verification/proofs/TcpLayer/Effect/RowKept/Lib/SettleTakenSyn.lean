import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Lib.SeatSynIss
import TcpLayer.Effect.Tcp.SettleTakenSyn

/-! # `settle_taken_syn` keeps its row (`RowKept`)

A run of `settle_taken_syn` on the row `self` answers a row `r` with
`RowKept r self`, read through `settle_taken_syn_run`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.settle_taken_syn» {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self r : conn.Conn B E} {before : conn.State} {floor : Option U64} {key : Array U8 32#usize} {micros now : U64} {seat : Seat}
    (h : _root_.fictionet_layer_tcp.settle_taken_syn iR iM eR eM self before floor key micros now = ok r)
    (within : (Seat.clock key micros now).Within seat) :
    RowKept eM seat r self := by
  obtain ⟨kept, handed, seated⟩ := TcpEffect.settle_taken_syn_run h
  have first : RowKept eM seat kept self := by
    unfold TcpEffect.handedOver at handed
    split at handed
    · exact Library.ok_inj handed ▸ .same rfl rfl rfl
    · split at handed
      · exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» handed).trans (.same rfl rfl rfl)
      · exact Library.ok_inj handed ▸ .same rfl rfl rfl
  obtain rfl | ⟨_, unsent, chosen⟩ := seated
  · exact first
  · exact («fictionet_layer_tcp.seat_syn_iss» chosen unsent within).trans first

end TcpRowKept
