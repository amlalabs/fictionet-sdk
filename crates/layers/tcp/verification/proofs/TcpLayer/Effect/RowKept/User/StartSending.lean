import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.RowKept.Alive.SettleIdle
import TcpLayer.Effect.RowKept.Alive.StartIdle
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Ring.Reset
import TcpLayer.Effect.RowKept.User.SeatIss

/-! # `user::Conn::start_sending` keeps its row (`RowKept`)

A run of `user.Conn.start_sending` on the row `self` answers a row `r` with
`RowKept r self`, read through `start_sending_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.start_sending»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.start_sending coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat.opening r self := by
  kept_read _root_.TcpEffect.start_sending_effect

/-- A row that starts to send is not put off. -/
theorem start_sending_unmarked {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self r : conn.Conn B E} (h : user.Conn.start_sending iR iM eR eM self = ok r) : ¬ Marked r := by
  cases (_root_.TcpEffect.start_sending_effect _ _ _ _ self r).mp h with
  | started _ _ _ _ _ _ _ _ _ _ settle idle refresh =>
    intro marked
    have marked := ((«fictionet_layer_tcp.alive.Conn.settle_idle» (seat := default) settle).mark
      ((«fictionet_layer_tcp.alive.Conn.start_idle» (seat := default) idle).mark
        ((«fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := default) refresh).mark marked).1).1).1
    rw [marked_iff] at marked
    simp [_root_.TcpEffect.initializedSendRow, conn.COLD_DEFERRED] at marked

end TcpRowKept
