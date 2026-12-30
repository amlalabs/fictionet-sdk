import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.User.ResetSettings
import TcpLayer.Effect.RowKept.User.StartSending

/-! # `user::Conn::open_active_with_mtu` keeps its row (`RowKept`)

A run of `user.Conn.open_active_with_mtu` on the row `self` answers a row `r` with
`RowKept r self`, read through `open_active_with_mtu_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.open_active_with_mtu»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {ends : conn.Ends}
    {now : Std.U64}
    {generation : Std.U64}
    {mtu : Std.U32}
    {x0 : core.result.Result Unit user.CallError}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.open_active_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ends now generation mtu = ok (x0, r))
    (opens : seat.opens) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  refine ⟨by kept_read _root_.TcpEffect.open_active_with_mtu_effect, ?_, ?_, ?_, ?_⟩
  rotate_left
  · cases (_root_.TcpEffect.open_active_with_mtu_effect _ _ _ _ _ _ _ _ _ _).mp h with
    | refused _ => exact id
    | _ => have := reset_settings_plain (by assumption); kept_facts; kept_close
  · cases (_root_.TcpEffect.open_active_with_mtu_effect _ _ _ _ _ _ _ _ _ _).mp h with
    | refused _ => rfl
    | _ => have := congrArg (_root_.TcpEffect.runsPlaces coreconvertAsMutESliceRunInst ·.rows) (reset_settings_sacked (by assumption)); kept_facts; kept_close
  · cases (_root_.TcpEffect.open_active_with_mtu_effect _ _ _ _ _ _ _ _ _ _).mp h with
    | refused _ => exact .same rfl
    | opened _ _ _ _ _ _ starts _ refresh =>
      exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh).number.written.trans
        (.due (_root_.TcpEffect.start_sending_fresh starts).2.2.1
          (.inr fun passive => nomatch passive.symm.trans (_root_.TcpEffect.start_sending_fresh starts).2.1) fun _ _ => opens)
  cases (_root_.TcpEffect.open_active_with_mtu_effect _ _ _ _ _ _ _ _ _ _).mp h with
  | refused _ => exact .same rfl rfl
  | opened _ _ _ _ _ _ starts _ refresh =>
    exact fun marked =>
      (start_sending_unmarked starts ((«fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := seat) refresh).mark marked).1).elim

end TcpRowKept
