import TcpLayer.Effect.RowKept.Ring.Reset
import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.RowKept.Arrive.ListenAgain
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.User.ResetSettings

/-! # `user::Conn::open_passive` keeps its row (`RowKept`)

A run of `user.Conn.open_passive` on the row `self` answers a row `r` with
`RowKept r self`, read through `open_passive_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.open_passive»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {port : Std.U16}
    {bound : conn.Bound}
    {generation : Std.U64}
    {x0 : core.result.Result Unit user.CallError}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.open_passive coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self port bound generation = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  refine ⟨by kept_read _root_.TcpEffect.open_passive_effect, ?_, ?_, ?_, ?_⟩
  rotate_left
  · cases (_root_.TcpEffect.open_passive_effect _ _ _ _ _ _ _ _ _).mp h with
    | refused _ => exact id
    | _ => have := reset_settings_plain (by assumption); kept_facts; kept_close
  · cases (_root_.TcpEffect.open_passive_effect _ _ _ _ _ _ _ _ _).mp h with
    | refused _ => rfl
    | _ => have := congrArg (_root_.TcpEffect.runsPlaces coreconvertAsMutESliceRunInst ·.rows) (reset_settings_sacked (by assumption)); kept_facts; kept_close
  · cases (_root_.TcpEffect.open_passive_effect _ _ _ _ _ _ _ _ _).mp h with
    | refused _ => exact .same rfl
    | listening _ _ _ _ _ again =>
      rw [_root_.TcpEffect.listen_again_eq] at again
      obtain rfl := Library.ok_inj again
      exact .peerless rfl (by rintro (h | h) <;> cases h) (nomatch ·.2) fun _ => rfl
  cases (_root_.TcpEffect.open_passive_effect _ _ _ _ _ _ _ _ _).mp h with
  | refused _ => exact .same rfl rfl
  | listening _ _ _ _ _ again =>
    intro marked
    rw [_root_.TcpEffect.listen_again_eq] at again
    obtain rfl := Library.ok_inj again
    rw [marked_iff] at marked
    simp [conn.COLD_DEFERRED] at marked

end TcpRowKept
