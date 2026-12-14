import TcpLayer.Top.Join.ResolutionHost.SettingWaiter
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Arrive.ListenAgain

/-! # An OPEN keeps the row's resolution marker under the new generation

`Conn::open_active_with_mtu` and `Conn::open_passive` (`layers/tcp/src/user.rs`)
give the row the generation the host names and leave
`incarnation.wait_v6` as it was: an OPEN of a CLOSED row that still holds the
marker of its last connection carries that marker into the new one. A
refused OPEN leaves the row as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem seat_iss_keeps_waiter {row out : conn.Conn B E} {iss : U32}
    (run : user.Conn.seat_iss iR iM eR eM row iss = ok out) : waiter out = waiter row := by
  cases (seat_iss_effect iR iM eR eM row iss out).mp run <;> rfl

theorem start_sending_keeps_waiter {row out : conn.Conn B E}
    (run : user.Conn.start_sending iR iM eR eM row = ok out) : waiter out = waiter row := by
  cases (start_sending_effect iR iM eR eM row out).mp run with
  | @started seated _ _ _ _ _ _ _ _ _ settled idled _ seat _ _ _ _ _ _ _ _ _ settle idle refresh =>
    have started : waiter idled = waiter settled := by
      rw [start_idle_eq] at idle
      obtain rfl := Library.ok_inj idle
      rfl
    have settledKept := settle_idle_keeps_waiter settle
    have seatedKept : waiter seated = waiter row := seat_iss_keeps_waiter seat
    exact (refresh_cold_mask_keeps_waiter refresh).trans
      (started.trans (settledKept.trans seatedKept))

/-- A run of `open_active_with_mtu`: refused, the row as it was; taken, the
row in `generation` with the resolution marker it had. -/
theorem open_active_with_mtu_waiter {row : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32} {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.open_active_with_mtu iR iM eR eM row ends now generation mtu = ok answer) :
    (∀ e, answer.1 = .Err e → answer.2 = row) ∧
      (answer.1 = .Ok () → waiter answer.2 = (generation.val, row.incarnation.wait_v6)) := by
  cases (open_active_with_mtu_effect iR iM eR eM row ends now generation mtu answer).mp run with
  | refused => exact ⟨(fun _ _ => rfl), (fun h => by simp at h)⟩
  | opened _ resetSettings _ _ _ _ startSending _ refresh =>
    rw [reset_settings_eq] at resetSettings
    obtain rfl := Library.ok_inj resetSettings
    refine ⟨(fun _ h => by simp at h), (fun _ => ?_)⟩
    exact (refresh_cold_mask_keeps_waiter refresh).trans (start_sending_keeps_waiter startSending)

/-- A run of `open_passive`: refused, the row as it was; taken, the row in
`generation` with the resolution marker it had. -/
theorem open_passive_waiter {row : conn.Conn B E} {port : U16} {bound : conn.Bound} {generation : U64}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.open_passive iR iM eR eM row port bound generation = ok answer) :
    (∀ e, answer.1 = .Err e → answer.2 = row) ∧
      (answer.1 = .Ok () → waiter answer.2 = (generation.val, row.incarnation.wait_v6)) := by
  cases (open_passive_effect iR iM eR eM row port bound generation answer).mp run with
  | refused => exact ⟨(fun _ _ => rfl), (fun h => by simp at h)⟩
  | listening _ resetSettings refresh listen =>
    rw [reset_settings_eq] at resetSettings
    obtain rfl := Library.ok_inj resetSettings
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    refine ⟨(fun _ h => by simp at h), (fun _ => ?_)⟩
    have kept := refresh_cold_mask_keeps_waiter refresh
    exact congrArg (fun w : Nat × U64 => (generation.val, w.2)) kept

end TcpEffect
