import TcpLayer.Top.Join.ResolutionHost.SettingWaiter
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.Arrive.ListenAgain

/-! # A taken OPEN clears the previous connection's resolution token -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A run of `open_active_with_mtu`: refused, the row as it was; taken, the
row in `generation` with a zero resolution token, not released, between the sockets `ends`, with the reset it owed. -/
theorem open_active_with_mtu_named {row : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32} {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.open_active_with_mtu iR iM eR eM row ends now generation mtu = ok answer) :
    (∀ e, answer.1 = .Err e → answer.2 = row) ∧
      (∀ u, answer.1 = .Ok u → named answer.2 = ((generation.val, 0#u128, false), ends, row.reset)) := by
  cases (open_active_with_mtu_effect iR iM eR eM row ends now generation mtu answer).mp run with
  | refused => exact ⟨(fun _ _ => rfl), (fun _ h => by simp at h)⟩
  | opened _ resetSettings _ _ _ _ startSending _ refresh =>
    rw [reset_settings_eq] at resetSettings
    obtain rfl := Library.ok_inj resetSettings
    refine ⟨(fun _ h => by simp at h), (fun _ _ => ?_)⟩
    exact (refresh_cold_mask_named refresh).trans (start_sending_named startSending)

/-- An active OPEN leaves no row in LISTEN with something to send. -/
theorem open_active_with_mtu_listening {row next : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32} {done : Unit}
    (run : user.Conn.open_active_with_mtu iR iM eR eM row ends now generation mtu = ok (.Ok done, next)) :
    ListenEmpty next := by
  cases (open_active_with_mtu_effect iR iM eR eM row ends now generation mtu _).mp run with
  | opened _ _ _ _ _ _ _ _ refresh => exact (refresh_cold_mask_waiter refresh).listening nofun

/-- An active OPEN clears the receive ring. -/
theorem open_active_with_mtu_front {row next : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32} {done : Unit}
    (run : user.Conn.open_active_with_mtu iR iM eR eM row ends now generation mtu = ok (.Ok done, next)) :
    next.recv_buffer.start = 0#usize := by
  cases (open_active_with_mtu_effect iR iM eR eM row ends now generation mtu _).mp run with
  | opened _ _ _ _ _ _ startSending _ refresh =>
    exact UScalar.eq_of_val_eq (Nat.le_zero.mp
      ((refresh_cold_mask_waiter refresh).front.trans (congrArg UScalar.val (start_sending_fresh startSending).1).le))

/-- A passive OPEN leaves nothing to send, the receive ring clear, and the row in LISTEN. -/
theorem open_passive_listening {row next : conn.Conn B E} {port : U16} {bound : conn.Bound} {generation : U64}
    (run : user.Conn.open_passive iR iM eR eM row port bound generation = ok (.Ok (), next)) :
    ListenEmpty next ∧ next.recv_buffer.start = 0#usize ∧ next.incarnation.state = .Listen := by
  cases (open_passive_effect iR iM eR eM row port bound generation _).mp run with
  | listening _ _ _ _ _ listen =>
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    exact ⟨fun _ => rfl, rfl, rfl⟩

/-- A run of `open_passive`: refused, the row as it was; taken, the row in
`generation` with a zero resolution token, not released, with the reset it owed. -/
theorem open_passive_waiter {row : conn.Conn B E} {port : U16} {bound : conn.Bound} {generation : U64}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.open_passive iR iM eR eM row port bound generation = ok answer) :
    (∀ e, answer.1 = .Err e → answer.2 = row) ∧
      (answer.1 = .Ok () → waiter answer.2 = (generation.val, 0#u128, false) ∧ answer.2.reset = row.reset) := by
  cases (open_passive_effect iR iM eR eM row port bound generation answer).mp run with
  | refused => exact ⟨(fun _ _ => rfl), (fun h => by simp at h)⟩
  | listening _ resetSettings refresh _ _ listen =>
    rw [reset_settings_eq] at resetSettings
    obtain rfl := Library.ok_inj resetSettings
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    refine ⟨(fun _ h => by simp at h), (fun _ => ?_)⟩
    have kept := refresh_cold_mask_named refresh
    exact ⟨congrArg (fun w => (generation.val, 0#u128, w.1.2.2)) kept, congrArg (·.2.2) kept⟩

end TcpEffect
