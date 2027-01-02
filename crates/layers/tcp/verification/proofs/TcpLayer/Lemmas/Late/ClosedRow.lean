import Library
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Icmp.HardIcmpClose

/-! # The state and the timers of a row that ends

`close_row` leaves the row CLOSED, as do the user timeout and unanswered keep-alives, and `passive_back_to_listen`
leaves it in LISTEN. Its timers are stopped. The summary bits hold no state. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {now : U64}

theorem closed_row (run : arrive.Conn.close_row iR iM eR eM row = ok out) : out.incarnation.state = .Closed := by
  rw [TcpEffect.close_row_eq] at run
  exact Library.ok_inj run ▸ rfl

theorem closed_timers (run : arrive.Conn.close_row iR iM eR eM row = ok out) : out.incarnation.timers = conn.Timers.NONE := by
  rw [TcpEffect.close_row_eq] at run
  exact Library.ok_inj run ▸ rfl

/-- The user timeout and the last unanswered keep-alive close the row. -/
theorem closed_idle (run : alive.Conn.idle_due iR iM eR eM row now = ok (true, out)) :
    ∃ last, arrive.Conn.close_row iR iM eR eM last = ok out := by
  cases (TcpEffect.idle_due_effect iR iM eR eM _ now _).mp run with
  | rearm _ _ _ _ arm | answered _ _ _ _ arm =>
    cases arm with
    | keepAliveClosed _ keep =>
      cases (TcpEffect.keep_alive_due_effect iR iM eR eM _ now _).mp keep with
      | abort _ _ _ delete =>
        obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.delete_timed_out_effect iR iM eR eM _ _ _).mp delete
        exact ⟨_, close⟩
  | close _ _ _ _ _ _ _ _ close => exact ⟨_, close⟩

theorem listening_row (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) :
    out.incarnation.state = .Listen := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row out).mp run with
  | mk listen =>
    rw [TcpEffect.listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> rfl

theorem listening_timers (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) :
    out.incarnation.timers = conn.Timers.NONE := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row out).mp run with
  | mk listen =>
    rw [TcpEffect.listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> rfl

theorem refreshed_state (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) :
    out.incarnation.state = row.incarnation.state := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  exact congrArg (·.incarnation.state) (Library.ok_inj (run.symm.trans shaped))

/-- A hard ICMP error closes the row, or a listener's goes back to LISTEN. -/
theorem hard_closed (run : icmp.Conn.hard_icmp_close iR iM eR eM row = ok out) :
    out.incarnation.state = .Closed ∨ out.incarnation.state = .Listen := by
  cases TcpLayerHardIcmpClose.hard_icmp_close_to_run iR iM eR eM run with
  | listen _ back refresh =>
    exact .inr (by rw [refreshed_state refresh, listening_row back])
  | close _ closed _ _ refresh =>
    have state := closed_row closed
    exact .inl (by rw [refreshed_state refresh]; exact state)

end TcpLayerLate
