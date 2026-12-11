import FictionetLayerTcp.Groups.user_Conn_consume_window_update
import Library

/-! # `Conn::consume_window_update`, the one place proofs read it

`consume_window_update self offered` works out the window the row would
offer now (`window_offered`, scaled down and back up by the receive shift,
capped at 65,535 before the shift). If that is larger than `offered`, the
window the peer last saw, an ACK is owed (`ack_owed`, `owes`); else the row is
unchanged.

`consume_window_update_effect` states a run as `ConsumeWindowUpdateRun`. It
is the only proof that unfolds `user.Conn.consume_window_update`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with a window update owed. -/
def windowUpdateOwed (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with ack_owed := true }, owes := true }

/-- What a run of `user.Conn.consume_window_update` answers. -/
inductive ConsumeWindowUpdateRun (self : conn.Conn B E) (offered : U64) : conn.Conn B E → Prop
  /-- The window now offered is larger: an ACK is owed. -/
  | owed {next shifted capped scaled : U64}
      (window : conn.Conn.window_offered iR iM eR eM self = ok next)
      (down : next >>> self.incarnation.agreed.receive_shift = ok shifted)
      (cap : seq.min64 shifted 65535#u64 = ok capped)
      (up : capped <<< self.incarnation.agreed.receive_shift = ok scaled)
      (grew : scaled > offered) :
      ConsumeWindowUpdateRun self offered (windowUpdateOwed self)
  /-- The window now offered is not larger: the row is unchanged. -/
  | quiet {next shifted capped scaled : U64}
      (window : conn.Conn.window_offered iR iM eR eM self = ok next)
      (down : next >>> self.incarnation.agreed.receive_shift = ok shifted)
      (cap : seq.min64 shifted 65535#u64 = ok capped)
      (up : capped <<< self.incarnation.agreed.receive_shift = ok scaled)
      (notGrew : ¬ scaled > offered) :
      ConsumeWindowUpdateRun self offered self

theorem consume_window_update_effect (self : conn.Conn B E) (offered : U64)
    (out : conn.Conn B E) :
    user.Conn.consume_window_update iR iM eR eM self offered = ok out ↔
      ConsumeWindowUpdateRun iR iM eR eM self offered out := by
  unfold user.Conn.consume_window_update
  constructor
  · intro h
    obtain ⟨next, window, h⟩ := Library.bind_ok_inv h
    obtain ⟨shifted, down, h⟩ := Library.bind_ok_inv h
    obtain ⟨capped, cap, h⟩ := Library.bind_ok_inv h
    obtain ⟨scaled, up, h⟩ := Library.bind_ok_inv h
    by_cases grew : scaled > offered
    · rw [ite_eq_left grew] at h
      cases Library.ok_inj h
      exact .owed window down cap up grew
    · rw [ite_eq_right grew] at h
      cases Library.ok_inj h
      exact .quiet window down cap up grew
  · intro run
    cases run with
    | owed window down cap up grew =>
      simp only [window, down, cap, up, bind_ok, ite_eq_left grew, windowUpdateOwed]
    | quiet window down cap up notGrew =>
      simp only [window, down, cap, up, bind_ok, ite_eq_right notGrew]

end TcpEffect
