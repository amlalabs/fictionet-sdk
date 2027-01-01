import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.UserConnStartSending
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.Facts

/-! # A row an OPEN has taken records no end and is not released -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenMtu

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `start_sending` clears the recorded end and keeps the released flag. -/
theorem start_sending_unended {row row' : conn.Conn B E}
    (run : user.Conn.start_sending iR iM eR eM row = ok row') :
    row'.incarnation.ended = none ∧ row'.orphaned = row.orphaned := by
  have flag : row'.orphaned = row.orphaned := by
    cases TcpEffect.start_sending_to_run iR iM eR eM run with
    | @started seated _ _ _ _ _ _ _ _ _ settled idled _ seatIss _ _ _ _ _ _ _ _ _ settleIdle
        startIdle refresh =>
      obtain ⟨_, masked⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM idled
      rw [refresh] at masked
      obtain rfl := Library.ok_inj masked
      have seat : seated.orphaned = row.orphaned := by
        cases (TcpEffect.seat_iss_effect iR iM eR eM _ _ _).mp seatIss <;> rfl
      have settle := (TcpLayerOuter.Out.no_end
        (TcpLayerOuter.alive_Conn_settle_idle_out iR iM eR eM _) rfl settleIdle)
      have start := (TcpLayerOuter.Out.no_end
        (TcpLayerOuter.alive_Conn_start_idle_out iR iM eR eM settled) settle.1 startIdle)
      exact start.2.trans (settle.2.trans seat)
  refine ⟨?_, flag⟩
  cases TcpEffect.start_sending_to_run iR iM eR eM run with
  | @started seated _ _ _ _ _ _ _ _ _ settled idled _ _ _ _ _ _ _ _ _ _ _ settleIdle startIdle
      refresh =>
    have settle := (TcpLayerOuter.Out.no_end
      (TcpLayerOuter.alive_Conn_settle_idle_out iR iM eR eM _) rfl settleIdle)
    have start := (TcpLayerOuter.Out.no_end
      (TcpLayerOuter.alive_Conn_start_idle_out iR iM eR eM settled) settle.1 startIdle)
    exact (TcpLayerOuter.Out.no_end
      (TcpLayerOuter.conn_Conn_refresh_cold_mask_out iR iM eR eM idled) start.1 refresh).1

theorem open_active_mtu_unended {c c' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    {mtu : U32}
    (run : user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok (.Ok (), c')) :
    c'.incarnation.ended = none ∧ c'.orphaned = false := by
  cases TcpEffect.open_active_with_mtu_to_run iR iM eR eM run with
  | opened _ reset _ _ _ _ startSending _ refresh =>
    rw [TcpEffect.reset_settings_eq] at reset
    obtain rfl := Library.ok_inj reset
    have started := start_sending_unended startSending
    have masked := TcpLayerOuter.Out.no_end
      (TcpLayerOuter.conn_Conn_refresh_cold_mask_out iR iM eR eM _) (by exact started.1) refresh
    exact ⟨masked.1, masked.2.trans started.2⟩

theorem open_passive_unended {c c' : conn.Conn B E} {port : U16} {bound : conn.Bound}
    {generation : U64}
    (run : user.Conn.open_passive iR iM eR eM c port bound generation = ok (.Ok (), c')) :
    c'.incarnation.ended = none ∧ c'.orphaned = false := by
  cases (TcpEffect.open_passive_effect iR iM eR eM c port bound generation _).mp run with
  | listening _ reset refresh _ _ again =>
    rw [TcpEffect.reset_settings_eq] at reset
    obtain rfl := Library.ok_inj reset
    obtain ⟨_, masked⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (TcpEffect.passiveInitialState (TcpEffect.settingsReset { c with orphaned := false }))
    rw [refresh] at masked
    obtain rfl := Library.ok_inj masked
    rw [TcpEffect.listen_again_eq] at again
    obtain rfl := Library.ok_inj again
    exact ⟨rfl, rfl⟩

#print axioms open_active_mtu_unended
#print axioms open_passive_unended
end TcpLayerTopHandshakeOpenMtu
