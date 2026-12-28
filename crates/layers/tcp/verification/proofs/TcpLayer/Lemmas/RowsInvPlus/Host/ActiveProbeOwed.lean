import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Scoreboard.LostEdge

/-! OPEN owes no zero-window probe, has seen none and runs no probe clock: `start_sending` sets
the three fields of `retrans` (user.rs), and the idle settle, the idle arm and the cold mask
refresh after it keep `retrans`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj)

namespace TcpLayerTopRowsInvPlusHost

theorem open_active_probe_off {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    (h : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    c'.retrans.probe_owed = .No ∧ c'.retrans.probe_ms = 0#u64 ∧ c'.retrans.probe_seen = false := by
  cases (TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mp h with
  | @opened _ s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1 _ _ refreshColdMask =>
    obtain ⟨m2, hm2, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
    rw [hm2] at refreshColdMask
    obtain rfl := ok_inj refreshColdMask
    cases TcpEffect.start_sending_to_run bR bM eR eM hs1 with
    | started _ _ _ _ _ _ _ _ _ _ settleIdle startIdle refresh =>
      rw [TcpLayerTopHandshakeConnOps.settle_idle_spec] at settleIdle
      obtain rfl := ok_inj settleIdle
      rw [TcpEffect.start_idle_arm] at startIdle
      obtain ⟨_, _, _, _, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
      rw [harm] at startIdle
      obtain rfl := ok_inj startIdle
      obtain ⟨m1, hm1, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
      rw [hm1] at refresh
      obtain rfl := ok_inj refresh
      exact ⟨rfl, rfl, rfl⟩

end TcpLayerTopRowsInvPlusHost

#print axioms TcpLayerTopRowsInvPlusHost.open_active_probe_off
