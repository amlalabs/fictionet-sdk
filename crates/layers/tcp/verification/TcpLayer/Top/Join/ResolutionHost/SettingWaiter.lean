import TcpLayer.Top.Join.ResolutionHost.ConnWaiter
import TcpLayer.Effect.Conn.ApplySetting
import TcpLayer.Effect.Conn.SetR2
import TcpLayer.Effect.Conn.SetTos
import TcpLayer.Effect.Conn.Unblocked
import TcpLayer.Effect.Conn.SetChallengeAckLimit
import TcpLayer.Effect.Conn.SetChallengeAckInterval
import TcpLayer.Effect.Conn.SetCongestionControl
import TcpLayer.Effect.Conn.SetEcn
import TcpLayer.Effect.Conn.SetHopLimit
import TcpLayer.Effect.Conn.SetReports
import TcpLayer.Effect.Conn.SetTimestamps
import TcpLayer.Effect.Alive.SetKeepAlive
import TcpLayer.Effect.Alive.SetKeepAliveIntvl
import TcpLayer.Effect.Alive.SetKeepAliveProbes
import TcpLayer.Effect.Alive.SetUserTimeout
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartKeeping
import TcpLayer.Effect.User.SetNagle
import TcpLayer.Effect.User.ReleaseNagle

/-! # A SET keeps the row's waiter

Every `TcpSetting` writes settings, timers or the offers it names, never the
generation or the IPv6 resolution marker. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem arm_idle_keeps_waiter {row out : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : Keeps out row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  keeps_row

theorem settle_idle_keeps_waiter {row out : conn.Conn B E}
    (run : alive.Conn.settle_idle iR iM eR eM row = ok out) : Keeps out row := by
  rw [TcpLayerSettleIdle.settle_idle_eq] at run
  obtain rfl := Library.ok_inj run
  keeps_row

theorem start_keeping_keeps_waiter {row out : conn.Conn B E}
    (run : alive.Conn.start_keeping iR iM eR eM row = ok out) : Keeps out row := by
  rw [start_keeping_eq] at run
  obtain rfl := Library.ok_inj run
  unfold startKeepingRow
  dsimp only
  repeat' split
  all_goals keeps_row

theorem apply_setting_keeps_waiter {row out : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : conn.Conn.apply_setting iR iM eR eM row setting = ok out) : Keeps out row := by
  have shaped := (conn.Conn.apply_setting_effect iR iM eR eM row setting out).mp run
  cases shaped
  case nagle =>
    rename_i on setting
    rw [set_nagle_eq] at setting
    cases on
    · simp only [Bool.false_eq_true, ↓reduceIte, release_nagle_eq] at setting
      obtain rfl := Library.ok_inj setting
      unfold nagleReleased
      dsimp only
      repeat' split
      all_goals keeps_row
    · simp only [↓reduceIte] at setting
      obtain rfl := Library.ok_inj setting
      keeps_row
  case r2 =>
    rename_i setting
    rw [conn.Conn.set_r2_eq] at setting
    obtain rfl := Library.ok_inj setting
    keeps_row
  case userTimeout =>
    rename_i setting
    cases (set_user_timeout_effect iR iM eR eM _ _ _).mp setting with
    | @done started _ _ clamped start _ settle arm =>
      have before : Keeps (setUserTimeoutBeforeSettle started clamped) started := by
        unfold setUserTimeoutBeforeSettle
        dsimp only
        repeat' split
        all_goals keeps_row
      exact (arm_idle_keeps_waiter arm).trans ((settle_idle_keeps_waiter settle).trans
        (before.trans (start_keeping_keeps_waiter start)))
  case keepAlive =>
    rename_i ms setting
    cases (set_keep_alive_effect iR iM eR eM _ _ _).mp setting with
    | @done started _ _ clamped start _ settle arm =>
      have before : Keeps (setKeepAliveBeforeSettle started ms clamped) started := by
        unfold setKeepAliveBeforeSettle
        dsimp only
        repeat' split
        all_goals keeps_row
      exact (arm_idle_keeps_waiter arm).trans ((settle_idle_keeps_waiter settle).trans
        (before.trans (start_keeping_keeps_waiter start)))
  case keepAliveIntvl =>
    rename_i setting
    rw [set_keep_alive_intvl_eq] at setting
    obtain rfl := Library.ok_inj setting
    split <;> keeps_row
  case keepAliveProbes =>
    rename_i setting
    rw [set_keep_alive_probes_eq] at setting
    obtain rfl := Library.ok_inj setting
    keeps_row
  case finTimeout =>
    rename_i setting
    rw [set_fin_timeout_eq] at setting
    obtain rfl := Library.ok_inj setting
    keeps_row
  case reports =>
    rename_i setting
    cases (conn.Conn.set_reports_effect iR iM eR eM _ _ _).mp setting <;> keeps_row
  case tos =>
    rename_i setting
    rw [conn.Conn.set_tos_eq] at setting
    obtain ⟨row1, refresh, cleared⟩ := Library.bind_ok_inv setting
    obtain rfl := Library.ok_inj cleared
    refine HolderKept.trans ?_ ((refresh_cold_mask_keeps_waiter refresh).trans (.refl _))
    obtain ⟨_, _, frame⟩ := clearDeferredRow_frame row1
    rw [frame]
    keeps_row
  case timestamps =>
    rename_i setting
    cases (conn.Conn.set_timestamps_effect iR iM eR eM _ _ _).mp setting <;> keeps_row
  case ecn =>
    rename_i setting
    cases (conn.Conn.set_ecn_effect iR iM eR eM _ _ _).mp setting with
    | current _ refresh => exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
    | future => keeps_row
  case cubic =>
    rename_i setting
    cases (conn.Conn.set_congestion_control_effect iR iM eR eM _ _ _).mp setting with
    | kept _ refresh => exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
    | changed _ refresh => exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
  case challengeLimit =>
    rename_i setting
    rw [conn.Conn.set_challenge_ack_limit_eq] at setting
    split at setting <;> (obtain rfl := Library.ok_inj setting; keeps_row)
  case challengeInterval =>
    rename_i setting
    rw [conn.Conn.set_challenge_ack_interval_eq] at setting
    split at setting <;> (obtain rfl := Library.ok_inj setting; keeps_row)
  case r1 => keeps_row
  case hopDefault =>
    rename_i setting
    cases (conn.Conn.set_hop_limit_effect iR iM eR eM _ _ _ _).mp setting with
    | accepted _ refresh => exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
  case hopSet =>
    rename_i setting
    cases (conn.Conn.set_hop_limit_effect iR iM eR eM _ _ _ _).mp setting with
    | zero => keeps_row
    | accepted _ refresh => exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
  case ackDelay => keeps_row

end TcpEffect
