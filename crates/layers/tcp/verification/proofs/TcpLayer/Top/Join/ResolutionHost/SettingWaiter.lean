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
import TcpLayer.Effect.Tcp.TcpStatusOf

/-! # A SET keeps the row's waiter and its STATUS

Every `TcpSetting` writes settings, timers or the offers it names, never the
generation, the IPv6 resolution marker or what STATUS reads. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private structure SettingFrame (next row : conn.Conn B E) : Prop where
  kept : Keeps next row
  marker : next.incarnation.wait_v6 = row.incarnation.wait_v6
  status : statusReads next = statusReads row

private theorem SettingFrame.trans {last mid row : conn.Conn B E}
    (late : SettingFrame last mid) (early : SettingFrame mid row) : SettingFrame last row :=
  ⟨late.kept.trans early.kept, late.marker.trans early.marker, late.status.trans early.status⟩

local macro "setting_frame" : tactic => `(tactic| exact ⟨(by keeps_row), rfl, rfl⟩)

private theorem refresh_cold_mask_setting_frame {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : SettingFrame out row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  setting_frame

private theorem arm_idle_setting_frame {row out : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : SettingFrame out row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  setting_frame

private theorem settle_idle_setting_frame {row out : conn.Conn B E}
    (run : alive.Conn.settle_idle iR iM eR eM row = ok out) : SettingFrame out row := by
  rw [TcpLayerSettleIdle.settle_idle_eq] at run
  obtain rfl := Library.ok_inj run
  setting_frame

private theorem start_keeping_setting_frame {row out : conn.Conn B E}
    (run : alive.Conn.start_keeping iR iM eR eM row = ok out) : SettingFrame out row := by
  rw [start_keeping_eq] at run
  obtain rfl := Library.ok_inj run
  unfold startKeepingRow
  dsimp only
  repeat' split
  all_goals setting_frame

private theorem apply_setting_frame {row out : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : conn.Conn.apply_setting iR iM eR eM row setting = ok out) : SettingFrame out row := by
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
      all_goals setting_frame
    · simp only [↓reduceIte] at setting
      obtain rfl := Library.ok_inj setting
      setting_frame
  case r2 =>
    rename_i setting
    rw [conn.Conn.set_r2_eq] at setting
    obtain rfl := Library.ok_inj setting
    setting_frame
  case userTimeout =>
    rename_i setting
    cases (set_user_timeout_effect iR iM eR eM _ _ _).mp setting with
    | @done started _ _ clamped start _ settle arm =>
      have before : SettingFrame (setUserTimeoutBeforeSettle started clamped) started := by
        unfold setUserTimeoutBeforeSettle
        dsimp only
        repeat' split
        all_goals setting_frame
      exact (arm_idle_setting_frame arm).trans ((settle_idle_setting_frame settle).trans
        (before.trans (start_keeping_setting_frame start)))
  case keepAlive =>
    rename_i ms setting
    cases (set_keep_alive_effect iR iM eR eM _ _ _).mp setting with
    | @done started _ _ clamped start _ settle arm =>
      have before : SettingFrame (setKeepAliveBeforeSettle started ms clamped) started := by
        unfold setKeepAliveBeforeSettle
        dsimp only
        repeat' split
        all_goals setting_frame
      exact (arm_idle_setting_frame arm).trans ((settle_idle_setting_frame settle).trans
        (before.trans (start_keeping_setting_frame start)))
  case keepAliveIntvl =>
    rename_i setting
    rw [set_keep_alive_intvl_eq] at setting
    obtain rfl := Library.ok_inj setting
    split <;> setting_frame
  case keepAliveProbes =>
    rename_i setting
    rw [set_keep_alive_probes_eq] at setting
    obtain rfl := Library.ok_inj setting
    setting_frame
  case finTimeout =>
    rename_i setting
    rw [set_fin_timeout_eq] at setting
    obtain rfl := Library.ok_inj setting
    setting_frame
  case reports =>
    rename_i setting
    cases (conn.Conn.set_reports_effect iR iM eR eM _ _ _).mp setting <;> setting_frame
  case tos =>
    rename_i setting
    rw [conn.Conn.set_tos_eq] at setting
    obtain ⟨row1, refresh, cleared⟩ := Library.bind_ok_inv setting
    obtain rfl := Library.ok_inj cleared
    refine SettingFrame.trans ?_ ((refresh_cold_mask_setting_frame refresh).trans (by setting_frame))
    obtain ⟨_, _, frame⟩ := clearDeferredRow_frame row1
    rw [frame]
    setting_frame
  case timestamps =>
    rename_i setting
    cases (conn.Conn.set_timestamps_effect iR iM eR eM _ _ _).mp setting <;> setting_frame
  case ecn =>
    rename_i setting
    cases (conn.Conn.set_ecn_effect iR iM eR eM _ _ _).mp setting with
    | current _ refresh => exact (refresh_cold_mask_setting_frame refresh).trans (by setting_frame)
    | future => setting_frame
  case cubic =>
    rename_i setting
    cases (conn.Conn.set_congestion_control_effect iR iM eR eM _ _ _).mp setting with
    | kept _ refresh => exact (refresh_cold_mask_setting_frame refresh).trans (by setting_frame)
    | changed _ refresh => exact (refresh_cold_mask_setting_frame refresh).trans (by setting_frame)
  case challengeLimit =>
    rename_i setting
    rw [conn.Conn.set_challenge_ack_limit_eq] at setting
    split at setting <;> (obtain rfl := Library.ok_inj setting; setting_frame)
  case challengeInterval =>
    rename_i setting
    rw [conn.Conn.set_challenge_ack_interval_eq] at setting
    split at setting <;> (obtain rfl := Library.ok_inj setting; setting_frame)
  case r1 => setting_frame
  case hopDefault =>
    rename_i setting
    cases (conn.Conn.set_hop_limit_effect iR iM eR eM _ _ _ _).mp setting with
    | accepted _ refresh => exact (refresh_cold_mask_setting_frame refresh).trans (by setting_frame)
  case hopSet =>
    rename_i setting
    cases (conn.Conn.set_hop_limit_effect iR iM eR eM _ _ _ _).mp setting with
    | zero => setting_frame
    | accepted _ refresh => exact (refresh_cold_mask_setting_frame refresh).trans (by setting_frame)
  case ackDelay => setting_frame

theorem apply_setting_keeps_waiter {row out : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : conn.Conn.apply_setting iR iM eR eM row setting = ok out) : Keeps out row :=
  (apply_setting_frame run).kept

theorem apply_setting_marker {row out : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : conn.Conn.apply_setting iR iM eR eM row setting = ok out) :
    out.incarnation.wait_v6 = row.incarnation.wait_v6 :=
  (apply_setting_frame run).marker

theorem apply_setting_status {row out : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : conn.Conn.apply_setting iR iM eR eM row setting = ok out) : statusReads out = statusReads row :=
  (apply_setting_frame run).status

end TcpEffect
