import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState
import TcpLayer.Top.Join.ResolutionHost.SettingWaiter
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Effect.Tcp.ClearDeferredLoop

/-! # The row calls that leave what SEND reads alone

RECEIVE, SET, a report taken, a failed IPv6 lookup and the end of a deferral change
neither the send buffer, nor the connection's name, state or sequence numbers that SEND
reads, nor the reset it owes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What SEND reads of a connection, its two ends and the reset a settlement waits for, as one value. -/
def tcpSendView (row : conn.Conn B E) : ring.Ring B × U64 × Bool × conn.State × conn.Fin × U64 ×
    conn.Ends × conn.Reset :=
  (row.send_buffer, row.generation, row.orphaned, row.incarnation.state, row.incarnation.send.fin,
    row.incarnation.send.una, row.incarnation.ends, row.reset)

theorem TcpConnSendKept.of_view {before after : conn.Conn B E} {dialed : Bool}
    (same : tcpSendView after = tcpSendView before) : TcpConnSendKept before after dialed := by
  simp only [tcpSendView, Prod.mk.injEq] at same
  exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1, same.2.2.2.2.2.1,
    same.2.2.2.2.2.2.1, fun _ => same.2.2.2.2.2.2.2⟩

theorem TcpConnSendKept.refl (row : conn.Conn B E) {dialed : Bool} : TcpConnSendKept row row dialed := .of_view rfl

theorem TcpConnSendKept.trans {a b c : conn.Conn B E} {dialed : Bool} (first : TcpConnSendKept a b dialed)
    (second : TcpConnSendKept b c dialed) : TcpConnSendKept a c dialed :=
  ⟨second.buffer.trans first.buffer, second.generation.trans first.generation,
    second.orphaned.trans first.orphaned, second.state.trans first.state, second.fin.trans first.fin,
    second.una.trans first.una, second.ends.trans first.ends, fun none_ => (second.reset none_).trans (first.reset none_)⟩

theorem refresh_cold_mask_keeps_send {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : tcpSendView out = tcpSendView row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  rfl

theorem consume_cold_keeps_send {row out : conn.Conn B E}
    (run : user.Conn.consume_cold iR iM eR eM row = ok out) : tcpSendView out = tcpSendView row := by
  have shaped := (consume_cold_effect iR iM eR eM row out).mp run
  cases shaped
  case past =>
    rename_i refresh
    exact (refresh_cold_mask_keeps_send refresh).trans rfl
  case before => exact rfl

theorem consume_keeps_send {row out : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume iR iM eR eM row count = ok out) : tcpSendView out = tcpSendView row := by
  have shaped := (conn_consume_effect iR iM eR eM row count out).mp run
  cases shaped with
  | @consumed _ remembered _ _ _ _ remember _ _ update =>
    have cooled : ∀ {trimmed : ring.Ring B} {next : conn.Conn B E},
        consumeRemember iR iM eR eM row trimmed = ok next → tcpSendView next = tcpSendView row := by
      intro trimmed next run
      unfold consumeRemember at run
      simp only [lift, bind_ok] at run
      split at run
      · exact (consume_cold_keeps_send run).trans rfl
      · obtain rfl := Library.ok_inj run
        rfl
    have kept := cooled remember
    generalize (if count < row.recv_buffer.len then count else row.recv_buffer.len) = freed at update
    unfold consumeWindowUpdate at update
    obtain ⟨⟨state, synchronized⟩, copied, update⟩ := Library.bind_ok_inv update
    obtain rfl : state = remembered.incarnation.state := by
      cases st : remembered.incarnation.state <;> simp only [st] at copied <;>
        exact (Library.ok_pair_inj copied).1.symm
    simp only [uncurry_apply_pair] at update
    rw [← kept]
    split at update
    · split at update
      · obtain ⟨_, _, update⟩ := Library.bind_ok_inv update
        split at update
        · obtain ⟨_, _, update⟩ := Library.bind_ok_inv update
          obtain ⟨_, _, update⟩ := Library.bind_ok_inv update
          obtain ⟨_, _, update⟩ := Library.bind_ok_inv update
          obtain ⟨_, _, update⟩ := Library.bind_ok_inv update
          split at update <;> (obtain rfl := Library.ok_inj update; rfl)
        · obtain rfl := Library.ok_inj update; rfl
      · obtain rfl := Library.ok_inj update; rfl
    · obtain rfl := Library.ok_inj update; rfl

theorem consume_window_update_keeps_send {row out : conn.Conn B E} {offered : U64}
    (run : user.Conn.consume_window_update iR iM eR eM row offered = ok out) :
    tcpSendView out = tcpSendView row := by
  unfold user.Conn.consume_window_update at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> (obtain rfl := Library.ok_inj run; rfl)

/-- RECEIVE's other form, for a buffer that is not empty. -/
theorem consume_nonempty_keeps_send {row out : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume_nonempty iR iM eR eM row count = ok out) : tcpSendView out = tcpSendView row := by
  unfold user.Conn.consume_nonempty at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cold, trimmed, run⟩ := Library.bind_ok_inv run
  have first : tcpSendView cold = tcpSendView row := by
    split at trimmed
    · exact (consume_cold_keeps_send trimmed).trans rfl
    · obtain rfl := Library.ok_inj trimmed
      rfl
  obtain ⟨⟨state, synchronized⟩, copied, run⟩ := Library.bind_ok_inv run
  obtain rfl : state = cold.incarnation.state := by
    cases st : cold.incarnation.state <;> simp only [st] at copied <;>
      exact (Library.ok_pair_inj copied).1.symm
  simp only [uncurry_apply_pair] at run
  rw [← first]
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact (consume_window_update_keeps_send run).trans rfl
    · obtain rfl := Library.ok_inj run; rfl
  · obtain rfl := Library.ok_inj run; rfl

theorem arm_idle_keeps_send {row out : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok out) : tcpSendView out = tcpSendView row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem settle_idle_keeps_send {row out : conn.Conn B E}
    (run : alive.Conn.settle_idle iR iM eR eM row = ok out) : tcpSendView out = tcpSendView row := by
  rw [TcpLayerSettleIdle.settle_idle_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem start_keeping_keeps_send {row out : conn.Conn B E}
    (run : alive.Conn.start_keeping iR iM eR eM row = ok out) : tcpSendView out = tcpSendView row := by
  rw [start_keeping_eq] at run
  obtain rfl := Library.ok_inj run
  unfold startKeepingRow
  dsimp only
  repeat' split
  all_goals rfl

theorem clearDeferredRow_keeps_send (row : conn.Conn B E) :
    tcpSendView (clearDeferredRow row) = tcpSendView row := by
  unfold clearDeferredRow
  split <;> rfl

theorem apply_setting_keeps_send {row out : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : conn.Conn.apply_setting iR iM eR eM row setting = ok out) : tcpSendView out = tcpSendView row := by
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
      all_goals rfl
    · simp only [↓reduceIte] at setting
      obtain rfl := Library.ok_inj setting
      rfl
  case r2 =>
    rename_i setting
    rw [conn.Conn.set_r2_eq] at setting
    obtain rfl := Library.ok_inj setting
    rfl
  case userTimeout =>
    rename_i setting
    cases (set_user_timeout_effect iR iM eR eM _ _ _).mp setting with
    | @done started _ _ clamped start _ settle arm =>
      have before : tcpSendView (setUserTimeoutBeforeSettle started clamped) = tcpSendView started := by
        unfold setUserTimeoutBeforeSettle
        dsimp only
        repeat' split
        all_goals rfl
      exact (arm_idle_keeps_send arm).trans ((settle_idle_keeps_send settle).trans
        (before.trans (start_keeping_keeps_send start)))
  case keepAlive =>
    rename_i ms setting
    cases (set_keep_alive_effect iR iM eR eM _ _ _).mp setting with
    | @done started _ _ clamped start _ settle arm =>
      have before : tcpSendView (setKeepAliveBeforeSettle started ms clamped) = tcpSendView started := by
        unfold setKeepAliveBeforeSettle
        dsimp only
        repeat' split
        all_goals rfl
      exact (arm_idle_keeps_send arm).trans ((settle_idle_keeps_send settle).trans
        (before.trans (start_keeping_keeps_send start)))
  case keepAliveIntvl =>
    rename_i setting
    rw [set_keep_alive_intvl_eq] at setting
    obtain rfl := Library.ok_inj setting
    split <;> rfl
  case keepAliveProbes =>
    rename_i setting
    rw [set_keep_alive_probes_eq] at setting
    obtain rfl := Library.ok_inj setting
    rfl
  case finTimeout =>
    rename_i setting
    rw [set_fin_timeout_eq] at setting
    obtain rfl := Library.ok_inj setting
    rfl
  case reports =>
    rename_i setting
    cases (conn.Conn.set_reports_effect iR iM eR eM _ _ _).mp setting <;> rfl
  case tos =>
    rename_i setting
    rw [conn.Conn.set_tos_eq] at setting
    obtain ⟨_, refresh, cleared⟩ := Library.bind_ok_inv setting
    obtain rfl := Library.ok_inj cleared
    exact (clearDeferredRow_keeps_send _).trans ((refresh_cold_mask_keeps_send refresh).trans rfl)
  case timestamps =>
    rename_i setting
    cases (conn.Conn.set_timestamps_effect iR iM eR eM _ _ _).mp setting <;> rfl
  case ecn =>
    rename_i setting
    cases (conn.Conn.set_ecn_effect iR iM eR eM _ _ _).mp setting with
    | current _ refresh => exact (refresh_cold_mask_keeps_send refresh).trans rfl
    | future => rfl
  case cubic =>
    rename_i setting
    cases (conn.Conn.set_congestion_control_effect iR iM eR eM _ _ _).mp setting with
    | kept _ refresh => exact (refresh_cold_mask_keeps_send refresh).trans rfl
    | changed _ refresh => exact (refresh_cold_mask_keeps_send refresh).trans rfl
  case challengeLimit =>
    rename_i setting
    rw [conn.Conn.set_challenge_ack_limit_eq] at setting
    split at setting <;> (obtain rfl := Library.ok_inj setting; rfl)
  case challengeInterval =>
    rename_i setting
    rw [conn.Conn.set_challenge_ack_interval_eq] at setting
    split at setting <;> (obtain rfl := Library.ok_inj setting; rfl)
  case r1 => rfl
  case hopDefault =>
    rename_i setting
    cases (conn.Conn.set_hop_limit_effect iR iM eR eM _ _ _ _).mp setting with
    | accepted _ refresh => exact (refresh_cold_mask_keeps_send refresh).trans rfl
  case hopSet =>
    rename_i setting
    cases (conn.Conn.set_hop_limit_effect iR iM eR eM _ _ _ _).mp setting with
    | zero => rfl
    | accepted _ refresh => exact (refresh_cold_mask_keeps_send refresh).trans rfl
  case ackDelay => rfl

theorem refresh_has_report_keeps_send {row out : conn.Conn B E}
    (run : conn.Conn.refresh_has_report iR iM eR eM row = ok out) : tcpSendView out = tcpSendView row := by
  unfold conn.Conn.refresh_has_report at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  rfl

theorem take_report_keeps_send {row out : conn.Conn B E} {report : Option conn.Report}
    (run : conn.Conn.take_report iR iM eR eM row = ok (report, out)) : tcpSendView out = tcpSendView row := by
  cases (conn.Conn.take_report_effect iR iM eR eM row report out).mp run with
  | idle | clearPending | r1BeforeAbort => rfl
  | close _ refresh | urgent _ refresh | icmp _ refresh | r1 _ refresh | abandoned _ refresh =>
    exact (refresh_has_report_keeps_send refresh).trans rfl

theorem failedResolutionRow_keeps_send (row : conn.Conn B E) :
    tcpSendView (failedResolutionRow row) = tcpSendView row := rfl

end StackGlue.Poll
