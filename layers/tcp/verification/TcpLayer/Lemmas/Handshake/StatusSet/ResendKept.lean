import TcpLayer.Effect.Conn.SetR2
import TcpLayer.Inv.TopInv.ResendKept
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # A setting keeps a segment due again

A setting keeps the send positions, HighRxt, the count of timeouts and the retransmission timer (`SettingPreserves`). Only
`Set(R2Ms)` moves the limit R2: it can let a segment go that the old limit kept back, and then the row owes it
(`Conn::set_r2`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpEffect (resendAllowed)
open TcpLayerTopStreamResendGate (R2Blocked)
open TcpLayerTopHandshakeRowSpecs (SettingPreserves)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

theorem ResendKept.of_setting {row next : conn.Conn Bf Rn} {inc inc' : Inc Msg} {clock later : U64}
    (kept : ResendKept row inc clock) (same : SettingPreserves { row with now := next.now } next)
    (le : clock.val ≤ later.val) (forward : row.now.val ≤ next.now.val)
    (blocked : R2Blocked row later → next.owes = true ∨ R2Blocked next later)
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log) →
      RetransmittedOnExpiry inc'.agreed (entries inc'.log)) : ResendKept next inc' later := by
  have state : next.state = row.state := same.state
  have send : next.send = row.send := same.send
  have counted : next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := congrArg (·.ts_bytes_at) same.send_cold
  have rxt : next.send_cold.rxt = row.send_cold.rxt := congrArg (·.rxt) same.send_cold
  have timer : next.timers.retransmit = row.timers.retransmit := same.timer_retx
  have count : next.retrans.retransmissions = row.retrans.retransmissions := same.retrans_count
  have resend : next.resend = row.resend := same.resend
  have buffer : next.send_buffer = row.send_buffer := same.send_buffer
  exact kept.of_frame (fun due => due.imp same.owes_mono fun bit => by rw [same.cold_deferred]; exact bit) le
    (state := state.symm.trans) (iss := congrArg (·.iss) send) (una := congrArg (·.una) send)
    (next := congrArg (·.next) send) (max := congrArg (·.max) send)
    (blocked := fun held => (blocked held).imp_left .inl) (answered := answered)
    (over := fun early => by rw [counted]; exact early.trans_le forward)
    (probe := fun back => by unfold ProbeOwed; rw [send, count, resend, buffer]; exact back.probe)
    (rxt := by rw [rxt, send]; exact id)
    (stamps := fun behind => ⟨fun four => by rw [counted]; exact (behind.come (state ▸ four)).trans forward,
      by rw [counted, send, timer]; exact behind.over⟩)

end TcpLayerTopInv

namespace TcpLayerTopHandshakeStatusSet

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- R2 keeps a segment back exactly when `check_retrans_r1_r2` denies it. -/
theorem blocked_iff_denied (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) : R2Blocked row now ↔ resendAllowed row now = false := by
  obtain ⟨_, run, denied, allowed⟩ := TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec iR iM eR eM row now
  rw [TcpEffect.check_retrans_r1_r2_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨fun held => Bool.eq_false_iff.mpr fun allow => allowed allow held, denied⟩

/-- A segment that R2 keeps back before a setting is kept back after it, or the setting owes it. -/
theorem SettingWf.r2_kept {row next : conn.Conn B E} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (wf : SettingWf row next setting) (run : conn.Conn.apply_setting iR iM eR eM row setting = ok next)
    (since : next.retrans.retry_since = row.retrans.retry_since) (held : R2Blocked row row.now) :
    next.owes = true ∨ R2Blocked next row.now := by
  cases setting with
  | R2Ms ms =>
    rw [conn.Conn.apply_setting_eq] at run
    dsimp only at run
    rw [conn.Conn.set_r2_eq] at run
    obtain rfl := Library.ok_inj run
    have denied := (blocked_iff_denied iR iM eR eM _ _).mp held
    cases again : resendAllowed { row with settings.r2_ms := ms } row.now with
    | true => exact .inl (by simp [denied])
    | false => exact .inr (((blocked_iff_denied iR iM eR eM _ _).mpr again).frame rfl rfl rfl rfl)
  | _ =>
    have send := wf.preserves.send
    exact .inr (held.frame_fields (congrArg (·.una) send) (congrArg (·.iss) send) (congrArg (·.window) send)
      wf.probe_ans_eq wf.retrans_probe since wf.preserves.retrans_r2_syn wf.preserves.retrans_count wf.r2_eq)

end TcpLayerTopHandshakeStatusSet
