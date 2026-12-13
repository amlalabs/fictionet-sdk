import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Lemmas.PathRetry.Keeps

/-! # TcpLayerTopRowsInvPlusHost: the records fields and RowRecords of an active open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section OpenCalls
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Extra `RowRecords` fields established by `user.Conn.open_active` (on top of
`open_active_full_spec` and `open_active_extra_spec`). -/
theorem open_active_records_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64) {generation : U64}
    (_hcl : c.state = .Closed)
    (_href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    c'.congestion.recover = c'.send.iss ∧
    c'.retrans.first_handoff = .None ∧
    c'.retrans.probe_seen = false ∧ c'.retrans.probe_at = seq.FAR ∧
    c'.send_cold.path_mss = seq.FAR ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.prev_loss_end = 0#u64 ∧
    c'.recv.unacknowledged = 0#u8 ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.recv_cold.early_fin = seq.FAR ∧
    c'.congestion.recovery = .None ∧
    c'.send_cold.active_ts_offer = .Current ∧
    c'.send_cold.timer_resent_end = 0#u64 ∧
    c'.congestion.cwnd.val ≤ 1073725440 ∧ c'.congestion.ssthresh.val ≤ 1073725440 ∧
    c'.congestion.mss.val < c'.congestion.cwnd.val ∧ 0 < c'.congestion.mss.val ∧
    c'.send_cold.limited_credit = 0#u8 ∧
    c'.congestion.mss.val ≤ c'.congestion.ssthresh.val ∧
    c'.send_cold.first_syn_ack = .Gone ∧
    c'.flight = TcpEffect.flightCleared c.flight ∧
    c'.agreed.send_mss.val + TcpLayerTopRowPath.rowOptions c' ≤ TcpLayerTopRowPath.openingMss 0#u32 c' ∧
    c'.congestion.mss = c'.agreed.send_mss := by
  cases (TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mp h with
  | @opened _ s1 _ _ _ _ _ rmss smss cg1 _ resetSettings _ _ _ _ hs1 hmss hcg1 refreshColdMask =>
    rw [TcpEffect.reset_settings_eq, TcpEffect.settingsReset] at resetSettings
    obtain rfl := ok_inj resetSettings
    have hs1_f : s1.retrans.first_handoff = .None ∧ s1.retrans.probe_seen = false ∧
        s1.retrans.probe_at = seq.FAR ∧
        s1.send_cold.path_mss = seq.FAR ∧ s1.send_cold.ts_bytes = 0#u32 ∧
        s1.send_cold.ts_bytes_at = 0#u64 ∧ s1.send_cold.prev_loss_end = 0#u64 ∧
        s1.recv.unacknowledged = 0#u8 ∧ s1.recv_cold.urgent_signaled = false ∧
        s1.recv_cold.early_fin = seq.FAR ∧ s1.send_cold.active_ts_offer = .Current ∧
        s1.send_cold.timer_resent_end = 0#u64 ∧ s1.send_cold.limited_credit = 0#u8 ∧
        s1.send_cold.first_syn_ack = .Gone ∧ s1.flight = TcpEffect.flightCleared c.flight ∧
        s1.agreed.stamps = .Off ∧ s1.ends.network = ends.network := by
      simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow] at hs1
      obtain ⟨start, urg, hseat, -, -⟩ := TcpLayerTopHandshakeConnSpecs.seat_iss_spec bR bM eR eM _ 0#u32
      rw [hseat, bind_ok] at hs1
      simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_clear_eq, TcpEffect.flight_clear_eq, bind_ok,
    TcpEffect.capacity_lawful lw] at hs1
      obtain ⟨sh, hsh, -, -⟩ := TcpLayerTopHandshakeConnSpecs.shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
      rw [hsh, bind_ok] at hs1
      have hrt_ex : ∃ rt, fictionet_core.rtt.Tcp.new c.next_rtt_config = ok rt := by
        unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
      obtain ⟨rt, hrt⟩ := hrt_ex
      rw [hrt, bind_ok] at hs1
      obtain ⟨cg0, hcg0, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
        (by simp [conn.DEFAULT_MSS_V4_eq])
      rw [hcg0, bind_ok] at hs1
      simp only [lift, bind_ok] at hs1
      rw [TcpLayerTopHandshakeConnOps.settle_idle_spec, bind_ok] at hs1
      rw [TcpEffect.start_idle_arm] at hs1
      obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
      rw [harm, bind_ok] at hs1
      obtain ⟨m1, hm1, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
      rw [hm1] at hs1
      obtain rfl := ok_inj hs1
      exact ⟨by simp [conn.RetransLimits.DEFAULT_eq], rfl, rfl,
        by simp [conn.SendCold.EMPTY_eq], by simp [conn.SendCold.EMPTY_eq],
        by simp [conn.SendCold.EMPTY_eq], by simp [conn.SendCold.EMPTY_eq],
        rfl, by simp [conn.RecvCold.EMPTY_eq], by simp [conn.RecvCold.EMPTY_eq], by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq],
        by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq],
        by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq],
        by simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq], rfl,
        rfl, rfl⟩
    have hrec1 : cg1.recover = s1.incarnation.send.iss := by
      obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state hcg1
      rfl
    have hcg1_rec : cg1.recovery = .None := by
      obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state hcg1
      rfl
    -- `Congestion::new` with the default SMSS: the initial window and ssthresh at the
    -- largest window
    have hsm2 : smss.val ≤ 65535 ∧ 0 < smss.val := by
      cases hn : ends.network <;>
        simp only [TcpEffect.defaultMssPair, hn] at hmss <;>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hmss
      · exact ⟨by rw [conn.DEFAULT_MSS_V4_val]; decide, by rw [conn.DEFAULT_MSS_V4_val]; decide⟩
      · exact ⟨by rw [conn.DEFAULT_MSS_V6_val]; decide, by rw [conn.DEFAULT_MSS_V6_val]; decide⟩
    have hsm : smss.val ≤ 65535 := hsm2.1
    obtain ⟨cgo, hcgo, hcgo_mss, -, hcgo_ss, -, -, -, -, hcgo_cw⟩ :=
      TcpLayerTopHandshakeConnOps.congestion_opened_spec smss s1.incarnation.send.iss .Partial hsm
    have hceq : cg1 = cgo := ok_inj (hcg1.symm.trans hcgo)
    have hiw := TcpLayerTopRowReads.initialWindow_le_four smss.val
    have hcwL : cg1.cwnd.val ≤ 1073725440 := by rw [hceq, hcgo_cw]; omega
    have hssL : cg1.ssthresh.val ≤ 1073725440 := by rw [hceq, hcgo_ss]; decide
    have hwide : cg1.mss.val < cg1.cwnd.val := by
      rw [hceq, hcgo_cw, hcgo_mss]
      exact TcpLayerTopRowReads.lt_initialWindow hsm2.2
    obtain ⟨m2, hm2, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
    rw [hm2] at refreshColdMask
    obtain rfl := ok_inj refreshColdMask
    obtain ⟨f1, f2, fpa, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := hs1_f
    have hmpos : 0 < cg1.mss.val := by rw [hceq, hcgo_mss]; exact hsm2.2
    have hmss_ss : cg1.mss.val ≤ cg1.ssthresh.val := by rw [hceq, hcgo_mss, hcgo_ss]; omega
    have hopen : smss.val ≤ (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) := by
      cases hn : ends.network <;>
        simp only [TcpEffect.defaultMssPair, hn] at hmss <;>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hmss
      · rw [conn.DEFAULT_MSS_V4_val]
      · rw [conn.DEFAULT_MSS_V6_val]
    refine ⟨hrec1, f1, f2, fpa, f3, f4, f5, f6, f7, f8, f9, hcg1_rec, f10, f11, hcwL, hssL, hwide, hmpos, f12,
      hmss_ss, f13, f14, ?_, ?_⟩
    · unfold TcpLayerTopRowPath.rowOptions TcpLayerTopRowPath.openingMss TcpLayerTopRowPath.rowIpVersion
      show smss.val + (match s1.agreed.stamps with | .On => 12 | .Off => 0) ≤
        tcpDeviceMms (match s1.ends.network with | .V4 _ _ => .v4 | .V6 _ _ => .v6) (0#u32 : U32).val - 20
      rw [f15, f16]
      revert hopen
      cases ends.network <;> intro hopen <;> simp only [tcpDeviceMms, UScalar.ofNat_val_eq] at hopen ⊢ <;> omega
    · show cg1.mss = smss
      rw [hceq]
      exact hcgo_mss

end OpenCalls

#print axioms open_active_records_fields


end TcpLayerTopRowsInvPlusHost
