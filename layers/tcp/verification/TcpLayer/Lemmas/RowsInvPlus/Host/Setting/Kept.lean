import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import FictionetLayerTcp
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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.StartKeeping

/-! # TcpLayerTopRowsInvPlusHost: SettingRecordsKept and the setting's changed parts -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section StatusSet
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Extra row-record fields preserved by `conn.Conn.apply_setting` (beyond
`SettingPreserves` / `SettingWf`). Kept cleanly modular against `set_timestamps`
via `TcpLayerUser.set_timestamps_readback`. -/
structure SettingRecordsKept {B E : Type} (c c' : conn.Conn B E) : Prop where
  retry_since   : c'.retrans.retry_since = c.retrans.retry_since
  first_handoff : c'.retrans.first_handoff = c.retrans.first_handoff
  probe_seen    : c'.retrans.probe_seen = c.retrans.probe_seen
  chal_window   : c'.challenge.window_ms = c.challenge.window_ms
  chal_count_le : c'.challenge.count.val ≤ c.challenge.count.val
  ka_off_probes : c'.keep_alive_ms = seq.FAR →
    c.keep_alive_ms = seq.FAR ∨ c'.probes_unanswered = 0#u8
  limited       : (c.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
    (c'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0
  probe_at      : c'.retrans.probe_at = c.retrans.probe_at
  iw            : (c.cold_mask.val &&& conn.COLD_IW.val) ≠ 0 →
    (c'.cold_mask.val &&& conn.COLD_IW.val) ≠ 0

/-- The row parts a status or setting call can change, beyond the parts no row
read reads: the keep-alive interval and its probe count, the R1-advised flag
(in `retransState`) and the SYN timestamp offer. -/
def settingChangedParts : List TcpLayerTopFrame.Part :=
  [.keepAliveMs, .probesUnanswered, .retransState, .offerTs] ++ TcpLayerTopRowReads.unreadParts

/-- The other row fields a status or setting call can change: the challenge ACK
window and the active-open timestamp offer. -/
def settingChangedX : List TcpLayerTopRowReads.XPart := [.challenge, .activeTsOffer]

/-- A status or setting call keeps every row part outside `settingChangedParts`. -/
theorem setting_parts_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {t : Nat}
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (hnow_ge : row.now.val ≤ row'.now.val) :
    ∀ p, p ∉ settingChangedParts → p.Same row row' := by
  have hpres := hstep.preserves
  have c0 : row'.send_cold.crossing = row.send_cold.crossing := congrArg (·.crossing) hpres.send_cold
  have c1 : row'.send_cold.ts_bytes = row.send_cold.ts_bytes := congrArg (·.ts_bytes) hpres.send_cold
  have c2 : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := congrArg (·.ts_bytes_at) hpres.send_cold
  have c3 : row'.send_cold.loss_flight = row.send_cold.loss_flight := congrArg (·.loss_flight) hpres.send_cold
  have c4 : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget := congrArg (·.ep_seg_budget) hpres.send_cold
  have c5 : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent := congrArg (·.ep_seg_sent) hpres.send_cold
  have c6 : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq := congrArg (·.ep_last_seq) hpres.send_cold
  have c7 : (row'.send_cold.ep_min_until, row'.send_cold.ep_round_until) =
    (row.send_cold.ep_min_until, row.send_cold.ep_round_until) :=
    congrArg (fun s => (s.ep_min_until, s.ep_round_until)) hpres.send_cold
  have c8 : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start := congrArg (·.prev_loss_start) hpres.send_cold
  have c9 : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end := congrArg (·.prev_loss_end) hpres.send_cold
  intro p hp
  cases p <;> first
    | exact False.elim (hp (by decide))
    | exact hnow_ge
    | (simp only [TcpLayerTopFrame.Part.Same, hpres.state, hpres.agreed, hpres.send,
        hpres.timer_ack, hpres.recv, hpres.recv_cold, hpres.retrans_una, hstep.retrans_probe,
        hpres.opened, hpres.congestion, hstep.probe_ans_eq, hpres.reopen, hpres.ack_owed,
        hpres.last_ack_sent, hpres.send_buffer, hpres.timer_retx, hpres.rtt, hpres.retrans_probe_at, hpres.early, hpres.listener_port, hpres.ended, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
        and_self])

/-- A status or setting call keeps every other row field outside `settingChangedX`. -/
theorem setting_xparts_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {t : Nat}
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t) (hkept : SettingRecordsKept row row') :
    ∀ p, p ∉ settingChangedX → p.Same row row' := by
  have r1 : row'.incarnation.resend = row.incarnation.resend := hstep.preserves.resend
  have r2 : row'.send_cold.rxt = row.send_cold.rxt ∧ row'.send_cold.timer_resent = row.send_cold.timer_resent :=
    ⟨congrArg (·.rxt) hstep.preserves.send_cold, congrArg (·.timer_resent) hstep.preserves.send_cold⟩
  have credit : row'.send_cold.limited_credit = row.send_cold.limited_credit :=
    congrArg (·.limited_credit) hstep.preserves.send_cold
  have fsa : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack :=
    congrArg (·.first_syn_ack) hstep.preserves.send_cold
  xparts_by [hkept.first_handoff, hkept.probe_seen, hstep.preserves.isn, hstep.ecn_ece, hstep.ecn_th,
    hstep.ecn_red, hstep.preserves.timer_persist, r1, r2, hkept.probe_at, credit, fsa]

theorem settingRecordsKept_refl {B E : Type} (c : conn.Conn B E) :
    SettingRecordsKept c c :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h => Or.inl h, id, rfl, id⟩

theorem settingRecordsKept_trans {B E : Type} {a b c : conn.Conn B E}
    (h1 : SettingRecordsKept a b) (h2 : SettingRecordsKept b c)
    (hprobes_le : c.probes_unanswered.val ≤ b.probes_unanswered.val) :
    SettingRecordsKept a c :=
  ⟨h2.retry_since.trans h1.retry_since, h2.first_handoff.trans h1.first_handoff, h2.probe_seen.trans h1.probe_seen,
   h2.chal_window.trans h1.chal_window, Nat.le_trans h2.chal_count_le h1.chal_count_le,
   fun hc => by
     rcases h2.ka_off_probes hc with hb | h0
     · rcases h1.ka_off_probes hb with ha | h0b
       · exact Or.inl ha
       · exact Or.inr (UScalar.eq_of_val_eq (by rw [h0b] at hprobes_le; exact Nat.eq_zero_of_le_zero hprobes_le))
     · exact Or.inr h0,
   fun h => h2.limited (h1.limited h), h2.probe_at.trans h1.probe_at, fun h => h2.iw (h1.iw h)⟩

theorem settingRecordsKept_arm_after_settle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (hrun : (do
      let settled ← alive.Conn.settle_idle bR bM eR eM c
      alive.Conn.arm_idle bR bM eR eM settled) = ok c') :
    SettingRecordsKept c c' ∧ c'.probes_unanswered = c.probes_unanswered ∧
    c'.keep_alive_ms = c.keep_alive_ms := by
  rw [TcpLayerTopHandshakeConnOps.settle_idle_spec, bind_ok] at hrun
  let settled : conn.Conn B E :=
    { c with incarnation := { c.incarnation with
        idle := if (c.settings.keep_alive_ms &&& c.settings.user_timeout_ms) = seq.FAR then
          conn.Idle.Off else conn.Idle.On } }
  obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM settled hiss
  change alive.Conn.arm_idle bR bM eR eM settled = ok c' at hrun
  rw [harm] at hrun; obtain rfl := ok_inj hrun
  exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩, rfl, rfl⟩

theorem settingRecordsKept_start_keeping {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (hrun : alive.Conn.start_keeping bR bM eR eM c = ok c') :
    SettingRecordsKept c c' ∧ c'.state = c.state ∧ c'.send = c.send ∧
    c'.keep_alive_ms = c.keep_alive_ms := by
  rw [TcpEffect.start_keeping_eq] at hrun
  obtain rfl := ok_inj hrun
  unfold TcpEffect.startKeepingRow
  cases c.incarnation.idle with
  | On =>
    exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, id, rfl, id⟩, rfl, rfl, rfl⟩
  | Off =>
    exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => Or.inr rfl, id, rfl, id⟩, rfl, rfl, rfl⟩

theorem settingRecordsKept_unblocked {B E : Type} (c : conn.Conn B E) :
    SettingRecordsKept c (TcpEffect.clearDeferredRow c) := by
  have limited := TcpLayerTopTimersDeferred.walkRow_limited true c
  have iw := TcpLayerTopTimersDeferred.walkRow_iw true c
  change ((TcpEffect.clearDeferredRow c).cold_mask.val &&& _) = _ at limited iw
  obtain ⟨_, _, frame⟩ := TcpEffect.clearDeferredRow_frame c
  rw [frame] at limited iw ⊢
  exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, .inl, (ne_of_eq_of_ne limited ·), rfl, (ne_of_eq_of_ne iw ·)⟩

theorem settingRecordsKept_refresh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (hrun : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    SettingRecordsKept c c' ∧ c'.probes_unanswered = c.probes_unanswered := by
  obtain ⟨m, rfl, hbit⟩ := TcpLayerTopAckStageGate.refresh_gate bR bM eR eM c c' hrun
  exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h0 => Or.inl h0, (fun h => by
    change TcpLayerTopAckStageGate.limBit _ ≠ 0; rw [hbit]; exact h), rfl, fun h => by
    show (m.val &&& conn.COLD_IW.val) ≠ 0
    rw [TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM c m hrun]; exact h⟩, rfl⟩

end StatusSet

#print axioms setting_parts_same

#print axioms setting_xparts_same

end TcpLayerTopRowsInvPlusHost
