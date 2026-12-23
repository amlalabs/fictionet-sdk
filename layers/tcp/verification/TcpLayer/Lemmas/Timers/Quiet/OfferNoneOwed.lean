import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.FillSack
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.Fits
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Output.SendableCounted
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.PersistMs
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem fill_sack_push_preserves {rows : Slice assemble.Run} {idx : Usize}
    {opts opts1 : fictionet_proto_tcp.segment.Summary}
    {used used1 : Std.Array Usize 4#usize} {out : Usize}
    (h : TcpEffect.FillSackPush rows idx opts used out (opts1, used1)) :
    opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
    opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
  match h with
  | .mk .. => exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fill_sack_first_inv {B E : Type} (self : conn.Conn B E)
    (rows : Slice assemble.Run) (opts opts1 : fictionet_proto_tcp.segment.Summary)
    (used1 : Std.Array Usize 4#usize) (out1 cap : Usize) (hcap : 1 ≤ cap.val)
    (h : TcpEffect.FillSackFirst self rows opts (opts1, used1, out1)) :
    opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
    opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted ∧
    out1.val ≤ cap.val := by
  match h with
  | .some (push := hpush) .. =>
    obtain ⟨a, b, c, d⟩ := fill_sack_push_preserves hpush
    exact ⟨a, b, c, d, hcap⟩
  | .none .. => exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩

private theorem fill_sack_loop_inv {α : Type _} (n cap : Usize)
    (Step : Usize → fictionet_proto_tcp.segment.Summary × α × Usize →
      fictionet_proto_tcp.segment.Summary × α × Usize → Prop)
    (hstep : ∀ i opts opts' u u' out out',
      out.val ≤ cap.val →
      Step i (opts, u, out) (opts', u', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted ∧
      out'.val ≤ cap.val)
    {start : Usize} {s r : fictionet_proto_tcp.segment.Summary × α × Usize}
    {opts0 optsf : fictionet_proto_tcp.segment.Summary} {u0 uf : α} {out0 outf : Usize}
    (hs : s = (opts0, u0, out0)) (hr : r = (optsf, uf, outf))
    (hout : out0.val ≤ cap.val)
    (hfold : Loop.LoopFold n Step start s r) :
    optsf.mss = opts0.mss ∧ optsf.window_scale = opts0.window_scale ∧
    optsf.timestamps = opts0.timestamps ∧ optsf.sack_permitted = opts0.sack_permitted ∧
    outf.val ≤ cap.val := by
  have readFold {index : Usize} {initial final} (run : Loop.LoopFold n Step index initial final) :
      initial.2.2.val ≤ cap.val →
      final.1.mss = initial.1.mss ∧ final.1.window_scale = initial.1.window_scale ∧
      final.1.timestamps = initial.1.timestamps ∧ final.1.sack_permitted = initial.1.sack_permitted ∧
      final.2.2.val ≤ cap.val := by
    induction run with
    | done _ => exact fun bound => ⟨rfl, rfl, rfl, rfl, bound⟩
    | @step i _ acc next _ _ step _ _ ih =>
      rcases acc with ⟨opts, used, out⟩
      rcases next with ⟨opts1, used1, out1⟩
      intro bound
      obtain ⟨mss, scale, stamp, sack, nextBound⟩ := hstep i opts opts1 used used1 out out1 bound step
      obtain ⟨lastMss, lastScale, lastStamp, lastSack, lastBound⟩ := ih nextBound
      exact ⟨lastMss.trans mss, lastScale.trans scale, lastStamp.trans stamp, lastSack.trans sack, lastBound⟩
  subst s r
  exact readFold hfold hout

theorem fill_sack_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (opts opts' : fictionet_proto_tcp.segment.Summary) (cap : Usize)
    (hcap : cap.val ≤ 4) (h0 : opts.sack_len = 0#u8)
    (h : output.Conn.fill_sack iR iM eR eM c opts cap = ok opts') :
    opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
    opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted ∧
    opts'.sack_len.val ≤ cap.val := by
  match (TcpEffect.fill_sack_effect iR iM eR eM c opts cap opts').mp h with
  | .zero .. => rw [h0]; exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  | .fill (out3 := out3) (cap_pos := hne) (first_run := hfirst)
      (recent_run := hloop0) (rest_run := hloop1) .. =>
    have hcap_pos : 1 ≤ cap.val := by
      by_contra hlt; apply hne; apply UScalar.eq_of_val_eq
      have : (0#usize).val = 0 := rfl; omega
    have h1_p := fill_sack_first_inv c _ opts _ _ _ cap hcap_pos hfirst
    obtain ⟨a0, b0, d0, e0, ho0⟩ := fill_sack_loop_inv _ cap _ (fun _ opts opts' _ _ out out' _ st => by
      match st with
      | .full .. => exact ⟨rfl, rfl, rfl, rfl, ‹_›⟩
      | .skip .. => exact ⟨rfl, rfl, rfl, rfl, ‹_›⟩
      | .add (below_cap := hlt) (push := hpush) (inc_out := hinc) .. =>
        obtain ⟨a, b, c, d⟩ := fill_sack_push_preserves hpush
        have hov := add_ok out 1#usize out' hinc
        have h1u : (1#usize).val = 1 := rfl
        exact ⟨a, b, c, d, by omega⟩) rfl rfl h1_p.2.2.2.2 hloop0
    obtain ⟨a1, b1, d1, e1, ho1⟩ := fill_sack_loop_inv _ cap _ (fun _ opts opts' _ _ out out' _ st => by
      match st with
      | .full .. => exact ⟨rfl, rfl, rfl, rfl, ‹_›⟩
      | .skip .. => exact ⟨rfl, rfl, rfl, rfl, ‹_›⟩
      | .add (below_cap := hlt) (push := hpush) (inc_out := hinc) .. =>
        obtain ⟨a, b, c, d⟩ := fill_sack_push_preserves hpush
        have hov := add_ok out 1#usize out' hinc
        have h1u : (1#usize).val = 1 := rfl
        exact ⟨a, b, c, d, by omega⟩) rfl rfl ho0 hloop1
    have hcv : (UScalar.cast UScalarTy.U8 out3).val = out3.val := by
      rw [UScalar.cast_val_eq]
      have h256 : 2 ^ UScalarTy.U8.numBits = 256 := by decide
      rw [h256]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨a1.trans (a0.trans h1_p.1), b1.trans (b0.trans h1_p.2.1),
      d1.trans (d0.trans h1_p.2.2.1), e1.trans (e0.trans h1_p.2.2.2.1), by rw [hcv]; exact ho1⟩

theorem data_mss_cold_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U64)
    (h : output.Conn.data_mss_cold iR iM eR eM c = ok m) :
    m.val ≤ c.incarnation.agreed.send_mss.val := by
  match (TcpEffect.data_mss_cold_effect iR iM eR eM c m).mp h with
  | .no_blocks .. => exact le_refl _
  | .with_blocks (sub_ok := hsub) .. =>
    rw [sub0_val hsub]; omega

theorem data_mss_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U64)
    (h : output.Conn.data_mss iR iM eR eM c = ok m) :
    m.val ≤ c.incarnation.agreed.send_mss.val := by
  match (TcpEffect.data_mss_effect iR iM eR eM c m).mp h with
  | .hot .. => exact le_refl _
  | .cold (cold_ok := hcold) .. => exact data_mss_cold_le iR iM eR eM c m hcold

theorem fits_le_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (unsent mss res : U64)
    (h : output.Conn.fits iR iM eR eM c unsent mss = ok res) :
    res.val ≤ mss.val := by
  match (TcpEffect.fits_effect iR iM eR eM c unsent mss res).mp h with
  | .mk (mss_ok := hm) .. =>
    rw [TcpEffect.min64_val hm]; exact Nat.min_le_right _ _

theorem sendable_unsent_le_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (unsent mss res : U64)
    (h : output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok res) :
    res.val ≤ mss.val := by
  match (TcpEffect.sendable_unsent_effect iR iM eR eM c unsent mss res).mp h with
  | .fast (mss_ok := hm) .. =>
    rw [TcpEffect.min64_val hm]; exact Nat.min_le_right _ _
  | .allowed (mss_ok := hm) .. =>
    rw [TcpEffect.min64_val hm]; exact Nat.min_le_right _ _
  | .held .. => exact Nat.zero_le _

theorem sendable_pick_le_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (counted : Bool) (unsent mss res : U64)
    (h : (if counted then output.Conn.sendable_counted iR iM eR eM c unsent mss
      else output.Conn.sendable_unsent iR iM eR eM c unsent mss) = ok res) :
    res.val ≤ mss.val := by
  split at h
  · match (TcpEffect.sendable_counted_effect iR iM eR eM c unsent mss res).mp h with
    | .capped (text := t) (text_ok := ht) (min_ok := hm) .. =>
      have htm := sendable_unsent_le_mss iR iM eR eM c unsent mss t ht
      rw [TcpEffect.min64_val hm]; omega
    | .uncapped (text_ok := ht) .. =>
      exact sendable_unsent_le_mss iR iM eR eM c unsent mss res ht
  · exact sendable_unsent_le_mss iR iM eR eM c unsent mss res h

theorem plan_ack_text_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.text.val = 0 := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  rfl

theorem plan_syn_text_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (pl : output.Plan)
    (h : output.Conn.plan_syn iR iM eR eM c fl = ok (some pl)) :
    pl.text.val = 0 := by
  cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp h with
  | syn _ =>
    rfl
  | ack _ h =>
    exact plan_ack_text_zero iR iM eR eM c pl h

theorem plan_again_text_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) :
    pl.text = text :=
  (TcpEffect.plan_again_fields iR iM eR eM h).2

/-! ## 2. `QuietRowWf`, `tick_quiet_timers`, and `offer_none_quiet` -/

/-- Exact idle-deadline invariant matching `NotBeforeInv.idle_deadlines_exact`. -/
def IdleExact {B E : Type} (row : conn.Conn B E) : Prop :=
  row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
  (row.incarnation.idle = conn.Idle.Off →
    row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR ∧ row.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
  (row.incarnation.idle = conn.Idle.On →
    row.incarnation.keep_alive_at.val = kaDeadline row ∧ row.incarnation.user_timeout_at.val = utDeadline row)

/-- Helper: after `alive.Conn.idle_due` returns `(false, self1)`, `self1.incarnation.timers.idle` is strictly
greater than `now` (when `now < FAR`). -/
structure QuietKeepAliveStep {B E : Type} (row before after : conn.Conn B E)
    (now : U64) : Prop where
  deadline_gt : now.val < kaDeadline after
  state : after.incarnation.state = row.incarnation.state
  now : after.now = row.now
  owes : after.owes = row.owes
  reset : after.reset = row.reset
  send : after.incarnation.send = row.incarnation.send
  rtt : after.incarnation.rtt = row.incarnation.rtt
  rtt_config : after.incarnation.rtt_config = row.incarnation.rtt_config
  agreed : after.incarnation.agreed = row.incarnation.agreed
  timers_retransmit : after.incarnation.timers.retransmit = row.incarnation.timers.retransmit
  timers_ack : after.incarnation.timers.ack = seq.FAR ∨
    after.incarnation.timers.ack = row.incarnation.timers.ack
  timers_time_wait : after.incarnation.timers.time_wait = row.incarnation.timers.time_wait
  timers_persist : after.incarnation.timers.persist = row.incarnation.timers.persist
  reopen : after.reopen = row.reopen
  keep_alive_ms : after.settings.keep_alive_ms = row.settings.keep_alive_ms
  user_timeout_ms : after.settings.user_timeout_ms = row.settings.user_timeout_ms
  probes_unanswered : after.incarnation.probes_unanswered = row.incarnation.probes_unanswered
  probe_answered : after.incarnation.probe_answered = row.incarnation.probe_answered
  last_heard : after.incarnation.last_heard = row.incarnation.last_heard
  outstanding_since : after.incarnation.outstanding_since = before.incarnation.outstanding_since
  keep_alive_from_mono : row.incarnation.keep_alive_from.val ≤ after.incarnation.keep_alive_from.val

section QuietHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## 3. `offer_none_quiet` and `choose_len_none_quiet` -/

theorem hold_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (eff eff2 : U64) (row row' : conn.Conn B E)
    (heff : eff.val ≤ eff2.val)
    (hrto : 1000 ≤ row.incarnation.rtt.rto.val)
    (hack_gt : row.incarnation.timers.ack ≠ seq.FAR → eff.val < row.incarnation.timers.ack.val)
    (h4_gt : eff.val < seq.FAR.val →
      eff.val < row.incarnation.timers.retransmit.val ∧ eff.val < row.incarnation.timers.ack.val ∧
      eff.val < row.incarnation.timers.time_wait.val ∧ eff.val < row.incarnation.timers.idle.val)
    (h : output.Conn.hold iR iM eR eM row eff2 = ok row') :
    row'.owes = row.owes ∧
    (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
    (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) := by
  match (TcpEffect.hold_effect iR iM eR eM row eff2 row').mp h with
  | .mk (self1 := self1) (room := room) (settled := t)
      (arm_ok := hs1) (settle_ok := ht) .. =>
    obtain ⟨ht_eq, ht_wake⟩ := TcpEffect.settle_wake (TcpEffect.holdTimers self1 room eff2) t ht
    have hs1_p : self1.owes = row.owes ∧ self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
        self1.incarnation.timers.ack = row.incarnation.timers.ack ∧ self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
        self1.incarnation.timers.idle = row.incarnation.timers.idle ∧
        (eff.val < seq.FAR.val → eff.val < self1.incarnation.timers.persist.val) := by
      match (TcpEffect.arm_persist_effect iR iM eR eM row eff2 self1).mp hs1 with
      | .cleared_guard .. => exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => hlt⟩
      | .cleared_empty .. => exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => hlt⟩
      | .ecn_hold .. => exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => (h4_gt hlt).1⟩
      | .armed (pms := rto_v) (pms_ok := hrto_v) .. =>
        have hrto_pos : 0 < rto_v.val := by
          obtain ⟨r_ms, hr_ms, hr_msv⟩ := TcpEffect.rto_ms_exists iR iM eR eM row
          match (TcpEffect.persist_ms_effect iR iM eR eM row rto_v).mp hrto_v with
          | .mk (rto_ok := hrto1) =>
            rw [hr_ms] at hrto1
            obtain rfl := ok_inj hrto1
            unfold TcpEffect.persistMsOf
            split
            · rw [output.SWS_OVERRIDE_MS_eq]; decide
            · rw [hr_msv, seq.FAR_val]; omega
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => ?_⟩
        rw [core.num.U64.saturating_add_val_eq]
        have hu64 : UScalar.max UScalarTy.U64 = seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
        rw [hu64]; omega
      | .kept (due_ok := hb_ap) (not_arm := hnot_ap) .. =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => ?_⟩
        rw [TcpLayerTier1.reached_eq_le_lt] at hb_ap
        obtain rfl := ok_inj hb_ap
        have hne_far : row.incarnation.timers.persist ≠ seq.FAR := fun hf =>
          by simp [hf] at hnot_ap
        have hnot_r : ¬ (row.incarnation.timers.persist.val ≤ eff2.val ∧ row.incarnation.timers.persist.val < seq.FAR.val) := fun hr =>
          by simp [hr] at hnot_ap
        have hlt_far : row.incarnation.timers.persist.val < seq.FAR.val := by
          have hb := TcpLayerTopTimersTickRow.u64_val_le_far row.incarnation.timers.persist
          have hne_v : row.incarnation.timers.persist.val ≠ seq.FAR.val := fun hv => hne_far (UScalar.eq_of_val_eq hv)
          omega
        omega
    have ht_pre_p : (TcpEffect.holdTimers self1 room eff2).retransmit = self1.incarnation.timers.retransmit ∧
        (TcpEffect.holdTimers self1 room eff2).ack = self1.incarnation.timers.ack ∧
        (TcpEffect.holdTimers self1 room eff2).time_wait = self1.incarnation.timers.time_wait ∧
        (TcpEffect.holdTimers self1 room eff2).idle = self1.incarnation.timers.idle ∧
        (eff.val < seq.FAR.val → eff.val < (TcpEffect.holdTimers self1 room eff2).persist.val) := by
      obtain ⟨_, _, _, _, _, persistLater⟩ := hs1_p
      let stampOn := match self1.incarnation.agreed.stamps with | .Off => false | .On => true
      let short := stampOn && (decide (room = 0#u64) || decide (room < self1.incarnation.agreed.send_mss))
      have timerEq : TcpEffect.holdTimers self1 room eff2 =
          if short then { self1.incarnation.timers with
              persist := if core.num.U64.saturating_add eff2 1#u64 < self1.incarnation.timers.persist then
                  core.num.U64.saturating_add eff2 1#u64
                else self1.incarnation.timers.persist }
            else self1.incarnation.timers := rfl
      rw [timerEq]
      by_cases adjust : short = true
      · simp only [adjust, ↓reduceIte]
        refine ⟨True.intro, True.intro, True.intro, True.intro, fun hlt => ?_⟩
        have hnext_gt : eff.val < (core.num.U64.saturating_add eff2 1#u64).val := by
          rw [core.num.U64.saturating_add_val_eq]
          have hu64 : UScalar.max UScalarTy.U64 = seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
          have h1u : (1#u64).val = 1 := rfl
          rw [hu64]; omega
        split
        · exact hnext_gt
        · exact persistLater hlt
      · simp only [adjust, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, True.intro, True.intro, True.intro, persistLater⟩
    refine ⟨hs1_p.1, fun hlt => ?_, fun hne => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h4_gt hlt
      have h5 := ht_pre_p.2.2.2.2 hlt
      rw [ht_wake, ht_pre_p.1, ht_pre_p.2.1, ht_pre_p.2.2.1, ht_pre_p.2.2.2.1,
        hs1_p.2.1, hs1_p.2.2.1, hs1_p.2.2.2.1, hs1_p.2.2.2.2.1]
      omega
    · rw [ht_eq, ht_pre_p.2.1, hs1_p.2.2.1] at hne ⊢
      exact hack_gt hne

/-- What `tick_quiet_timers` proves of a row ticked at `eff`, and what the plan step of
`Tcp.offer` needs of the row it plans to leave it quiet. -/
def RowTickedQuiet {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (eff : U64) (row1 : conn.Conn B E) : Prop :=
  (row1.incarnation.timers.ack ≠ seq.FAR → eff.val < row1.incarnation.timers.ack.val) ∧
  (eff.val < seq.FAR.val →
    eff.val < row1.incarnation.timers.retransmit.val ∧
    eff.val < row1.incarnation.timers.ack.val ∧
    eff.val < row1.incarnation.timers.time_wait.val ∧
    eff.val < row1.incarnation.timers.idle.val ∧
    (eff.val < row1.incarnation.timers.persist.val ∨
      (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
        (row1.incarnation.state = .Established ∨ row1.incarnation.state = .FinWait1 ∨ row1.incarnation.state = .FinWait2 ∨
          row1.incarnation.state = .CloseWait ∨ row1.incarnation.state = .Closing ∨ row1.incarnation.state = .LastAck) ∧
        ∃ u, conn.Conn.unsent bR bM eR eM row1 = ok u ∧ TcpEffect.waitsWith row1 u = true))) ∧
  (HasFourTuple row1.incarnation.state → 1000 ≤ row1.incarnation.rtt.rto.val) ∧
  (HasFourTuple row1.incarnation.state →
    row1.incarnation.agreed.send_mss.val +
      (match row1.incarnation.agreed.stamps with | .On => 12 | .Off => 0) + 20 ≤ 65515) ∧
  (row1.incarnation.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
  row1.incarnation.timers.wake.val =
    min row1.incarnation.timers.retransmit.val
      (min row1.incarnation.timers.ack.val
        (min row1.incarnation.timers.time_wait.val
          (min row1.incarnation.timers.persist.val row1.incarnation.timers.idle.val)))

abbrev TickedQuiet (eff : U64) (row : conn.Conn Bf Rn) : Prop :=
  RowTickedQuiet mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst eff row

/-- A closed row with all timers cleared is quiet at any clock. -/
theorem rowTickedQuiet_of_closed {B E : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {eff : U64} {row : conn.Conn B E}
    (hs : row.incarnation.state = .Closed) (ht : row.incarnation.timers = conn.Timers.NONE) :
    RowTickedQuiet bR bM eR eM eff row := by
  unfold RowTickedQuiet
  rw [ht, hs]
  refine ⟨fun hne => ?_, fun hlt => ?_, fun hft => by simp [HasFourTuple] at hft,
    fun hft => by simp [HasFourTuple] at hft, fun hne => (hne rfl).elim, by simp [conn.Timers.NONE_eq]⟩
  · exact (hne (by simp [conn.Timers.NONE_eq])).elim
  · simp only [conn.Timers.NONE_eq]
    exact ⟨hlt, hlt, hlt, hlt, Or.inl hlt⟩

/-- A row `close_row` closed is quiet at any time: it has no timers and no four-tuple. -/
theorem closed_tickedQuiet (eff : U64) (r r' : conn.Conn Bf Rn)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok r') :
    TickedQuiet mem eff r' := by
  obtain ⟨rs, row1, _, hcl', hrow1, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst r
  rw [hcl'] at hcl
  have e := ok_inj hcl
  subst e
  have ht : row1.incarnation.timers = conn.Timers.NONE := by rw [hrow1]
  have hs : row1.incarnation.state = conn.State.Closed := by rw [hrow1]
  exact rowTickedQuiet_of_closed hs ht

theorem idle_plan_frame
    (row after : conn.Conn Bf Rn) (now : U64) (lowered : Bool)
    (run : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (lowered, after)) :
    ∃ cwnd cc,
      after = { row with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
      cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
      lowered = decide (cwnd < row.incarnation.congestion.cwnd) ∧
      (lowered = true → ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
        cwnd.val = limit.val) := by
  have clamp {limit cwnd : U64}
      (window : congestion.initial_window row.incarnation.congestion.mss = ok limit)
      (minRun : seq.min64 limit row.incarnation.congestion.cwnd = ok cwnd) :
      cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
      (cwnd < row.incarnation.congestion.cwnd →
        ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
          cwnd.val = limit.val) := by
    have hmin := TcpEffect.min64_val minRun
    refine ⟨by rw [hmin]; exact Nat.min_le_right _ _, ?_⟩
    intro decreased
    exact ⟨limit, window, by have : cwnd.val < row.incarnation.congestion.cwnd.val := decreased; omega⟩
  generalize hres : (lowered, after) = res at run
  match (TcpEffect.restart_after_idle_effect _ _ _ _ row now res).mp run with
  | .reno (restart_ok := hrest) .. =>
    obtain ⟨hl, ha⟩ := Prod.mk.inj hres
    cases (TcpEffect.Congestion.idle_restart_effect _ _ _ _).mp hrest with
    | @restarted _ cwnd _ hlimit minimum =>
      have ⟨bounded, clamp'⟩ := clamp hlimit minimum
      refine ⟨cwnd, row.incarnation.cc, ha, bounded, hl, fun yes => ?_⟩
      exact clamp' (of_decide_eq_true (hl.symm.trans yes))
    | kept _ =>
      refine ⟨row.incarnation.congestion.cwnd, row.incarnation.cc, ?_, Nat.le_refl _, hl,
        fun yes => (Nat.lt_irrefl _ (of_decide_eq_true (hl.symm.trans yes))).elim⟩
      rw [ha]
  | .cubic (c := cong) (cb := cb) (restart_ok := hrest) .. =>
    obtain ⟨hl, ha⟩ := Prod.mk.inj hres
    generalize hcres : (cong, cb) = cres at hrest
    cases (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mp hrest with
    | @restarted _ cwnd _ hlimit minimum =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcres
      have ⟨bounded, clamp'⟩ := clamp hlimit minimum
      refine ⟨cwnd, { cubic := _ }, ha, bounded, hl, fun yes => ?_⟩
      exact clamp' (of_decide_eq_true (hl.symm.trans yes))
    | kept _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcres
      refine ⟨row.incarnation.congestion.cwnd, { cubic := row.incarnation.cc.cubic }, ?_,
        Nat.le_refl _, hl, fun yes => (Nat.lt_irrefl _ (of_decide_eq_true (hl.symm.trans yes))).elim⟩
      rw [ha]

theorem idle_retry_frame
    (row after : conn.Conn Bf Rn) (now : U64)
    (run : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (true, after)) :
    ∃ cwnd cc limit,
      after = { row with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
      congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
      cwnd.val = limit.val ∧ cwnd.val < row.incarnation.congestion.cwnd.val := by
  obtain ⟨cwnd, cc, frame, _, reduced, clamp⟩ := idle_plan_frame mem row after now true run
  obtain ⟨limit, hlimit, atLimit⟩ := clamp rfl
  exact ⟨cwnd, cc, limit, frame, hlimit, atLimit, of_decide_eq_true reduced.symm⟩

theorem cycDist_step_q (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist; split at hat1 <;> (subst hat1; split <;> split <;> omega)

/-- `offerTail` returning `none` leaves the owed queue as it was.
-/
private theorem offerTail_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (none, s1)) :
    s1.owed = s.owed := by
  unfold offerTail at h
  split at h
  · obtain ⟨⟨_, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [TcpEffect.Tcp.offer_reset_eq] at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
      · obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hst_o : s_st.owed = s.owed := by
          rw [TcpLayerStepClock.step_clock_clockAt] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst); unfold stepped; split <;> rfl
        obtain ⟨o_r, _, _, hmut_r⟩ := hRows.1 s_st.rows at_
        rw [hmut_r, bind_ok] at h; simp only [uncurry_apply_pair] at h
        cases o_r with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact hst_o
        | some rr =>
          dsimp only at h
          cases hr_rr : rr.reset with
          | None => rw [hr_rr] at h; dsimp only at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact hst_o
          | Owed _ _ _ _ _ _ _ =>
            rw [hr_rr] at h; dsimp only at h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨o1, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            cases (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl

/-- `Tcp.offer_after_tick` returning `none` leaves the owed queue as it was. -/
private theorem offer_after_tick_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    s1.owed = s0.owed := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s0.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
  | some row =>
    obtain ⟨⟨⟨_, _⟩, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨b1, _, h⟩ := bind_ok_inv h
    let self1 : Tcp M Bf Rn Rw Ow :=
      { s0 with rows := t, reports_owed := b, advice_owed := b1, clock := eff }
    obtain ⟨o2, back2, _, hmut2⟩ := hRows.1 t at_
    rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o2 with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
    | some row2 => exact offerTail_none_owed mem hRows self1 s1 at_ now row2 back2 h

/-- `Tcp.offer` returning `none` leaves the owed queue as it was. -/
theorem offer_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    s1.owed = s.owed := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
  | some row =>
    by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, _, h⟩ := bind_ok_inv h
      by_cases hle : row.incarnation.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        exact offer_after_tick_none_owed mem hRows ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff h
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_none_owed mem hRows s s1 at_ now row back0 h
    · simp only [hwfar, ↓reduceIte] at h
      exact offerTail_none_owed mem hRows s s1 at_ now row back0 h

def PlanRowRetains (after row : conn.Conn Bf Rn) (code : U8) : Prop :=
  after.incarnation.ecn = row.incarnation.ecn ∧
    after.incarnation.cold_mask = row.incarnation.cold_mask ∧
    (code ≠ PLAN_AGAIN → user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
      after.incarnation.congestion = row.incarnation.congestion) ∧
    after.incarnation.user_timeout_at = row.incarnation.user_timeout_at

theorem walkRow_clears_deferred (r : conn.Conn Bf Rn) :
    ((TcpLayerTopTimersDeferred.walkRow true r).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
  simp only [↓reduceIte]
  split
  · have hbit : ((r.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq; intro k hk
      simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases (conn.COLD_DEFERRED.bv[k]'hk) <;> simp
    have hv := congrArg BitVec.toNat hbit
    change ((r.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val = 0 at hv
    rw [UScalar.val_and] at hv; exact hv
  · rename_i h0
    simpa [bne_iff_ne, UScalar.val_and] using h0

end QuietHost

/-- `¬ r.Due (l ++ es) (r.clock l now)` for `tcpHostForm` (whose `Due` is `False`). -/
theorem prepare_none_not_due {config : memory.Config} {key : Std.Array U8 32#usize}
    (l es : List (CallsEv Msg)) (now : U64) :
    ¬ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Due (l ++ es)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :=
  fun h => h

#print axioms prepare_none_not_due

end TcpLayerTopTimersQuiet
