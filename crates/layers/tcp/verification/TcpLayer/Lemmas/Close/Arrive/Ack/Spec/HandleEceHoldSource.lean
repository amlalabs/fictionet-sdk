import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Arrive.HandleEce

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Total spec for `arrive.Conn.handle_ece`, exposing the exact struct-update shape
and preserving `CongestionWf`, `COLD_DEFERRED`, `ColdMaskSound`, and timer wake. The
retransmission timer is kept or armed at now + RTO (saturating). An already
finite timer can only be extended. -/
theorem handle_ece_total_frame_spec (c : conn.Conn B E) (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (tm : conn.Timers) (cg : congestion.Congestion)
      (ecn' : conn.EcnState) (cb : congestion.Cubic),
      let c' : conn.Conn B E :=
        { c with
          incarnation.cold_mask := cm, incarnation.timers := tm, incarnation.congestion := cg,
          incarnation.ecn := ecn', incarnation.cc := { c.incarnation.cc with cubic := cb } }
      arrive.Conn.handle_ece iR iM eR eM c = ok c' ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (ColdMaskSound c → ColdMaskSound c') ∧
      tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      (tm.retransmit = c.incarnation.timers.retransmit ∨
       tm.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.incarnation.timers) ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
        c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) ∧ EceAckFrame c.incarnation.congestion cg := by
  have hmss : c.incarnation.congestion.mss.val ≤ 65535 := hwf.1
  have hde := TcpLayerTier1.eceDataEnd_read c.incarnation.send
  by_cases hguard : (((c.incarnation.send.una = c.incarnation.send.iss) || (c.incarnation.send.una < c.incarnation.ecn.reduced_until)) || (TcpLayerTier1.eceDataEnd c.incarnation.send <= c.incarnation.ecn.reduced_until)) = true
  · exact ⟨c.incarnation.cold_mask, c.incarnation.timers, c.incarnation.congestion, c.incarnation.ecn, c.incarnation.cc.cubic,
      (TcpEffect.handle_ece_effect iR iM eR eM c c).mpr
        (.guarded hde (by simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hguard)),
      hwf, rfl, id, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
      fun _ => Nat.le_refl _, TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _⟩
  · have hguard_not :
        ¬ (c.incarnation.send.una = c.incarnation.send.iss ∨
          c.incarnation.send.una < c.incarnation.ecn.reduced_until ∨
          TcpLayerTier1.eceDataEnd c.incarnation.send ≤ c.incarnation.ecn.reduced_until) := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hguard
    have hnot_iss : c.incarnation.send.una ≠ c.incarnation.send.iss := fun h => hguard_not (Or.inl h)
    have hpast : c.incarnation.ecn.reduced_until ≤ c.incarnation.send.una :=
      Nat.le_of_not_lt fun h => hguard_not (Or.inr (Or.inl h))
    have hmore : c.incarnation.ecn.reduced_until < TcpLayerTier1.eceDataEnd c.incarnation.send :=
      Nat.lt_of_not_le fun h => hguard_not (Or.inr (Or.inr h))
    obtain ⟨flight, hfl, _⟩ : ∃ fl, congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl ∧
        fl.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
      rw [TcpEffect.Congestion.flight_eq]; exact seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    by_cases hle : c.incarnation.congestion.cwnd ≤ c.incarnation.congestion.mss
    · set c_ecn := TcpEffect.handleEceHold c (TcpLayerTier1.eceDataEnd c.incarnation.send)
      set at_ := core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)
      have hrto_eq : TcpEffect.rtoMs c = TcpEffect.rtoMs c_ecn := rfl
      have hself1 : ∃ tm : conn.Timers,
          TcpEffect.HandleEceHoldTimer iR iM eR eM c (TcpLayerTier1.eceDataEnd c.incarnation.send)
            { c_ecn with incarnation.timers := tm } ∧
          tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
          tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
          (tm.retransmit = c.incarnation.timers.retransmit ∨ tm.retransmit = at_) ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.incarnation.timers) ∧
          (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
            c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) := by
        by_cases hrt : (((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)) = true
        · have hwv := TcpEffect.wakeOf_val { c.incarnation.timers with retransmit := at_ }
          set w := TcpEffect.wakeOf { c.incarnation.timers with retransmit := at_ }
          have hset : conn.Conn.set_retransmit iR iM eR eM c_ecn at_ =
              ok { c_ecn with incarnation.timers := { c.incarnation.timers with retransmit := at_, wake := w } } :=
            conn.Conn.set_retransmit_eq iR iM eR eM _ _
          have hcond : (c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
              c.incarnation.timers.retransmit < at_ := by
            rcases (Bool.or_eq_true _ _).mp hrt with hb | hl
            · obtain ⟨hf, hh⟩ := (Bool.and_eq_true _ _).mp hb
              cases hhold : c.incarnation.ecn.timer_hold
              · exact Or.inl ⟨of_decide_eq_true hf, rfl⟩
              · simp [hhold] at hh
            · exact Or.inr (of_decide_eq_true hl)
          refine ⟨{ c.incarnation.timers with retransmit := at_, wake := w },
            .rearm hcond hset, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl hwv, ?_⟩
          intro running
          rcases hcond with ⟨far, notHeld⟩ | later
          · rcases running with finite | held
            · exact (finite far).elim
            · rw [notHeld] at held; cases held
          · exact Nat.le_of_lt later
        · have hno : (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) ∧
              at_ ≤ c.incarnation.timers.retransmit := by
            refine ⟨?_, Nat.le_of_not_lt fun hlt => hrt ((Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hlt)))⟩
            cases hhold : c.incarnation.ecn.timer_hold
            · exact Or.inl fun hfar => hrt (by simp [hfar, hhold])
            · exact Or.inr rfl
          exact ⟨c.incarnation.timers, .keep hno, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl,
            fun _ => Nat.le_refl _⟩
      obtain ⟨tm, htimer, hta, httw, htp, hti, htrt, htwk, hdeadline⟩ := hself1
      let s1 : conn.Conn B E := { c_ecn with incarnation.timers := tm }
      have halg_ex : ∃ newSs,
          TcpEffect.HandleEceMinCwndCc c s1 flight newSs ∧
          newSs.val ≤ c.incarnation.congestion.ssthresh.val := by
        cases halg : c.settings.algorithm
        · obtain ⟨th, hth, _⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          refine ⟨_, .reno halg hth, ?_⟩
          rw [TcpEffect.lesser_val, TcpEffect.lesser_val]; omega
        · obtain ⟨c1, cb1, hce, _⟩ := cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          refine ⟨_, .cubic halg hce, ?_⟩
          rw [TcpEffect.lesser_val]; omega
      obtain ⟨i1, hcc, hss_le⟩ := halg_ex
      let cg1 : congestion.Congestion := { c.incarnation.congestion with ssthresh := i1, round_end := c.incarnation.send.max }
      let s2 := TcpEffect.handleEceMinCwndPreRefresh s1 i1
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      have hrun : arrive.Conn.handle_ece iR iM eR eM c = ok { s2 with incarnation.cold_mask := cm } :=
        (TcpEffect.handle_ece_effect iR iM eR eM c _).mpr
          (.minCwnd hde hnot_iss hpast hmore hfl hle htimer hcc hcm)
      refine ⟨cm, tm, cg1, c_ecn.incarnation.ecn, c.incarnation.cc.cubic, ?_, hwf, hdef, fun _ => hsound,
        hta, httw, htp, hti, htrt, htwk, rfl, rfl, hdeadline,
        { mss_kept := rfl, recover_kept := rfl, recovery_kept := rfl, duplicate_acks_kept := rfl,
          cwnd_le := le_rfl, ssthresh_le := hss_le, repair_kept := rfl }⟩
      simpa [s2, s1, c_ecn, cg1, TcpEffect.handleEceMinCwndPreRefresh, TcpEffect.handleEceHold] using hrun
    · have hgt : c.incarnation.congestion.mss < c.incarnation.congestion.cwnd := Nat.lt_of_not_le hle
      have halg_ex : ∃ cg1 cc1,
          TcpEffect.HandleEceAboveMssCc c flight cg1 cc1 ∧
          cg1.mss = c.incarnation.congestion.mss ∧
          cg1.recover = c.incarnation.congestion.recover ∧
          cg1.recovery = c.incarnation.congestion.recovery ∧
          cg1.duplicate_acks = c.incarnation.congestion.duplicate_acks ∧
          cg1.cwnd.val ≤ c.incarnation.congestion.cwnd.val ∧
          cg1.ssthresh.val ≤ c.incarnation.congestion.ssthresh.val ∧
          cg1.repair = c.incarnation.congestion.repair ∧
          CongestionWf cg1 cc1.cubic := by
        cases halg : c.settings.algorithm
        · obtain ⟨half, hhalf, hhalfv⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
          obtain ⟨th, hth, _⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          refine ⟨_, _, .reno halg hhalf hth, rfl, rfl, rfl, rfl, ?_, ?_, rfl, hwf⟩
          · rw [TcpEffect.greater_val, hhalfv]
            exact max_le (Nat.div_le_self _ _) (Nat.le_of_lt hgt)
          · rw [TcpEffect.lesser_val, TcpEffect.lesser_val]; omega
        · obtain ⟨c1, cb1, hce, hm_eq, hr_eq, hrec, repair, _, hdup⟩ :=
            cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          refine ⟨_, _, .cubic halg hce, hm_eq, hr_eq, hrec, hdup, ?_, ?_, repair,
            by dsimp only; rw [hm_eq, hr_eq]; exact ⟨hwf.1, hwf.2.1, hwf.2.2⟩⟩
          · rw [TcpEffect.lesser_val]; omega
          · rw [TcpEffect.lesser_val]; omega
      obtain ⟨cg1, cc1, hcc, hm_eq, hr_eq, hrec_eq, hdup_eq, hcw_le, hss_le, hrep, hwf'⟩ := halg_ex
      let s2 := TcpEffect.handleEceAboveMssPreRefresh c (TcpLayerTier1.eceDataEnd c.incarnation.send) cg1 cc1
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      have hrun : arrive.Conn.handle_ece iR iM eR eM c = ok { s2 with incarnation.cold_mask := cm } :=
        (TcpEffect.handle_ece_effect iR iM eR eM c _).mpr
          (.aboveMss hde hnot_iss hpast hmore hfl hgt hcc hcm)
      refine ⟨cm, c.incarnation.timers, cg1, s2.incarnation.ecn, cc1.cubic, ?_, hwf',
        hdef, fun _ => hsound, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
        fun _ => Nat.le_refl _, {
          mss_kept := hm_eq, recover_kept := hr_eq, recovery_kept := hrec_eq,
          duplicate_acks_kept := hdup_eq, cwnd_le := hcw_le, ssthresh_le := hss_le, repair_kept := hrep }⟩
      cases cc1
      simpa [s2, TcpEffect.handleEceAboveMssPreRefresh] using hrun

theorem handle_ece_hold_source {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (wellFormed : CongestionWf x.congestion x.cc.cubic)
    (held : d.ecn.timer_hold = true) (far : d.timers.retransmit = seq.FAR) :
    EcnHoldSource x := by
  obtain ⟨cm, tm, cg, ecn, cb, chosen, _, _, _, _, _, _, _, timer, _, _, _, _, _⟩ :=
    handle_ece_total_frame_spec iR iM eR eM x wellFormed
  rw [run] at chosen
  obtain rfl := TcpLayerArrive.ok_inj chosen
  change tm.retransmit = seq.FAR at far
  rcases timer with kept | allocated
  · have oldFar := kept.symm.trans far
    by_cases previous : x.ecn.timer_hold = true
    · exact Or.inl ⟨previous, Or.inl oldFar⟩
    · have off : x.ecn.timer_hold = false := Bool.eq_false_iff.mpr previous
      rcases (handle_ece_hold run).2.2 held with already | ⟨outside, small⟩
      · exact (previous already).elim
      · obtain ⟨_, cut, same⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM x _ run
        have lower : x.ecn.reduced_until.val ≤ x.send.una.val := by omega
        have upper : x.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd x.send).val := by omega
        have hne : x.incarnation.send.una ≠ x.incarnation.send.iss := fun hi => by
          have hd := same hi
          rw [hd] at held
          rw [held] at off
          cases off
        obtain ⟨_, rto, rtoRun, set, _⟩ := (cut hne lower upper).2.2.1 small
        rw [TcpEffect.rto_ms_eq] at rtoRun
        obtain rfl := TcpLayerArrive.ok_inj rtoRun
        have deadline := (set (Or.inl ⟨oldFar, off⟩)).1
        exact Or.inr (deadline.symm.trans far)
  · exact Or.inr (allocated.symm.trans far)

/-- `handle_ece` leaves the hold as it was, or the hold stands and runs to `holdEndFrom`: one RTO
after now, or the end of an older hold that is later. -/
theorem handle_ece_hold_end {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    (d.ecn.timer_hold = x.ecn.timer_hold ∧ d.ecn.hold_end = x.ecn.hold_end) ∨
      (d.ecn.timer_hold = true ∧ d.ecn.hold_end = TcpEffect.holdEndFrom x.ecn
        (core.num.U64.saturating_add x.now (TcpEffect.rtoMs x))) := by
  cases (TcpEffect.handle_ece_effect iR iM eR eM x d).mp run with
  | guarded => exact Or.inl ⟨rfl, rfl⟩
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    refine Or.inr ?_
    cases timer with
    | rearm _ set =>
      rw [conn.Conn.set_retransmit_eq] at set
      cases TcpLayerArrive.ok_inj set
      exact ⟨rfl, rfl⟩
    | keep => exact ⟨rfl, rfl⟩
  | aboveMss _ _ _ _ _ _ _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    exact Or.inl ⟨rfl, rfl⟩

/-- A reaction at one segment of window starts the hold (RFC 3168 section 6.1.2). -/
theorem handle_ece_hold_end_at_one_segment {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (reacted : d.ecn.reduced_until ≠ x.ecn.reduced_until)
    (oneSegment : x.congestion.cwnd.val ≤ x.congestion.mss.val) :
    d.ecn.hold_end = TcpEffect.holdEndFrom x.ecn
      (core.num.U64.saturating_add x.now (TcpEffect.rtoMs x)) := by
  cases (TcpEffect.handle_ece_effect iR iM eR eM x d).mp run with
  | guarded => exact absurd rfl reacted
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    cases timer with
    | rearm _ set =>
      rw [conn.Conn.set_retransmit_eq] at set
      cases TcpLayerArrive.ok_inj set
      rfl
    | keep => rfl
  | aboveMss _ _ _ _ _ larger => exact absurd larger (Nat.not_lt.mpr oneSegment)

/-- A `handle_ece` that left the end of the last reduction where it was did nothing: a reaction
moves it to the end of the data sent. -/
theorem handle_ece_kept {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (same : d.ecn.reduced_until = x.ecn.reduced_until) : d = x := by
  obtain ⟨early, cut, initial⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM x _ run
  by_cases first : x.incarnation.send.una = x.incarnation.send.iss
  · exact initial first
  · refine early ?_
    by_contra later
    obtain ⟨past, more⟩ := not_or.mp later
    obtain ⟨-, moved, -⟩ := cut first (Nat.le_of_not_lt past) (Nat.lt_of_not_le more)
    exact more (congrArg UScalar.val (moved.symm.trans same)).le

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec
end TcpLayerTopCloseArriveAckSpec
