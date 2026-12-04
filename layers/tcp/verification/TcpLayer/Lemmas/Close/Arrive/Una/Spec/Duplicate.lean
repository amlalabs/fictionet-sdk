import TcpLayer.Lemmas.Close.Arrive.CcSpec
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Recovery
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Cold.Mask
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps
/-! # TcpLayerTopCloseArriveUnaSpec: duplicate_total_spec -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `duplicate`'s Limited Transmit credit step: one more credit when granted; otherwise kept,
or ended under SACK by a duplicate ACK without new SACK information (RFC 6675 section 2). -/
theorem limited_credit_total3 (mask credit : U8) (grant newSack : Bool)
    (room : grant = true → credit < 2#u8) (sack : conn.Sack) :
    ∃ mask' credit' : U8,
      (if grant then do
        let credit' ← credit + 1#u8
        let mask' ← lift (mask ||| conn.COLD_LIMITED)
        ok (mask', sack, credit')
      else do
        let keep ← match sack with
          | conn.Sack.Off => ok true
          | conn.Sack.On => ok false
        let credit' ← if keep || newSack then ok credit else ok 0#u8
        ok (mask, sack, credit')) = ok (mask', sack, credit') ∧
      (mask'.val &&& conn.COLD_TX.val) = (mask.val &&& conn.COLD_TX.val) ∧
      (mask'.val &&& conn.COLD_RX.val) = (mask.val &&& conn.COLD_RX.val) ∧
      (mask'.val &&& conn.COLD_DEFERRED.val) = (mask.val &&& conn.COLD_DEFERRED.val) := by
  cases grant
  · cases sack <;> cases newSack
    · exact ⟨mask, credit, by simp, rfl, rfl, rfl⟩
    · exact ⟨mask, credit, by simp, rfl, rfl, rfl⟩
    · exact ⟨mask, 0#u8, by simp, rfl, rfl, rfl⟩
    · exact ⟨mask, credit, by simp, rfl, rfl, rfl⟩
  · obtain ⟨mask', credit', run, tx, rx, deferred⟩ := limited_credit_total mask credit true room
    refine ⟨mask', credit', ?_, tx, rx, deferred⟩
    simp only [↓reduceIte] at run ⊢
    obtain ⟨next, added, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    simp only [added, bind_ok, lift] at run ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj run)
    rfl

theorem duplicate_total_cap_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block newSack : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.incarnation.send.una.val)
    (huna_lt_max : c.incarnation.send.una.val < c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block newSack =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      ecn'.timer_hold = c.incarnation.ecn.timer_hold ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.incarnation.send.una ∧ sc.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cg.mss = c.incarnation.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.settings.algorithm cg.ssthresh.val c.incarnation.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.incarnation.karn.active) ∧
      (DuplicateFirstGuard c window → PrevLossCap c = true → PreviousLossCapOutcome c cg) ∧
      cg.repair = c.congestion.repair ∧
      (¬ DuplicateFirstGuard c window →
        cg.recover = c.congestion.recover ∧ cg.recovery = c.congestion.recovery) ∧
      cg.mss = c.congestion.mss ∧
      (¬ DuplicateFirstGuard c window → c.congestion.recovery ≠ .Fast →
        rs = c.incarnation.resend ∧
        sc.timer_resent_end = c.incarnation.send_cold.timer_resent_end) ∧
      (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        cg.mss.val ≤ cg.ssthresh.val ∧
        (c.congestion.mss.val ≤ c.congestion.cwnd.val → cg.mss.val ≤ cg.cwnd.val)) := by
  let fast := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases c.incarnation.congestion.recovery <;> rfl
  have roundRun : ∃ segments : U64,
      (if fast then arrive.Conn.ep_round_check iR iM eR eM c false else ok c) =
        ok { c with incarnation.send_cold.ep_seg_sent := segments } := by
    cases isFast : fast
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, rfl⟩
    · exact ep_round_check_total iR iM eR eM c false
  obtain ⟨segments, hround⟩ := roundRun
  let rounded := { c with incarnation.send_cold.ep_seg_sent := segments }
  have roundedSound : ColdMaskSound rounded :=
    coldMaskSound_of_fields hcms rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl id rfl rfl
  by_cases hskip : (¬ c.incarnation.has_rx_ack_window) || (c.incarnation.last_rx_ack_window != window)
  · have notFirst : ¬ DuplicateFirstGuard c window := by
      intro guard
      simp [guard.1, guard.2.1] at hskip
    have hskipRounded : ((¬ rounded.incarnation.has_rx_ack_window) ||
        (rounded.incarnation.last_rx_ack_window != window)) = true := hskip
    have route : ∀ row,
        (do
          let (repair, sack) ← match rounded.incarnation.congestion.repair with
            | .Partial => ok (congestion.Repair.Partial, false)
            | .Sack => ok (congestion.Repair.Sack, true)
          let ready := { rounded with incarnation.congestion.repair := repair }
          if fast && sack then arrive.Conn.sack_recovery iR iM eR eM ready else ok ready) = ok row →
        arrive.Conn.duplicate iR iM eR eM c window ece_block newSack = ok row := by
      intro row continued
      unfold arrive.Conn.duplicate
      refine (congrArg (fun x => Std.bind x _) recoveryCase).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) hround).trans ?_
      rw [bind_ok]
      change (if ((¬ rounded.incarnation.has_rx_ack_window) ||
          (rounded.incarnation.last_rx_ack_window != window)) = true then _ else _) = _
      simp only [hskipRounded, ↓reduceIte]
      exact continued
    cases hrepair : c.incarnation.congestion.repair with
    | Partial =>
      exact ⟨rounded.incarnation.cold_mask, rounded.incarnation.resend, rounded.incarnation.congestion,
        rounded.incarnation.karn.active, rounded.incarnation.ecn, rounded.incarnation.send_cold,
        rounded.incarnation.cc.cubic, route _ (by simp [rounded, hrepair, bind_ok]; rw [← hrepair]), hwf, rfl, roundedSound,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, hrepair, fun _ => ⟨rfl, rfl⟩, rfl,
        (fun _ _ => ⟨rfl, rfl⟩), fun ss => ⟨ss, id⟩⟩
    | Sack =>
      cases isFast : fast
      · exact ⟨rounded.incarnation.cold_mask, rounded.incarnation.resend, rounded.incarnation.congestion,
          rounded.incarnation.karn.active, rounded.incarnation.ecn, rounded.incarnation.send_cold,
          rounded.incarnation.cc.cubic, route _ (by simp [rounded, hrepair, isFast, bind_ok]; rw [← hrepair]), hwf, rfl, roundedSound,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, hrepair, fun _ => ⟨rfl, rfl⟩, rfl,
          (fun _ _ => ⟨rfl, rfl⟩), fun ss => ⟨ss, id⟩⟩
      · obtain ⟨resend, cwnd, room, responded, _, _, floor⟩ :=
          sack_recovery_total_spec iR iM eR eM lwE rounded hsacked (Nat.le_of_lt huna_lt_max) hmax_lim hwf
        let final : conn.Conn B E := { rounded with
          incarnation.resend := resend
          incarnation.congestion.cwnd := cwnd
          incarnation.send_cold.room := room
          incarnation.send_cold.sack_resent := 0#u64 }
        have sound : ColdMaskSound final :=
          coldMaskSound_of_fields roundedSound rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl id rfl rfl
        exact ⟨final.incarnation.cold_mask, resend, final.incarnation.congestion,
          final.incarnation.karn.active, final.incarnation.ecn, final.incarnation.send_cold,
          final.incarnation.cc.cubic, route _ (by
            have repairEq : rounded.incarnation.congestion.repair = .Sack := hrepair
            simp only [repairEq, bind_ok, uncurry_apply_pair, isFast, Bool.and_self, ↓reduceIte]
            have ready : { rounded with incarnation.congestion.repair := .Sack } = rounded := by
              rw [← repairEq]
            rw [ready]
            exact responded),
          hwf, rfl, sound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, hrepair, fun _ => ⟨rfl, rfl⟩, rfl,
          (fun _ notFast => absurd (by
            revert isFast; dsimp only [fast]; cases h : c.incarnation.congestion.recovery <;> simp [h] at notFast ⊢) notFast),
          fun ss => ⟨ss, fun cw => (le_min cw ss).trans floor⟩⟩
  · have hsk : c.incarnation.has_rx_ack_window = true ∧ c.incarnation.last_rx_ack_window = window := by
      revert hskip
      cases c.incarnation.has_rx_ack_window <;> by_cases hw : c.incarnation.last_rx_ack_window = window <;> simp [hw]
    obtain ⟨fl, hfl, hflv⟩ := seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    have hflight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl := by unfold congestion.flight; exact hfl
    set was_fast : Bool := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
    obtain ⟨limitedFlight, limitedRun, limitedValue⟩ :=
      seq_sub0_spec fl c.incarnation.send_cold.limited_sent
    let lossFlight :=
      if (!was_fast) && (c.incarnation.congestion.duplicate_acks = 2#u64) then limitedFlight else fl
    have lossInput :
        (if (!was_fast) && (c.incarnation.congestion.duplicate_acks = 2#u64) then do
          let bytes ← seq.sub0 fl c.incarnation.send_cold.limited_sent
          ok (rounded.incarnation.send_cold, bytes)
        else ok (rounded.incarnation.send_cold, fl)) = ok (rounded.incarnation.send_cold, lossFlight) := by
      unfold lossFlight
      split <;> simp [limitedRun, bind_ok]
    have firstLossValue (guard : DuplicateFirstGuard c window) :
        lossFlight.val =
          c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val := by
      have nonFast : was_fast = false := by
        dsimp only [was_fast]
        cases recovery : c.incarnation.congestion.recovery
        · rfl
        · exact (guard.2.2.1 recovery).elim
        · rfl
      have third : c.incarnation.congestion.duplicate_acks = 2#u64 :=
        UScalar.eq_of_val_eq guard.2.2.2.1
      simp only [lossFlight, nonFast, Bool.not_false, Bool.true_and, third,
        decide_true, ↓reduceIte, limitedValue, hflv]
    have hdup : ∃ (cg1 : congestion.Congestion) (cb1 : congestion.Cubic) (res1 : conn.Resend),
        (match c.settings.algorithm with
         | congestion.Algorithm.Reno => do
             let (c2, r1) ← congestion.duplicate_ack { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
               lossFlight c.incarnation.send.una c.incarnation.send.max
             ok (c2, c.incarnation.cc, r1)
         | congestion.Algorithm.Cubic => do
             let (c2, cb, r1) ← congestion.cubic_duplicate_ack { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery }
               c.incarnation.cc.cubic lossFlight c.incarnation.send.una c.incarnation.send.max
             ok (c2, ({ cubic := cb } : conn.Cc), r1)) =
        ok (cg1, ({ cubic := cb1 } : conn.Cc), res1) ∧
        CongestionWf cg1 cb1 ∧
        ((match cg1.recovery with | .Fast => true | _ => false) = true →
          res1 = conn.Resend.First ∨ was_fast = true) ∧
        (cg1.recovery = .Timeout → c.incarnation.congestion.recovery = .Timeout) ∧
        (res1 = conn.Resend.First ↔ DupFirstGuard c.incarnation.congestion c.incarnation.send.una) ∧
        cg1.mss = c.incarnation.congestion.mss ∧ cg1.repair = c.congestion.repair ∧
        (res1 = conn.Resend.First →
          cg1.recovery = .Fast ∧ cg1.recover.val = c.incarnation.send.max.val - 1 ∧
          cg1.mss = c.incarnation.congestion.mss ∧ cg1.repair = c.incarnation.congestion.repair ∧
          cg1.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm) lossFlight.val c.incarnation.congestion.mss.val ∧
          cg1.cwnd.val = dupCwnd c.settings.algorithm cg1.ssthresh.val c.incarnation.congestion.mss.val) ∧
        (res1 ≠ conn.Resend.First →
          cg1.recover = c.congestion.recover ∧ cg1.recovery = c.congestion.recovery) ∧
        (res1 ≠ conn.Resend.First → cg1.ssthresh = c.congestion.ssthresh ∧
          min c.congestion.cwnd.val 1073725440 ≤ cg1.cwnd.val) := by
      have e : ({ c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } : congestion.Congestion).mss =
          c.incarnation.congestion.mss := rfl
      have hrec_wf : ∀ r : U64,
          (r = c.incarnation.congestion.recover ∨ r.val = c.incarnation.send.max.val - 1) →
          seq.CYCLE.val ≤ r.val ∧ r.val < seq.LIMIT.val := by
        intro r hr
        rcases hr with rfl | hr
        · exact ⟨hwf.2.1, hwf.2.2⟩
        · omega
      cases halg : c.settings.algorithm with
      | Reno =>
        obtain ⟨cg1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst, recoveryKept, quietFloor⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
            { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } lossFlight c.incarnation.send.una c.incarnation.send.max hwf.1
        have hfast_imp : (match cg1.recovery with | .Fast => true | _ => false) = true →
            res1 = conn.Resend.First ∨ was_fast = true := by
          intro hrf
          have hrf' : cg1.recovery = congestion.Recovery.Fast := by
            cases h : cg1.recovery <;> simp [h] at hrf; rfl
          rcases hfast_raw hrf' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp only [was_fast]; rw [h2])
        exact ⟨cg1, c.incarnation.cc.cubic, res1, by simp only [hd, bind_ok, uncurry_apply_pair],
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_imp, htimeout, hiff, hm1, hrep1,
          (fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            rw [e] at a4 a5
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, lossThreshold, Bool.false_eq_true, ↓reduceIte]),
          recoveryKept, quietFloor⟩
      | Cubic =>
        obtain ⟨cg1, cb1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst, recoveryKept, quietFloor⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
            { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } c.incarnation.cc.cubic lossFlight c.incarnation.send.una c.incarnation.send.max hwf.1
        have hfast_imp : (match cg1.recovery with | .Fast => true | _ => false) = true →
            res1 = conn.Resend.First ∨ was_fast = true := by
          intro hrf
          have hrf' : cg1.recovery = congestion.Recovery.Fast := by
            cases h : cg1.recovery <;> simp [h] at hrf; rfl
          rcases hfast_raw hrf' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp only [was_fast]; rw [h2])
        exact ⟨cg1, cb1, res1, by simp only [hd, bind_ok, uncurry_apply_pair],
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_imp, htimeout, hiff, hm1, hrep1,
          (fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            rw [e] at a4 a5
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, ↓reduceIte, Nat.mul_comm lossFlight.val 7]),
          recoveryKept, quietFloor⟩
    obtain ⟨cg1, cb1, res1, hdup_ok, hwf1, hfast_imp, htimeout, hiff1, mssFirst, repairFirst, hfirst1,
      recoveryFirst, quietFloor⟩ := hdup
    have firstFloor (ss : c.congestion.mss.val ≤ c.congestion.ssthresh.val) :
        c.congestion.mss.val ≤ cg1.ssthresh.val ∧
        (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg1.cwnd.val) := by
      by_cases enters : res1 = .First
      · obtain ⟨_, _, _, _, threshold, window⟩ := hfirst1 enters
        have minimum : c.congestion.mss.val ≤ cg1.ssthresh.val := by
          rw [threshold]
          change c.incarnation.congestion.mss.val ≤ _
          cases isCubic c.settings.algorithm <;> simp [lossThresholdFor, lossThreshold] <;> omega
        refine ⟨minimum, fun _ => ?_⟩
        rw [window]
        change c.incarnation.congestion.mss.val ≤ _
        have maxMss := hwf.1
        cases c.settings.algorithm <;> simp only [dupCwnd] <;> omega
      · obtain ⟨threshold, window⟩ := quietFloor enters
        have maxMss : c.congestion.mss.val ≤ 65535 := hwf.1
        exact ⟨threshold ▸ ss, fun cw => (le_min cw (by omega)).trans window⟩
    have hcg2 : ∃ cg2 : congestion.Congestion,
        (if ece_block then do
          let i ← seq.min64 cg1.cwnd c.incarnation.congestion.cwnd
          let i1 ← seq.min64 cg1.ssthresh c.incarnation.congestion.ssthresh
          ok { cg1 with cwnd := i, ssthresh := i1 }
         else ok cg1) = ok cg2 ∧
        cg2.mss = cg1.mss ∧ cg2.recover = cg1.recover ∧ cg2.recovery = cg1.recovery ∧ cg2.repair = cg1.repair ∧
        cg2.ssthresh.val ≤ cg1.ssthresh.val ∧
        (ece_block = true → cg2.cwnd.val ≤ c.incarnation.congestion.cwnd.val) ∧
        (ece_block = false → cg2 = cg1) ∧
        (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
          c.congestion.mss.val ≤ cg2.ssthresh.val ∧
          (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg2.cwnd.val)) := by
      cases ece_block with
      | false => exact ⟨cg1, rfl, rfl, rfl, rfl, rfl, le_refl _, (fun h => by cases h), (fun _ => rfl), firstFloor⟩
      | true =>
        obtain ⟨i, hi, hiv⟩ := seq_min64_total cg1.cwnd c.incarnation.congestion.cwnd
        obtain ⟨i1, hi1, hi1v⟩ := seq_min64_total cg1.ssthresh c.incarnation.congestion.ssthresh
        refine ⟨{ cg1 with cwnd := i, ssthresh := i1 }, by simp only [↓reduceIte, hi, bind_ok, hi1], rfl, rfl, rfl, rfl,
          by show i1.val ≤ cg1.ssthresh.val; rw [hi1v]; omega,
          (fun _ => by show i.val ≤ c.incarnation.congestion.cwnd.val; rw [hiv]; omega), (fun h => by cases h), ?_⟩
        intro ss
        obtain ⟨threshold, window⟩ := firstFloor ss
        change c.congestion.mss.val ≤ i1.val ∧ (_ → c.congestion.mss.val ≤ i.val)
        rw [hi1v, hiv]
        exact ⟨le_min threshold ss, fun cw => le_min (window cw) cw⟩
    obtain ⟨cg2, hcg2_ok, hm2, hrec2, hrcy2, hrep2, hss2, hece2, hnece2, secondFloor⟩ := hcg2
    have hwf2 : CongestionWf cg2 cb1 :=
      ⟨by rw [hm2]; exact hwf1.1, by rw [hrec2]; exact hwf1.2.1, by rw [hrec2]; exact hwf1.2.2⟩
    let counted := { rounded with
      incarnation.congestion := cg2, incarnation.cc := { cubic := cb1 } }
    have limitedSend : ∃ (mask : U8) (cold : conn.SendCold),
        (if cg2.duplicate_acks >= 3#u64 then
          conn.Conn.end_limited_credit iR iM eR eM counted
        else do
          let (sack, sackOff) ← match counted.incarnation.agreed.sack with
            | .Off => ok (conn.Sack.Off, true)
            | .On => ok (conn.Sack.On, false)
          let agreed := { counted with incarnation.agreed.sack := sack }
          let bytes ← conn.Conn.unsent iR iM eR eM agreed
          let (mask, sack1, credit) ←
            if (((((!was_fast) && (!ece_block)) && (cg2.duplicate_acks > 0#u64)) &&
                (sackOff || newSack)) && (counted.incarnation.send_cold.limited_credit < 2#u8)) &&
                (bytes > 0#u64) then do
              let credit ← counted.incarnation.send_cold.limited_credit + 1#u8
              let mask ← lift (counted.incarnation.cold_mask ||| conn.COLD_LIMITED)
              ok (mask, sack, credit)
            else do
              let keep ← (match sack with
                | conn.Sack.Off => ok true
                | conn.Sack.On => ok false)
              let credit ← (if keep || newSack then ok counted.incarnation.send_cold.limited_credit
                else ok 0#u8)
              ok (counted.incarnation.cold_mask, sack, credit)
          ok { agreed with incarnation.cold_mask := mask, incarnation.agreed.sack := sack1, incarnation.send_cold.limited_credit := credit })
        = ok { counted with incarnation.cold_mask := mask, incarnation.send_cold := cold } ∧
        (mask.val &&& conn.COLD_TX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
        (mask.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        cold.urgent = c.incarnation.send_cold.urgent ∧
        cold.urgent_active = c.incarnation.send_cold.urgent_active ∧
        cold.rxt = c.incarnation.send_cold.rxt ∧ cold.path_mss = c.incarnation.send_cold.path_mss ∧
        cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
        cold.prev_loss_start = c.incarnation.send_cold.prev_loss_start ∧
        cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
        cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧ cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
        cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end := by
      by_cases clear : cg2.duplicate_acks >= 3#u64
      · simp only [clear, ↓reduceIte]
        unfold conn.Conn.end_limited_credit
        exact ⟨c.incarnation.cold_mask, { counted.incarnation.send_cold with limited_credit := 0#u8 }, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · let sackOff := match counted.incarnation.agreed.sack with | .Off => true | .On => false
        have sackInput :
            (match counted.incarnation.agreed.sack with
             | .Off => ok (conn.Sack.Off, true)
             | .On => ok (conn.Sack.On, false)) =
              ok (counted.incarnation.agreed.sack, sackOff) := by
          unfold sackOff
          cases counted.incarnation.agreed.sack <;> rfl
        have sameSack :
            { counted with incarnation.agreed.sack := counted.incarnation.agreed.sack } = counted := rfl
        obtain ⟨bytes, unsentRun, _⟩ :=
          TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec iR iM eR eM counted
        let credit := counted.incarnation.send_cold.limited_credit
        let grant := (((((!was_fast) && (!ece_block)) && (cg2.duplicate_acks > 0#u64)) &&
          (sackOff || newSack)) && (credit < 2#u8)) && (bytes > 0#u64)
        have gap : grant = true → credit < 2#u8 := by
          intro enabled
          simp only [grant, Bool.and_eq_true, decide_eq_true_eq] at enabled
          exact enabled.1.2
        obtain ⟨mask, credit', creditRun, tx, rx, deferred⟩ :=
          limited_credit_total3 c.incarnation.cold_mask credit grant newSack gap
            counted.incarnation.agreed.sack
        refine ⟨mask, { counted.incarnation.send_cold with limited_credit := credit' }, ?_,
          tx, rx, deferred, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [clear, ↓reduceIte, sackInput, bind_ok, uncurry_apply_pair, sameSack, unsentRun]
        rw [show (if grant then do
          let updated ← credit + 1#u8
          let mask' ← lift (c.incarnation.cold_mask ||| conn.COLD_LIMITED)
          ok (mask', counted.incarnation.agreed.sack, updated)
          else do
            let keep ← match counted.incarnation.agreed.sack with
              | conn.Sack.Off => ok true
              | conn.Sack.On => ok false
            let credit' ← if keep || newSack then ok credit else ok 0#u8
            ok (c.incarnation.cold_mask, counted.incarnation.agreed.sack, credit')) =
            ok (mask, counted.incarnation.agreed.sack, credit') from creditRun, bind_ok]
        rfl
    obtain ⟨limitMask, limitCold, limitRun, limitTx, limitRx, limitDeferred,
      limitUrgent, limitActive, limitRxt, limitMss, limitLossEnd, limitLossStart,
      limitBytesAt, limitBytes, limitOffset, limitTre⟩ := limitedSend
    let limited := { counted with
      incarnation.cold_mask := limitMask, incarnation.send_cold := limitCold }
    let loaded := { limited with
      incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }
    have maskedSound : ColdMaskSound { c with incarnation.cold_mask := limitMask } := by
      constructor
      · intro tx
        change (limitMask.val &&& conn.COLD_TX.val) ≠ 0
        rw [limitTx]
        exact hcms.1 tx
      · intro rx
        change (limitMask.val &&& conn.COLD_RX.val) ≠ 0
        rw [limitRx]
        exact hcms.2 rx
    have hs1 : ∃ (cm1 : U8) (rs1 : conn.Resend) (cg3 : congestion.Congestion) (ka1 : Bool)
        (ecn1 : conn.EcnState) (sc1 : conn.SendCold),
        Std.bind (match res1 with | .No => ok false | .First => ok true | .Lost => ok false)
        (fun b => if b then do
          let self3 ← conn.Conn.clear_limited_transmit iR iM eR eM limited
          let self2 ← if was_fast then ok { self3 with
              incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }
            else arrive.Conn.init_recovery_budget iR iM eR eM ({ self3 with incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }) fl c.incarnation.send.una c.incarnation.send.max
          let self2 ← if was_fast then ok self2
            else
              arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
                c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh
          let self2 ← if ece_block then do
              let i ← 3#u64 * self2.incarnation.congestion.mss
              let i1 ← lift (core.num.U64.saturating_add self2.incarnation.congestion.ssthresh i)
              let i2 ← seq.min64 self2.incarnation.congestion.cwnd i1
              ok { self2 with incarnation.congestion.cwnd := i2 }
            else ok self2
          let (e, b1) ← match self2.incarnation.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
          let (s, es) ← if b1 then ok (self2.incarnation.send, { self2.incarnation.ecn with cwr_owed := true, reduced_until := self2.incarnation.send.max })
            else ok (self2.incarnation.send, self2.incarnation.ecn)
          conn.Conn.refresh_cold_mask iR iM eR eM
            { self2 with
              incarnation.resend := conn.Resend.First,
              incarnation.agreed := { self2.incarnation.agreed with ecn := e },
              incarnation.send := s, incarnation.karn := { self2.incarnation.karn with active := false },
              incarnation.ecn := es, incarnation.send_cold := { self2.incarnation.send_cold with rxt := c.incarnation.send.una } }
         else ok limited) =
        ok { c with
          incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
          incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } } ∧
        CongestionWf cg3 cb1 ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { c with
          incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
          incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } } ∧
        ecn1.enabled = c.incarnation.ecn.enabled ∧ ecn1.ece_owed = c.incarnation.ecn.ece_owed ∧ ecn1.timer_hold = c.incarnation.ecn.timer_hold ∧
        sc1.urgent = c.incarnation.send_cold.urgent ∧ sc1.urgent_active = c.incarnation.send_cold.urgent_active ∧
        sc1.path_mss = c.incarnation.send_cold.path_mss ∧
        sc1.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc1.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
        sc1.ts_offset = c.incarnation.send_cold.ts_offset ∧
        (res1 = conn.Resend.First →
          rs1 = conn.Resend.First ∧ ka1 = false ∧ sc1.rxt = c.incarnation.send.una ∧ sc1.loss_flight = fl ∧
          cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
          cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
          (ece_block = false → (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val)) ∧
          (ece_block = true → cg3.cwnd.val ≤ cg3.ssthresh.val + 3 * cg2.mss.val) ∧
          (ece_block = false → PrevLossCap c = false → cg3 = cg2) ∧
          (was_fast = false → PrevLossCap c = true → PreviousLossCapOutcome c cg3)) ∧
        (res1 ≠ conn.Resend.First → ka1 = c.incarnation.karn.active ∧ cg3 = cg2) ∧
        (res1 ≠ conn.Resend.First → rs1 = c.incarnation.resend ∧
          sc1.timer_resent_end = c.incarnation.send_cold.timer_resent_end) ∧
        (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
          c.congestion.mss.val ≤ cg3.ssthresh.val ∧
          (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg3.cwnd.val)) := by
      cases hres1 : res1 with
      | No | Lost =>
        have hfast_was : (match cg2.recovery with | .Fast => true | _ => false) = true →
            (match c.incarnation.congestion.recovery with | .Fast => true | _ => false) = true := by
          intro h
          rw [hrcy2] at h
          rcases hfast_imp h with h1 | h2
          · rw [hres1] at h1; cases h1
          · exact h2
        have hsound : ColdMaskSound limited :=
          coldMaskSound_of_fields maskedSound rfl rfl rfl rfl limitActive limitLossEnd
            hfast_was (fun h => htimeout (hrcy2 ▸ h)) rfl rfl rfl rfl rfl rfl id rfl rfl
        refine ⟨limitMask, c.incarnation.resend, cg2, c.incarnation.karn.active, c.incarnation.ecn, limitCold, ?_,
          hwf2, limitDeferred, hsound, rfl, rfl, rfl, limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset,
          (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun _ => ⟨rfl, limitTre⟩), secondFloor⟩
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, limited, counted, rounded]
      | First =>
        simp only [bind_ok, ↓reduceIte]
        obtain ⟨clearMask, clearCold, clearRun, -, -, clearDeferred, clearFrame⟩ :=
          clear_limited_transmit_total iR iM eR eM limited
        -- Fast retransmit clears Limited Transmit first; the facts read below
        -- are of the cleared row.
        have limitDeferred := clearDeferred.trans limitDeferred
        have limitUrgent : clearCold.urgent = c.incarnation.send_cold.urgent :=
          (congrArg conn.SendCold.urgent clearFrame).trans limitUrgent
        have limitActive : clearCold.urgent_active = c.incarnation.send_cold.urgent_active :=
          (congrArg conn.SendCold.urgent_active clearFrame).trans limitActive
        have limitMss : clearCold.path_mss = c.incarnation.send_cold.path_mss :=
          (congrArg conn.SendCold.path_mss clearFrame).trans limitMss
        have limitBytesAt : clearCold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at :=
          (congrArg conn.SendCold.ts_bytes_at clearFrame).trans limitBytesAt
        have limitBytes : clearCold.ts_bytes = c.incarnation.send_cold.ts_bytes :=
          (congrArg conn.SendCold.ts_bytes clearFrame).trans limitBytes
        have limitOffset : clearCold.ts_offset = c.incarnation.send_cold.ts_offset :=
          (congrArg conn.SendCold.ts_offset clearFrame).trans limitOffset
        have limitLossEnd : clearCold.prev_loss_end = c.incarnation.send_cold.prev_loss_end :=
          (congrArg conn.SendCold.prev_loss_end clearFrame).trans limitLossEnd
        have limitLossStart : clearCold.prev_loss_start = c.incarnation.send_cold.prev_loss_start :=
          (congrArg conn.SendCold.prev_loss_start clearFrame).trans limitLossStart
        clear clearFrame
        let limited := { counted with
          incarnation.cold_mask := clearMask, incarnation.send_cold := clearCold }
        let loaded := { limited with
          incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64 }
        let base2 := loaded
        have hs2 : ∃ sc2 : conn.SendCold,
            (if was_fast then ok base2
             else arrive.Conn.init_recovery_budget iR iM eR eM base2 fl c.incarnation.send.una c.incarnation.send.max) =
            ok { base2 with incarnation.send_cold := sc2 } ∧
            sc2.urgent = c.incarnation.send_cold.urgent ∧ sc2.urgent_active = c.incarnation.send_cold.urgent_active ∧
            sc2.path_mss = c.incarnation.send_cold.path_mss ∧
            sc2.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc2.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
            sc2.ts_offset = c.incarnation.send_cold.ts_offset ∧
            sc2.loss_flight = fl ∧ sc2.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
            sc2.prev_loss_start = c.incarnation.send_cold.prev_loss_start := by
          cases was_fast with
          | true => exact ⟨base2.incarnation.send_cold, rfl, limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset, rfl, limitLossEnd, limitLossStart⟩
          | false =>
            obtain ⟨bud, hbud⟩ := init_recovery_budget_total_spec iR iM eR eM base2 fl c.incarnation.send.una c.incarnation.send.max
            exact ⟨{ base2.incarnation.send_cold with ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet },
              by simp only [Bool.false_eq_true, ↓reduceIte, hbud],
              limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset, rfl, limitLossEnd, limitLossStart⟩
        obtain ⟨sc2, hs2_ok, hu2, hua2, hpm2, htba2, htb2, hto2, hlfB, hplE2, hplS2⟩ := hs2
        let self2 : conn.Conn B E := { base2 with incarnation.send_cold := sc2 }
        have hc3 : ∃ cg3 : congestion.Congestion,
            (if was_fast then ok self2
             else arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
               c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh) =
              ok { self2 with incarnation.congestion := cg3 } ∧ CongestionWf cg3 cb1 ∧
            cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
            cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
            (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val) ∧
            (PrevLossCap c = false → cg3 = cg2) ∧
            (was_fast = false → PrevLossCap c = true → PreviousLossCapOutcome c cg3) ∧
            (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
              c.congestion.mss.val ≤ cg3.ssthresh.val ∧
              (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg3.cwnd.val)) := by
          by_cases hcond : ((((¬ was_fast) && (self2.incarnation.send_cold.prev_loss_end != 0#u64)) &&
              (c.incarnation.send.una >= self2.incarnation.send_cold.prev_loss_start)) &&
              (c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_end))
          · obtain ⟨i, hi, hiv⟩ := seq_sub0_spec c.incarnation.congestion.ssthresh 1#u64
            have h2v : (2#u64).val = 2 := rfl
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
              (UScalar.mul_spec (x := 2#u64) (y := cg2.mss) (by rw [u64_max_eq, h2v]; have := hwf2.1; omega))
            obtain ⟨sc, hsc, hscv⟩ := seq_max64_total i i1
            obtain ⟨sst, hsst, hsstv⟩ := seq_min64_total cg2.ssthresh sc
            have hcap : ∃ cw_cap : U64,
                (match c.settings.algorithm with
                 | .Reno => do let i2 ← c.incarnation.congestion.cwnd / 2#u64; seq.max64 i2 cg2.mss
                 | .Cubic => if c.incarnation.congestion.cwnd > cg2.mss then c.incarnation.congestion.cwnd - 1#u64 else ok c.incarnation.congestion.cwnd) =
                ok cw_cap ∧
                cw_cap.val ≤ max (c.incarnation.congestion.cwnd.val - 1) cg2.mss.val ∧
                (c.settings.algorithm = .Reno → cw_cap.val = max (c.incarnation.congestion.cwnd.val / 2) cg2.mss.val) ∧
                (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cw_cap.val) := by
              cases halg : c.settings.algorithm with
              | Reno =>
                obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
                obtain ⟨m, hm, hmv⟩ := seq_max64_total q cg2.mss
                refine ⟨m, by simp only [hq, bind_ok, hm], ?_, (fun _ => ?_), fun _ => ?_⟩
                · rw [hmv, hqv]; change max (c.incarnation.congestion.cwnd.val / 2) cg2.mss.val ≤ _; omega
                · rw [hmv, hqv]; rfl
                · rw [hmv, hm2, mssFirst]; exact Nat.le_max_right _ _
              | Cubic =>
                by_cases hgt : c.incarnation.congestion.cwnd > cg2.mss
                · have hgv : cg2.mss.val < c.incarnation.congestion.cwnd.val := hgt
                  have h1v : (1#u64).val = 1 := rfl
                  obtain ⟨s, hs, hsv⟩ := ok_of_spec (UScalar.sub_spec (x := c.incarnation.congestion.cwnd) (y := 1#u64) (by rw [h1v]; omega))
                  refine ⟨s, by simp [hgt, hs], (by rw [hsv.1]; omega), (fun h => by cases h), fun _ => ?_⟩
                  rw [hm2, mssFirst] at hgv
                  change c.congestion.mss.val < c.incarnation.congestion.cwnd.val at hgv
                  rw [hsv.1, h1v]
                  omega
                · exact ⟨c.incarnation.congestion.cwnd, by simp [hgt],
                    (by change ¬ cg2.mss.val < c.incarnation.congestion.cwnd.val at hgt; omega),
                    (fun h => by cases h), id⟩
            obtain ⟨cw_cap, hcap, hcaplt, hcapR, capFloor⟩ := hcap
            obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total sst cw_cap
            have hcapc : PrevLossCap c = true := by
              have hc := hcond
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
              obtain ⟨⟨⟨_, hA⟩, hB⟩, hC⟩ := hc
              simp only [self2, base2, hplE2, hplS2] at hA hB hC
              simp only [PrevLossCap, hA, hB, hC, Bool.and_self]
            have exactGuard : was_fast = false ∧
                self2.incarnation.send_cold.prev_loss_end ≠ 0#u64 ∧
                self2.incarnation.send_cold.prev_loss_start ≤ c.incarnation.send.una ∧
                c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_end := by
              have flags := hcond
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at flags
              exact ⟨by cases hf : was_fast <;> simp_all, flags.1.1.2, flags.1.2, flags.2⟩
            obtain ⟨notFast, liveLoss, afterStart, beforeEnd⟩ := exactGuard
            have outside : ¬ (((self2.incarnation.send_cold.prev_loss_end = 0#u64) ||
                (c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_start)) ||
                (c.incarnation.send.una >= self2.incarnation.send_cold.prev_loss_end)) = true := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
              exact ⟨⟨liveLoss, not_lt.mpr afterStart⟩, not_le.mpr beforeEnd⟩
            have capRun : (if was_fast then ok self2
                else arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
                  c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh) =
                ok { self2 with incarnation.congestion := { cg2 with cwnd := i2, ssthresh := sst } } := by
              simp only [notFast, Bool.false_eq_true, ↓reduceIte, arrive.Conn.cap_successive_loss, outside]
              rw [hi, bind_ok, hi1, bind_ok, hsc, bind_ok]
              cases algorithm : c.settings.algorithm with
              | Reno =>
                obtain ⟨half, divided, _⟩ := UScalar.div_spec
                  (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
                obtain ⟨ceiling, bounded, _⟩ := seq_max64_total half cg2.mss
                have chosen : ceiling = cw_cap := by
                  rw [algorithm] at hcap
                  simp only [divided, bind_ok, bounded] at hcap
                  rw [Result.ok.injEq] at hcap
                  exact hcap
                simp only [algorithm, self2, base2, loaded, limited, counted, rounded,
                  divided, bind_ok, bounded, uncurry_apply_pair, hsst, chosen, hi2]
                rw [← algorithm]
              | Cubic =>
                rw [algorithm] at hcap
                simp only [algorithm, self2, base2, loaded, limited, counted, rounded,
                  hcap, bind_ok, uncurry_apply_pair, hsst, hi2]
                rw [← algorithm]
            refine ⟨{ cg2 with cwnd := i2, ssthresh := sst },
              capRun, hwf2,
              rfl, rfl, rfl, rfl, by show sst.val ≤ cg2.ssthresh.val; rw [hsstv]; omega,
              Or.inr (by show i2.val ≤ sst.val; rw [hi2v]; omega),
              (fun h => absurd (hcapc.symm.trans h) (by decide)), ?_, ?_⟩
            · intro _ _
              dsimp only [PreviousLossCapOutcome]
              refine ⟨?_, ?_, ?_⟩
              · rw [hi2v]
                exact (Nat.min_le_right sst.val cw_cap.val).trans hcaplt
              · rw [hsstv, hscv, hiv, hi1v]
                exact Nat.min_le_right _ _
              · rw [hi2v]
                cases halg : c.settings.algorithm with
                | Reno => simp only [isCubic, Bool.false_eq_true, ↓reduceIte]; rw [hcapR halg]; exact Nat.min_le_right _ _
                | Cubic => simp only [isCubic, ↓reduceIte]; exact Nat.min_le_left _ _
            · intro ss
              change c.congestion.mss.val ≤ sst.val ∧ (_ → c.congestion.mss.val ≤ i2.val)
              have floor : c.congestion.mss.val ≤ sst.val := by
                rw [hsstv, hscv, hi1v, hm2, mssFirst, h2v]
                refine le_min (secondFloor ss).1 ?_
                exact (by omega : c.congestion.mss.val ≤ 2 * c.congestion.mss.val).trans (Nat.le_max_right _ _)
              rw [hi2v]
              exact ⟨floor, fun cw => le_min floor (capFloor cw)⟩
          · have capRun : (if was_fast then ok self2
                else arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
                  c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh) = ok self2 := by
              cases fast : was_fast
              · have outside : (((self2.incarnation.send_cold.prev_loss_end = 0#u64) ||
                    (c.incarnation.send.una < self2.incarnation.send_cold.prev_loss_start)) ||
                    (c.incarnation.send.una >= self2.incarnation.send_cold.prev_loss_end)) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq]
                  by_contra notOutside
                  push Not at notOutside
                  apply hcond
                  simp only [fast, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and,
                    bne_iff_ne, decide_eq_true_eq, Bool.and_eq_true]
                  exact notOutside
                simp only [Bool.false_eq_true, ↓reduceIte, arrive.Conn.cap_successive_loss, outside]
              · rfl
            exact ⟨cg2, capRun, hwf2,
              rfl, rfl, rfl, rfl, le_refl _, Or.inl rfl, (fun _ => rfl), (by
                intro hwfast hcap
                apply False.elim
                apply hcond
                simpa [self2, base2, hplE2, hplS2, hwfast, PrevLossCap] using hcap), secondFloor⟩
        obtain ⟨cg3, hc3_ok, hwf3, hrcy3, hrcv3, hm3, hrep3, hss3, hcw3, hcap3, hcapBounds, capFloor⟩ := hc3
        let self3 : conn.Conn B E := { self2 with incarnation.congestion := cg3 }
        have hc4 : ∃ cg4 : congestion.Congestion,
            (if ece_block then do
              let i ← 3#u64 * self3.incarnation.congestion.mss
              let i1 ← lift (core.num.U64.saturating_add self3.incarnation.congestion.ssthresh i)
              let i2 ← seq.min64 self3.incarnation.congestion.cwnd i1
              ok { self3 with incarnation.congestion.cwnd := i2 }
             else ok self3) = ok { self3 with incarnation.congestion := cg4 } ∧
            cg4 = { cg3 with cwnd := cg4.cwnd } ∧ cg4.cwnd.val ≤ cg3.cwnd.val ∧
            (ece_block = false → cg4 = cg3) ∧
            (ece_block = true → cg4.cwnd.val ≤ cg3.ssthresh.val + 3 * cg3.mss.val) ∧
            min cg3.cwnd.val cg3.ssthresh.val ≤ cg4.cwnd.val := by
          cases ece_block with
          | false => exact ⟨cg3, rfl, rfl, le_refl _, (fun _ => rfl), (fun h => by cases h), Nat.min_le_left _ _⟩
          | true =>
            have h3v : (3#u64).val = 3 := rfl
            obtain ⟨i, hi, hiv⟩ := ok_of_spec
              (UScalar.mul_spec (x := 3#u64) (y := cg3.mss) (by rw [u64_max_eq, h3v]; have := hwf3.1; omega))
            obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total cg3.cwnd (core.num.U64.saturating_add cg3.ssthresh i)
            have hsat := core.num.U64.saturating_add_val_eq cg3.ssthresh i
            refine ⟨{ cg3 with cwnd := i2 }, ?_, rfl, by show i2.val ≤ cg3.cwnd.val; rw [hi2v]; omega,
              (fun h => by cases h), (fun _ => ?_), ?_⟩
            · simp only [↓reduceIte, self3, hi, bind_ok, lift, hi2]
            · show i2.val ≤ cg3.ssthresh.val + 3 * cg3.mss.val
              have hi3 : i.val = 3 * cg3.mss.val := by rw [hiv, h3v]
              rw [hi2v, hsat]
              omega
            · change min cg3.cwnd.val cg3.ssthresh.val ≤ i2.val
              rw [hi2v, hsat]
              have bound : cg3.ssthresh.val ≤ UScalar.max .U64 := by scalar_tac
              omega
        obtain ⟨cg4, hc4_ok, hcg4, hcw4, hnece4, hece4, clampFloor⟩ := hc4
        have hrcy4 : cg4.recovery = cg3.recovery := by rw [hcg4]
        have hrcv4 : cg4.recover = cg3.recover := by rw [hcg4]
        have hm4 : cg4.mss = cg3.mss := by rw [hcg4]
        have hrep4 : cg4.repair = cg3.repair := by rw [hcg4]
        have hss4 : cg4.ssthresh = cg3.ssthresh := by rw [hcg4]
        have hwf4 : CongestionWf cg4 cb1 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hm4]; exact hwf3.1
          · rw [hrcv4]; exact hwf3.2.1
          · rw [hrcv4]; exact hwf3.2.2
        set ecn1 : conn.EcnState := match c.incarnation.agreed.ecn with
          | .Off => c.incarnation.ecn | .On => { c.incarnation.ecn with cwr_owed := true, reduced_until := c.incarnation.send.max }
        have hecn1 : (do
            let (e, b1) ← match c.incarnation.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
            let (s, es) ← if b1 then ok (c.incarnation.send, { c.incarnation.ecn with cwr_owed := true, reduced_until := c.incarnation.send.max })
              else ok (c.incarnation.send, c.incarnation.ecn)
            ok (e, s, es)) = ok (c.incarnation.agreed.ecn, c.incarnation.send, ecn1) := by
          dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> simp [bind_ok]
        let c_pre : conn.Conn B E := { limited with
          incarnation.resend := conn.Resend.First, incarnation.congestion := cg4,
          incarnation.karn := { c.incarnation.karn with active := false }, incarnation.ecn := ecn1,
          incarnation.send_cold := { sc2 with rxt := c.incarnation.send.una },
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } }
        obtain ⟨cm1, hcm1, hdef1, hsound1⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
        refine ⟨cm1, conn.Resend.First, cg4, false, ecn1, { sc2 with rxt := c.incarnation.send.una }, ?_,
          hwf4, hdef1.trans limitDeferred, hsound1,
          by dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> rfl,
          by dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> rfl,
          by dsimp only [ecn1]; cases c.incarnation.agreed.ecn <;> rfl,
          hu2, hua2, hpm2, htba2, htb2, hto2,
          fun _ => ⟨rfl, rfl, rfl, hlfB, hrcy4.trans hrcy3, hrcv4.trans hrcv3,
            hm4.trans hm3, hrep4.trans hrep3, by rw [hss4]; exact hss3,
            fun hec => by rw [hnece4 hec]; exact hcw3,
            fun hec => by have := hece4 hec; rw [hss4, ← hm3]; exact this,
            fun hec hcap => by rw [hnece4 hec]; exact hcap3 hcap,
            fun hwf hcap => by
              have outcome := hcapBounds hwf hcap
              dsimp only [PreviousLossCapOutcome] at outcome ⊢
              rw [hm4, hss4]
              exact ⟨hcw4.trans outcome.1, outcome.2.1, hcw4.trans outcome.2.2⟩⟩,
          (fun h => absurd rfl h), (fun h => absurd rfl h), ?floor⟩
        case floor =>
          intro ss
          obtain ⟨threshold, window⟩ := capFloor ss
          exact ⟨hss4 ▸ threshold, fun cw => (le_min (window cw) threshold).trans clampFloor⟩
        rw [clearRun, bind_ok]
        change Std.bind (if was_fast then ok base2
          else arrive.Conn.init_recovery_budget iR iM eR eM base2 fl c.incarnation.send.una
            c.incarnation.send.max) _ = _
        rw [hs2_ok, bind_ok, hc3_ok, bind_ok, hc4_ok, bind_ok]
        cases hec : c.incarnation.agreed.ecn with
        | Off =>
          have heta : ({ self2 with
              incarnation.resend := conn.Resend.First,
              incarnation.agreed := { self2.incarnation.agreed with ecn := conn.Ecn.Off },
              incarnation.send := self2.incarnation.send, incarnation.congestion := cg4, incarnation.karn := { self2.incarnation.karn with active := false },
              incarnation.ecn := self2.incarnation.ecn, incarnation.send_cold := { self2.incarnation.send_cold with rxt := c.incarnation.send.una } } : conn.Conn B E) = c_pre := by
            simp only [c_pre, self2, base2, ecn1, hec]; rw [← hec]
          simp only [self2, base2, hec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          change conn.Conn.refresh_cold_mask iR iM eR eM _ = _
          rw [show _ = c_pre from heta, hcm1]
        | On =>
          have heta : ({ self2 with
              incarnation.resend := conn.Resend.First,
              incarnation.agreed := { self2.incarnation.agreed with ecn := conn.Ecn.On },
              incarnation.send := self2.incarnation.send, incarnation.congestion := cg4, incarnation.karn := { self2.incarnation.karn with active := false },
              incarnation.ecn := { self2.incarnation.ecn with cwr_owed := true, reduced_until := self2.incarnation.send.max },
              incarnation.send_cold := { self2.incarnation.send_cold with rxt := c.incarnation.send.una } } : conn.Conn B E) = c_pre := by
            simp only [c_pre, self2, base2, ecn1, hec]; rw [← hec]
          simp only [self2, base2, hec, bind_ok, uncurry_apply_pair, ↓reduceIte]
          change conn.Conn.refresh_cold_mask iR iM eR eM _ = _
          rw [show _ = c_pre from heta, hcm1]
    obtain ⟨cm1, rs1, cg3, ka1, ecn1, sc1, hs1_ok, hwf3, hdef1, hsound1,
      he1, he2, he3, hu1, hua1, hpm1, htba1, htb1, hto1, hs1F, hs1N, hs1R, duplicateFloor⟩ := hs1
    have repairThird : cg3.repair = cg2.repair := by
      by_cases first : res1 = .First
      · obtain ⟨_, _, _, _, _, _, _, repair, _⟩ := hs1F first
        exact repair
      · rw [(hs1N first).2]
    have mssThird : cg3.mss = cg2.mss := by
      by_cases first : res1 = .First
      · obtain ⟨_, _, _, _, _, _, mss, _⟩ := hs1F first
        exact mss
      · rw [(hs1N first).2]
    let self1 : conn.Conn B E := { c with
      incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
      incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
      incarnation.cc := { c.incarnation.cc with cubic := cb1 } }
    have hfin : ∃ (rs2 : conn.Resend) (cw2 : U64) (sc2 : conn.SendCold),
        (do
          let (r1, b1) ← match self1.incarnation.congestion.recovery with
            | .None => ok (congestion.Recovery.None, false)
            | .Fast => ok (congestion.Recovery.Fast, true)
            | .Timeout => ok (congestion.Recovery.Timeout, false)
          let (r2, b2) ← match self1.incarnation.congestion.repair with
            | .Partial => ok (congestion.Repair.Partial, false)
            | .Sack => ok (congestion.Repair.Sack, true)
          if b1 && b2 then
            arrive.Conn.sack_recovery iR iM eR eM
              { self1 with incarnation.congestion := { self1.incarnation.congestion with recovery := r1, repair := r2 } }
          else ok { self1 with incarnation.congestion := { self1.incarnation.congestion with recovery := r1, repair := r2 } }) =
        ok { self1 with incarnation.resend := rs2, incarnation.congestion := { cg3 with cwnd := cw2 }, incarnation.send_cold := sc2 } ∧
        sc2.urgent = sc1.urgent ∧ sc2.urgent_active = sc1.urgent_active ∧
        sc2.prev_loss_end = sc1.prev_loss_end ∧
        sc2.path_mss = sc1.path_mss ∧
        sc2.ts_bytes_at = sc1.ts_bytes_at ∧ sc2.ts_bytes = sc1.ts_bytes ∧
        sc2.ts_offset = sc1.ts_offset ∧
        sc2.rxt = sc1.rxt ∧ sc2.loss_flight = sc1.loss_flight ∧
        cw2.val ≤ cg3.cwnd.val ∧
        (cg3.repair = congestion.Repair.Partial → cw2 = cg3.cwnd) ∧
        (rs1 = conn.Resend.First → rs2 = conn.Resend.First) ∧
        (cg3.recovery ≠ .Fast → rs2 = rs1 ∧ sc2 = sc1) ∧
        min cg3.cwnd.val cg3.ssthresh.val ≤ cw2.val := by
      cases hrc : cg3.recovery with
      | None | Timeout =>
        cases hrp : cg3.repair with
        | Partial | Sack =>
          refine ⟨rs1, cg3.cwnd, sc1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            le_refl _, (fun _ => rfl), id, (fun _ => ⟨rfl, rfl⟩), Nat.min_le_left _ _⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | Fast =>
        cases hrp : cg3.repair with
        | Partial =>
          refine ⟨rs1, cg3.cwnd, sc1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            le_refl _, (fun _ => rfl), id, (fun _ => ⟨rfl, rfl⟩), Nat.min_le_left _ _⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        | Sack =>
          have heta : ({ self1 with incarnation.congestion := { self1.incarnation.congestion with recovery := .Fast, repair := .Sack } } : conn.Conn B E) =
              self1 := by simp only [self1, ← hrc, ← hrp]
          obtain ⟨rs2, cw', rm', hsr, hcwle, hrsF, floor⟩ :=
            sack_recovery_total_spec iR iM eR eM lwE self1 hsacked (by dsimp only [self1]; omega) hmax_lim hwf3
          refine ⟨rs2, cw', { sc1 with room := rm', sack_resent := 0#u64 }, ?_,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcwle, (fun h => by cases h), hrsF,
            (fun h => absurd rfl h), floor⟩
          simp only [self1, hrc, hrp, bind_ok, uncurry_apply_pair, Bool.and_self, ↓reduceIte]
          rw [show _ = self1 from heta, hsr]
          congr 1
          simp only [self1, hrc, hrp]
    obtain ⟨rs2, cw2, sc2, hfin_ok, hu2, hua2, hple2, hpm2, htba2, htb2, hto2,
      hrxt2, hlf2, hcwF, hrepF, hrsF, hrsN, sackFloor⟩ := hfin
    have noFirst (guard : ¬ DuplicateFirstGuard c window) : res1 ≠ conn.Resend.First :=
      fun first => guard ⟨hsk.1, hsk.2, hiff1.mp first⟩
    have hNG (guard : ¬ DuplicateFirstGuard c window) : ka1 = c.incarnation.karn.active :=
      (hs1N (noFirst guard)).1
    have recoveryKept (guard : ¬ DuplicateFirstGuard c window) :
        cg3.recover = c.congestion.recover ∧ cg3.recovery = c.congestion.recovery := by
      rw [(hs1N (noFirst guard)).2, hrec2, hrcy2]
      exact recoveryFirst (noFirst guard)
    have hG : DuplicateFirstGuard c window →
        rs2 = conn.Resend.First ∧ ka1 = false ∧
        sc2.rxt = c.incarnation.send.una ∧ sc2.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg3.recovery = congestion.Recovery.Fast ∧ cg3.recover.val = c.incarnation.send.max.val - 1 ∧
        cg3.mss = c.incarnation.congestion.mss ∧
        cg3.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cw2.val ≤ cg3.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg3.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cw2.val = dupCwnd c.settings.algorithm cg3.ssthresh.val c.incarnation.congestion.mss.val)) := by
      intro hg
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      obtain ⟨hr1, hk1, hrxt1, hlf1, hrcy3', hrcv3', hm3', hrep3', hss3', hcw3, hcw3', hcap3', _⟩ := hs1F hres
      obtain ⟨hrc1, hrv1, hmm1, hrp1, hss1, hcw1⟩ := hfirst1 hres
      rw [firstLossValue hg] at hss1
      have hcwle := hcwF
      refine ⟨hrsF hr1, hk1, hrxt2.trans hrxt1, by rw [hlf2, hlf1, hflv],
        by rw [hrcy3', hrcy2, hrc1], by rw [hrcv3', hrec2, hrv1], hm3'.trans (hm2.trans hmm1),
        by rw [← hss1]; omega, ?_, ?_⟩
      · cases hec : ece_block with
        | true =>
          have hle := hcw3' hec
          rw [hm2, hmm1] at hle
          omega
        | false =>
          rcases hcw3 hec with heq | hle
          · have hcweq : cg3.cwnd.val = cg2.cwnd.val := by rw [heq]
            have hsseq : cg3.ssthresh.val = cg2.ssthresh.val := by rw [heq]
            have h21 := hnece2 hec
            have hcw21 : cg2.cwnd.val = cg1.cwnd.val := by rw [h21]
            have hss21 : cg2.ssthresh.val = cg1.ssthresh.val := by rw [h21]
            have := dupCwnd_le c.settings.algorithm cg1.ssthresh.val c.incarnation.congestion.mss.val
            rw [hcw1] at hcw21; omega
          · omega
      · intro hec hcap
        have h32 := hcap3' hec hcap
        have h21 := hnece2 hec
        refine ⟨by rw [h32, h21, hss1], fun hrp => ?_⟩
        have hrep3p : cg3.repair = congestion.Repair.Partial := by rw [hrep3', hrep2, hrp1, hrp]
        rw [hrepF hrep3p, h32, h21]
        exact hcw1
    have hsound2 : ColdMaskSound { c with
        incarnation.cold_mask := cm1, incarnation.resend := rs2,
        incarnation.congestion := { cg3 with cwnd := cw2 }, incarnation.karn := { c.incarnation.karn with active := ka1 },
        incarnation.ecn := ecn1, incarnation.send_cold := sc2, incarnation.cc := { c.incarnation.cc with cubic := cb1 } } :=
      coldMaskSound_of_fields hsound1 rfl rfl rfl rfl hua2 hple2
        id id rfl rfl rfl rfl rfl rfl id rfl rfl
    refine ⟨cm1, rs2, { cg3 with cwnd := cw2 }, ka1, ecn1, sc2, cb1, ?run,
      hwf3, hdef1, hsound2, he1, he2, he3,
      hu2.trans hu1, hua2.trans hua1, hpm2.trans hpm1, htba2.trans htba1, htb2.trans htb1, hto2.trans hto1,
      hG, hNG, ?caps, repairThird.trans (hrep2.trans repairFirst), recoveryKept,
      mssThird.trans (hm2.trans mssFirst), ?frame, ?floor⟩
    case floor =>
      intro ss
      obtain ⟨threshold, window⟩ := duplicateFloor ss
      change cg3.mss.val ≤ cg3.ssthresh.val ∧ (_ → cg3.mss.val ≤ cw2.val)
      rw [mssThird, hm2, mssFirst]
      exact ⟨threshold, fun cw => (le_min (window cw) threshold).trans sackFloor⟩
    case frame =>
      intro guard notFast
      have kept := recoveryKept guard
      obtain ⟨e1, e2⟩ := hrsN (by rw [kept.2]; exact notFast)
      obtain ⟨e3, e4⟩ := hs1R (noFirst guard)
      exact ⟨e1.trans e3, (congrArg conn.SendCold.timer_resent_end e2).trans e4⟩
    case caps =>
      intro hg hcap
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      have hwfa : was_fast = false := by
        have hnf := hg.2.2.1
        dsimp only [was_fast]
        cases hrc : c.incarnation.congestion.recovery with
        | Fast => exact absurd hrc hnf
        | None | Timeout => rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, caps⟩ := hs1F hres
      obtain ⟨hcw, hss, hbound⟩ := caps hwfa hcap
      have hcwle := hcwF
      dsimp only [PreviousLossCapOutcome] at hcw hss hbound ⊢
      exact ⟨hcwle.trans hcw, hss, hcwle.trans hbound⟩
    case run =>
      unfold arrive.Conn.duplicate
      refine (congrArg (fun x => Std.bind x _) recoveryCase).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) hround).trans ?_
      rw [bind_ok]
      have sameWindow : ¬ ((¬ rounded.incarnation.has_rx_ack_window) ||
          (rounded.incarnation.last_rx_ack_window != window)) = true := hskip
      change (if ((¬ rounded.incarnation.has_rx_ack_window) ||
          (rounded.incarnation.last_rx_ack_window != window)) = true then _ else _) = _
      rw [ite_eq_right sameWindow]
      refine (congrArg (fun x => Std.bind x _) hflight).trans ?_
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.congestion.recovery, was_fast))).trans ?_
      · dsimp only [was_fast]; cases c.incarnation.congestion.recovery <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) lossInput).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ :
        _ = ok (cg1, ({ cubic := cb1 } : conn.Cc), res1))).trans ?_
      · exact hdup_ok
      simp only [bind_ok, uncurry_apply_pair, hcg2_ok]
      refine (congrArg (fun x => Std.bind x _) limitRun).trans ?_
      rw [bind_ok]
      cases res1 <;> (
        simp only [bind_ok] at hs1_ok ⊢
        refine (congrArg (fun x => Std.bind x _) hs1_ok).trans ?_
        rw [bind_ok]
        exact hfin_ok)

theorem duplicate_total_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block newSack : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.incarnation.send.una.val)
    (huna_lt_max : c.incarnation.send.una.val < c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block newSack =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      ecn'.timer_hold = c.incarnation.ecn.timer_hold ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.incarnation.send.una ∧ sc.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cg.mss = c.incarnation.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.settings.algorithm cg.ssthresh.val c.incarnation.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.incarnation.karn.active) := by
  obtain ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged, _, _⟩ :=
    duplicate_total_cap_spec iR iM eR eM lwE c window ece_block newSack hcms hsacked
      huna_lo huna_lt_max hmax_lim hwf
  exact ⟨cm, rs, cg, ka, ecn, sc, cb, run, wf, deferred, sound, enabled, ece, hold,
    urgent, urgentActive, path, tsAt, ts, offset, fresh, unchanged⟩

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec

#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_spec

end TcpLayerTopCloseArriveUnaSpec
