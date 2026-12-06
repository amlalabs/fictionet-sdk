import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Lower bounds of the ECN-Echo cut (`TcpLayerTopCongFloorEce`)

`handle_ece` (arrive.rs) keeps cwnd and ssthresh at least SMSS when they were (RFC 3168
section 6.1.2: "the value of the congestion window is bounded below by a value of one MSS"):
`handle_ece_floor_spec` is `handle_ece_total_frame_spec` with that conjunct. -/

namespace TcpLayerTopCongFloor

open TcpLayerArrive (ok_inj bind_ok_inv) in
/-- CUBIC's ECN-Echo cut leaves cwnd and ssthresh at least SMSS (RFC 9438 section 4.6:
`cwnd >= 1 * SMSS`, `ssthresh >= 2 * SMSS`). -/
theorem cubic_on_ece_floor {c d : congestion.Congestion} {cb db : congestion.Cubic} {flight : U64}
    (h : congestion.cubic_on_ece c cb flight = ok (d, db)) (hmss : c.mss.val ≤ 65535) :
    c.mss.val ≤ d.cwnd.val ∧ c.mss.val ≤ d.ssthresh.val ∧ d.mss = c.mss := by
  unfold congestion.cubic_on_ece at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
  have e4 := TcpEffect.max64_val hi4
  have e6 := TcpEffect.max64_val hi6
  have h5 : c.mss.val ≤ i5.val := by
    have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have h2 : (2#u64).val = 2 := rfl
    obtain ⟨z, hz, hzv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [h2, hmax64]; omega))
    rw [hz] at hi5
    obtain rfl := ok_inj hi5
    rw [hzv, h2]; omega
  exact ⟨by show c.mss.val ≤ i4.val; omega, by show c.mss.val ≤ i6.val; omega, rfl⟩


section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Total spec for `arrive.Conn.handle_ece`, exposing the exact struct-update shape
and preserving `CongestionWf`, `COLD_DEFERRED`, `ColdMaskSound`, and timer wake. The
retransmission timer is kept or armed at now + RTO (saturating). An already
finite timer can only be extended. -/
theorem handle_ece_floor_spec (c : conn.Conn B E) (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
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
        c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) ∧ EceAckFrame c.incarnation.congestion cg ∧
      (c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val →
        c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.ssthresh.val →
        c.incarnation.congestion.mss.val ≤ cg.cwnd.val ∧
          c.incarnation.congestion.mss.val ≤ cg.ssthresh.val) := by
  have hmss : c.incarnation.congestion.mss.val ≤ 65535 := hwf.1
  have heta_c :
      ({ c with
         incarnation.cold_mask := c.incarnation.cold_mask, incarnation.timers := c.incarnation.timers, incarnation.congestion := c.incarnation.congestion,
         incarnation.ecn := c.incarnation.ecn, incarnation.cc := { c.incarnation.cc with cubic := c.incarnation.cc.cubic } } : conn.Conn B E) = c := rfl
  unfold arrive.Conn.handle_ece
  simp only [TcpLayerTier1.eceDataEnd_read, bind_ok]
  by_cases hguard : (((c.incarnation.send.una = c.incarnation.send.iss) || (c.incarnation.send.una < c.incarnation.ecn.reduced_until)) || (TcpLayerTier1.eceDataEnd c.incarnation.send <= c.incarnation.ecn.reduced_until)) = true
  · refine ⟨c.incarnation.cold_mask, c.incarnation.timers, c.incarnation.congestion, c.incarnation.ecn, c.incarnation.cc.cubic, ?_,
      hwf, rfl, id, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
      fun _ => Nat.le_refl _, TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _, fun a b => ⟨a, b⟩⟩
    simp only [hguard, ↓reduceIte, heta_c]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨flight, hfl, _⟩ : ∃ fl, congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl ∧
        fl.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
      unfold congestion.flight; exact seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    simp only [hfl, bind_ok]
    by_cases hle : c.incarnation.congestion.cwnd <= c.incarnation.congestion.mss
    · simp only [hle, ↓reduceIte]
      set ecn1 : conn.EcnState := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send, timer_hold := true }
      set c_ecn : conn.Conn B E := { c with incarnation.ecn := ecn1 }
      have hrto := TcpEffect.rto_ms_eq iR iM eR eM c_ecn
      simp only [hrto, bind_ok, lift]
      set at_ := core.num.U64.saturating_add c.now (TcpEffect.rtoMs c_ecn)
      have hself1 : ∃ tm : conn.Timers,
          (if ((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)
           then conn.Conn.set_retransmit iR iM eR eM c_ecn at_ else ok c_ecn) =
          ok { c_ecn with incarnation.timers := tm } ∧
          tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
          tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
          (tm.retransmit = c.incarnation.timers.retransmit ∨ tm.retransmit = at_) ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.incarnation.timers) ∧
          (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
            c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) := by
        by_cases hrt : (((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)) = true
        · obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { c.incarnation.timers with retransmit := at_ }
          refine ⟨{ c.incarnation.timers with retransmit := at_, wake := w }, ?_, rfl, rfl, rfl, rfl,
            Or.inr rfl, Or.inl hwv, ?_⟩
          · simp only [hrt, ↓reduceIte]
            unfold conn.Conn.set_retransmit
            dsimp only [c_ecn]
            simp only [hw, bind_ok]
          · intro running
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hrt
            rcases hrt with ⟨far, notHeld⟩ | later
            · rcases running with finite | held
              · exact (finite far).elim
              · exact (notHeld held).elim
            · exact Nat.le_of_lt later
        · refine ⟨c.incarnation.timers, ?_, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl,
            fun _ => Nat.le_refl _⟩
          simp only [hrt, Bool.false_eq_true, ↓reduceIte]
          rfl
      obtain ⟨tm, hs1, hta, httw, htp, hti, htrt, htwk, hdeadline⟩ := hself1
      rw [hs1, bind_ok]
      let s1 : conn.Conn B E := { c_ecn with incarnation.timers := tm }
      have halg_ex : ∃ (i1 : U64),
          (match c.settings.algorithm with
           | congestion.Algorithm.Reno =>
               ∃ th i2, congestion.loss_threshold flight c.incarnation.congestion.mss = ok th ∧
                 seq.min64 c.incarnation.congestion.ssthresh th = ok i2 ∧
                 seq.min64 i2 c.incarnation.congestion.cwnd = ok i1
           | congestion.Algorithm.Cubic =>
               ∃ c1 cb1, congestion.cubic_on_ece c.incarnation.congestion c.incarnation.cc.cubic flight = ok (c1, cb1) ∧
                 seq.min64 c.incarnation.congestion.ssthresh c1.ssthresh = ok i1) := by
        cases c.settings.algorithm
        · obtain ⟨th, hth, _⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          obtain ⟨i2, hi2, _⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh th
          obtain ⟨i3, hi3, _⟩ := TcpEffect.min64_exists i2 c.incarnation.congestion.cwnd
          exact ⟨i3, th, i2, hth, hi2, hi3⟩
        · obtain ⟨c1, cb1, hce, _⟩ := cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          obtain ⟨i2, hi2, _⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh c1.ssthresh
          exact ⟨i2, c1, cb1, hce, hi2⟩
      obtain ⟨i1, halg_w⟩ := halg_ex
      let cg1 : congestion.Congestion := { c.incarnation.congestion with ssthresh := i1, round_end := c.incarnation.send.max }
      let s2 : conn.Conn B E := { c with incarnation.timers := tm, incarnation.congestion := cg1, incarnation.ecn := ecn1 }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      refine ⟨cm, tm, cg1, ecn1, c.incarnation.cc.cubic, ?_, hwf, hdef, fun _ => hsound,
        hta, httw, htp, hti, htrt, htwk, rfl, rfl, hdeadline, ?_, ?_⟩
      rotate_left 2
      · -- cwnd is kept; the new ssthresh is a minimum of values at least SMSS
        intro hcw hss
        refine ⟨hcw, ?_⟩
        show c.incarnation.congestion.mss.val ≤ i1.val
        cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨th, i2, hth, hi2, hi3⟩ := halg_w
          obtain ⟨th', hth', hthv⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          rw [hth'] at hth; obtain rfl := TcpLayerArrive.ok_inj hth
          have e2 := TcpEffect.min64_val hi2
          have e3 := TcpEffect.min64_val hi3
          omega
        · rw [halg] at halg_w
          obtain ⟨c1, cb1, hce, hi2⟩ := halg_w
          have f := TcpLayerTopCongFloor.cubic_on_ece_floor hce hmss
          have e2 := TcpEffect.min64_val hi2
          omega
      swap
      · refine {
          mss_kept := rfl, recover_kept := rfl, recovery_kept := rfl, duplicate_acks_kept := rfl
          cwnd_le := le_rfl, ssthresh_le := ?_, repair_kept := rfl }
        cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨th, i2, _, hi2, hi3⟩ := halg_w
          exact (TcpEffect.min64_le_left hi3).trans (TcpEffect.min64_le_left hi2)
        · rw [halg] at halg_w
          obtain ⟨c1, cb1, _, hi2⟩ := halg_w
          exact TcpEffect.min64_le_left hi2
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (i1, c.incarnation.cc))).trans ?_
      · cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨th, i2, hth, hi2, hi3⟩ := halg_w
          simp only [c_ecn, hth, bind_ok, hi2, hi3]
        · rw [halg] at halg_w
          obtain ⟨c1, cb1, hce, hi2⟩ := halg_w
          simp only [c_ecn, hce, bind_ok, uncurry_apply_pair, hi2]
      simp only [bind_ok, uncurry_apply_pair]
      simpa [s2, s1, c_ecn, cg1] using hcm
    · simp only [hle, ↓reduceIte]
      have halg_ex : ∃ (i i1 i2 i3 : U64) (r : congestion.Recovery) (i4 i5 : U64)
          (r1 : congestion.Repair) (cb : congestion.Cubic),
          (match c.settings.algorithm with
           | congestion.Algorithm.Reno =>
               ∃ i6 th i7, c.incarnation.congestion.cwnd / 2#u64 = ok i6 ∧
                 seq.max64 i6 c.incarnation.congestion.mss = ok i ∧
                 congestion.loss_threshold flight c.incarnation.congestion.mss = ok th ∧
                 seq.min64 c.incarnation.congestion.ssthresh th = ok i7 ∧
                 seq.min64 i7 i = ok i1 ∧
                 i2 = c.incarnation.congestion.mss ∧ i3 = c.incarnation.congestion.duplicate_acks ∧
                 r = c.incarnation.congestion.recovery ∧ i4 = c.incarnation.send.max ∧
                 i5 = c.incarnation.congestion.recover ∧ r1 = c.incarnation.congestion.repair ∧ cb = c.incarnation.cc.cubic
           | congestion.Algorithm.Cubic =>
               ∃ c1, congestion.cubic_on_ece c.incarnation.congestion c.incarnation.cc.cubic flight = ok (c1, cb) ∧
                 seq.min64 c.incarnation.congestion.cwnd c1.cwnd = ok i ∧
                 seq.min64 c.incarnation.congestion.ssthresh c1.ssthresh = ok i1 ∧
                 i2 = c1.mss ∧ i3 = c1.duplicate_acks ∧ r = c1.recovery ∧
                 i4 = c1.round_end ∧ i5 = c1.recover ∧ r1 = c1.repair) ∧
          i2 = c.incarnation.congestion.mss ∧ i5 = c.incarnation.congestion.recover ∧
          r = c.incarnation.congestion.recovery ∧ i3 = c.incarnation.congestion.duplicate_acks ∧
          i.val ≤ c.incarnation.congestion.cwnd.val ∧ i1.val ≤ c.incarnation.congestion.ssthresh.val ∧
          r1 = c.incarnation.congestion.repair := by
        cases c.settings.algorithm
        · obtain ⟨i6, hi6, hi6v⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
          obtain ⟨nc, hnc, hncv⟩ := TcpEffect.max64_exists i6 c.incarnation.congestion.mss
          obtain ⟨th, hth, _⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          obtain ⟨i7, hi7, _⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh th
          obtain ⟨i8, hi8, _⟩ := TcpEffect.min64_exists i7 nc
          refine ⟨nc, i8, c.incarnation.congestion.mss, c.incarnation.congestion.duplicate_acks, c.incarnation.congestion.recovery,
            c.incarnation.send.max, c.incarnation.congestion.recover, c.incarnation.congestion.repair, c.incarnation.cc.cubic,
            ⟨i6, th, i7, hi6, hnc, hth, hi7, hi8, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            rfl, rfl, rfl, rfl, ?_, (TcpEffect.min64_le_left hi8).trans (TcpEffect.min64_le_left hi7), rfl⟩
          rw [hncv, hi6v]
          change ¬ c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val at hle
          exact max_le (Nat.div_le_self c.incarnation.congestion.cwnd.val (2#u64).val)
            (Nat.le_of_lt (Nat.lt_of_not_ge hle))
        · obtain ⟨c1, cb1, hce, hm_eq, hr_eq, hrec, repair, _, hdup⟩ := cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          obtain ⟨i6, hi6, _⟩ := TcpEffect.min64_exists c.incarnation.congestion.cwnd c1.cwnd
          obtain ⟨i7, hi7, _⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh c1.ssthresh
          exact ⟨i6, i7, c1.mss, c1.duplicate_acks, c1.recovery, c1.round_end,
            c1.recover, c1.repair, cb1,
            ⟨c1, hce, hi6, hi7, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hm_eq, hr_eq, hrec, hdup, TcpEffect.min64_le_left hi6, TcpEffect.min64_le_left hi7, repair⟩
      obtain ⟨i, i1, i2, i3, r, i4, i5, r1, cb, halg_w, hi2_eq, hi5_eq, hrec_eq, hdup_eq, hcw_le, hss_le, repair⟩ := halg_ex
      let cg1 : congestion.Congestion :=
        { cwnd := i, ssthresh := i1, mss := i2, duplicate_acks := i3,
          recovery := r, round_end := i4, recover := i5, repair := r1 }
      let ecn1 : conn.EcnState := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send }
      let s2 : conn.Conn B E := { c with incarnation.congestion := cg1, incarnation.ecn := ecn1, incarnation.cc := { c.incarnation.cc with cubic := cb } }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      refine ⟨cm, c.incarnation.timers, cg1, ecn1, cb, ?_,
        ⟨by dsimp only [cg1]; rw [hi2_eq]; exact hwf.1,
         by dsimp only [cg1]; rw [hi5_eq]; exact hwf.2.1,
         by dsimp only [cg1]; rw [hi5_eq]; exact hwf.2.2⟩,
        hdef, fun _ => hsound, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
        fun _ => Nat.le_refl _, {
          mss_kept := hi2_eq, recover_kept := hi5_eq, recovery_kept := hrec_eq, duplicate_acks_kept := hdup_eq
          cwnd_le := hcw_le, ssthresh_le := hss_le, repair_kept := repair }, ?_⟩
      rotate_left
      · -- the cut keeps cwnd and ssthresh at least SMSS (RFC 3168 section 6.1.2)
        intro hcw hss
        show c.incarnation.congestion.mss.val ≤ i.val ∧ c.incarnation.congestion.mss.val ≤ i1.val
        cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨i6, th, i7, hi6, hnc, hth, hi7, hi8, -⟩ := halg_w
          obtain ⟨th', hth', hthv⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          rw [hth'] at hth; obtain rfl := TcpLayerArrive.ok_inj hth
          have e1 := TcpEffect.max64_val hnc
          have e7 := TcpEffect.min64_val hi7
          have e8 := TcpEffect.min64_val hi8
          omega
        · rw [halg] at halg_w
          obtain ⟨c1, hce, hi6, hi7, -⟩ := halg_w
          have f := TcpLayerTopCongFloor.cubic_on_ece_floor hce hmss
          have e6 := TcpEffect.min64_val hi6
          have e7 := TcpEffect.min64_val hi7
          omega
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok (i, i1, i2, i3, r, i4, i5, r1, ({ cubic := cb } : conn.Cc)))).trans ?_
      · cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨i6, th, i7, hi6, hnc, hth, hi7, hi8, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := halg_w
          simp only [hi6, bind_ok, hnc, hth, hi7, hi8]
        · rw [halg] at halg_w
          obtain ⟨c1, hce, hi6, hi7, rfl, rfl, rfl, rfl, rfl, rfl⟩ := halg_w
          simp only [hce, bind_ok, uncurry_apply_pair, hi6, hi7]
      simp only [bind_ok, uncurry_apply_pair]
      simpa [s2, cg1, ecn1] using hcm

/-- `handle_ece` keeps SMSS and the recovery phase and leaves cwnd and ssthresh at least SMSS
when they were. -/
theorem handle_ece_floor {c c' : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok c')
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hcw : c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val)
    (hss : c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.ssthresh.val) :
    c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      c'.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      c.incarnation.congestion.mss.val ≤ c'.incarnation.congestion.cwnd.val ∧
      c.incarnation.congestion.mss.val ≤ c'.incarnation.congestion.ssthresh.val := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, frame, floor⟩ :=
    handle_ece_floor_spec iR iM eR eM c hwf
  obtain rfl := TcpLayerArrive.ok_inj (h.symm.trans hrun)
  exact ⟨frame.mss_kept, frame.recovery_kept, floor hcw hss⟩

end

end TcpLayerTopCongFloor

#print axioms TcpLayerTopCongFloor.cubic_on_ece_floor
#print axioms TcpLayerTopCongFloor.handle_ece_floor_spec
#print axioms TcpLayerTopCongFloor.handle_ece_floor
