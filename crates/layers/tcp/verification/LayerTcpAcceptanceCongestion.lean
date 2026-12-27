import RfcAcceptance
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Lemmas.Cubic.CubicNewAckNonfast
import TcpLayer.Step.Cubic.CubicNewAckRfc
import TcpLayer.Lemmas.Cubic.CubicWRfc
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Step.NewReno.CubicNewAckSackNewrenoRfc
import TcpLayer.Step.SackEcn.ArriveOpenWithCeEceRfc
import TcpLayer.Step.SackEcn.OptionsSackRfc
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import TcpLayer.Effect.Conn.SendColdEmpty
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import LayerTcpAcceptance.Congestion

/-! # RFC acceptance: TCP congestion control, SACK and ECN

The CUBIC (RFC 9438), NewReno, SACK and ECN, SACK scoreboard and loss
recovery theorems of `crates/layers/tcp`, each checked against the TCP spec. The
examples are in `LayerTcpAcceptance/Congestion.lean`. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-! ## RFC 9438 fixed-point CUBIC congestion control (`TcpLayerCubic`) -/


#rfc_acceptance TcpLayerCubic.icbrt_spec
  (witness := ⟨27#u64, trivial⟩)
  (mutant congestion.icbrt := fun n =>
    ok (if n < 8#u64 then (if n = 0#u64 then 0#u64 else 1#u64) else 2#u64))
  (refutes := fun claim => by
    obtain ⟨r, hr, hfloor, -, -⟩ := claim 27#u64
    have hr2 : r = 2#u64 := (TcpLayerArrive.ok_inj hr).symm
    subst hr2
    have hlt := hfloor.2
    revert hlt
    decide)
  (pin := 909879004878648475)


#rfc_acceptance TcpLayerCubic.cubic_k_ms_rfc
  (witness := ⟨1000#u64, 1000#u64, 1460#u64, 0#u64, cubic_k_ms_zero_wit, trivial⟩)
  (mutant congestion.cubic_k_ms := fun w c m =>
    if (w ≤ c) || (m = 0#u64) then ok 0#u64 else ok 1000#u64)
  (refutes := fun claim => by
    have h := (claim 146000#u64 102200#u64 1460#u64 1000#u64 (by simp)).2.2
      (by decide) (by decide)
    have hlt := h.2 (by decide)
    have hsat := @TcpProtoSpec.Cubic.cubicK_satisfies (146000 : ℝ) (102200 : ℝ) (1460 : ℝ)
      (by norm_num)
    have hnn : (0 : ℝ) ≤ TcpProtoSpec.Cubic.cubicK 146000 102200 1460 := hsat.2.1
    have heq : TcpProtoSpec.Cubic.C * (1460 : ℝ) *
        (TcpProtoSpec.Cubic.cubicK 146000 102200 1460) ^ 3 = max 0 (146000 - 102200) := hsat.2.2
    have hC : TcpProtoSpec.Cubic.C = 4 / 10 := rfl
    rw [hC] at heq
    have hlt' : TcpProtoSpec.Cubic.cubicK 146000 102200 1460 < (1001 : ℝ) / 1000 := by
      have hv : ((1000#u64 : U64).val : ℝ) = 1000 := by norm_num
      have hw : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
      have hc : ((102200#u64 : U64).val : ℝ) = 102200 := by norm_num
      have hm : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
      rw [hv, hw, hc, hm] at hlt
      linarith
    have hcube : (TcpProtoSpec.Cubic.cubicK 146000 102200 1460) ^ 3 < ((1001 : ℝ) / 1000) ^ 3 := by
      nlinarith [sq_nonneg (TcpProtoSpec.Cubic.cubicK 146000 102200 1460)]
    norm_num at heq hcube
    linarith)
  (pin := 8104928575568884643)


#rfc_acceptance TcpLayerCubic.cubic_w_rfc
  (witness := ⟨14600#u64, 0#u64, 1460#u64, 0#u64, 14600#u64, cubic_w_at_zero_wit, trivial⟩)
  (mutant congestion.cubic_w := fun w k m t =>
    if t < k then ok (core.num.U64.saturating_add w m) else ok w)
  (refutes := fun claim => by
    have h := (claim 146000#u64 4217#u64 1460#u64 2000#u64 147460#u64 (by
      simp only [show (2000#u64 < 4217#u64) from by decide, ↓reduceIte]
      rw [sat_add_u64_eq 146000#u64 1460#u64 147460#u64 (by decide)])).1 (by decide)
    revert h
    decide)
  (pin := 12435132355712307780)


#rfc_acceptance TcpLayerCubic.cubic_target_rfc
  (witness := ⟨14600#u64, 14600#u64, 0#u64, 1460#u64, 0#u64, 0#u64, 14600#u64,
    cubic_target_zero_wit, by decide, by decide, trivial⟩)
  (mutant congestion.cubic_target := fun cwnd _ _ _ _ _ =>
    ok (core.num.U64.saturating_add cwnd cwnd))
  (refutes := fun claim => by
    have h := (claim 14600#u64 14600#u64 0#u64 1460#u64 5000#u64 100#u64 29200#u64
      (by dsimp only; rw [sat_add_u64_eq 14600#u64 14600#u64 29200#u64 (by decide)])
      (by decide) (by decide)).2.1
    have h1 : ((29200#u64 : U64).val : ℝ) = 29200 := by norm_num
    have h2 : ((14600#u64 : U64).val : ℝ) = 14600 := by norm_num
    rw [h1, h2] at h
    norm_num at h)
  (pin := 9118425639664790242)


#rfc_acceptance TcpLayerCubic.cubic_w_max_update_rfc
  (witness := ⟨146000#u64, 146000#u64, false, 146000#u64, cubic_w_max_update_wit, trivial⟩)
  (mutant congestion.cubic_w_max_update := fun cwnd _ _ => ok cwnd)
  (refutes := fun claim => by
    have h := (claim 116800#u64 146000#u64 true 116800#u64 rfl).2.1
    unfold TcpProtoSpec.Cubic.fastConvergenceWMax at h
    rw [TcpProtoSpec.Cubic.fastConvFactor_eq] at h
    have h1 : ((116800#u64 : U64).val : ℝ) = 116800 := by norm_num
    have h2 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    rw [h1, h2] at h
    norm_num at h)
  (pin := 7092596445593716584)


#rfc_acceptance TcpLayerCubic.cubic_ssthresh_rfc
  (witness := ⟨146000#u64, 1460#u64, 102200#u64, cubic_ssthresh_wit, trivial⟩)
  (mutant congestion.cubic_ssthresh := fun flight mss => congestion.loss_threshold flight mss)
  (refutes := fun claim => by
    have h := (claim 146000#u64 1460#u64 73000#u64 loss_threshold_146000).1
    unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic at h
    have h1 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    have h2 : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
    have h3 : ((73000#u64 : U64).val : ℝ) = 73000 := by norm_num
    rw [h1, h2, h3] at h
    norm_num at h)
  (pin := 3845590918540562534)


#rfc_acceptance TcpLayerCubic.cubic_on_loss_rfc
  (witness := ⟨testCubicCong, { testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 },
    testCubic, cubicLossAfter, 146000#u64, cubic_on_loss_wit, trivial⟩)
  (mutant congestion.cubic_on_loss := fun c cb flight => do
    let th ← congestion.loss_threshold flight c.mss
    ok ({ c with cwnd := th, ssthresh := th },
        { cb with
          w_max := c.cwnd, cwnd_prior := c.cwnd, epoch_active := false,
          cwnd_cnt := 0#u64, est_rem := 0#u64 }))
  (refutes := fun claim => by
    obtain ⟨s_rfc, hloss, -, -, -, hss_lo, -⟩ :=
      claim testCubicCong { testCubicCong with cwnd := 73000#u64, ssthresh := 73000#u64 }
        testCubic cubicLossAfter 146000#u64
        (by simp only [testCubicCong, testCubic, cubicLossAfter, loss_threshold_146000, bind_ok])
    have hsseq : s_rfc.ssthresh =
        TcpProtoSpec.Cubic.cubicSsthresh (146000#u64 : U64).val testCubicCong.mss.val :=
      hloss.2.2.1
    rw [hsseq] at hss_lo
    unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic at hss_lo
    dsimp only [testCubicCong] at hss_lo
    have h1 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    have h2 : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
    have h3 : ((73000#u64 : U64).val : ℝ) = 73000 := by norm_num
    rw [h1, h2, h3] at hss_lo
    norm_num at hss_lo)
  (pin := 4046685850732213031)


#rfc_acceptance TcpLayerCubic.cubic_on_ece_rfc
  (witness := ⟨testCubicCong, { testCubicCong with cwnd := 102200#u64, ssthresh := 102200#u64 },
    testCubic, cubicLossAfter, 146000#u64, cubic_on_ece_wit, trivial⟩)
  (mutant congestion.cubic_on_ece := fun c cb _ =>
    ok ({ c with cwnd := c.mss, ssthresh := c.mss },
        { cb with w_max := c.cwnd, cwnd_prior := c.cwnd, epoch_active := false }))
  (refutes := fun claim => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hss2, -⟩ :=
      claim testCubicCong { testCubicCong with cwnd := 1460#u64, ssthresh := 1460#u64 }
        testCubic { testCubic with w_max := 146000#u64, cwnd_prior := 146000#u64, epoch_active := false }
        1460#u64 rfl
    revert hss2
    decide)
  (pin := 1687197231014757322)


#rfc_acceptance TcpLayerCubic.cubic_timeout_rfc
  (witness := ⟨{ testCubicCong with recovery := .Timeout },
    { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout },
    testCubic, cubicTimeoutAfter, 146000#u64, 1#u64, true, cubic_timeout_wit, trivial⟩)
  (mutant congestion.cubic_timeout := fun c cb _ _ _ =>
    ok ({ c with cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout },
        { cb with w_max := 0#u64, epoch_active := false }))
  (refutes := fun claim => by
    obtain ⟨s_rfc, hto, -, hk, -⟩ :=
      claim testCubicCong
        { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout }
        testCubic { testCubic with w_max := 0#u64, epoch_active := false }
        146000#u64 1#u64 false rfl
    have hk0 : s_rfc.k = 0 := hto.2.1
    rw [hk0] at hk
    dsimp only [testCubic] at hk
    have h1 : ((4217#u64 : U64).val : ℝ) = 4217 := by norm_num
    rw [h1] at hk
    norm_num at hk)
  (pin := 15677377886955039474)


#rfc_acceptance TcpLayerCubic.cubic_idle_restart_rfc
  (witness := ⟨testCubicCong, testCubicCong, testCubic, testCubic,
    500#u64, 1000#u64, cubic_idle_restart_wit, trivial⟩)
  (mutant congestion.cubic_idle_restart := fun c cb _ _ => ok (c, cb))
  (refutes := fun claim => by
    have h := (claim testCubicCong testCubicCong { testCubic with epoch_active := false }
      { testCubic with epoch_active := false } 5000#u64 1000#u64 rfl).1
    unfold TcpProtoSpec.Cubic.IdleRestartOk TcpProtoSpec.Cubic.initialWindowBytes
      TcpProtoSpec.Cubic.initialWindowSegs at h
    have h5 : ((5000#u64 : U64).val : ℝ) = 5000 := by norm_num
    have h1 : ((1000#u64 : U64).val : ℝ) = 1000 := by norm_num
    have hc : ((testCubicCong.cwnd : U64).val : ℝ) = 146000 := by
      dsimp only [testCubicCong]; norm_num
    have hm : ((testCubicCong.mss : U64).val : ℝ) = 1460 := by
      dsimp only [testCubicCong]; norm_num
    simp only [h5, h1, hc, hm] at h
    rw [ite_eq_left (by norm_num)] at h
    have hcw := h.1
    norm_num at hcw)
  (pin := 10703972936788149780)


#rfc_acceptance TcpLayerCubic.cubic_update_est_rfc
  (witness := ⟨testCubic, testCubic, 0#u64, 1460#u64, 1460#u64,
    cubic_update_est_wit, by decide, by decide, by decide, trivial⟩)
  (mutant congestion.cubic_update_est := fun cb cwnd _ _ =>
    if cwnd = 0#u64 then ok cb
    else ok { cb with w_est := core.num.U64.saturating_add cb.w_est 20#u64, est_rem := 0#u64 })
  (refutes := fun claim => by
    have h := (claim testCubic { testCubic with w_est := 102220#u64, est_rem := 0#u64 }
      102200#u64 1460#u64 1460#u64
      (by simp only [show ¬ (102200#u64 = 0#u64) from by decide, ↓reduceIte, testCubic]
          rw [sat_add_u64_eq 102200#u64 20#u64 102220#u64 (by decide)])
      (by decide) (by decide) (by decide)).2 (by decide)
    have hle := h.2.2.1
    unfold TcpProtoSpec.Cubic.wEstStep TcpProtoSpec.Cubic.effectiveAlpha at hle
    rw [TcpProtoSpec.Cubic.alphaCubic_eq] at hle
    have h1 : ((102220#u64 : U64).val : ℝ) = 102220 := by norm_num
    have h2 : ((102200#u64 : U64).val : ℝ) = 102200 := by norm_num
    have h3 : ((testCubic.cwnd_prior : U64).val : ℝ) = 146000 := by
      dsimp only [testCubic]; norm_num
    have hw : ((testCubic.w_est : U64).val : ℝ) = 102200 := by
      dsimp only [testCubic]; norm_num
    have hr : ((testCubic.est_rem : U64).val : ℝ) = 0 := by
      dsimp only [testCubic]; norm_num
    have h4 : ((1460#u64 : U64).val : ℝ) = 1460 := by norm_num
    simp only [h1, h2, h3, hw, hr, h4] at hle
    norm_num at hle)
  (pin := 6203230816251536419)


#rfc_acceptance TcpLayerCubic.cubic_new_ack_rfc
  (witness := ⟨testCubicCong, { testCubicCong with duplicate_acks := 0#u64, recovery := .None },
    testCubic, testCubic, 0#u64, 0#u64, 50#u64, 2000#u64, false,
    cubic_new_ack_wit, by decide, by decide, by decide, by decide, trivial⟩)
  (mutant congestion.cubic_new_ack := fun c cb acked _ _ _ _ =>
    ok ({ c with
          cwnd := core.num.U64.saturating_add c.cwnd acked,
          duplicate_acks := 0#u64, recovery := .None },
        { cb with epoch_active := false }))
  (refutes := fun claim => by
    have h := (claim testCubicCong
      { testCubicCong with cwnd := 147460#u64, duplicate_acks := 0#u64, recovery := .None }
      testCubic { testCubic with epoch_active := false }
      1460#u64 0#u64 50#u64 2000#u64 true
      (by dsimp only [testCubicCong]
          rw [sat_add_u64_eq 146000#u64 1460#u64 147460#u64 (by decide)])
      (by decide) (by decide) (by decide) (by decide)).2.2.2.1
      (fun hc => by cases hc) (by decide) rfl
    have happ := h.1
    unfold TcpProtoSpec.Cubic.AppLimitedCwndOk at happ
    dsimp only [testCubicCong] at happ
    have h1 : ((147460#u64 : U64).val : ℝ) = 147460 := by norm_num
    have h2 : ((146000#u64 : U64).val : ℝ) = 146000 := by norm_num
    rw [h1, h2] at happ
    norm_num at happ)
  (pin := 11639914751940316520)


#rfc_acceptance TcpLayerCubic.cubic_duplicate_ack_rfc
  (witness := ⟨testCubicCong, { testCubicCong with duplicate_acks := 1#u64 },
    testCubic, testCubic, 146000#u64, 0#u64, 0#u64, .No, cubic_duplicate_ack_wit, trivial⟩)
  (mutant congestion.cubic_duplicate_ack := fun c cb _ _ _ =>
    ok ({ c with duplicate_acks := core.num.U64.saturating_add c.duplicate_acks 1#u64 }, cb, .No))
  (refutes := fun claim => by
    have h := (claim { testCubicCong with duplicate_acks := 2#u64 }
      { testCubicCong with duplicate_acks := 3#u64 }
      testCubic testCubic 146000#u64 5#u64 10#u64 .No
      (by dsimp only [testCubicCong]
          rw [sat_add_u64_eq 2#u64 1#u64 3#u64 (by decide)])).1
      (fun hc => by cases hc) (by decide) (by decide)
    exact absurd h.1 (by simp))
  (pin := 10509418770406186448)


/-! ## NewReno and equation (2) (`TcpLayerNewReno`) -/


#rfc_acceptance TcpLayerNewReno.opened_rfc
  (witness := by
    obtain ⟨c, hc⟩ := opened_wit
    exact ⟨1460#u64, 7#u64, .Partial, c, hc, trivial⟩)
  (mutant congestion.Congestion.opened := fun _ _ _ => ok testCong)
  (refutes := fun claim => by
    have h := (claim 1460#u64 7#u64 .Partial testCong rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.InitOk
    decide)
  (pin := 11156348573913033589)


#rfc_acceptance TcpLayerNewReno.recovery_ack_rfc
  (witness := ⟨nrFast, { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None },
    0#u64, 200#u64, 0, rfl, rfl, recovery_ack_full_wit, trivial⟩)
  (mutant congestion.recovery_ack := fun c _ _ => ok { c with recovery := .None })
  (refutes := fun claim => by
    have h := (claim nrFast { nrFast with recovery := .None } 0#u64 200#u64 0 rfl rfl rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.RecoveryAckOk TcpProtoSpec.NewReno.FullAckOk
      TcpProtoSpec.NewReno.PartialAckOk
    decide)
  (pin := 8466220224864118309)


#rfc_acceptance TcpLayerNewReno.recovery_ack_full_rfc
  (witness := ⟨nrFast, { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None },
    0#u64, 200#u64, 0, by decide, recovery_ack_full_wit, trivial⟩)
  (mutant congestion.recovery_ack := fun c _ _ => ok { c with recovery := .None })
  (refutes := fun claim => by
    have h := (claim nrFast { nrFast with recovery := .None } 0#u64 200#u64 0 (by decide) rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.FullAckOk
    decide)
  (pin := 5093557690671844367)


#rfc_acceptance TcpLayerNewReno.sack_window_room_rfc
  (witness := ⟨testCong, testCong, 1000#u64, 0#u64, 1460, sack_window_wit, by decide, by decide,
    trivial⟩)
  (mutant congestion.sack_window := fun c _ _ => ok { c with cwnd := 100000#u64 })
  (refutes := fun claim => by
    have h := claim testCong { testCong with cwnd := 100000#u64 } 70000#u64 65000#u64 1460 rfl
      (by decide) (by decide)
    revert h
    unfold TcpProtoSpec.SackRecovery.RoomOk
    decide)
  (pin := 12420100768389371027)


#rfc_acceptance TcpLayerNewReno.new_ack_rfc
  (witness := ⟨testCong, testCong, 0#u64, 0#u64, 0#u64, 0#u64, new_ack_wit, trivial⟩)
  (mutant congestion.new_ack := fun c _ _ _ _ =>
    ok { c with duplicate_acks := 0#u64, recovery := .None })
  (refutes := fun claim => by
    have h := (claim testCong testCong 1460#u64 0#u64 0#u64 0#u64 rfl).2
      (fun hc => by cases hc)
    have hss := (h.2.2.2.2.2.2.2.1 (by decide) (by decide)).2 (by decide)
    revert hss
    unfold TcpProtoSpec.NewReno.equation2
    decide)
  (pin := 129866518438212094)


#rfc_acceptance TcpLayerNewReno.new_ack_full_rfc
  (witness := ⟨nrFast, { nrFast with cwnd := 65535#u64, duplicate_acks := 0#u64, recovery := .None },
    0#u64, 0#u64, 200#u64, 0#u64, 0, rfl, by decide, new_ack_full_wit, trivial⟩)
  (mutant congestion.new_ack := fun c _ _ _ _ =>
    ok { c with duplicate_acks := 0#u64, recovery := .None })
  (refutes := fun claim => by
    have h := (claim nrFast { nrFast with duplicate_acks := 0#u64, recovery := .None }
      0#u64 0#u64 200#u64 0#u64 0 rfl (by decide) rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.FullAckOk
    decide)
  (pin := 5649958659455280095)


#rfc_acceptance TcpLayerNewReno.conn_recovery_ack_rfc
  (witness := by
    obtain ⟨d, hd⟩ := conn_recovery_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, nrRow, d,
      0#u64, 200#u64, 0, rfl, rfl, hd, trivial⟩)
  (mutant arrive.Conn.recovery_ack := fun _ _ _ _ x _ _ => ok x)
  (refutes := fun claim => by
    let nrRowB : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { nrRow with
        incarnation :=
          { nrRow.incarnation with
            send_cold := { defSendCold with ep_seg_budget := 1#u64 } } }
    have h := (claim asRef asMut asRefRuns asMutRuns nrRowB nrRowB 0#u64 50#u64 0 rfl rfl rfl).2.1 rfl
    simp [nrRowB, nrRow, row, defSendCold, conn.SendCold.EMPTY_eq] at h)
  (pin := 18264688842194916709)


#rfc_acceptance TcpLayerNewReno.conn_recovery_ack_full_rfc
  (witness := by
    obtain ⟨d, hd⟩ := conn_recovery_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, nrRow, d,
      0#u64, 200#u64, 0, by decide, hd, trivial⟩)
  (mutant arrive.Conn.recovery_ack := fun _ _ _ _ x _ _ => ok x)
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns nrRow nrRow 0#u64 200#u64 0 (by decide) rfl).2.1
    simp [nrRow, nrFast] at h)
  (pin := 4688269246222443234)


#rfc_acceptance TcpLayerNewReno.duplicate_ack_newreno_rfc
  (witness := ⟨nrDup, { nrDup with duplicate_acks := 3#u64 }, .No,
    10000#u64, 50#u64, 60#u64, (fun hc => by cases hc), by decide, duplicate_ack_held_wit, trivial⟩)
  (mutant congestion.duplicate_ack := fun c _ _ _ =>
    ok ({ c with duplicate_acks := 3#u64, recovery := .Fast }, .First))
  (refutes := fun claim => by
    have h := (claim nrDup { nrDup with duplicate_acks := 3#u64, recovery := .Fast } .First
      10000#u64 50#u64 60#u64 (fun hc => by cases hc) (by decide) rfl).1
    simp [TcpProtoSpec.NewReno.ThirdDupAckOk, TcpProtoSpec.NewReno.covers, nrDup, testCong] at h)
  (pin := 13047947938817144765)


#rfc_acceptance TcpLayerNewReno.timeout_newreno_rfc
  (witness := ⟨{ testCong with recovery := .Timeout },
    { testCong with cwnd := 1460#u64, recovery := .Timeout }, 0#u64, 1#u64, true,
    timeout_newreno_wit, trivial⟩)
  (mutant congestion.timeout := fun c _ _ _ =>
    ok { c with cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout })
  (refutes := fun claim => by
    have h := claim testCong { testCong with cwnd := 1460#u64, recovery := .Timeout } 0#u64 100#u64 false rfl
    revert h
    unfold TcpProtoSpec.NewReno.TimeoutOk
    decide)
  (pin := 14324086093604695794)


#rfc_acceptance TcpLayerNewReno.cubic_duplicate_ack_newreno_rfc
  (witness := ⟨nrCubicDup, { nrCubicDup with duplicate_acks := 3#u64 }, testCubic, testCubic, .No,
    146000#u64, 50#u64, 60#u64, (fun hc => by cases hc), by decide, cubic_duplicate_ack_held_wit,
    trivial⟩)
  (mutant congestion.cubic_duplicate_ack := fun c cb _ _ _ =>
    ok ({ c with duplicate_acks := 3#u64, recovery := .Fast }, cb, .First))
  (refutes := fun claim => by
    have h := (claim nrCubicDup { nrCubicDup with duplicate_acks := 3#u64, recovery := .Fast }
      testCubic testCubic .First 146000#u64 50#u64 60#u64 (fun hc => by cases hc) (by decide) rfl).1
    simp [TcpProtoSpec.NewReno.ThirdDupAckOk, TcpProtoSpec.NewReno.covers, nrCubicDup,
      testCubicCong] at h)
  (pin := 15290185692205777548)


#rfc_acceptance TcpLayerNewReno.cubic_new_ack_newreno_rfc
  (witness := ⟨nrCubicFast,
    { nrCubicFast with cwnd := 102200#u64, duplicate_acks := 0#u64, recovery := .None },
    testCubic, { testCubic with epoch_active := false }, 0#u64, 200#u64, 50#u64, 2000#u64, false, 0,
    rfl, rfl, cubic_new_ack_full_wit, trivial⟩)
  (mutant congestion.cubic_new_ack := fun c cb _ _ _ _ _ =>
    ok ({ c with duplicate_acks := 0#u64, recovery := .None }, { cb with epoch_active := false }))
  (refutes := fun claim => by
    have h := (claim nrCubicFast { nrCubicFast with duplicate_acks := 0#u64, recovery := .None }
      testCubic { testCubic with epoch_active := false } 0#u64 200#u64 50#u64 2000#u64 false 0
      rfl rfl rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.RecoveryAckOk TcpProtoSpec.NewReno.FullAckOk
      TcpProtoSpec.NewReno.PartialAckOk
    decide)
  (pin := 7389062480334018399)


#rfc_acceptance TcpLayerNewReno.cubic_new_ack_full_newreno_rfc
  (witness := ⟨nrCubicFast,
    { nrCubicFast with cwnd := 102200#u64, duplicate_acks := 0#u64, recovery := .None },
    testCubic, { testCubic with epoch_active := false }, 0#u64, 200#u64, 50#u64, 2000#u64, false, 0,
    rfl, by decide, cubic_new_ack_full_wit, trivial⟩)
  (mutant congestion.cubic_new_ack := fun c cb _ _ _ _ _ =>
    ok ({ c with duplicate_acks := 0#u64, recovery := .None }, { cb with epoch_active := false }))
  (refutes := fun claim => by
    have h := (claim nrCubicFast { nrCubicFast with duplicate_acks := 0#u64, recovery := .None }
      testCubic { testCubic with epoch_active := false } 0#u64 200#u64 50#u64 2000#u64 false 0
      rfl (by decide) rfl).1
    revert h
    unfold TcpProtoSpec.NewReno.FullAckOk
    decide)
  (pin := 17781137591547079082)


#rfc_acceptance TcpLayerNewReno.cubic_timeout_newreno_rfc
  (witness := ⟨{ testCubicCong with recovery := .Timeout },
    { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout },
    testCubic, cubicTimeoutAfter, 146000#u64, 1#u64, true, cubic_timeout_wit, trivial⟩)
  (mutant congestion.cubic_timeout := fun c cb _ _ _ =>
    ok ({ c with cwnd := c.mss, duplicate_acks := 0#u64, recovery := .Timeout },
        { cb with w_max := 0#u64, epoch_active := false }))
  (refutes := fun claim => by
    have h := claim testCubicCong
      { testCubicCong with cwnd := 1460#u64, duplicate_acks := 0#u64, recovery := .Timeout }
      testCubic { testCubic with w_max := 0#u64, epoch_active := false } 146000#u64 100#u64 false rfl
    revert h
    unfold TcpProtoSpec.NewReno.TimeoutOk
    decide)
  (pin := 17656412707844568857)


/-! ## SACK (RFC 2018 / RFC 6675) and ECN (RFC 3168 / RFC 9438) (`TcpLayerSackEcn`) -/


#rfc_acceptance TcpLayerSackEcn.arrive_open_with_ce_ece_rfc
  (witness := by
    obtain ⟨rep, c', hrst, hsyn, hpaws, hacc, hack, hhow, -⟩ := witness_arrive_open_with
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, ecnAgreedRow, c', dummyDecoded, noAckSegR, sl [],
      true, rep, hrst, hsyn, hpaws, hacc, hack, hhow, rfl, trivial⟩)
  (mutant arrive.Conn.arrive_open_with := fun _ _ _ _ c _ _ _ _ _ =>
    ok (.None, { c with incarnation := { c.incarnation with ecn := { c.incarnation.ecn with ece_owed := !c.incarnation.ecn.ece_owed } } }))
  (refutes := fun claim => by
    obtain ⟨_, _, hrst, hsyn, hpaws, hacc, hack, -, -⟩ := witness_arrive_open_with
    have h := (claim asRef asMut asRefRuns asMutRuns ecnAgreedRow
      { ecnAgreedRow with incarnation := { ecnAgreedRow.incarnation with ecn := { ecnAgreedRow.incarnation.ecn with ece_owed := !ecnAgreedRow.incarnation.ecn.ece_owed } } }
      dummyDecoded noAckSegR (sl []) true .None hrst hsyn hpaws hacc hack rfl rfl).2
      (by decide)
    have hece := congrArg (fun c => c.incarnation.ecn.ece_owed) h
    simp [ecnAgreedRow, row, defEcn] at hece)
  (pin := 17798457917753098430)


#rfc_acceptance TcpLayerSackEcn.handle_ece_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, eceGuardedRow, eceGuardedRow, handle_ece_guarded_wit, trivial⟩)
  (mutant arrive.Conn.handle_ece := fun _ _ _ _ c =>
    ok { c with
         incarnation :=
           { c.incarnation with
             congestion := { c.incarnation.congestion with cwnd := c.incarnation.congestion.mss },
             ecn := { c.incarnation.ecn with cwr_owed := true, reduced_until := c.incarnation.send.max } } })
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns eceGuardedRow
      { eceGuardedRow with
        incarnation :=
          { eceGuardedRow.incarnation with
            congestion := { eceGuardedRow.incarnation.congestion with cwnd := 1460#u64 },
            ecn := { eceGuardedRow.incarnation.ecn with cwr_owed := true, reduced_until := 300#u64 } } }
      rfl).1 (Or.inl (by decide))
    have hcw := congrArg (fun c => c.incarnation.congestion.cwnd) h
    simp [eceGuardedRow, testCubicCong] at hcw)
  (pin := 16524492521070084316)


#rfc_acceptance TcpLayerSackEcn.ecn_syn_flags_rfc
  (witness := by
    obtain ⟨out, hout⟩ := outgoing_row_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, row, ackPlan, 0#u16, out, hout, trivial⟩)
  (mutant output.Conn.outgoing := fun _ _ _ _ _ pl win =>
    ok { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
         acknowledgment := 0#u32, flags := pl.flags, window := win, urgent := 0#u16,
         options := emptySummary })
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns
      { row with incarnation := { row.incarnation with ecn := { row.incarnation.ecn with enabled := .On } } }
      { seq := 4294967296#u64, text := 0#u64, flags := 2#u8 } 0#u16
      { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
        acknowledgment := 0#u32, flags := 2#u8, window := 0#u16, urgent := 0#u16,
        options := emptySummary } rfl).1 (by decide) (by decide) rfl
    have hece := h.2.2.1
    revert hece
    decide)
  (pin := 4294851977703556776)


#rfc_acceptance TcpLayerSackEcn.options_sack_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, lawfulRuns, row, 16#u8, emptySummary, options_row_ack_wit, trivial⟩)
  (mutant output.Conn.options := fun _ _ _ _ _ _ _ =>
    ok { emptySummary with sack_permitted := .No, sack_len := 4#u8 })
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns lawfulRuns row 2#u8
      { emptySummary with sack_permitted := .No, sack_len := 4#u8 } rfl).1 (by decide)
    have hyes := h.mpr (Or.inl (by decide))
    cases hyes)
  (pin := 10251799456571669414)


section SackRecovery


open TcpProtoSpec.SackRecovery

open TcpLayerScoreboard (exRows witness_board witness_apart witness_within witness_lost_edge
  witness_lost_edge_rfc witness_pipe witness_pipe_rfc witness_first_hole witness_max64)

open TcpLayerSackRecovery (bufRef bufMut runsRef runsMut runsLawful exConn ex_apart ex_within
  ex_buffer ex_send_mss_pos ex_send_mss_le ex_mss_pos ex_una_le_max witness_plan_lost
  witness_plan_lost_none witness_sack_recovery witness_resent witness_plan_first)


#rfc_acceptance TcpLayerScoreboard.lost_edge_rfc
  (witness := ⟨exRows, 1#usize, 2#u64, 12#u64, witness_lost_edge, witness_apart, 10,
    ex_unsacked_10, trivial⟩)
  (mutant assemble.lost_edge := fun _ _ _ _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim exRows 1#usize 2#u64 0#u64 rfl witness_apart 10 ex_unsacked_10
    have hl := (witness_lost_edge_rfc 10 ex_unsacked_10).1 (by simp)
    have h0 : 10 < (0#u64 : U64).val := h.2 hl
    simp at h0)
  (pin := 88906206073212248)


#rfc_acceptance TcpLayerScoreboard.pipe_rfc
  (witness := ⟨exRows, 1#usize, 2#u64, 10#u64, 24#u64, 12#u64, 10#u64, 4#u64, witness_pipe,
    witness_apart, witness_within, witness_lost_edge_rfc, trivial⟩)
  (mutant assemble.pipe := fun _ _ _ _ _ _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim exRows 1#usize 2#u64 10#u64 24#u64 12#u64 10#u64 0#u64 rfl witness_apart
      witness_within witness_lost_edge_rfc
    rw [witness_board] at h
    have h0 : ¬ PipeOk [(12, 20)] 2 10 24 10 0 := by decide
    exact h0 h)
  (pin := 3274030569933273069)


#rfc_acceptance TcpLayerScoreboard.first_hole_rfc
  (witness := ⟨exRows, 1#usize, 10#u64, 12#u64, 10#u64, 12#u64, witness_first_hole,
    witness_apart, trivial⟩)
  (mutant assemble.first_hole := fun _ _ frm _ => ok (frm, frm))
  (refutes := fun claim => by
    have h := claim exRows 1#usize 10#u64 12#u64 10#u64 10#u64 rfl witness_apart
    rcases h with ⟨h1, -⟩ | ⟨-, -, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> simp at h1)
  (pin := 7267649340495482741)


#rfc_acceptance TcpLayerScoreboard.next_lost_rfc
  (witness := ⟨exRows, 1#usize, 2#u64, 10#u64, 24#u64, 10#u64, 10#u64, 12#u64, 10#u64, 12#u64,
    witness_max64, witness_first_hole, witness_apart, fun r hr => (witness_within r hr).2,
    witness_lost_edge_rfc, trivial⟩)
  (mutant assemble.first_hole := fun _ _ frm _ => ok (frm, frm))
  (refutes := fun claim => by
    have h := claim exRows 1#usize 2#u64 10#u64 24#u64 10#u64 10#u64 12#u64 10#u64 10#u64
      witness_max64 rfl witness_apart (fun r hr => (witness_within r hr).2)
      witness_lost_edge_rfc
    exact h.2 (by simp) 10 ex_rule1_10)
  (pin := 14832815156111057571)


/-- The example connection with lost segments owed and cwnd 8. -/
local notation "exLost" => exConn rowA conn.Resend.Lost 8#u64


#rfc_acceptance TcpLayerSackRecovery.plan_lost_rfc
  (witness := by
    obtain ⟨pl, hpl⟩ := witness_plan_lost rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful, exLost,
      pl, hpl, ex_apart rowA _ _, ex_within rowA _ _, ex_buffer rowA _ _,
      ex_send_mss_pos rowA _ _, ex_send_mss_le rowA _ _, rfl, trivial⟩)
  (mutant output.Conn.plan_lost := fun _ _ _ _ c =>
    ok (some { seq := c.send.una, text := 0#u64, flags := 0#u8 }))
  (refutes := fun claim => by
    have h := claim bufRef bufMut runsRef runsMut runsLawful exLost
      { seq := (exLost).send.una, text := 0#u64, flags := 0#u8 } rfl (ex_apart rowA _ _)
      (ex_within rowA _ _) (ex_buffer rowA _ _) (ex_send_mss_pos rowA _ _)
      (ex_send_mss_le rowA _ _) rfl
    have h0 : 0 < (0#u64 : U64).val := h.1.2.2.1
    simp at h0)
  (pin := 8902906084119899562)


#rfc_acceptance TcpLayerSackRecovery.plan_lost_none_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful,
    exConn rowA conn.Resend.Lost 0#u64, witness_plan_lost_none rowA, ex_apart rowA _ _,
    ex_within rowA _ _, ex_buffer rowA _ _, ex_send_mss_pos rowA _ _, rfl, trivial⟩)
  (mutant output.Conn.plan_lost := fun _ _ _ _ _ => ok none)
  (refutes := fun claim => by
    have h := claim bufRef bufMut runsRef runsMut runsLawful exLost rfl (ex_apart rowA _ _)
      (ex_within rowA _ _) (ex_buffer rowA _ _) (ex_send_mss_pos rowA _ _) rfl
    rcases h with h | ⟨start, text, -, hmin, htext, -, hcw⟩
    · exact h 10 ex_rule1_10
    · have h10 : ¬ 10 < start := fun hlt => hmin 10 hlt ex_rule1_10
      have ht : text ≤ 2 := htext
      rcases hcw with hcw | hwnd
      · have hc : 10 + 8 < start + text := hcw
        omega
      · have hw : 10 + 20 ≤ start := hwnd
        omega)
  (pin := 17055886750948271397)


#rfc_acceptance TcpLayerSackRecovery.sack_recovery_rfc
  (witness := by
    obtain ⟨c', hc', -⟩ := witness_sack_recovery rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful,
      exConn rowA conn.Resend.No 8#u64, c', hc', ex_apart rowA _ _, ex_within rowA _ _,
      ex_mss_pos rowA _ _, rfl, (4#u64 : U64).val, witness_pipe_rfc, trivial⟩)
  (mutant arrive.Conn.sack_recovery := fun _ _ _ _ c => ok c)
  (refutes := fun claim => by
    have h := (claim bufRef bufMut runsRef runsMut runsLawful (exConn rowA conn.Resend.No 8#u64)
      (exConn rowA conn.Resend.No 8#u64) rfl (ex_apart rowA _ _) (ex_within rowA _ _)
      (ex_mss_pos rowA _ _) rfl (4#u64 : U64).val witness_pipe_rfc).2.2.2 (by simp [exConn])
    have hroom : RoomOk 6 4 2 := by decide
    have h1 := (h.1 ⟨by simp [exConn], hroom, 10, ex_rule1_10⟩).1
    have h2 := congrArg conn.Conn.resend h1
    simp [exConn] at h2)
  (pin := 2398400777811485507)


#rfc_acceptance TcpLayerSackRecovery.resent_rfc
  (witness := by
    obtain ⟨c', hc', -⟩ := witness_resent rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, exLost, c', 10#u64,
      2#u64, 24#u64, hc', trivial⟩)
  (mutant output.Conn.resent := fun _ _ _ _ c _ _ _ => ok c)
  (refutes := fun claim => by
    have h := (claim bufRef bufMut runsRef runsMut exLost exLost 10#u64 2#u64 24#u64 rfl).2
      (by simp) (by simp)
    have h1 : (10 : Nat) = 10 + 2 := h.1
    omega)
  (pin := 13564379968183695936)


#rfc_acceptance TcpLayerSackRecovery.plan_first_rfc
  (witness := by
    obtain ⟨pl, hpl⟩ := witness_plan_first rowA
    exact ⟨Slice U8, Slice assemble.Run, bufRef, bufMut, runsRef, runsMut, runsLawful,
      exConn rowA conn.Resend.First 8#u64, pl, hpl, ex_apart rowA _ _, ex_una_le_max rowA _ _,
      trivial⟩)
  (mutant output.Conn.plan_first := fun _ _ _ _ c =>
    ok (some { seq := c.send.max, text := 1#u64, flags := 0#u8 }))
  (refutes := fun claim => by
    have h := claim bufRef bufMut runsRef runsMut runsLawful
      (exConn rowA conn.Resend.First 8#u64)
      { seq := (exConn rowA conn.Resend.First 8#u64).send.max, text := 1#u64, flags := 0#u8 }
      rfl (ex_apart rowA _ _) (ex_una_le_max rowA _ _)
    have h1 : 24 + 1 ≤ 24 := h.2.1
    omega)
  (pin := 5444124521147860719)


end SackRecovery


end TcpLayerAcceptance
