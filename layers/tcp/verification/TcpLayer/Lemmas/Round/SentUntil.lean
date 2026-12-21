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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.SentCong
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Output.RoundSent
import CoreProofs.Effect.Rtt.Rto

/-! # TcpLayerTopRoundSentUntil: what `Conn::sent` writes to `ep_round_until`

A send that occupies sequence space in fast recovery runs `round_sent` (output.rs) once, on
the estimator the row had before the send: `ep_round_until` becomes the larger of its old value
and the clock plus the round RTT (at least 1 ms). The round RTT is the estimator's smoothed RTT
(the ceiling of the upper end of its interval), or before any sample the RTO capped at `FAR`, or
the minimum RTT sample when larger. `sent_round_until` reads that against the log's estimate
(`RtoEst`): the round ends no sooner than one smoothed round trip of the log (the initial RTO
before any sample) after the send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundSentUntil


/-- The round RTT `round_sent` reads from the estimator `rtt`: the ceiling of the smoothed
interval's upper end when it fits 64 bits, and before any sample at least the RTO capped at
`FAR`. -/
def RoundRr (rtt : fictionet_core.rtt.Tcp) (rr : U64) : Prop :=
  (∀ est, rtt.estimate = some est →
    (est.smoothed.upper.val + 65535) / 65536 ≤ 18446744073709551615 →
    rr.val = (est.smoothed.upper.val + 65535) / 65536) ∧
  (rtt.estimate = none → min rtt.rto.val 18446744073709551615 ≤ rr.val)

private theorem capped_val (rto : U128) :
    min rto.val 18446744073709551615 ≤
      (if rto > UScalar.cast .U128 seq.FAR then seq.FAR else UScalar.cast .U64 rto).val := by
  have hc : (UScalar.cast .U128 seq.FAR).val = 18446744073709551615 := by
    rw [UScalar.cast_val_eq, seq.FAR_val]; rfl
  split
  · rw [seq.FAR_val]; omega
  · rename_i h
    have hle : rto.val ≤ 18446744073709551615 := by
      have : ¬ (UScalar.cast .U128 seq.FAR).val < rto.val := fun hl =>
        h ((UScalar.lt_equiv _ _).mpr hl)
      omega
    rw [UScalar.cast_val_eq]
    have : rto.val % 2 ^ UScalarTy.U64.numBits = rto.val := by
      apply Nat.mod_eq_of_lt
      simp only [UScalarTy.numBits]
      omega
    rw [this]
    omega

/-- **`round_sent` and the round RTT it reads.** -/
theorem round_sent_rr {cold sc : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {mrs : Option U64} {start now : U64}
    (h : output.round_sent cold rtt mrs start now = ok sc) :
    ∃ rr, RoundRr rtt rr ∧
      sc.ep_round_until = TcpEffect.greater cold.ep_round_until
        (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64)) := by
  match (TcpEffect.round_sent_effect cold rtt mrs start now sc).mp h with
  | .smoothed (srtt := srtt) (rtt1 := rtt1) (roundUntil := roundUntil)
      (srtt_ok := hsrtt) (rtt1_ok := hrtt1) (round_until_ok := hru) .. =>
    have h1 : rtt1 = TcpEffect.greater srtt 1#u64 := by
      rw [TcpEffect.max64_eq] at hrtt1; exact (ok_inj hrtt1).symm
    have h2 : roundUntil = TcpEffect.greater cold.ep_round_until
        (core.num.U64.saturating_add now rtt1) := by
      rw [TcpEffect.max64_eq] at hru; exact (ok_inj hru).symm
    subst h1 h2
    refine ⟨srtt, ⟨?_, ?_⟩, rfl⟩
    swap
    · intro hn
      unfold fictionet_core.rtt.Tcp.smoothed_rtt at hsrtt
      rw [hn] at hsrtt
      change ok (none : Option U64) = ok (some srtt) at hsrtt
      cases ok_inj hsrtt
    intro est he hfit
    unfold fictionet_core.rtt.Tcp.smoothed_rtt at hsrtt
    have hnz : fictionet_core.rtt.SCALE.val ≠ 0 := by unfold fictionet_core.rtt.SCALE; decide
    have hsv : fictionet_core.rtt.SCALE.val = 65536 := by unfold fictionet_core.rtt.SCALE; rfl
    obtain ⟨q, hq, hqv⟩ := ok_of_spec
      (UScalar.div_ceil.spec est.smoothed.upper fictionet_core.rtt.SCALE hnz)
    rw [hsv, Nat.ceilDiv_eq_add_pred_div] at hqv
    rw [he] at hsrtt
    simp only [core.num.U128.div_ceil, hq, bind_ok, lift, Result.ok.injEq, Option.some.injEq] at hsrtt
    subst hsrtt
    rw [UScalar.cast_val_eq, hqv]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.numBits]
    omega
  | .fallback (rto := rto) (roundRtt := roundRtt) (rtt1 := rtt1) (roundUntil := roundUntil)
      (no_srtt := hno) (rto_ok := hrto) (round_rtt_ok := hrr) (rtt1_ok := hrtt1)
      (round_until_ok := hru) .. =>
    have hrto_eq : rto = rtt.rto := by
      rw [CoreEffect.Rtt.rto_eq] at hrto; exact (ok_inj hrto).symm
    subst hrto_eq
    have hrr_eq : roundRtt = TcpEffect.greater (TcpEffect.clampRto64 rtt.rto)
        (TcpEffect.roundMinRtt mrs) := by
      rw [TcpEffect.max64_eq] at hrr; exact (ok_inj hrr).symm
    have h1 : rtt1 = TcpEffect.greater roundRtt 1#u64 := by
      rw [TcpEffect.max64_eq] at hrtt1; exact (ok_inj hrtt1).symm
    have h2 : roundUntil = TcpEffect.greater cold.ep_round_until
        (core.num.U64.saturating_add now rtt1) := by
      rw [TcpEffect.max64_eq] at hru; exact (ok_inj hru).symm
    subst h1 h2
    refine ⟨roundRtt, ⟨?_, ?_⟩, rfl⟩
    · intro est he _
      unfold fictionet_core.rtt.Tcp.smoothed_rtt at hno
      have hnz : fictionet_core.rtt.SCALE.val ≠ 0 := by unfold fictionet_core.rtt.SCALE; decide
      obtain ⟨q, hq, _⟩ := ok_of_spec
        (UScalar.div_ceil.spec est.smoothed.upper fictionet_core.rtt.SCALE hnz)
      rw [he] at hno
      simp only [core.num.U128.div_ceil, hq, bind_ok, lift] at hno
      cases ok_inj hno
    · intro _
      rw [hrr_eq, TcpEffect.greater_val]
      exact Nat.le_trans (capped_val rtt.rto) (Nat.le_max_left _ _)

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_tail_shape)

/-- The smoothed-RTT end `Conn::sent_cold` writes on `row` for a send of `plan` ending at
`endSeq` at `now`: in fast recovery, a send that occupies sequence space raises it to `now`
plus the round RTT of the row's estimator. -/
def UntilCold (row row' : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) : Prop :=
  (row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
    ∃ rr, RoundRr row.incarnation.rtt rr ∧
      row'.incarnation.send_cold.ep_round_until =
        TcpEffect.greater row.incarnation.send_cold.ep_round_until
          (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64))

private theorem u64_lt_iff (a b : U64) : a < b ↔ a.val < b.val := by
  constructor <;> intro h <;> scalar_tac

private theorem tx_in_cold (m : U8) (h : (m &&& conn.COLD_TX) ≠ 0#u8) :
    (m &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8 := by
  intro h0
  apply h
  have e1 : conn.COLD_TX = 1#u8 := by simp [conn.COLD_TX_eq]
  have e2 : conn.COLD_IW = 8#u8 := by simp [conn.COLD_IW_eq]
  have e3 : conn.COLD_LIMITED = 16#u8 := by simp [conn.COLD_LIMITED_eq]
  rw [e1, e2, e3] at h0
  rw [e1]
  have hv := congrArg UScalar.val h0
  simp only [UScalar.val_and, UScalar.val_or] at hv
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and]
  have k : ((1#u8 : U8).val ||| (8#u8 : U8).val ||| (16#u8 : U8).val) &&& (1#u8 : U8).val =
      (1#u8 : U8).val := by decide
  rw [← k, ← Nat.and_assoc, hv]
  decide

/-- The cold tail of `Conn::sent_cold` writes `UntilCold`. -/
private theorem coldTail_until (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM row plan pm endSeq now = ok row') :
    UntilCold row row' plan endSeq now := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  have k1 : self1.incarnation.send_cold = row.incarnation.send_cold ∧
      self1.incarnation.rtt = row.incarnation.rtt ∧
      self1.incarnation.congestion = row.incarnation.congestion := by
    split at h1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at h1
      obtain rfl := ok_inj h1
      split
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only
        split <;> exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : self2.incarnation.send_cold = self1.incarnation.send_cold ∧
      self2.incarnation.rtt = self1.incarnation.rtt ∧
      self2.incarnation.congestion = self1.incarnation.congestion := by
    split at h2
    · obtain ⟨hrow, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ h2
      rw [hrow]; exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := ok_inj h2; exact ⟨rfl, rfl, rfl⟩
  have cold2 : self2.incarnation.send_cold = row.incarnation.send_cold := k2.1.trans k1.1
  have rtt2 : self2.incarnation.rtt = row.incarnation.rtt := k2.2.1.trans k1.2.1
  have cong2 : self2.incarnation.congestion = row.incarnation.congestion := k2.2.2.trans k1.2.2
  obtain ⟨⟨r, b1⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr_eq : r = row.incarnation.congestion.recovery := by
    rw [← cong2]
    cases hc : self2.incarnation.congestion.recovery <;> rw [hc] at hr <;>
      exact (Prod.mk.inj (ok_inj hr)).1.symm
  obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
  have k3 : sc = { self2.incarnation.send_cold with timer_resent_end := sc.timer_resent_end } := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      obtain rfl := ok_inj hsc; rfl
    · obtain rfl := ok_inj hsc; rfl
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  have hb2_iff : b2 = true ↔ row.incarnation.congestion.recovery = .Fast := by
    rw [← hr_eq]
    cases r <;> obtain rfl := ok_inj hb2 <;> simp
  obtain ⟨sc1, hsc1, h⟩ := bind_ok_inv h
  have k4 : (row.incarnation.congestion.recovery = .Fast ∧ plan.seq.val < endSeq.val) →
      ∃ rr, RoundRr row.incarnation.rtt rr ∧
        sc1.ep_round_until = TcpEffect.greater row.incarnation.send_cold.ep_round_until
          (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64)) := by
    intro hy
    split at hsc1
    · obtain ⟨rr, hrr, hu⟩ := round_sent_rr hsc1
      refine ⟨rr, by rw [← rtt2]; exact hrr, ?_⟩
      rw [hu, k3, cold2]
    · rename_i hg
      exfalso
      apply hg
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hb2_iff.mpr hy.1, (u64_lt_iff _ _).mpr hy.2⟩
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hfinal : row'.incarnation.send_cold =
      { sc1 with
        prev_loss_end := i4,
        ts_bytes := row'.incarnation.send_cold.ts_bytes,
        ts_bytes_at := row'.incarnation.send_cold.ts_bytes_at } := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; rfl
      · obtain rfl := ok_inj h; rfl
    · obtain rfl := ok_inj h; rfl
  intro hy
  obtain ⟨rr, hrr, hu⟩ := k4 hy
  exact ⟨rr, hrr, by rw [hfinal]; exact hu⟩

/-- `Conn::sent_cold` with `COLD_TX` set writes `UntilCold`. -/
private theorem sentCold_until (row row' : conn.Conn B E) (plan : output.Plan)
    (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM row plan pm endSeq now = ok row')
    (htx : (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8) :
    UntilCold row row' plan endSeq now := by
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM h
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM row plan pm endSeq now hcnt] at h
  split at h
  · have := coldTail_until iR iM eR eM _ _ _ _ _ _ h
    exact this
  · have := coldTail_until iR iM eR eM _ _ _ _ _ _ h
    exact this

/-- The retry block of `Conn::sent`: without text it keeps the send bookkeeping, the congestion
state, the cold mask and the estimator; with text and `COLD_TX` set it writes `UntilCold`. -/
private theorem tup_until (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    (¬ 0 < plan.text.val → (tupToConn tup).incarnation.send_cold = self5.incarnation.send_cold ∧
      (tupToConn tup).incarnation.congestion = self5.incarnation.congestion ∧
      (tupToConn tup).incarnation.cold_mask = self5.incarnation.cold_mask ∧
      (tupToConn tup).incarnation.rtt = self5.incarnation.rtt) ∧
    (0 < plan.text.val → (self5.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 →
      UntilCold self5 (tupToConn tup) plan end1 now) := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨tup2, htup2, run⟩ := bind_ok_inv run
    have hfields : (tupToConn tup).incarnation.send_cold =
          (tupToConn tup2).incarnation.send_cold ∧
        (tupToConn tup).incarnation.congestion = (tupToConn tup2).incarnation.congestion ∧
        (tupToConn tup).incarnation.cold_mask = (tupToConn tup2).incarnation.cold_mask ∧
        (tupToConn tup).incarnation.rtt = (tupToConn tup2).incarnation.rtt := by
          as_aux_lemma =>
      rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain rfl := ok_inj run
      dsimp only [tupToConn]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hcold := hfields.1
    have huntil : UntilCold self5 (tupToConn tup) plan end1 now ↔
        UntilCold self5 (tupToConn tup2) plan end1 now := by
      unfold UntilCold; rw [hcold]
    rw [huntil, hcold, hfields.2.1, hfields.2.2.1, hfields.2.2.2]
    split at htup2
    · rename_i hpos
      obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
      simp only [lift, bind_ok] at htup2
      obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
      obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
      obtain rfl := ok_inj htup2
      have hpos' : 0 < plan.text.val := by
        simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hpos
      refine ⟨fun hn => absurd hpos' hn, fun _ htx => ?_⟩
      dsimp only [tupToConn]
      split at hs6_t
      · have := sentCold_until iR iM eR eM _ _ _ _ _ _ hs6_t htx
        exact this
      · rename_i hmask
        exact absurd (bne_iff_ne.mpr (tx_in_cold _ htx)) hmask
    · rename_i hnpos
      have hnpos' : ¬ 0 < plan.text.val := by
        simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
      obtain rfl := ok_inj htup2
      exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hp => absurd hp hnpos'⟩
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp =>
      hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj run
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hp => absurd hp hnpos⟩

/-- The steps of `Conn::sent` after the retry block: a send of SYN or FIN without text while
`COLD_TX` is set writes `UntilCold`; any other keeps the send bookkeeping. -/
private theorem after_tuple_until (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    (¬ (synFin ≠ 0#u8 ∧ plan.text = 0#u64) →
      sent.incarnation.send_cold = before.incarnation.send_cold) ∧
    (synFin ≠ 0#u8 → plan.text = 0#u64 →
      (before.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 →
        UntilCold before sent plan endSeq now) := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.send_cold = coldRow.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentCold : sent.incarnation.send_cold = coldRow.incarnation.send_cold := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  split at coldRun
  · rename_i hsf
    have hsf' : synFin ≠ 0#u8 := by simpa using hsf
    split at coldRun
    · rename_i ht
      split at coldRun
      · have sc := sentCold_until iR iM eR eM _ _ _ _ _ _ coldRun
        refine ⟨fun hn => absurd ⟨hsf', ht⟩ hn, fun _ _ htx => ?_⟩
        have u := sc htx
        unfold UntilCold at u ⊢
        rw [sentCold]
        exact u
      · rename_i htx
        obtain rfl := ok_inj coldRun
        exact ⟨fun hn => absurd ⟨hsf', ht⟩ hn,
          fun _ _ hne => absurd (bne_iff_ne.mpr hne) htx⟩
    · rename_i ht
      obtain rfl := ok_inj coldRun
      exact ⟨fun _ => sentCold, fun _ h0 => absurd h0 ht⟩
  · rename_i hsf
    obtain rfl := ok_inj coldRun
    exact ⟨fun _ => sentCold,
      fun hne => absurd (Classical.not_not.mp (fun h => hsf (bne_iff_ne.mpr h))) hne⟩

/-- **`Conn::sent` and the round's smoothed-RTT end.** In fast recovery a send that occupies
sequence space (`e1` is the end of its sequence space) raises `ep_round_until` to the clock
plus the round RTT read from the estimator the row had before the send. -/
theorem sent_until_rr (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) (sound : ColdMaskSound old)
    (fast : old.incarnation.congestion.recovery = .Fast)
    (e1 : Nat)
    (he1 : e1 = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1
          else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1
          else 0))
    (occ : built.plan.seq.val < e1) :
    ∃ rr, RoundRr old.incarnation.rtt rr ∧
      sent.incarnation.send_cold.ep_round_until =
        TcpEffect.greater old.incarnation.send_cold.ep_round_until
          (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64)) := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix_karn iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState hend hendNe _next hmax _acked _unacked tupleRun
    remainder _cold1 _karn keep _cwnd5
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have cong5 : self5.incarnation.congestion.recovery = old.incarnation.congestion.recovery := by
    rw [shape5, shape4, shape3, shape2]
    exact congrArg (·.recovery) keep.2.2.2.2.2.2.2.1
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have rtt5 : self5.incarnation.rtt = old.incarnation.rtt := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨_, _, _, _, _, _, k7, -⟩ := keep
  obtain ⟨-, k7b⟩ := Prod.mk.inj k7
  have occ5 : built.plan.seq.val < end1.val := by rw [hend, ← he1]; exact occ
  have hne : end1 ≠ built.plan.seq := by
    intro h; rw [h] at occ5; exact Nat.lt_irrefl _ occ5
  have htx : (old.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 := by
    intro h0
    have hnot : coldTx old = false := by
      cases hct : coldTx old
      · rfl
      · exfalso
        apply sound.1 hct
        have := congrArg UScalar.val h0
        rw [UScalar.val_and] at this
        exact this
    unfold coldTx at hnot
    simp only [Bool.or_eq_false_iff] at hnot
    have hrec := hnot.1.1.1.2
    simp only [conn.Conn.congestion] at hrec
    rw [fast] at hrec
    cases hrec
  have T := tup_until iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple
    tupleRun
  have A := after_tuple_until iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  have fast5 : self5.incarnation.congestion.recovery = .Fast := by rw [cong5]; exact fast
  by_cases ht : 0 < built.plan.text.val
  · have ht0 : built.plan.text ≠ 0#u64 := fun h0 => by rw [h0] at ht; exact absurd ht (by decide)
    have same := A.1 (fun c => ht0 c.2)
    obtain ⟨rr, hrr, hu⟩ := (T.2 ht) (by rw [mask5]; exact htx) ⟨fast5, occ5⟩
    refine ⟨rr, by rw [← rtt5]; exact hrr, ?_⟩
    rw [same, hu, cold5]
    dsimp only
    rw [k7b]
  · obtain ⟨tc, tg, tm, tr⟩ := T.1 ht
    have hsf : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
      rcases hendNe.mp hne with h | h
      · exact absurd h ht
      · exact h
    have ht0 : built.plan.text = 0#u64 := by
      apply UScalar.eq_of_val_eq; have := Nat.eq_zero_of_not_pos ht; simpa using this
    obtain ⟨rr, hrr, hu⟩ := A.2 hsf ht0 (by rw [tm, mask5]; exact htx)
      ⟨by rw [tg]; exact fast5, occ5⟩
    refine ⟨rr, by rw [← rtt5, ← tr]; exact hrr, ?_⟩
    rw [hu, tc, cold5]
    dsimp only
    rw [k7b]

end Native

/-! ## Against the log's estimate -/

private theorem u64_max_val : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min 18446744073709551615 (a.val + b.val) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val]

private theorem rounded_upper_bound (upper : Nat) :
    upper ≤ ((upper + 65535) / 65536) * 65536 := by
  omega

/-- **The round's end after a fast-recovery send, against the log's smoothed RTT.** For a send
that occupies sequence space in fast recovery, a finite `ep_round_until` covers the
log's smoothed RTT, or the initial RTO before the first sample. -/
theorem sent_round_until {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built) (inc : Inc Msg)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) (sound : ColdMaskSound old)
    (four : HasFourTuple old.state)
    (est : TcpLayerTopRowRecovery.RtoEst old inc)
    (fast : old.incarnation.congestion.recovery = .Fast)
    (e1 : Nat)
    (he1 : e1 = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1
          else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1
          else 0))
    (occ : built.plan.seq.val < e1)
    (hrto : 1000 ≤ old.incarnation.rtt.rto.val)
    (bounded : (RttProofs.tcp old.incarnation.rtt).Bounded)
    (finite : sent.incarnation.send_cold.ep_round_until.val < seq.FAR.val) :
    (now.val : Rat) +
        max 1 (((rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate.map
          Prod.fst).getD tcpEndpointConfig.rto.initial) ≤
      (sent.incarnation.send_cold.ep_round_until.val : Rat) := by
  obtain ⟨rr, ⟨hsome, hnone⟩, hu⟩ := sent_until_rr iR iM eR eM now old sent built run sound fast
    e1 he1 occ
  have huv : sent.incarnation.send_cold.ep_round_until.val =
      max old.incarnation.send_cold.ep_round_until.val
        (min 18446744073709551615 (now.val + max rr.val 1)) := by
    rw [hu, TcpEffect.greater_val, sat_add_val, TcpEffect.greater_val]; rfl
  have fits : now.val + max rr.val 1 < 18446744073709551615 := by
    rw [seq.FAR_val, huv] at finite
    omega
  have key (delay : Nat) (lower : delay ≤ max rr.val 1) :
      now.val + delay ≤ sent.incarnation.send_cold.ep_round_until.val := by
    rw [huv]
    omega
  have hc := est four
  change RttSpec.Precision.ContainsEstimate
    (RttProofs.tcp old.incarnation.rtt).estimate _ at hc
  have hmap : (RttProofs.tcp old.incarnation.rtt).estimate =
      old.incarnation.rtt.estimate.map RttProofs.estimate := rfl
  rw [hmap] at hc
  have hinit : tcpEndpointConfig.rto.initial = 1000 := rfl
  cases hne : old.incarnation.rtt.estimate with
  | none =>
    rw [hne] at hc
    cases hse : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate with
    | some mv =>
      rw [hse] at hc
      obtain ⟨m, v⟩ := mv
      simp [RttSpec.Precision.ContainsEstimate] at hc
    | none =>
      have hr := hnone hne
      have hk := key 1000 (by omega)
      simp only [Option.map_none, Option.getD_none, hinit]
      have hk' : ((now.val + 1000 : Nat) : Rat) ≤
          (sent.incarnation.send_cold.ep_round_until.val : Rat) := by exact_mod_cast hk
      have h1000 : max (1 : Rat) 1000 = 1000 := by norm_num
      rw [h1000]
      push_cast at hk'
      exact hk'
  | some e =>
    rw [hne] at hc
    cases hse : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate with
    | none =>
      rw [hse] at hc
      simp [RttSpec.Precision.ContainsEstimate] at hc
    | some mv =>
      rw [hse] at hc
      obtain ⟨m, v⟩ := mv
      have hcm : (65536 : Rat) * m ≤ (e.smoothed.upper.val : Rat) := by
        have := hc.1.2
        simpa [RttProofs.estimate, RttProofs.interval, RttSpec.Precision.scale] using this
      have native := (bounded.2.2 (RttProofs.estimate e) (by simp [RttProofs.tcp, hne])).2.1
      simp only [RttProofs.estimate, RttProofs.interval, RttSpec.Precision.endpointLimit,
        RttSpec.Precision.scale] at native
      have hrr := hsome e hne (by omega)
      have hq : e.smoothed.upper.val ≤ rr.val * 65536 := by
        rw [hrr]
        exact rounded_upper_bound _
      have hk := key (max rr.val 1) (Nat.le_refl _)
      have hk' : ((now.val + max rr.val 1 : Nat) : Rat) ≤
          (sent.incarnation.send_cold.ep_round_until.val : Rat) := by exact_mod_cast hk
      have hqr : (e.smoothed.upper.val : Rat) ≤ (rr.val : Rat) * 65536 := by exact_mod_cast hq
      have hm : m ≤ (rr.val : Rat) := by linarith
      simp only [Option.map_some, Option.getD_some]
      have hmx : max (1 : Rat) m ≤ ((max rr.val 1 : Nat) : Rat) := by
        apply max_le
        · exact_mod_cast Nat.le_max_right rr.val 1
        · exact le_trans hm (by exact_mod_cast Nat.le_max_left rr.val 1)
      push_cast at hk' hmx ⊢
      linarith

/-- `Conn::sent` never lowers the round's smoothed-RTT end. -/
theorem sent_round_until_mono {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) (sound : ColdMaskSound old) :
    old.incarnation.send_cold.ep_round_until.val ≤
      sent.incarnation.send_cold.ep_round_until.val := by
  obtain ⟨e1, -, -, -, -, -, -, hcnt, hkp⟩ :=
    TcpLayerTopTimersRowEmitResidual.sent_cong iR iM eR eM now old sent built run sound
  by_cases hy : old.incarnation.congestion.recovery = .Fast ∧ built.plan.seq.val < e1.val
  · obtain ⟨-, -, mrs, rr, -, hu⟩ := hcnt hy
    rw [hu, TcpEffect.greater_val]
    exact Nat.le_max_left _ _
  · obtain ⟨-, -, hp⟩ := hkp hy
    rw [(Prod.mk.inj hp).2]

end TcpLayerTopRoundSentUntil
