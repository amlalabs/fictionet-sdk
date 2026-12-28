import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Data.Tick.ProbeTimeoutState
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # A tick leaves no expired TIME-WAIT row (`TcpLayerTopTimersTickTwLive`)

`output.Conn.tick` at `now` closes a TIME-WAIT row whose 2 MSL ran out
(`time_wait_due`, conn.rs), and no branch of the tick enters TIME-WAIT.
So a row the tick leaves in TIME-WAIT is live at
`now`: `now < time_wait`, or the deadline is FAR without `tw_at_far`.

* `twLive_of_not_due`: the arithmetic from `¬ time_wait_due`.
* `rto_tw_live`: `retransmit_timeout` of a row out of TIME-WAIT.
* `tick_tw_live`: the tick.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopInv (TwLive)
open TcpLayerTopCloseArriveClosingTick (TickPremises)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickTwLive

private theorem imp_cases {P Q R : Prop} (h1 : P → Q) (h2 : ¬ P → R) : Q ∨ R := by
  by_cases h : P
  · exact Or.inl (h1 h)
  · exact Or.inr (h2 h)

private theorem ite_state {B E : Type} (X : conn.Conn B E) (c : Prop) [Decidable c] (A C : conn.Conn B E)
    (hA : A.incarnation.state = X.incarnation.state) (hC : C.incarnation.state = X.incarnation.state) :
    (if c then A else C).incarnation.state = X.incarnation.state := by
  split <;> assumption

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `¬ time_wait_due now` gives `TwLive now`. -/
theorem twLive_of_not_due (row : conn.Conn B E) (now : U64)
    (h : ¬ ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) : TwLive now row := by
  intro _
  change now.val < row.incarnation.timers.time_wait.val ∨
    (row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = false)
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have htw : row.incarnation.timers.time_wait.val ≤ 18446744073709551615 := by scalar_tac
  have hnow : now.val ≤ 18446744073709551615 := by scalar_tac
  by_cases hlt : row.incarnation.timers.time_wait.val < seq.FAR.val
  · left; omega
  · have heq : row.incarnation.timers.time_wait = seq.FAR := UScalar.eq_of_val_eq (by omega)
    cases hf : row.incarnation.tw_at_far
    · exact Or.inr ⟨heq, rfl⟩
    · left
      have hne : now ≠ seq.FAR := fun h0 => h (Or.inr ⟨h0, hf⟩)
      have hne' : now.val ≠ seq.FAR.val := fun h0 => hne (UScalar.eq_of_val_eq h0)
      rw [heq]; omega

/-- Retransmission timeout of a row out of TIME-WAIT leaves it out of TIME-WAIT. -/
theorem rto_tw_live (X Y : conn.Conn B E) (now : U64)
    (p2 : X.send.una.val ≤ X.send.max.val)
    (p3 : X.send.max.val - X.send.una.val ≤ 1073741826)
    (p4 : X.congestion.mss.val ≤ 65535)
    (p5 : X.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 })
    (p6 : (RttProofs.config X.rtt_config).Valid)
    (p7 : (RttProofs.tcp X.rtt).Bounded)
    (p8 : 1000 ≤ X.rtt.rto.val) (p9 : X.rtt.rto.val ≤ 60000)
    (hX : X.incarnation.state ≠ .TimeWait)
    (run : output.Conn.retransmit_timeout bR bM eR eM X now = ok Y) : TwLive now Y := by
  intro hY
  change Y.incarnation.state = .TimeWait at hY
  have spec := TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM X now p2 p3 p4 p5 p6 p7 p8 p9
  dsimp only at spec
  obtain ⟨Y', run', hr2, hnr2⟩ := spec
  rw [run] at run'; obtain rfl := ok_inj run'
  rcases imp_cases hr2 hnr2 with ⟨hlisten, habort⟩ | hkeep
  · by_cases hpas : X.incarnation.state = .SynReceived ∧
        TcpLayerReturnsToListen.returnsToListen X = true
    · obtain ⟨_, row', _, hrun', hshape, _⟩ :=
        TcpLayerTopTimersTickRto.passive_back_to_listen_spec bR bM eR eM _
      rw [hlisten hpas] at hrun'
      obtain rfl := ok_inj hrun'
      rw [hshape] at hY; cases hY
    · obtain ⟨_, _, hshape⟩ := habort hpas
      rw [hshape] at hY; cases hY
  · exfalso; apply hX
    rcases hkeep with ⟨_, hw⟩ | ⟨_, hrest⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := hw
      rcases hb with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hb⟩ <;> rw [hb] at hY <;> dsimp only at hY <;>
        (rw [ite_state X] at hY; exact hY; all_goals rfl)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩ := hrest
      have hho_st : ∀ r : conn.Conn B E, (TcpLayerTopTimersTickRto.halfOpenArmed r).incarnation.state =
          r.incarnation.state := fun r => by
        unfold TcpLayerTopTimersTickRto.halfOpenArmed; split_ifs <;> rfl
      rw [hb, hho_st] at hY
      rw [ite_state X] at hY; exact hY; all_goals rfl

/-- `IdleKept` keeps every field but the idle deadlines, the wake and the keepalive
bookkeeping. -/
private theorem idleKept_keep {r r' : conn.Conn B E} {now : U64}
    (h : TcpLayerTopTimersTickCalmIdle.IdleKept r r' now) :
    r'.incarnation.state = r.incarnation.state ∧
    r'.incarnation.timers.time_wait = r.incarnation.timers.time_wait ∧
    r'.incarnation.tw_at_far = r.incarnation.tw_at_far ∧
    r'.incarnation.timers.retransmit = r.incarnation.timers.retransmit ∧
    r'.incarnation.send = r.incarnation.send ∧
    r'.incarnation.congestion = r.incarnation.congestion ∧
    r'.incarnation.rtt = r.incarnation.rtt ∧
    r'.incarnation.rtt_config = r.incarnation.rtt_config := by
  rcases h with rfl | ⟨r1, _, rfl, rearmed⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The tick leaves no expired TIME-WAIT row.** -/
theorem tick_tw_live (row row1 : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (hret : row.incarnation.state = .TimeWait → row.incarnation.timers.retransmit = seq.FAR)
    (htick : output.Conn.tick bR bM eR eM row now = ok row1) : TwLive now row1 := by
  intro hY
  change row1.incarnation.state = .TimeWait at hY
  have prem0 := prem
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  obtain ⟨row', htick', hquiet, hclose, horphan, hbody⟩ := spec
  rw [htick] at htick'; obtain rfl := ok_inj htick'
  have closeNot : ∀ (c : conn.Conn B E), arrive.Conn.close_row bR bM eR eM c = ok row1 → False := by
    intro c hc
    obtain ⟨_, _, _, hc', hshape⟩ := TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM c
    rw [hc] at hc'; obtain rfl := ok_inj hc'
    rw [hshape.1] at hY; cases hY
  by_cases ht : row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
  · exact (closeNot _ (hclose ht)).elim
  by_cases hw : TcpEffect.tickWakeDue row now = true
  swap
  · have h0 := hquiet ⟨hw, ht⟩
    subst h0
    exact twLive_of_not_due _ now (fun hd => ht ⟨hY, hd⟩) hY
  by_cases ho : TcpEffect.isFinWait2Due row now = true
  · have discards := horphan ⟨hw, ht, ho⟩
    rw [TcpEffect.flush_and_close_eq] at discards
    exact (closeNot _ discards).elim
  obtain ⟨closed, rowI, hidle, hcl, hncl⟩ := hbody ⟨hw, ht, ho⟩
  cases closed with
  | true =>
    have h1 := hcl rfl
    subst h1
    obtain ⟨closed', r', heq, hct, _⟩ := TcpLayerTopTimersTickRow.idle_due_spec bR bM eR eM
      { row with owes := true, now := if row.now.val < now.val then now else row.now } now p1 p10
    rw [hidle] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj heq)
    obtain ⟨_, _, _, hshape⟩ := hct rfl
    rw [hshape] at hY; cases hY
  | false =>
    obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept bR bM eR eM
      { row with owes := true, now := if row.now.val < now.val then now else row.now } _ now p1 p10 hidle
    obtain ⟨row2, hrow2, ack_owed', ack_t', persist_t', wake_t', _, _, _, hfinK, hfinB⟩ := hncl rfl
    obtain ⟨kst, ktw, kfar, kre, ksend, kcong, krtt, kcfg⟩ := idleKept_keep hk
    have q2 : rowI.send.una.val ≤ rowI.send.max.val := by
      change rowI.incarnation.send.una.val ≤ rowI.incarnation.send.max.val; rw [ksend]; exact p2
    have q3 : rowI.send.max.val - rowI.send.una.val ≤ 1073741826 := by
      change rowI.incarnation.send.max.val - rowI.incarnation.send.una.val ≤ 1073741826; rw [ksend]; exact p3
    have q4 : rowI.congestion.mss.val ≤ 65535 := by
      change rowI.incarnation.congestion.mss.val ≤ 65535; rw [kcong]; exact p4
    have q5 : rowI.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
      change rowI.incarnation.rtt_config = _; rw [kcfg]; exact p5
    have q6 : (RttProofs.config rowI.rtt_config).Valid := by
      change (RttProofs.config rowI.incarnation.rtt_config).Valid; rw [kcfg]; exact p6
    have q7 : (RttProofs.tcp rowI.rtt).Bounded := by
      change (RttProofs.tcp rowI.incarnation.rtt).Bounded; rw [krtt]; exact p7
    have q8 : 1000 ≤ rowI.rtt.rto.val := by
      change 1000 ≤ rowI.incarnation.rtt.rto.val; rw [krtt]; exact p8
    have q9 : rowI.rtt.rto.val ≤ 60000 := by
      change rowI.incarnation.rtt.rto.val ≤ 60000; rw [krtt]; exact p9
    have h2 : TwLive now row2 := by
      split at hrow2
      · rename_i hre
        have hnt : rowI.incarnation.state ≠ .TimeWait := fun h => by
          rw [kre] at hre
          have h0 := hret (kst ▸ h)
          rw [h0] at hre
          exact Nat.lt_irrefl _ hre.2
        split at hrow2
        · cases hfh : rowI.incarnation.retrans.first_handoff with
          | None =>
            rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM _ _ hfh] at hrow2
            obtain ⟨_, hcm, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
              { rowI with incarnation.timers.retransmit := seq.FAR, incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
            rw [hcm] at hrow2; obtain rfl := ok_inj hrow2
            exact fun h => (hnt h).elim
          | Deferred =>
            obtain ⟨mask, deadline, _, hrun⟩ :=
              TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM _ now hfh
            dsimp only at hrun
            rw [hrun] at hrow2
            split at hrow2
            · refine rto_tw_live bR bM eR eM _ _ now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrow2
              all_goals first | exact q2 | exact q3 | exact q4 | exact q5 | exact q6 | exact q7 | exact q8 | exact q9 | exact hnt
            · obtain rfl := ok_inj hrow2
              exact fun h => (hnt h).elim
        · exact rto_tw_live bR bM eR eM _ _ now q2 q3 q4 q5 q6 q7 q8 q9 hnt hrow2
      · rw [hrow2]
        intro hY2
        exact twLive_of_not_due rowI now (fun hd => ht ⟨by rw [← kst]; exact hY2,
          by rw [ktw, kfar] at hd; exact hd⟩) hY2
    -- A window probe that ends the row leaves it CLOSED or in LISTEN; one that goes on
    -- keeps its state and TIME-WAIT clock.
    by_cases probe : (row2.incarnation.timers.persist.val ≤ now.val ∧
        row2.incarnation.timers.persist.val < seq.FAR.val) ∧
      TcpEffect.probing
        { row2 with
          incarnation.ack_owed := ack_owed',
          incarnation.timers := { row2.incarnation.timers with ack := ack_t' } } = true
    · cases hfinB probe.1 probe.2 with
      | early => exact h2 hY
      | ended _ run =>
        rcases (TcpLayerTopDataTick.probe_timeout_state bR bM eR eM probe.2 run).1 rfl with closed | listen
        · exact nomatch closed.symm.trans hY
        · exact nomatch listen.symm.trans hY
      | @owed out _ run =>
        obtain ⟨same, clock, far⟩ := (TcpLayerTopDataTick.probe_timeout_state bR bM eR eM probe.2 run).2 rfl
        show now.val < out.incarnation.timers.time_wait.val ∨
          (out.incarnation.timers.time_wait = seq.FAR ∧ out.incarnation.tw_at_far = false)
        rw [clock, far]
        exact h2 (same.symm.trans hY)
    · have hfin := hfinK (fun reached => Bool.eq_false_iff.mpr (fun p => probe ⟨reached, p⟩))
      subst hfin
      exact h2 hY

end TcpLayerTopTimersTickTwLive
