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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Effect.Flight.HasRetry

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- A row off every cold planner (`planNewColdMask` clear) has `COLD_TX` clear. -/
private theorem tx_clear_of_not_cold {m : U8} (h : (m &&& TcpEffect.planNewColdMask) = 0#u8) :
    (m &&& conn.COLD_TX) = 0#u8 := by
  have bit : ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_TX.val = conn.COLD_TX.val := by
    rewrite [conn.COLD_TX_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
    decide
  have zero := congrArg UScalar.val h
  rw [TcpEffect.planNewColdMask, UScalar.val_and] at zero
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, ← bit, ← Nat.and_assoc, zero]
  exact Nat.zero_and _

private theorem cond_of {P Q A : Prop} (h : Q ∧ A) : (P → Q) ∧ A := ⟨fun _ => h.1, h.2⟩

private theorem cond_atMax {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {P : Prop} {c : conn.Conn B E} {pl : output.Plan}
    (h : (P → PlanFacts c pl) ∧ PlanNew eR eM c pl) :
    (P → PlanFacts c pl) ∧ PlanAtMax eR eM c pl :=
  ⟨h.1, fun occ _ => Or.inl (h.2 occ)⟩

private theorem plan_new_cold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (hcold : (c.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8)
    (hunsent : conn.Conn.unsent iR iM eR eM c = ok u)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    ((ProbeCold c → PlanFacts c pl) ∧ PlanNew eR eM c pl) ∧
      PlanRespectsInitialWindow eR eM c pl := by
  cases (TcpEffect.plan_new_cold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | awaits_ack _ ack =>
    have facts := plan_ack_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max ack
    exact ⟨cond_of facts, plan_initial_of_quiet facts.1.seq_le_max (plan_ack_quiet iR iM eR eM c pl ack).1⟩
  | limited_transmit _ limitedRun =>
    obtain ⟨boundsFor, atNext, _, room⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u pl limitedRun
    have bounds := TcpLayerSegmentOut.limitedTransmitPlan_of_for
      (TcpLayerSegmentOut.unsent_val iR iM eR eM c u hunsent) boundsFor
    have positive : 0 < pl.text.val := by
      obtain ⟨_, _, _, _, positive, _, _, _, _⟩ := bounds
      exact positive
    refine ⟨⟨fun _ => ⟨Or.inl (by rw [atNext]; exact hiss_next), by rw [atNext]; exact hnext_max, Or.inl ?_,
      fun hlt _ _ => absurd hlt (by rw [atNext]; exact Nat.lt_irrefl _)⟩,
      fun _ => ⟨atNext, Or.inr (Or.inr (Or.inr (Or.inr ⟨bounds, room, hcold⟩)))⟩⟩,
      fun _ _ => Or.inr ⟨atNext, bounds, room⟩⟩
    rw [atNext]
    constructor <;> omega
  | initial _ _ _ hinit =>
    match (TcpEffect.plan_new_initial_effect iR iM eR eM c u (.Segment pl)).mp hinit with
    | .cold_tx _ htx =>
      obtain ⟨facts, limit⟩ := plan_new_tx_facts iR iM eR eM c u true pl
        hiss_una huna_max hiss_next hnext_max hntw htx
      exact ⟨cond_of facts, fun _ exhausted => Or.inl (limit rfl exhausted)⟩
    | .hot_pos (text := text) hclear _ counted htxt =>
      have textBound : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val :=
        sendable_pick_bound iR iM eR eM c true u c.incarnation.agreed.send_mss text text
          (by simpa only [↓reduceIte] using counted) (Nat.le_refl _)
      obtain ⟨_, _, _, cap⟩ := TcpLayerSegmentOut.sendable_counted_bounds
        iR iM eR eM c u c.incarnation.agreed.send_mss text counted
      obtain ⟨facts, limit⟩ := plan_new_text_facts iR iM eR eM c u text pl
        hiss_una huna_max hiss_next hnext_max hntw hclear textBound htxt
      exact ⟨facts, fun _ ⟨outside, initial, spent⟩ => Or.inl (limit (cap outside initial spent))⟩
    | .hot_zero hclear _ htxt =>
      obtain ⟨facts, limit⟩ := plan_new_text_facts iR iM eR eM c u 0#u64 pl
        hiss_una huna_max hiss_next hnext_max hntw hclear (Or.inl rfl) htxt
      exact ⟨facts, fun _ _ => Or.inl (limit (Nat.zero_le _))⟩
  | tx _ _ initialOff htx =>
    refine ⟨cond_of (plan_new_tx_facts iR iM eR eM c u false pl
      hiss_una huna_max hiss_next hnext_max hntw htx).1, ?_⟩
    intro initialOn _
    exact (initialOn initialOff).elim

theorem plan_no_resend_counted_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl)) :
    ((ProbeCold c → PlanFacts c pl) ∧ PlanNew eR eM c pl) ∧
      PlanRespectsInitialWindow eR eM c pl := by
  have no_initial_of_not_cold :
      (c.incarnation.cold_mask &&& TcpEffect.planNewColdMask) = 0#u8 →
      PlanRespectsInitialWindow eR eM c pl := by
    intro masked initialOn _
    apply (initialOn ?_).elim
    have bit : ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
        conn.COLD_IW.val = conn.COLD_IW.val := by
      rewrite [conn.COLD_TX_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
      decide
    have zero := congrArg UScalar.val masked
    rw [TcpEffect.planNewColdMask, UScalar.val_and] at zero
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, ← bit, ← Nat.and_assoc, zero]
    exact Nat.zero_and _
  match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) _ _ _ ho hseg =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases (ok_inj hseg)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      have facts := plan_ack_facts iR iM eR eM c p hiss_una huna_max hiss_next hnext_max ho
      exact ⟨cond_of facts, plan_initial_of_quiet facts.1.seq_le_max
        (plan_ack_quiet iR iM eR eM c p ho).1⟩
  | .cold (unsent := u) hunsent _ hcold hcold_ok =>
    exact plan_new_cold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw
      hcold hunsent hcold_ok
  | .warm_zero _ _ hnc htxt =>
    refine ⟨(plan_new_text_facts iR iM eR eM c 0#u64 0#u64 pl
      hiss_una huna_max hiss_next hnext_max hntw (tx_clear_of_not_cold hnc) (Or.inl rfl) htxt).1,
      no_initial_of_not_cold hnc⟩
  | .warm_pos (unsent := u) (text := text) _ _ hnc ht1 htxt =>
    have htext_b : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
        c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val :=
      sendable_bound iR iM eR eM c u _ text text ht1 (le_refl _)
    refine ⟨(plan_new_text_facts iR iM eR eM c u text pl
      hiss_una huna_max hiss_next hnext_max hntw (tx_clear_of_not_cold hnc) htext_b htxt).1,
      no_initial_of_not_cold hnc⟩

theorem plan_no_resend_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl)) :
    (ProbeCold c → PlanFacts c pl) ∧ PlanNew eR eM c pl :=
  (plan_no_resend_counted_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max hntw h).1

/-- One walk of `output.Conn.plan` for `PlanFacts` and `PlanCursor`. -/
private theorem plan_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (_huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    (ProbeCold c → PlanFacts c pl) ∧ PlanAtMax eR eM c pl := by
  have segOf : ∀ {o : Option output.Plan}, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun seg => TcpEffect.segment_or_nothing_segment.mp seg
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack state ho h =>
    cases segOf h
    rcases state with hst | hst | hst
    · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed _ state => exact (state (by simp [TcpEffect.BeforeSync, hst])).elim
    · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed _ state => exact (state (by simp [TcpEffect.BeforeSync, hst])).elim
    · have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
      exact cond_of <| planAtMax_of_new <| plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
  | syn hst ho h =>
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    cases segOf h
    exact cond_of <| planAtMax_of_new <| plan_syn_facts iR iM eR eM c arrive.SYN pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
      (by rewrite [arrive.SYN_eq, arrive.FIN_eq]; decide) ho
  | synReceived hst h =>
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact cond_of <| planAtMax_of_new <| plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
        (by rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide) ho
    | fin _ _ _ =>
      have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      refine cond_of ⟨⟨Or.inl (hiss_next hft), hnext_max hft, Or.inl ?_, fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
        fun _ _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, this, hsynb⟩))⟩⟩
      dsimp only
      rw [this]; simp
    | ack _ _ ho h =>
      cases segOf h
      exact cond_of <| planAtMax_of_new <| plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
  | opened state h =>
    have hft : HasFourTuple c.incarnation.state := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> (trivial)
    have hntw : c.incarnation.state ≠ .TimeWait := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> (intro hc; cases hc)
    have hns : c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> (exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩)
    have hiss_nx : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val := hiss_next hft
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact cond_of <| planAtMax_of_new <| plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
        (by rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide) ho
    | pathRetry _ noResend active hpr _ =>
      obtain ⟨_, huna_s, _, _, hle_n, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure hpr
      have retryActive : c.flight.retry_end ≠ 0#u64 := by
        rw [TcpEffect.flight_has_retry_eq, Result.ok.injEq] at active
        exact bne_iff_ne.mp active
      have notFast := TcpLayerFlight.plan_path_retry_not_fast hpr
      have next_max := hnext_max hft
      have progress : PlanRetryOccupies c pl ∧ pl.seq.val < c.incarnation.send.next.val ∧
          c.flight.retry_at.val ≤ pl.seq.val ∧ c.incarnation.send.window > 0#u64 ∧
          (c.incarnation.congestion.recovery = .Timeout → pl.seq.val + pl.text.val ≤
            max c.incarnation.send.una.val c.incarnation.send_cold.timer_resent.end.val) ∧
          (pl.text = 0#u64 → (pl.flags &&& arrive.FIN) ≠ 0#u8) := by
        cases payload with
        | data positive _ _ =>
          obtain ⟨_, cursor, _, _, _, _, window, _, timeout⟩ :=
            TcpLayerFlight.plan_path_retry_retry_bounds hpr positive
          exact ⟨.data positive, by omega, cursor, window, timeout, fun empty => by rw [empty] at positive; exact (Nat.lt_irrefl 0 positive).elim⟩
        | fin pending cursor sent empty flags beforeNext window timeout =>
          exact ⟨.fin pending sent empty flags, beforeNext, cursor, window, timeout, fun _ => by
            rw [flags, arrive.ACK_eq, arrive.FIN_eq]
            decide⟩
      obtain ⟨occupied, below, cursor, window, timeout, finIfEmpty⟩ := progress
      have windowPositive : 0 < c.incarnation.send.window.val := window
      exact cond_of ⟨⟨Or.inl ((hiss hft).trans huna_s), by omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨noResend, below, window, notFast, retryActive, cursor, occupied, hle_n.trans next_max⟩)))),
        fun _ _ empty absent => (finIfEmpty empty absent).elim⟩,
        fun _ _ => Or.inr ⟨below, huna_s, occupied, hle_n.trans next_max, windowPositive, timeout⟩⟩
    | pathRetryAck _ _ _ _ _ ho =>
      exact cond_of <| planAtMax_of_new <| plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho
    | fresh _ _ _ h =>
      exact cond_atMax <| plan_no_resend_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
    | owed _ resend h =>
      cases hres : c.incarnation.resend with
      | No => exact absurd hres resend
      | First =>
        cases (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h with
        | none _ hnew =>
          exact cond_atMax <| plan_no_resend_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw hnew
        | held_ack _ _ ho1 =>
          exact cond_of <| planAtMax_of_new <| plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
        | direct hop _ =>
          cases (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp hop with
          | lost hl => exact absurd hres (by rw [hl]; intro e; cases e)
          | first _ hfirst =>
            have hok := TcpLayerSegmentOut.plan_first_ok iR iM eR eM c pl hfirst
            have hle_m : pl.seq.val ≤ c.incarnation.send.max.val := by
              rcases hok.2.2.2 with h1 | h1
              · rw [h1]; exact huna_max hft
              · omega
            exact cond_of ⟨⟨Or.inl (le_trans (hiss hft) hok.1), hle_m, Or.inr (Or.inl hres),
              fun _ _ ht hf => absurd (plan_first_occupies iR iM eR eM c pl hfirst) (by rw [ht]; simp [hf])⟩,
              fun _ hd => by
                rcases hd with hno | ⟨hpos, hsm⟩
                · rw [hres] at hno; cases hno
                · exfalso
                  have e := congrArg UScalar.val hsm
                  have := hok.2.1
                  omega⟩
      | Lost =>
        cases (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h with
        | none _ hnew =>
          exact cond_atMax <| plan_no_resend_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw hnew
        | held_ack _ _ ho1 =>
          exact cond_of <| planAtMax_of_new <| plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
        | direct hop _ =>
          cases (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp hop with
          | first hnl _ => exact absurd hres hnl
          | lost _ hlost_ok =>
            obtain ⟨lw, hap, hle_max⟩ := hlost hft hns hres
            have hpl := TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c pl hlost_ok hap hle_max
            have hrxt_lt : c.incarnation.send_cold.rxt.val < pl.seq.val + pl.text.val ∧ 0 < pl.text.val := by
              match (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp hlost_ok with
              | .planned (frm := frm) (hStart := hs) (text := text)
                  (from_ok := hfrm) (hole_ok := hhole) (not_blocked := hnb) (plan_ok := hp1) .. =>
                have hfrm_v : frm.val = max c.incarnation.send.una.val c.incarnation.send_cold.rxt.val := by
                  simp only [TcpEffect.max64_eq, TcpEffect.greater] at hfrm
                  split at hfrm
                  · rename_i hlt; obtain rfl := ok_inj hfrm
                    have hlt' : c.incarnation.send.una.val < c.incarnation.send_cold.rxt.val := hlt; omega
                  · rename_i hge; obtain rfl := ok_inj hfrm
                    have hge' : ¬ c.incarnation.send.una.val < c.incarnation.send_cold.rxt.val := hge; omega
                have hpa := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text pl hp1
                have hfb : frm.val ≤ hs.val := by
                  match (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hhole with
                  | .mk (hole := hhole') .. => exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole').1
                have ht_pos : 0 < text.val := by
                  unfold TcpEffect.planLostBlocked at hnb
                  rw [Bool.or_eq_false_iff] at hnb
                  have hne : text ≠ 0#u64 := fun h0 => by simp [h0] at hnb
                  have h0v : (0#u64 : U64).val = 0 := rfl
                  by_contra hle; apply hne; apply UScalar.eq_of_val_eq; omega
                rw [hpa.1, hpa.2]; exact ⟨by omega, ht_pos⟩
            simp only [conn.Conn.send, conn.Conn.agreed] at hpl
            exact cond_of ⟨⟨Or.inl (le_trans (hiss hft) hpl.1), by omega, Or.inr (Or.inr (Or.inl ⟨hres, hrxt_lt.1, le_of_lt hpl.2.1⟩)),
              fun _ _ ht _ => absurd hrxt_lt.2 (by rw [ht]; exact Nat.lt_irrefl 0)⟩,
              fun _ hd => by
                rcases hd with hno | ⟨_, hsm⟩
                · rw [hres] at hno; cases hno
                · exfalso
                  have e := congrArg UScalar.val hsm
                  have := hpl.2.1
                  omega⟩

theorem plan_gives_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (hcold : c.incarnation.state ≠ .SynSent → ProbeCold c)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl := by
  by_cases synSent : c.incarnation.state = .SynSent
  · have hft : HasFourTuple c.incarnation.state := by rw [synSent]; trivial
    cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
    | syn _ ho seg =>
      cases TcpEffect.segment_or_nothing_segment.mp seg
      exact (plan_syn_facts iR iM eR eM c arrive.SYN pl (hiss hft) (huna_max hft) (hiss_next hft)
        (hnext_max hft) (by rewrite [arrive.SYN_eq, arrive.FIN_eq]; decide) ho).1
    | ack state _ _ => simp [TcpEffect.AckOnly, synSent] at state
    | synReceived state _ => simp [synSent] at state
    | opened state _ => simp [TcpEffect.Opened, synSent] at state
  · exact (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).1
      (hcold synSent)

/-- **The planner side of a send** (`output.Conn.plan`): with no resend owed, a planned
segment that uses sequence space starts at SND.NXT and is a SYN, window-bounded text, a FIN
alone, or a persist probe (`PlanKind`). -/
theorem plan_gives_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanCursor eR eM c pl :=
  fun noResend occupied =>
    (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2 occupied
      (Or.inl noResend)

/-- **A planned segment with text at SND.MAX** (`output.Conn.plan`), whatever resend is owed,
starts at SND.NXT and is a SYN, window-bounded text, a FIN alone, a persist probe or Limited
Transmit (`PlanKind`): a resend owed plans its segment below SND.MAX (`plan_first_ok`,
`plan_lost_within`) or falls back to `plan_no_resend`. -/
theorem plan_text_at_max {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (positive : 0 < pl.text.val) (atMax : pl.seq = c.incarnation.send.max) :
    pl.seq = c.incarnation.send.next ∧ PlanKind eR eM c pl :=
  match (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2
    (Or.inl positive) (Or.inr ⟨positive, atMax⟩) with
  | Or.inl hok => hok
  | Or.inr hpr => by
      have : pl.seq.val = c.incarnation.send.max.val := congrArg UScalar.val atMax
      have := hpr.withinMax
      omega

/-- **Where an occupying planned segment starts** (`output.Conn.plan`): at SND.NXT, or it is the
segment `plan_first` gives with the first segment owed again, or the one `plan_lost` gives with the
lost segments owed again, or a path-MTU retry from `plan_path_retry` with a retry armed. -/
theorem plan_owed_origin {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (_huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    pl.seq = c.incarnation.send.next ∨
      (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .Lost ∧ output.Conn.plan_lost iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .No ∧ flight.Flight.has_retry c.flight = ok true ∧
        output.Conn.plan_path_retry iR iM eR eM c = ok (some pl)) := by
  have segOf : ∀ {o : Option output.Plan}, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun seg => TcpEffect.segment_or_nothing_segment.mp seg
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack state ho h =>
    cases segOf h
    rcases state with hst | hst | hst
    · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed _ state => exact (state (by simp [TcpEffect.BeforeSync, hst])).elim
    · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed _ state => exact (state (by simp [TcpEffect.BeforeSync, hst])).elim
    · have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
      exact Or.inl ((plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1
  | syn hst ho h =>
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    cases segOf h
    exact Or.inl ((plan_syn_facts iR iM eR eM c arrive.SYN pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by rewrite [arrive.SYN_eq, arrive.FIN_eq]; decide) ho).2 occ).1
  | synReceived hst h =>
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact Or.inl ((plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide) ho).2 occ).1
    | fin _ _ _ =>
      have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      exact Or.inl rfl
    | ack _ _ ho h =>
      cases segOf h
      exact Or.inl ((plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1
  | opened state h =>
    have hft : HasFourTuple c.incarnation.state := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> (trivial)
    have hntw : c.incarnation.state ≠ .TimeWait := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> (intro hc; cases hc)
    have hiss_nx : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val := hiss_next hft
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact Or.inl ((plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) pl (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide) ho).2 occ).1
    | pathRetry _ noResend hasRetry hpr _ =>
      exact Or.inr (Or.inr (Or.inr ⟨noResend, hasRetry, hpr⟩))
    | pathRetryAck _ _ _ _ _ ho =>
      exact Or.inl ((plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho).2 occ).1
    | fresh _ _ _ h =>
      exact Or.inl ((plan_no_resend_facts iR iM eR eM c pl (hiss hft) (huna_max hft)
        hiss_nx (hnext_max hft) hntw h).2 occ).1
    | owed _ resend h =>
      cases hres : c.incarnation.resend with
      | No => exact absurd hres resend
      | First =>
        cases (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h with
        | none _ hnew =>
          exact Or.inl ((plan_no_resend_facts iR iM eR eM c pl (hiss hft) (huna_max hft)
            hiss_nx (hnext_max hft) hntw hnew).2 occ).1
        | held_ack _ _ ho1 =>
          exact Or.inl ((plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1).2 occ).1
        | direct hop _ =>
          cases (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp hop with
          | lost hl => exact absurd hres (by rw [hl]; intro e; cases e)
          | first _ hfirst => exact Or.inr (Or.inl ⟨rfl, hfirst⟩)
      | Lost =>
        cases (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h with
        | none _ hnew =>
          exact Or.inl ((plan_no_resend_facts iR iM eR eM c pl (hiss hft) (huna_max hft)
            hiss_nx (hnext_max hft) hntw hnew).2 occ).1
        | held_ack _ _ ho1 =>
          exact Or.inl ((plan_ack_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1).2 occ).1
        | direct hop _ =>
          cases (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp hop with
          | first hnl _ => exact absurd hres hnl
          | lost _ hlost_ok => exact Or.inr (Or.inr (Or.inl ⟨rfl, hlost_ok⟩))

#print axioms plan_owed_origin

#print axioms plan_gives_facts

#print axioms plan_gives_cursor

#print axioms plan_text_at_max

end TcpLayerTopTimersBurstSent
