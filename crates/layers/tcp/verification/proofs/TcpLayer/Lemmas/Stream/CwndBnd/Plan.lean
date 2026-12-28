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
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

/-! # TcpLayerTopStreamCwndBndPlan: where a planned segment comes from, for `cwndBnd_new`

`plan_cwnd_walk`: a segment `output.Conn.plan` gives is one `PlanNew` describes (it starts at
SND.NXT and is a SYN, text within the send window and cwnd from SND.UNA, a FIN alone, a persist
probe or Limited Transmit), or the segment `plan_first` owes again (a fast retransmit, a partial
acknowledgment's retransmission, or the one-octet resend into a zero window), or the lost segment
`plan_lost` gives (RFC 6675 section 4, `NextSeg` rule 1), or an armed path-MTU repair
`plan_path_retry` gives with no resend owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
open TcpLayerTopTimersBurstSent
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamCwndBnd

theorem plan_cwnd_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    (PlanNew eR eM c pl ∧ PlanRespectsInitialWindow eR eM c pl) ∨
      (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .Lost ∧ output.Conn.plan_lost iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .No ∧ flight.Flight.has_retry c.flight = ok true ∧
        output.Conn.plan_path_retry iR iM eR eM c = ok (some pl)) := by
  have ack {p : output.Plan} (four : HasFourTuple c.incarnation.state)
      (run : output.Conn.plan_ack iR iM eR eM c = ok (some p)) :
      PlanNew eR eM c p ∧ PlanRespectsInitialWindow eR eM c p := by
    obtain ⟨facts, new⟩ := plan_ack_facts iR iM eR eM c p (hiss four) (huna_max four)
      (hiss_next four) (hnext_max four) run
    exact ⟨new, plan_initial_of_quiet facts.seq_le_max (plan_ack_quiet iR iM eR eM c p run).1⟩
  have syn {flags : U8} {p : output.Plan} (four : HasFourTuple c.incarnation.state)
      (bit : (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true)
      (run : output.Conn.plan_syn iR iM eR eM c flags = ok (some p)) :
      PlanNew eR eM c p ∧ PlanRespectsInitialWindow eR eM c p := by
    obtain ⟨facts, new⟩ := plan_syn_facts iR iM eR eM c flags p (hiss four) (huna_max four)
      (hiss_next four) (hnext_max four) bit run
    refine ⟨new, plan_initial_of_quiet facts.seq_le_max ?_⟩
    cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp run with
    | syn _ =>
      rfl
    | ack _ run =>
      exact (plan_ack_quiet iR iM eR eM c p run).1
  have newPlan {p : output.Plan} (four : HasFourTuple c.incarnation.state)
      (openState : c.incarnation.state ≠ .TimeWait)
      (run : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment p)) :
      PlanNew eR eM c p ∧ PlanRespectsInitialWindow eR eM c p := by
    obtain ⟨⟨_, new⟩, count⟩ := plan_no_resend_counted_facts iR iM eR eM c p (hiss four)
      (huna_max four) (hiss_next four) (hnext_max four) openState run
    exact ⟨new, count⟩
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
    · exact Or.inl (ack (by rw [hst]; trivial) ho)
  | syn hst ho h =>
    cases segOf h
    exact Or.inl <| syn (by rw [hst]; trivial) (by rewrite [arrive.SYN_eq, arrive.FIN_eq]; decide) ho
  | synReceived hst h =>
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact Or.inl <| syn hft (by rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide) ho
    | fin _ _ _ =>
      have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      exact Or.inl ⟨fun _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, this, hsynb⟩))⟩,
        plan_initial_of_quiet (hnext_max hft) rfl⟩
    | ack _ _ ho h =>
      cases segOf h
      exact Or.inl (ack hft ho)
  | opened state h =>
    have hft : HasFourTuple c.incarnation.state := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> trivial
    have hntw : c.incarnation.state ≠ .TimeWait := by
      rcases state with hst | hst | hst | hst | hst | hst <;> rw [hst] <;> intro hc <;> cases hc
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact Or.inl <| syn hft (by rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide) ho
    | pathRetry _ noResend active retry _ => exact Or.inr (Or.inr (Or.inr ⟨noResend, active, retry⟩))
    | pathRetryAck _ _ _ _ _ ho => exact Or.inl (ack hft ho)
    | fresh _ _ _ h => exact Or.inl (newPlan hft hntw h)
    | owed _ resend h =>
      have goOwed : ∀ out, TcpEffect.PlanOwedRun iR iM eR eM c out → out = .Segment pl →
          (PlanNew eR eM c pl ∧ PlanRespectsInitialWindow eR eM c pl) ∨
            (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
            (c.incarnation.resend = .Lost ∧ output.Conn.plan_lost iR iM eR eM c = ok (some pl)) ∨
            (c.incarnation.resend = .No ∧ flight.Flight.has_retry c.flight = ok true ∧
              output.Conn.plan_path_retry iR iM eR eM c = ok (some pl)) := by
        intro out run heq
        match run with
        | .none (new_ok := hn) .. =>
          rw [heq] at hn
          exact Or.inl (newPlan hft hntw hn)
        | .direct (resend_some := hop) .. =>
          have e := output.Planned.Segment.inj heq; rw [e] at hop
          cases (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp hop with
          | lost is_lost lost_ok => exact Or.inr (Or.inr (Or.inl ⟨is_lost, lost_ok⟩))
          | first not_lost first_ok =>
            cases hres : c.incarnation.resend with
            | No => exact absurd hres resend
            | First => exact Or.inr (Or.inl ⟨rfl, first_ok⟩)
            | Lost => exact absurd hres not_lost
        | .held .. => cases heq
        | .held_ack (ack_some := ho1) .. =>
          have e := output.Planned.Segment.inj heq; subst e
          exact Or.inl (ack hft ho1)
      exact goOwed _ ((TcpEffect.plan_owed_effect iR iM eR eM c _).mp h) rfl

section Resends
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `plan_first`'s segment: the one-octet resend at SND.UNA into a zero window outside fast recovery,
or a segment from SND.UNA or past it that ends by SND.UNA + SND.WND (RFC 9293 section 3.8.6.2.1). -/
theorem plan_first_room (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) (htext : 0 < pl.text.val) :
    (c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
      c.incarnation.congestion.recovery ≠ .Fast ∧ pl.seq = c.incarnation.send.una ∧
      pl.text.val = 1 ∧ 0 < c.incarnation.agreed.send_mss.val) ∨
    (c.incarnation.send.una.val ≤ pl.seq.val ∧
      pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
      pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
      (c.incarnation.send.una.val < pl.seq.val →
        min (UScalar.max .U64) (pl.seq.val + pl.text.val) ≤
          min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val))) := by
  have go : ∀ o, TcpEffect.PlanFirstRun iR iM eR eM c o → o = some pl →
      (c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
        c.incarnation.congestion.recovery ≠ .Fast ∧ pl.seq = c.incarnation.send.una ∧
        pl.text.val = 1 ∧ 0 < c.incarnation.agreed.send_mss.val) ∨
      (c.incarnation.send.una.val ≤ pl.seq.val ∧
        pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
        pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
        (c.incarnation.send.una.val < pl.seq.val →
          min (UScalar.max .U64) (pl.seq.val + pl.text.val) ≤
            min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val))) := by
    intro o run heq
    match run with
    | .probe (mss := dm0) (mss_ok := hdm0) (probe := hc) .. =>
      have e := Option.some.inj heq; subst e
      have hdm0v := TcpLayerSegmentOut.data_mss_le iR iM eR eM _ dm0 hdm0
      simp only [TcpEffect.planFirstZeroWinProbe, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨hw, hn⟩, _⟩, hnr⟩, _⟩, hdmpos⟩ := hc
      have hdmpos' : 0 < dm0.val := hdmpos
      have hrec : c.incarnation.congestion.recovery ≠ .Fast := fun fast => by
        simp [fast, TcpEffect.planFirstNotFast] at hnr
      exact Or.inl ⟨hw, hn, hrec, rfl, rfl, by omega⟩
    | .dropped .. => cases heq
    | .planned (mss := dm) (fromSeq := frm) (hStart := hs) (start := start)
        (room := room) (text := i1) (mss_ok := hdm) (from_ok := hfrm)
        (hole_ok := hhole) (span := hspan) (room_ok := hroom) (min1_ok := hi0)
        (min2_ok := hi1) (again_ok := hp) (keep := hc) .. =>
      have e := Option.some.inj heq; rw [e] at hp hc
      right
      have hfrmv := TcpEffect.max64_val hfrm
      have hroomv := TcpLayerCongestion.sub0_val hroom
      rw [core.num.U64.saturating_add_val_eq] at hroomv
      have hdmv := TcpLayerSegmentOut.data_mss_le iR iM eR eM _ dm hdm
      have hi0v := TcpEffect.min64_val hi0
      have hi1v := TcpEffect.min64_val hi1
      obtain ⟨hseq, htxt⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c start i1 pl hp
      have hcw : c.incarnation.send.una.val < start.val →
          min (UScalar.max .U64) (start.val + pl.text.val) ≤
            min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) := by
        intro hlt
        have hbad : ¬ (c.incarnation.send.una < start ∧
            core.num.U64.saturating_add c.incarnation.send.una c.incarnation.congestion.cwnd <
              core.num.U64.saturating_add start pl.text) := by
          intro ⟨ha, hb⟩
          have htrue : TcpEffect.planFirstDropped c start pl = true := by
            simp only [TcpEffect.planFirstDropped, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨ha, hb⟩
          rw [hc] at htrue; cases htrue
        have hlt' : ¬ (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.congestion.cwnd).val <
            (core.num.U64.saturating_add start pl.text).val :=
          fun hb => hbad ⟨hlt, hb⟩
        rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq] at hlt'
        omega
      have hstart : c.incarnation.send.una.val ≤ start.val := by
        match hspan with
        | .hole .. =>
          have : frm.val ≤ hs.val := by
            cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hhole with
            | @mk _ _ _ hhole' => exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole').1
          omega
        | .no_hole .. => exact le_refl _
      rw [htxt] at htext hcw
      rw [hseq, htxt]
      refine ⟨hstart, by omega, by omega, hcw⟩
  exact go _ ((TcpEffect.plan_first_effect iR iM eR eM c _).mp h) rfl

/-- `plan_lost`'s segment ends within cwnd and the send window from SND.UNA (RFC 5681 section 2,
RFC 9293 section 3.8.6.2.1). -/
theorem plan_lost_room (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
    min (UScalar.max .U64) (pl.seq.val + pl.text.val) ≤
      min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
    pl.text.val ≤ c.incarnation.agreed.send_mss.val := by
  have go : ∀ o, TcpEffect.PlanLostRun iR iM eR eM c o → o = some pl →
      c.incarnation.send.una.val ≤ pl.seq.val ∧
      min (UScalar.max .U64) (pl.seq.val + pl.text.val) ≤
        min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) ∧
      pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
      pl.text.val ≤ c.incarnation.agreed.send_mss.val := by
    intro o run heq
    match run with
    | .no_hole .. | .blocked .. => cases heq
    | .planned (frm := frm) (hStart := hs) (room := room) (mss := dm)
        (minMss := i6) (text := text) (from_ok := hfrm) (hole_ok := hhole)
        (room_ok := hroom) (mss_ok := hdm) (min_mss_ok := hi6) (text_ok := htext)
        (not_blocked := hblk) (plan_ok := hp) .. =>
      have e := Option.some.inj heq; rw [e] at hp
      have hfrmv := TcpEffect.max64_val hfrm
      have hfb : frm.val ≤ hs.val := by
        cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hhole with
        | @mk _ _ _ hhole' => exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole').1
      have hroomv := TcpLayerCongestion.sub0_val hroom
      rw [core.num.U64.saturating_add_val_eq] at hroomv
      have hdmv := TcpLayerSegmentOut.data_mss_le iR iM eR eM _ dm hdm
      have hi6v := TcpEffect.min64_val hi6
      have htextv := TcpEffect.min64_val htext
      have htz : text.val ≠ 0 := by
        intro hz
        have htrue : TcpEffect.planLostBlocked c hs text = true := by
          simp only [TcpEffect.planLostBlocked, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl (UScalar.eq_of_val_eq hz)
        rw [hblk] at htrue; cases htrue
      have hcwv : min (UScalar.max .U64) (hs.val + text.val) ≤
          min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) := by
        have hbad : ¬ (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.congestion.cwnd <
            core.num.U64.saturating_add hs text) := by
          intro hb
          have htrue : TcpEffect.planLostBlocked c hs text = true := by
            simp only [TcpEffect.planLostBlocked, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr hb
          rw [hblk] at htrue; cases htrue
        have hlt' : ¬ (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.congestion.cwnd).val <
            (core.num.U64.saturating_add hs text).val := hbad
        rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq] at hlt'
        omega
      obtain ⟨hseq, htxt⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text pl hp
      rw [hseq, htxt]
      refine ⟨by omega, hcwv, by omega, by omega⟩
  exact go _ ((TcpEffect.plan_lost_effect iR iM eR eM c _).mp h) rfl

end Resends

end TcpLayerTopStreamCwndBnd
