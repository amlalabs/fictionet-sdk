import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Effect.Arrive.OfferedSyn
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.TimerRun
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import CoreProofs.Effect.Rtt.Rto
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.AfterFinSent
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Output.SentZwp
import TcpLayer.Effect.Output.RoundSent
import TcpLayer.Effect.Output.TimerResent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitSent

theorem bind_exists_of_ok {α β : Type _} {m : Result α} {f : α → Result β}
    {P : β → Prop} (v : α) (hm : m = ok v) (h : ∃ r, f v = ok r ∧ P r) :
    ∃ r, (do let x ← m; f x) = ok r ∧ P r := by
  rw [hm, bind_ok]; exact h

/-! ## 1. `output.Conn.resent` -/

theorem resent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (start text prev_max : U64)
    (hadd : start.val < prev_max.val → 0 < text.val → start.val + text.val ≤ U64.max) :
    ∃ row',
      output.Conn.resent bR bM eR eM row start text prev_max = ok row' ∧
      (prev_max.val ≤ start.val ∨ text = 0#u64 →
        row' = { row with incarnation.resend := conn.Resend.No }) ∧
      (start.val < prev_max.val ∧ text ≠ 0#u64 →
        ∃ (rxt' room' : U64),
          rxt'.val = start.val + text.val ∧
          room'.val = row.incarnation.send_cold.room.val - text.val ∧
          let sr' : U64 := match row.incarnation.congestion.repair with
            | .Sack => core.num.U64.saturating_add row.incarnation.send_cold.sack_resent text
            | .Partial => row.incarnation.send_cold.sack_resent
          (row.incarnation.resend = conn.Resend.First →
            row' = { row with
              incarnation.resend := conn.Resend.No,
              incarnation.send_cold := { row.incarnation.send_cold with rxt := rxt', sack_resent := sr' } }) ∧
          (row.incarnation.resend ≠ conn.Resend.First →
            row' = { row with
              incarnation.resend := if room'.val < row.incarnation.congestion.mss.val ∨
                  row.incarnation.send_cold.ep_seg_budget.val ≤ min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val
                then conn.Resend.No else row.incarnation.resend,
              incarnation.send_cold := { row.incarnation.send_cold with rxt := rxt', room := room', sack_resent := sr' } })) := by
  by_cases hskip : prev_max.val ≤ start.val ∨ text = 0#u64
  · have hb : (decide (start >= prev_max) || decide (text = 0#u64)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, uscalar_ge_iff]; exact hskip
    refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr (.not_resend hb),
      fun _ => rfl, fun h => ?_⟩
    rcases hskip with h1 | h2
    · omega
    · exact absurd h2 h.2
  · have hlt : start.val < prev_max.val := by
      by_contra hc; exact hskip (Or.inl (by omega))
    have hnz : text ≠ 0#u64 := fun h => hskip (Or.inr h)
    have htpos : 0 < text.val := by
      by_contra hc
      have : text.val = 0 := by omega
      exact hnz (UScalar.eq_of_val_eq this)
    have hb : (decide (start >= prev_max) || decide (text = 0#u64)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, uscalar_ge_iff]
      exact ⟨by omega, hnz⟩
    obtain ⟨rxt', hrxt', hrxtv⟩ := ok_of_spec
      (UScalar.add_spec (x := start) (y := text) (by simpa [U64.max] using hadd hlt htpos))
    obtain ⟨room', hroom', hroomv⟩ := seq_sub0_spec row.incarnation.send_cold.room text
    by_cases hres : row.incarnation.resend = .First
    · refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr
        (.first hb hrxt' hres), fun h => absurd h hskip, fun _ =>
        ⟨rxt', room', hrxtv, hroomv, fun _ => by
          unfold TcpEffect.resentFirstRow TcpEffect.resentSackCount
          cases row.incarnation.congestion.repair <;> rfl,
          fun h => absurd hres h⟩⟩
    · refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr
        (.other hb hrxt' hres hroom'), fun h => absurd h hskip, fun _ =>
        ⟨rxt', room', hrxtv, hroomv, fun h => absurd h hres, fun _ => ?_⟩⟩
      have hep1v : (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64).val =
          min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val :=
        u64_sat_add_val row.incarnation.send_cold.ep_seg_sent 1#u64
      have hcond_iff : (decide (room' < row.incarnation.congestion.mss) ||
          decide (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64 ≥
            row.incarnation.send_cold.ep_seg_budget)) = true ↔
          (room'.val < row.incarnation.congestion.mss.val ∨
           row.incarnation.send_cold.ep_seg_budget.val ≤ min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val) := by
        simp [UScalar.lt_equiv, uscalar_ge_iff, hep1v]
      rw [show TcpEffect.resentLostRow row rxt' text room' =
          { row with
            incarnation.resend := if (decide (room' < row.incarnation.congestion.mss) ||
                decide (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64 ≥
                  row.incarnation.send_cold.ep_seg_budget)) = true
              then conn.Resend.No else row.incarnation.resend,
            incarnation.send_cold := { row.incarnation.send_cold with
              rxt := rxt', room := room', sack_resent := TcpEffect.resentSackCount row text } } from rfl]
      unfold TcpEffect.resentSackCount
      by_cases hc : room'.val < row.incarnation.congestion.mss.val ∨
          row.incarnation.send_cold.ep_seg_budget.val ≤ min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val
      · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]
        cases row.incarnation.congestion.repair <;> rfl
      · have hcf : (decide (room' < row.incarnation.congestion.mss) ||
            decide (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64 ≥
              row.incarnation.send_cold.ep_seg_budget)) = false :=
          Bool.eq_false_iff.mpr (fun ht => hc (hcond_iff.mp ht))
        rw [ite_eq_right (fun ht => by rw [hcf] at ht; cases ht), ite_eq_right hc]
        cases row.incarnation.congestion.repair <;> rfl

/-! ## 2. `alive.Conn.idle_sent`, `after_fin_sent`, `sent_karn` -/

theorem idle_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64) :
    let isKa : Bool := decide (plan.seq.val < row.incarnation.send.una.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8)
    let occupies : Bool := decide (0 < plan.text.val ∨
      (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    alive.Conn.idle_sent bR bM eR eM row plan now =
      ok { row with
        incarnation.keep_alive_owed := if isKa then conn.KeepAlive.No else row.incarnation.keep_alive_owed,
        incarnation.probes_unanswered := if isKa then core.num.U8.saturating_add row.incarnation.probes_unanswered 1#u8
          else row.incarnation.probes_unanswered,
        incarnation.keep_alive_from := if isKa then now else row.incarnation.keep_alive_from,
        incarnation.last_keep_alive := if isKa then now else row.incarnation.last_keep_alive,
        incarnation.outstanding_since := if occupies && decide (row.incarnation.send.max = row.incarnation.send.una) then now
          else row.incarnation.outstanding_since } :=
  TcpEffect.idle_sent_eq bR bM eR eM row plan now

export TcpEffect (after_fin_sent_spec)

open Classical in
theorem sent_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo endSeq prev_max now : U64) :
    output.Conn.sent_karn bR bM eR eM row seqNo endSeq prev_max now =
      ok (if seqNo.val < prev_max.val
          then { row with incarnation.karn := { row.incarnation.karn with active := false } }
          else if row.incarnation.karn.active = false
          then { row with incarnation.karn := { seq := endSeq, sent_at := now, active := true } }
          else row) := by
  rw [TcpEffect.sent_karn_eq]
  unfold TcpEffect.sentKarnValue
  by_cases hlt : seqNo.val < prev_max.val
  · have hb : seqNo < prev_max := by simpa [UScalar.lt_equiv] using hlt
    simp [hlt, hb]
  · have hb : ¬ (seqNo < prev_max) := by simpa [UScalar.lt_equiv] using hlt
    simp only [hlt, hb, ↓reduceIte]
    cases ha : row.incarnation.karn.active <;> simp [ha]

/-! ## 3. `output.Conn.sent_zwp` and `output.Conn.sent_cold` -/

/-- The persist probe position `sent_zwp` records: SND.UNA when a one-octet
segment without FIN goes at SND.UNA with nothing else outstanding. -/
def probeAtAfter (row : conn.Incarnation) (plan : output.Plan) (prevMax : U64) : U64 :=
  if prevMax = row.send.una ∧ plan.seq = prevMax ∧ plan.text = 1#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8
  then prevMax else row.retrans.probe_at

theorem sent_zwp_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64) :
    output.Conn.sent_zwp bR bM eR eM row plan prevMax endSeq now =
      ok (if (plan.flags &&& arrive.SYN) ≠ 0#u8 then row
          else
            let ps' : U64 :=
              if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
                 row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
              then now else row.incarnation.retrans.probe_since
            let pat' : U64 := probeAtAfter row.incarnation plan prevMax
            if TcpEffect.ProbeText row.incarnation.send plan then
              { row with
                incarnation.probe_answered := conn.Answered.No,
                incarnation.retrans := { row.incarnation.retrans with
                  probe_since := ps', probe_seen := true, probe_at := pat' } }
            else
              { row with incarnation.retrans := { row.incarnation.retrans with
                  probe_since := ps', probe_at := pat' } }) := by
  rw [TcpEffect.sent_zwp_eq]
  unfold TcpEffect.sentZwpRow TcpEffect.sentZwpProbeSince TcpEffect.sentZwpProbeAnswered
    TcpEffect.sentZwpProbeSeen TcpEffect.sentZwpProbeAt probeAtAfter
  by_cases hsyn : (plan.flags &&& arrive.SYN) ≠ 0#u8
  · rw [ite_eq_left hsyn, ite_eq_left hsyn]
  · rw [ite_eq_right hsyn, ite_eq_right hsyn]
    have hps_iff : (endSeq > plan.seq ∧ plan.seq ≤ row.incarnation.send.una ∧
        endSeq > row.incarnation.send.una ∧ row.incarnation.retrans.probe_since = seq.FAR) ↔
        (plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
        row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR) := by
      simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv]
    have hps_eq :
        (if endSeq > plan.seq ∧ plan.seq ≤ row.incarnation.send.una ∧
            endSeq > row.incarnation.send.una ∧ row.incarnation.retrans.probe_since = seq.FAR
          then now else row.incarnation.retrans.probe_since) =
        (if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
            row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
          then now else row.incarnation.retrans.probe_since) := by
      by_cases h : plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
          row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
      · rw [ite_eq_left (hps_iff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun ht => h (hps_iff.mp ht)), ite_eq_right h]
    rw [hps_eq]
    by_cases ht : TcpEffect.ProbeText row.incarnation.send plan <;> simp only [ht, ↓reduceIte]

/-- A send in timeout recovery goes again by the timer: it starts below SND.MAX, takes sequence space, and is no
probe of a closed window. -/
def ByTimer (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) : Prop :=
  inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
    (0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss)

instance (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    Decidable (ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The timer's run after a send: what goes again joins it, or starts a new one once the old one is acknowledged. -/
def timerResentAfter (cold : conn.SendCold)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) : assemble.Run :=
  if ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout then
    TcpEffect.joinedRun cold.timer_resent una seqNo (TcpEffect.lesser endSeq prevMax)
  else cold.timer_resent

theorem timer_resent_spec (cold : conn.SendCold)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    ∃ cold',
      (if (((inTimeout && decide (seqNo < prevMax)) && decide (endSeq > seqNo)) &&
          ((decide (window > 0#u64) || (synFlags != 0#u8)) || decide (una = iss))) = true then do
        let stop ← seq.min64 endSeq prevMax
        let run ← output.timer_resent cold.timer_resent una seqNo stop
        ok { cold with timer_resent := run }
      else ok cold) = ok cold' ∧
      cold' = { cold with timer_resent := cold'.timer_resent } ∧
      cold'.timer_resent = timerResentAfter cold una iss seqNo prevMax endSeq window
        synFlags inTimeout := by
  have goes :
      (((inTimeout && decide (seqNo < prevMax)) && decide (endSeq > seqNo)) &&
          ((decide (window > 0#u64) || (synFlags != 0#u8)) || decide (una = iss))) = true ↔
        ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout := by
    simp only [ByTimer, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      UScalar.lt_equiv, uscalar_gt_iff, and_assoc, or_assoc]
    rfl
  simp only [goes, timerResentAfter, TcpEffect.min64_eq, TcpEffect.timer_resent_eq, bind_ok]
  split <;> exact ⟨_, rfl, rfl, rfl⟩

/-- An outstanding position is in the new run when it was in the old one or goes again now. -/
theorem timerResentAfter_covers {cold : conn.SendCold}
    {una iss seqNo prevMax endSeq window : U64} {synFlags : U8} {inTimeout : Bool} {pos : Nat}
    (start : una.val ≤ pos) (finish : pos < prevMax.val)
    (within : cold.timer_resent.start.val ≤ una.val + 1)
    (adjacent : ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout →
      una.val ≤ seqNo.val ∧ seqNo.val ≤ max (una.val + 1) cold.timer_resent.end.val) :
    InRun (timerResentAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout) pos ↔
      InRun cold.timer_resent pos ∨
        (ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout ∧ seqNo.val ≤ pos ∧ pos < endSeq.val) := by
  unfold timerResentAfter TcpEffect.joinedRun
  split
  · rename_i goes
    have next := adjacent goes
    have used := goes.2.2.1
    split <;> rename_i old <;> rw [UScalar.le_equiv] at old <;>
      simp only [InRun, TcpEffect.lesser_val, TcpEffect.greater_val, goes, true_and] <;> omega
  · rename_i stays
    simp only [stays, false_and, or_false]

/-- The run still starts at most one octet past SND.UNA and ends at or below SND.MAX. -/
theorem timerResentAfter_bounds {cold : conn.SendCold}
    {una iss seqNo prevMax endSeq window : U64} {synFlags : U8} {inTimeout : Bool}
    (within : cold.timer_resent.start.val ≤ una.val + 1) (bound : cold.timer_resent.end.val ≤ prevMax.val)
    (adjacent : ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout →
      una.val ≤ seqNo.val ∧ seqNo.val ≤ max (una.val + 1) cold.timer_resent.end.val) :
    (timerResentAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout).start.val ≤ una.val + 1 ∧
      (timerResentAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout).end.val ≤ prevMax.val := by
  unfold timerResentAfter TcpEffect.joinedRun
  split
  · rename_i goes
    have next := adjacent goes
    split <;> rename_i old <;> rw [UScalar.le_equiv] at old <;>
      simp only [TcpEffect.lesser_val, TcpEffect.greater_val] <;> omega
  · exact ⟨within, bound⟩

/-- The run's end does not go down while it holds an outstanding position. -/
theorem timerResentAfter_end_ge {cold : conn.SendCold}
    {una iss seqNo prevMax endSeq window : U64} {synFlags : U8} {inTimeout : Bool}
    (adjacent : ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout → una.val ≤ seqNo.val) :
    cold.timer_resent.end.val ≤
      (timerResentAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout).end.val := by
  unfold timerResentAfter TcpEffect.joinedRun
  split
  · rename_i goes
    have next := adjacent goes
    have used := goes.2
    split <;> rename_i old <;> rw [UScalar.le_equiv] at old <;>
      simp only [TcpEffect.lesser_val, TcpEffect.greater_val] <;> omega
  · exact Nat.le_refl _

/-- The run after a send reads the earlier cold state only through its run. -/
theorem timerResentAfter_congr {cold cold' : conn.SendCold}
    (same : cold.timer_resent = cold'.timer_resent)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    timerResentAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout =
      timerResentAfter cold' una iss seqNo prevMax endSeq window synFlags inTimeout := by
  unfold timerResentAfter
  rw [same]

/-- A segment that uses no sequence space leaves the run where it was. -/
theorem timerResentAfter_empty (cold : conn.SendCold) (una iss seqNo prevMax window : U64)
    (synFlags : U8) (inTimeout : Bool) :
    timerResentAfter cold una iss seqNo prevMax seqNo window synFlags inTimeout = cold.timer_resent := by
  unfold timerResentAfter
  rw [ite_eq_right (fun h => Nat.lt_irrefl _ h.2.2.1)]

/-- The send bookkeeping `round_sent` leaves for a fast-recovery round send starting at
`start` at `now`, with minimum RTT sample `mrs` and round RTT `rr` (the smoothed RTT, or
before any sample the RTO or the minimum RTT when larger): one more send, the round's last
send, and the minimum-RTT and smoothed-RTT ends raised to `now` plus each. -/
def roundSentCold (cold : conn.SendCold) (mrs : Option U64) (rr start now : U64) :
    conn.SendCold :=
  { cold with
    ep_seg_sent := core.num.U64.saturating_add cold.ep_seg_sent 1#u64,
    ep_last_seq := start,
    ep_min_until := TcpEffect.greater cold.ep_min_until (core.num.U64.saturating_add now (mrs.getD 0#u64)),
    ep_round_until :=
      TcpEffect.greater cold.ep_round_until (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64)) }

/-- `round_sent` (output.rs) always returns `roundSentCold` for some round RTT. -/
theorem round_sent_spec (cold : conn.SendCold) (rtt : fictionet_core.rtt.Tcp)
    (mrs : Option U64) (start now : U64) :
    ∃ rr : U64, output.round_sent cold rtt mrs start now = ok (roundSentCold cold mrs rr start now) := by
  obtain ⟨sm, hsm⟩ : ∃ o : Option U64, fictionet_core.rtt.Tcp.smoothed_rtt rtt = ok o := by
    unfold fictionet_core.rtt.Tcp.smoothed_rtt
    cases rtt.estimate with
    | none => exact ⟨none, rfl⟩
    | some est =>
      have hnz : fictionet_core.rtt.SCALE.val ≠ 0 := by unfold fictionet_core.rtt.SCALE; decide
      obtain ⟨q, hq, _⟩ := ok_of_spec (UScalar.div_ceil.spec est.smoothed.upper fictionet_core.rtt.SCALE hnz)
      exact ⟨some (UScalar.cast .U64 q), by simp only [core.num.U128.div_ceil, hq, bind_ok, lift]⟩
  cases sm with
  | some srtt =>
    refine ⟨srtt, (TcpEffect.round_sent_effect cold rtt mrs start now _).mpr ?_⟩
    have hm_eq : TcpEffect.roundMinRtt mrs = mrs.getD 0#u64 := by cases mrs <;> rfl
    simpa [TcpEffect.roundSentCold, roundSentCold, hm_eq] using
      TcpEffect.RoundSentRun.smoothed (cold := cold) (rtt := rtt) (minRttSample := mrs)
        (start := start) (now := now) hsm (TcpEffect.max64_eq _ _) (TcpEffect.max64_eq _ _)
        (TcpEffect.max64_eq _ _)
  | none =>
    have hrto : fictionet_core.rtt.Tcp.impl.rto rtt = ok rtt.rto := CoreEffect.Rtt.rto_eq rtt
    set rr := TcpEffect.greater (TcpEffect.clampRto64 rtt.rto) (TcpEffect.roundMinRtt mrs)
    refine ⟨rr, (TcpEffect.round_sent_effect cold rtt mrs start now _).mpr ?_⟩
    have hm_eq : TcpEffect.roundMinRtt mrs = mrs.getD 0#u64 := by cases mrs <;> rfl
    have hmr := TcpEffect.max64_eq rr 1#u64
    have hru := TcpEffect.max64_eq cold.ep_round_until
      (core.num.U64.saturating_add now (TcpEffect.greater rr 1#u64))
    simpa [TcpEffect.roundSentCold, roundSentCold, hm_eq] using
      TcpEffect.RoundSentRun.fallback (cold := cold) (rtt := rtt) (minRttSample := mrs)
        (start := start) (now := now) hsm hrto (TcpEffect.max64_eq _ _) (TcpEffect.max64_eq _ _)
        hmr hru

/-- What `round_sent` returned is `roundSentCold` for some round RTT. -/
theorem round_sent_ok {cold sc : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {mrs : Option U64} {start now : U64}
    (h : output.round_sent cold rtt mrs start now = ok sc) :
    ∃ rr, sc = roundSentCold cold mrs rr start now := by
  obtain ⟨rr, hr⟩ := round_sent_spec cold rtt mrs start now
  rw [hr] at h
  exact ⟨rr, (ok_inj h).symm⟩

/-- The send state `Conn::sent_cold` leaves in the initial window: one more
segment of new text counted when the segment carries new text. -/
def scIW {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq : U64) :
    conn.SendCold :=
  if (decide (plan.text > 0#u64) && decide (endSeq > prev_max)) = true then
    { row.incarnation.send_cold with iw_sent := core.num.U64.saturating_add row.incarnation.send_cold.iw_sent 1#u64 }
  else row.incarnation.send_cold

def scLimited {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (counted : Bool) : conn.SendCold :=
  let sc := row.incarnation.send_cold
  let outOctets := core.num.U64.saturating_sub prevMax row.incarnation.send.una
  let spend := (((sc.limited_credit > 0#u8) && (plan.text > 0#u64)) && (plan.seq = prevMax)) &&
    ((outOctets ≥ row.incarnation.congestion.cwnd) || counted)
  { sc with
    limited_sent := if spend then core.num.U64.saturating_add sc.limited_sent plan.text else sc.limited_sent,
    limited_credit := if spend then core.num.U8.saturating_sub sc.limited_credit 1#u8 else sc.limited_credit }

theorem scLimited_frame {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (counted : Bool) :
    let sc := scLimited row plan prevMax counted
    sc.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
    sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
    sc.timer_resent = row.incarnation.send_cold.timer_resent :=
  ⟨rfl, rfl, rfl⟩

structure SentProbeKept {B E : Type} (row row1 : conn.Conn B E) : Prop where
  cold_mask : row1.incarnation.cold_mask = row.incarnation.cold_mask
  state : row1.incarnation.state = row.incarnation.state
  owes : row1.owes = row.owes
  ack_owed : row1.incarnation.ack_owed = row.incarnation.ack_owed
  timers : row1.incarnation.timers = row.incarnation.timers
  send : row1.incarnation.send = row.incarnation.send
  recv : row1.incarnation.recv = row.incarnation.recv
  congestion : row1.incarnation.congestion = row.incarnation.congestion
  rtt : row1.incarnation.rtt = row.incarnation.rtt
  agreed : row1.incarnation.agreed = row.incarnation.agreed
  karn : row1.incarnation.karn = row.incarnation.karn
  reports : row1.reports = row.reports
  reopen : row1.reopen = row.reopen
  sacked : row1.sacked = row.sacked
  cc : row1.incarnation.cc = row.incarnation.cc
  now : row1.now = row.now
  last_send : row1.incarnation.last_send = row.incarnation.last_send
  keep_alive_ms : row1.settings.keep_alive_ms = row.settings.keep_alive_ms
  user_timeout_ms : row1.settings.user_timeout_ms = row.settings.user_timeout_ms
  keep_alive_at : row1.incarnation.keep_alive_at = row.incarnation.keep_alive_at
  user_timeout_at : row1.incarnation.user_timeout_at = row.incarnation.user_timeout_at
  outstanding_since : row1.incarnation.outstanding_since = row.incarnation.outstanding_since
  retrans_clocks : (row1.incarnation.retrans.una_since, row1.incarnation.retrans.retry_since) =
    (row.incarnation.retrans.una_since, row.incarnation.retrans.retry_since)
  r1_advised : row1.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised
  retransmissions : row1.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions
  r2_ms : row1.settings.r2_ms = row.settings.r2_ms
  r2_syn_ms : row1.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms
  ecn : row1.incarnation.ecn = row.incarnation.ecn
  send_cold : row1.incarnation.send_cold = row.incarnation.send_cold

open Classical in
structure SentColdTailKept {B E : Type} (row row' : conn.Conn B E)
    (plan : output.Plan) (prev_max : U64) : Prop where
  deferred_bit : (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  state : row'.incarnation.state = row.incarnation.state
  owes : row'.owes = row.owes
  ack_owed : row'.incarnation.ack_owed = row.incarnation.ack_owed
  timers : row'.incarnation.timers = row.incarnation.timers
  send : row'.incarnation.send = row.incarnation.send
  recv : row'.incarnation.recv = row.incarnation.recv
  congestion : row'.incarnation.congestion = row.incarnation.congestion
  rtt : row'.incarnation.rtt = row.incarnation.rtt
  agreed : row'.incarnation.agreed = row.incarnation.agreed
  karn : row'.incarnation.karn = row.incarnation.karn
  reports : row'.reports = row.reports
  reopen : row'.reopen = row.reopen
  sacked : row'.sacked = row.sacked
  cc : row'.incarnation.cc = row.incarnation.cc
  now : row'.now = row.now
  last_send : row'.incarnation.last_send = row.incarnation.last_send
  keep_alive_ms : row'.settings.keep_alive_ms = row.settings.keep_alive_ms
  user_timeout_ms : row'.settings.user_timeout_ms = row.settings.user_timeout_ms
  keep_alive_at : row'.incarnation.keep_alive_at = row.incarnation.keep_alive_at
  user_timeout_at : row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at
  outstanding_since : row'.incarnation.outstanding_since = row.incarnation.outstanding_since
  retrans_clocks : (row'.incarnation.retrans.una_since, row'.incarnation.retrans.retry_since) =
    (row.incarnation.retrans.una_since, row.incarnation.retrans.retry_since)
  r1_advised : row'.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised
  retransmissions : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions
  r2_ms : row'.settings.r2_ms = row.settings.r2_ms
  r2_syn_ms : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms
  ecn_timer_hold : row'.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold
  ece_owed : row'.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed
  reduced_until : row'.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until
  ecn_enabled : row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled
  cwr_owed : (let clearCwr : Prop :=
    row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.incarnation.send.window.val
   row'.incarnation.ecn.cwr_owed = if clearCwr then false else row.incarnation.ecn.cwr_owed)

/-! ## 4. Congestion window restart before segment planning -/

theorem initial_window_spec (mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ iw : U64, congestion.initial_window mss = ok iw ∧
      iw.val = initialWindow mss.val := by
  obtain ⟨iw, hiw, -⟩ := TcpEffect.Congestion.initial_window_ok mss (by rw [U64.max_eq]; omega)
  refine ⟨iw, hiw, ?_⟩
  rw [TcpEffect.Congestion.initial_window_val hiw]
  unfold initialWindow initialWindowSegments
  split_ifs <;> omega

theorem idle_restart_spec (c : congestion.Congestion) (idle_ms rto_ms : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' : congestion.Congestion,
      congestion.idle_restart c idle_ms rto_ms = ok c' ∧
      c'.cwnd.val = (if rto_ms.val < idle_ms.val then min (initialWindow c.mss.val) c.cwnd.val else c.cwnd.val) ∧
      c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss ∧
      c'.recovery = c.recovery ∧ c'.recover = c.recover ∧
      c'.duplicate_acks = c.duplicate_acks ∧ c'.repair = c.repair ∧
      c'.round_end = c.round_end := by
  by_cases hgt : rto_ms.val < idle_ms.val
  · obtain ⟨iw, hiw, hiwv⟩ := initial_window_spec c.mss hmss
    obtain ⟨m, hm, hmv⟩ := TcpEffect.min64_exists iw c.cwnd
    refine ⟨_, (TcpEffect.Congestion.idle_restart_effect _ _ _ _).mpr (.restarted hgt hiw hm), ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hgt, ↓reduceIte]
    rw [hmv, hiwv]
  · refine ⟨c, (TcpEffect.Congestion.idle_restart_effect _ _ _ _).mpr (.kept (Nat.le_of_not_lt hgt)), ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hgt, ↓reduceIte]

theorem cubic_idle_restart_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (idle_ms rto_ms : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb',
      congestion.cubic_idle_restart c cb idle_ms rto_ms = ok (c', cb') ∧
      c'.cwnd.val = (if rto_ms.val < idle_ms.val then min (initialWindow c.mss.val) c.cwnd.val else c.cwnd.val) ∧
      c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss ∧
      c'.recovery = c.recovery ∧ c'.recover = c.recover ∧
      c'.duplicate_acks = c.duplicate_acks ∧ c'.repair = c.repair ∧
      c'.round_end = c.round_end := by
  by_cases hgt : rto_ms.val < idle_ms.val
  · obtain ⟨iw, hiw, hiwv⟩ := initial_window_spec c.mss hmss
    obtain ⟨m, hm, hmv⟩ := TcpEffect.min64_exists iw c.cwnd
    refine ⟨_, _, (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mpr (.restarted hgt hiw hm), ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hgt, ↓reduceIte]
    rw [hmv, hiwv]
  · refine ⟨c, cb, (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mpr (.kept (Nat.le_of_not_lt hgt)), ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hgt, ↓reduceIte]

theorem idle_restart_hystart {c c' : congestion.Congestion} {idle_ms rto_ms : U64}
    (h : congestion.idle_restart c idle_ms rto_ms = ok c') : c'.hystart = c.hystart := by
  unfold congestion.idle_restart at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
  · rw [← ok_inj h]

theorem cubic_idle_restart_hystart {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {idle_ms rto_ms : U64}
    (h : congestion.cubic_idle_restart c cb idle_ms rto_ms = ok (c', cb')) :
    c'.hystart = c.hystart := by
  unfold congestion.cubic_idle_restart at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
    rfl
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
    rfl

/-! ## 5. `arrive.Conn.offered` -/

theorem offered_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (field : U16)
    (hsh : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hnext : row.incarnation.recv.next.val < seq.LIMIT.val - 1) :
    ∃ edge' : U64,
      arrive.Conn.offered bR bM eR eM row field =
        ok { row with incarnation.recv := { row.incarnation.recv with edge := edge' } } ∧
      edge'.val = max row.incarnation.recv.edge.val (row.incarnation.recv.next.val + field.val * 2 ^ row.incarnation.agreed.receive_shift.val) := by
  have hfrom : (core.convert.num.FromU64U16.from field).val = field.val := rfl
  have hsh_lt : row.incarnation.agreed.receive_shift.val < 64 := by omega
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec
    (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from field)
      row.incarnation.agreed.receive_shift hsh_lt)
  have hpow : 2 ^ row.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega) hsh
  have hf_le : field.val ≤ 65535 := by have := field.hBounds; simp [U16.max] at this; omega
  have hi1_exact : i1.val = field.val * 2 ^ row.incarnation.agreed.receive_shift.val := by
    have hlt264 : field.val * 2 ^ row.incarnation.agreed.receive_shift.val < 2 ^ 64 := by
      have : field.val * 2 ^ row.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf_le hpow
      omega
    have hsize : U64.size = 2 ^ 64 := by rw [U64.size, U64.numBits]; rfl
    rw [hi1v, hfrom, Nat.shiftLeft_eq, hsize]
    exact Nat.mod_eq_of_lt hlt264
  have hadd_ok : row.incarnation.recv.next.val + i1.val ≤ UScalar.max UScalarTy.U64 := by
    rw [hi1_exact]
    have h1 : field.val * 2 ^ row.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf_le hpow
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp only [UScalar.max, UScalarTy.numBits]; omega
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    rw [hmax]; omega
  obtain ⟨edge, hedge, hedgev⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.recv.next) (y := i1) hadd_ok)
  obtain ⟨edge', hedge', hedge'v⟩ := TcpEffect.max64_exists row.incarnation.recv.edge edge
  have hrun := (TcpEffect.offered_effect bR bM eR eM row field
    { row with incarnation.recv := { row.incarnation.recv with edge := edge' } }).mpr
    (.offered hi1 hedge hedge')
  exact ⟨edge', hrun, by omega⟩

/-- `arrive.Conn.offered_syn`: the right edge becomes the larger of the old edge and
RCV.NXT plus the SYN's window field, unscaled (RFC 7323 section 2.2). -/
theorem offered_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (field : U16)
    (hnext : row.incarnation.recv.next.val < seq.LIMIT.val - 1) :
    ∃ edge' : U64,
      arrive.Conn.offered_syn bR bM eR eM row field =
        ok { row with incarnation.recv := { row.incarnation.recv with edge := edge' } } ∧
      edge'.val = max row.incarnation.recv.edge.val (row.incarnation.recv.next.val + field.val) := by
  have hfrom : (core.convert.num.FromU64U16.from field).val = field.val := rfl
  have hf_le : field.val ≤ 65535 := by have := field.hBounds; simp [U16.max] at this; omega
  have hadd_ok : row.incarnation.recv.next.val + (core.convert.num.FromU64U16.from field).val ≤
      UScalar.max UScalarTy.U64 := by
    rw [hfrom]
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp only [UScalar.max, UScalarTy.numBits]; omega
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    rw [hmax]; omega
  obtain ⟨edge, hedge, hedgev⟩ := ok_of_spec
    (UScalar.add_spec (x := row.incarnation.recv.next) (y := core.convert.num.FromU64U16.from field) hadd_ok)
  obtain ⟨edge', hedge', hedge'v⟩ := TcpEffect.max64_exists row.incarnation.recv.edge edge
  have hrun := (TcpEffect.offered_syn_effect bR bM eR eM row field
    { row with incarnation.recv := { row.incarnation.recv with edge := edge' } }).mpr
    (.offered hedge hedge')
  rw [hfrom] at hedgev
  exact ⟨edge', hrun, by omega⟩

#print axioms resent_spec
#print axioms idle_sent_spec
#print axioms after_fin_sent_spec
#print axioms sent_karn_spec
#print axioms sent_zwp_spec

#print axioms initial_window_spec
#print axioms idle_restart_spec
#print axioms cubic_idle_restart_spec
#print axioms offered_spec

end TcpLayerTopTimersEmitSent
