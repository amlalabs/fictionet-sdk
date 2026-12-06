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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants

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
  unfold output.Conn.resent
  by_cases hskip : prev_max.val ≤ start.val ∨ text = 0#u64
  · have hb : (decide (start >= prev_max) || decide (text = 0#u64)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, uscalar_ge_iff]; exact hskip
    refine ⟨{ row with incarnation.resend := conn.Resend.No }, by rw [ite_eq_left hb], fun _ => rfl, fun h => ?_⟩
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
    have hb : ¬ ((decide (start >= prev_max) || decide (text = 0#u64)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, uscalar_ge_iff]; exact hskip
    rw [ite_eq_right hb]
    obtain ⟨rxt', hrxt', hrxtv⟩ := ok_of_spec
      (UScalar.add_spec (x := start) (y := text) (by simpa [U64.max] using hadd hlt htpos))
    rw [hrxt', bind_ok]
    set isSack : Bool := match row.incarnation.congestion.repair with | .Sack => true | .Partial => false
    apply bind_exists_of_ok (row.incarnation.congestion.repair, isSack)
      (by dsimp only [isSack]; cases row.incarnation.congestion.repair <;> rfl)
    simp only [uncurry_apply_pair]
    set sr' : U64 := match row.incarnation.congestion.repair with
      | .Sack => core.num.U64.saturating_add row.incarnation.send_cold.sack_resent text
      | .Partial => row.incarnation.send_cold.sack_resent
    have hsr_eq : (if isSack = true
        then ok (core.num.U64.saturating_add row.incarnation.send_cold.sack_resent text)
        else ok row.incarnation.send_cold.sack_resent) = ok sr' := by
      cases hrep : row.incarnation.congestion.repair <;> simp only [isSack, sr', hrep] <;> rfl
    rw [hsr_eq, bind_ok]
    set isFirst : Bool := match row.incarnation.resend with | .First => true | _ => false
    apply bind_exists_of_ok (row.incarnation.resend, isFirst)
      (by dsimp only [isFirst]; cases row.incarnation.resend <;> rfl)
    simp only [uncurry_apply_pair]
    have hcong_eq : { row.incarnation.congestion with repair := row.incarnation.congestion.repair } = row.incarnation.congestion := rfl
    obtain ⟨room', hroom', hroomv⟩ := seq_sub0_spec row.incarnation.send_cold.room text
    cases hres : row.incarnation.resend with
    | First =>
      have hisF : isFirst = true := by dsimp only [isFirst]; rw [hres]
      simp only [hisF, ↓reduceIte, hcong_eq]
      exact ⟨_, rfl, fun h => absurd h hskip, fun _ =>
        ⟨rxt', room', hrxtv, hroomv, fun _ => rfl, fun h => absurd rfl h⟩⟩
    | No | Lost =>
      have hne_f : isFirst = false := by dsimp only [isFirst]; rw [hres]
      simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hroom', bind_ok, lift, hcong_eq]
      set ep1 := core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64
      have hep1v : ep1.val = min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val :=
        u64_sat_add_val row.incarnation.send_cold.ep_seg_sent 1#u64
      have hcond_iff : (decide (room' < row.incarnation.congestion.mss) || decide (ep1 >= row.incarnation.send_cold.ep_seg_budget)) = true ↔
          (room'.val < row.incarnation.congestion.mss.val ∨
           row.incarnation.send_cold.ep_seg_budget.val ≤ min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val) := by
        simp [UScalar.lt_equiv, uscalar_ge_iff, hep1v]
      by_cases hc : room'.val < row.incarnation.congestion.mss.val ∨
          row.incarnation.send_cold.ep_seg_budget.val ≤ min (row.incarnation.send_cold.ep_seg_sent.val + 1) seq.FAR.val
      · have hct := hcond_iff.mpr hc
        simp only [hct, ↓reduceIte]
        refine ⟨_, rfl, fun h => absurd h hskip, fun _ =>
          ⟨rxt', room', hrxtv, hroomv, (fun h => by cases h), fun _ => ?_⟩⟩
        rw [ite_eq_left hc]
      · have hcf : ¬ ((decide (room' < row.incarnation.congestion.mss) || decide (ep1 >= row.incarnation.send_cold.ep_seg_budget)) = true) :=
          fun ht => hc (hcond_iff.mp ht)
        simp only [hcf, ↓reduceIte]
        refine ⟨_, rfl, fun h => absurd h hskip, fun _ =>
          ⟨rxt', room', hrxtv, hroomv, (fun h => by cases h), fun _ => ?_⟩⟩
        rw [ite_eq_right hc]

/-! ## 2. `alive.Conn.idle_sent`, `after_fin_sent`, `sent_karn` -/

theorem idle_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64) :
    let isKa : Bool := decide (plan.seq.val < row.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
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
          else row.incarnation.outstanding_since } := by
  dsimp only
  unfold alive.Conn.idle_sent
  simp only [lift, bind_ok]
  have hka_eq :
      ((decide (plan.seq < row.incarnation.send.next) && decide (plan.text = 0#u64)) &&
        decide ((plan.flags &&& arrive.FIN) = 0#u8)) =
      decide (plan.seq.val < row.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
        (plan.flags &&& arrive.FIN) = 0#u8) := by
    by_cases h1 : plan.seq.val < row.incarnation.send.next.val <;>
      by_cases h2 : plan.text = 0#u64 <;>
      by_cases h3 : (plan.flags &&& arrive.FIN) = 0#u8 <;>
      simp [h1, h2, h3, UScalar.lt_equiv]
  have hocc_eq :
      ((decide (plan.text > 0#u64) || (plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8)) &&
        decide (row.incarnation.send.max = row.incarnation.send.una)) =
      (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
        decide (row.incarnation.send.max = row.incarnation.send.una)) := by
    by_cases h1 : 0 < plan.text.val <;>
      by_cases h2 : (plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 <;>
      by_cases h3 : row.incarnation.send.max = row.incarnation.send.una <;>
      simp [h1, h2, h3, uscalar_gt_iff]
  rw [hka_eq]
  cases hka : decide (plan.seq.val < row.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, lift, uncurry_apply_pair] <;>
    rw [hocc_eq] <;>
    cases hocc : (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
      decide (row.incarnation.send.max = row.incarnation.send.una)) <;>
    simp

theorem after_fin_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    output.Conn.after_fin_sent bR bM eR eM row =
      ok { row with
        incarnation.state := match row.incarnation.state with
          | .SynReceived | .Established => conn.State.FinWait1
          | .CloseWait => conn.State.LastAck
          | s => s
        reopen := match row.incarnation.state with
          | .SynReceived => if row.reopen.from_tw then
              { row.reopen with saved := none, from_tw := false }
            else row.reopen
          | _ => row.reopen } := by
  unfold output.Conn.after_fin_sent
  have unchanged (state : conn.State) (eq : row.incarnation.state = state) :
      { row with incarnation.state := state } = row := by
    rw [← eq]
  cases value : row.incarnation.state <;> simp only [value]
  all_goals first
    | exact congrArg ok (unchanged _ value).symm
    | cases reopened : row.reopen.from_tw <;> simp [reopened]

open Classical in
theorem sent_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo endSeq prev_max now : U64) :
    output.Conn.sent_karn bR bM eR eM row seqNo endSeq prev_max now =
      ok (if seqNo.val < prev_max.val
          then { row with incarnation.karn := { row.incarnation.karn with active := false } }
          else if row.incarnation.karn.active = false ∧ row.incarnation.agreed.stamps = conn.Stamps.Off
          then { row with incarnation.karn := { seq := endSeq, sent_at := now, active := true } }
          else row) := by
  unfold output.Conn.sent_karn
  have hag_eq : ∀ s, row.incarnation.agreed.stamps = s → { row.incarnation.agreed with stamps := s } = row.incarnation.agreed := by
    intro s hs; cases hag : row.incarnation.agreed; rw [hag] at hs; dsimp only at hs; rw [hs]
  by_cases hlt : seqNo.val < prev_max.val
  · have hb : seqNo < prev_max := by simpa [UScalar.lt_equiv] using hlt
    simp [hlt, hb]
  · have hb : ¬ (seqNo < prev_max) := by simpa [UScalar.lt_equiv] using hlt
    simp only [hlt, hb, ↓reduceIte]
    cases hs : row.incarnation.agreed.stamps with
    | On => simp [hs, hag_eq _ hs]
    | Off =>
      simp only [bind_ok, Bool.and_true]
      cases ha : row.incarnation.karn.active with
      | true => simp [ha, hs, hag_eq _ hs]
      | false => simp [ha, hs, hag_eq _ hs]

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
            if 0 < plan.text.val then
              { row with
                incarnation.probe_answered := conn.Answered.No,
                incarnation.retrans := { row.incarnation.retrans with
                  probe_since := ps', probe_seen := true, probe_at := pat' } }
            else
              { row with incarnation.retrans := { row.incarnation.retrans with
                  probe_since := ps', probe_at := pat' } }) := by
  unfold output.Conn.sent_zwp
  simp only [lift, bind_ok]
  by_cases hsyn : (plan.flags &&& arrive.SYN) = 0#u8
  · simp only [hsyn, ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hps_iff :
        (((decide (endSeq > plan.seq) && decide (plan.seq <= row.incarnation.send.una)) &&
          decide (endSeq > row.incarnation.send.una)) && decide (row.incarnation.retrans.probe_since = seq.FAR)) = true ↔
        (plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
         row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, UScalar.le_equiv]
      tauto
    set ps' : U64 :=
      if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
         row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
      then now else row.incarnation.retrans.probe_since
    have hps_eq :
        (if (((decide (endSeq > plan.seq) && decide (plan.seq <= row.incarnation.send.una)) &&
            decide (endSeq > row.incarnation.send.una)) && decide (row.incarnation.retrans.probe_since = seq.FAR)) = true
         then ok now else ok row.incarnation.retrans.probe_since) = ok ps' := by
      by_cases h : plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
          row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
      · simp [ps', h, hps_iff.mpr h]
      · have hf : ¬ ((((decide (endSeq > plan.seq) && decide (plan.seq <= row.incarnation.send.una)) &&
            decide (endSeq > row.incarnation.send.una)) && decide (row.incarnation.retrans.probe_since = seq.FAR)) = true) :=
          fun ht => h (hps_iff.mp ht)
        simp [ps', h, hf]
    rw [hps_eq, bind_ok]
    have hc_iff : ((((decide (prevMax = row.incarnation.send.una) && decide (plan.seq = prevMax)) &&
        decide (plan.text = 1#u64)) && decide ((plan.flags &&& arrive.FIN) = 0#u8)) = true) ↔
        (prevMax = row.incarnation.send.una ∧ plan.seq = prevMax ∧ plan.text = 1#u64 ∧
          (plan.flags &&& arrive.FIN) = 0#u8) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
    by_cases hp : prevMax = row.incarnation.send.una ∧ plan.seq = prevMax ∧ plan.text = 1#u64 ∧
        (plan.flags &&& arrive.FIN) = 0#u8
    · have hpat : probeAtAfter row.incarnation plan prevMax = prevMax := by
        unfold probeAtAfter; simp only [hp, and_self, ↓reduceIte]
      have hc := hc_iff.mpr hp
      have ht : 0 < plan.text.val := by rw [hp.2.2.1]; decide
      have hgt : plan.text > 0#u64 := by simpa [uscalar_gt_iff] using ht
      simp [hpat, hc, hgt, ht]
    · have hpat : probeAtAfter row.incarnation plan prevMax = row.incarnation.retrans.probe_at := by
        unfold probeAtAfter; simp only [hp, ↓reduceIte]
      have hc : ((((decide (prevMax = row.incarnation.send.una) && decide (plan.seq = prevMax)) &&
          decide (plan.text = 1#u64)) && decide ((plan.flags &&& arrive.FIN) = 0#u8)) = true) = False :=
        eq_false (fun h => hp (hc_iff.mp h))
      by_cases ht : 0 < plan.text.val
      · have hgt : plan.text > 0#u64 := by simpa [uscalar_gt_iff] using ht
        simp [hpat, hc, hgt, ht]
      · have hngt : ¬ (plan.text > 0#u64) := by simpa [uscalar_gt_iff] using ht
        simp [hpat, hc, hngt, ht]
  · have hb : ((plan.flags &&& arrive.SYN) != 0#u8) = true := by simp [hsyn]
    simp [hsyn, hb]

def timerResentEndAfter (cold : conn.SendCold)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) : Nat :=
  if inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
    (0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss) ∧ seqNo.val ≤ max una.val cold.timer_resent_end.val
  then max cold.timer_resent_end.val (min endSeq.val prevMax.val)
  else cold.timer_resent_end.val

/-- An outstanding position below the resulting end was recorded earlier or
covered by the new contiguous timer retransmission. -/
theorem timerResentEndAfter_covers (cold : conn.SendCold)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool)
    (offset : Nat) (huna : una.val ≤ offset) (hmax : offset < prevMax.val) :
    offset < timerResentEndAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout ↔
      offset < cold.timer_resent_end.val ∨
        (inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
         (0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss) ∧
         seqNo.val ≤ max una.val cold.timer_resent_end.val ∧ seqNo.val ≤ offset ∧
         offset < endSeq.val) := by
  unfold timerResentEndAfter
  split
  · rename_i h
    constructor
    · intro held
      by_cases old : offset < cold.timer_resent_end.val
      · exact Or.inl old
      · have newly := (lt_max_iff.mp held).resolve_left old
        have covered : seqNo.val ≤ offset := by omega
        exact Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, covered, by omega⟩
    · rintro (old | ⟨_, _, _, _, _, _, newEnd⟩)
      · exact lt_max_iff.mpr (Or.inl old)
      · exact lt_max_iff.mpr (Or.inr (lt_min_iff.mpr ⟨newEnd, hmax⟩))
  · rename_i h
    constructor
    · exact Or.inl
    · rintro (old | ⟨active, sentBefore, occupies, windowOpen, adjacent, _, _⟩)
      · exact old
      · exact False.elim (h ⟨active, sentBefore, occupies, windowOpen, adjacent⟩)

/-- The end reads the earlier cold state only through its timer resend end. -/
theorem timerResentEndAfter_congr {cold cold' : conn.SendCold}
    (same : cold.timer_resent_end.val = cold'.timer_resent_end.val)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    timerResentEndAfter cold una iss seqNo prevMax endSeq window synFlags inTimeout =
      timerResentEndAfter cold' una iss seqNo prevMax endSeq window synFlags inTimeout := by
  unfold timerResentEndAfter
  rw [same]

/-- A segment that uses no sequence space leaves the end where it was. -/
theorem timerResentEndAfter_empty (cold : conn.SendCold) (una iss seqNo prevMax window : U64)
    (synFlags : U8) (inTimeout : Bool) :
    timerResentEndAfter cold una iss seqNo prevMax seqNo window synFlags inTimeout =
      cold.timer_resent_end.val := by
  unfold timerResentEndAfter
  rw [ite_eq_right (fun h => Nat.lt_irrefl _ h.2.2.1)]

theorem timer_resent_end_spec (cold : conn.SendCold)
    (una iss seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    ∃ cold',
      (if (((inTimeout && decide (seqNo < prevMax)) && decide (endSeq > seqNo)) &&
          ((decide (window > 0#u64) || (synFlags != 0#u8)) || decide (una = iss))) = true then do
        let frontier ← seq.max64 una cold.timer_resent_end
        let resentEnd ← if seqNo <= frontier then do
            let cappedEnd ← seq.min64 endSeq prevMax
            seq.max64 cold.timer_resent_end cappedEnd
          else ok cold.timer_resent_end
        ok { cold with timer_resent_end := resentEnd }
      else ok cold) = ok cold' ∧
      cold' = { cold with timer_resent_end := cold'.timer_resent_end } ∧
      cold'.timer_resent_end.val = timerResentEndAfter cold una iss seqNo prevMax endSeq window
        synFlags inTimeout := by
  unfold timerResentEndAfter
  have base :
      (((inTimeout && decide (seqNo < prevMax)) && decide (endSeq > seqNo)) &&
          ((decide (window > 0#u64) || (synFlags != 0#u8)) || decide (una = iss))) = true ↔
        inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
          (0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss) := by
    have hne : (synFlags != 0#u8) = true ↔ synFlags ≠ 0#u8 := by simp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      UScalar.lt_equiv, uscalar_gt_iff, hne]
    tauto
  split
  · rename_i enabled
    have hbase := base.mp enabled
    obtain ⟨frontier, run, frontVal⟩ := seq_max64_spec una cold.timer_resent_end
    rw [run, bind_ok]
    by_cases adjacent : seqNo <= frontier
    · have room : seqNo.val ≤ max una.val cold.timer_resent_end.val := by
        rwa [← frontVal]
      rw [ite_eq_left adjacent]
      obtain ⟨cap, capRun, capVal⟩ := seq_min64_spec endSeq prevMax
      obtain ⟨edge, edgeRun, edgeVal⟩ := seq_max64_spec cold.timer_resent_end cap
      rw [capRun, bind_ok, edgeRun, bind_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      rw [ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, room⟩, edgeVal, capVal]
    · have outside : ¬ seqNo.val ≤ max una.val cold.timer_resent_end.val := by
        rwa [← frontVal]
      rw [ite_eq_right adjacent, bind_ok]
      exact ⟨_, rfl, rfl, by simp [outside]⟩
  · rename_i disabled
    have outside := mt base.mpr disabled
    exact ⟨_, rfl, rfl, by rw [ite_eq_right (fun h => outside ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]⟩
/-- `max64` as a value. -/
def roundMax (a b : U64) : U64 := if a < b then b else a

/-- The send bookkeeping `round_sent` leaves for a fast-recovery round send starting at
`start` at `now`, with minimum RTT sample `mrs` and round RTT `rr` (the smoothed RTT, or
before any sample the RTO or the minimum RTT when larger): one more send, the round's last
send, and the minimum-RTT and smoothed-RTT ends raised to `now` plus each. -/
def roundSentCold (cold : conn.SendCold) (mrs : Option U64) (rr start now : U64) :
    conn.SendCold :=
  { cold with
    ep_seg_sent := core.num.U64.saturating_add cold.ep_seg_sent 1#u64,
    ep_last_seq := start,
    ep_min_until := roundMax cold.ep_min_until (core.num.U64.saturating_add now (mrs.getD 0#u64)),
    ep_round_until :=
      roundMax cold.ep_round_until (core.num.U64.saturating_add now (roundMax rr 1#u64)) }

private theorem max64_eq (a b : U64) : seq.max64 a b = ok (roundMax a b) := by
  unfold seq.max64 roundMax; split <;> rfl

private theorem ite_ok_eq {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b : Result α) = ok (if c then a else b) := by
  split <;> rfl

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
  unfold output.round_sent fictionet_core.rtt.Tcp.impl.rto
  cases mrs <;> cases sm <;>
    simp only [hsm, bind_ok, lift, max64_eq, ite_ok_eq, Option.getD_none, Option.getD_some] <;>
    exact ⟨_, rfl⟩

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

def scLimited {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) :
    conn.SendCold :=
  let sc := row.incarnation.send_cold
  let flight := core.num.U64.saturating_sub prevMax row.incarnation.send.una
  let spend := (((sc.limited_credit > 0#u8) && (plan.text > 0#u64)) && (plan.seq = prevMax)) &&
    (flight ≥ row.incarnation.congestion.cwnd)
  { sc with
    limited_sent := if spend then core.num.U64.saturating_add sc.limited_sent plan.text else sc.limited_sent,
    limited_credit := if spend then core.num.U8.saturating_sub sc.limited_credit 1#u8 else sc.limited_credit }

theorem scLimited_frame {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) :
    let sc := scLimited row plan prevMax
    sc.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
    sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
    sc.timer_resent_end = row.incarnation.send_cold.timer_resent_end :=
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
  unfold congestion.initial_window initialWindow initialWindowSegments
  have hu64max : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp only [UScalar.max, UScalarTy.numBits]; omega
  by_cases h1 : 2190 < mss.val
  · have hgt : mss > 2190#u64 := by simpa [uscalar_gt_iff] using h1
    have h2v : (2#u64).val = 2 := rfl
    have hle : (2#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by rw [hu64max, h2v]; omega
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hle)
    exact ⟨v, by simp [hgt, hv], by simp [h1, hvv]⟩
  · have hngt : ¬ (mss > 2190#u64) := by simpa [uscalar_gt_iff] using h1
    by_cases h2 : 1095 < mss.val
    · have hgt2 : mss > 1095#u64 := by simpa [uscalar_gt_iff] using h2
      have h3v : (3#u64).val = 3 := rfl
      have hle : (3#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by rw [hu64max, h3v]; omega
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) hle)
      exact ⟨v, by simp [hngt, hgt2, hv], by simp [h1, h2, hvv]⟩
    · have hngt2 : ¬ (mss > 1095#u64) := by simpa [uscalar_gt_iff] using h2
      have h4v : (4#u64).val = 4 := rfl
      have hle : (4#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by rw [hu64max, h4v]; omega
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := mss) hle)
      exact ⟨v, by simp [hngt, hngt2, hv], by simp [h1, h2, hvv]⟩

theorem idle_restart_spec (c : congestion.Congestion) (idle_ms rto_ms : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' : congestion.Congestion,
      congestion.idle_restart c idle_ms rto_ms = ok c' ∧
      c'.cwnd.val = (if rto_ms.val < idle_ms.val then min (initialWindow c.mss.val) c.cwnd.val else c.cwnd.val) ∧
      c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss ∧
      c'.recovery = c.recovery ∧ c'.recover = c.recover ∧
      c'.duplicate_acks = c.duplicate_acks ∧ c'.repair = c.repair ∧
      c'.round_end = c.round_end := by
  unfold congestion.idle_restart
  by_cases hgt : rto_ms.val < idle_ms.val
  · have hb : idle_ms > rto_ms := by simpa [uscalar_gt_iff] using hgt
    obtain ⟨iw, hiw, hiwv⟩ := initial_window_spec c.mss hmss
    obtain ⟨m, hm, hmv⟩ := seq_min64_spec iw c.cwnd
    simp only [hb, hgt, ↓reduceIte, hiw, hm, bind_ok]
    exact ⟨_, rfl, by rw [hmv, hiwv], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hb : ¬ (idle_ms > rto_ms) := by simpa [uscalar_gt_iff] using hgt
    simp only [hb, hgt, ↓reduceIte]
    exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cubic_idle_restart_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (idle_ms rto_ms : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb',
      congestion.cubic_idle_restart c cb idle_ms rto_ms = ok (c', cb') ∧
      c'.cwnd.val = (if rto_ms.val < idle_ms.val then min (initialWindow c.mss.val) c.cwnd.val else c.cwnd.val) ∧
      c'.ssthresh = c.ssthresh ∧ c'.mss = c.mss ∧
      c'.recovery = c.recovery ∧ c'.recover = c.recover ∧
      c'.duplicate_acks = c.duplicate_acks ∧ c'.repair = c.repair ∧
      c'.round_end = c.round_end := by
  unfold congestion.cubic_idle_restart
  by_cases hgt : rto_ms.val < idle_ms.val
  · have hb : idle_ms > rto_ms := by simpa [uscalar_gt_iff] using hgt
    obtain ⟨iw, hiw, hiwv⟩ := initial_window_spec c.mss hmss
    obtain ⟨m, hm, hmv⟩ := seq_min64_spec iw c.cwnd
    simp only [hb, hgt, ↓reduceIte, hiw, hm, bind_ok]
    exact ⟨_, _, rfl, by rw [hmv, hiwv], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hb : ¬ (idle_ms > rto_ms) := by simpa [uscalar_gt_iff] using hgt
    simp only [hb, hgt, ↓reduceIte]
    exact ⟨c, cb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  unfold arrive.Conn.offered
  simp only [lift, bind_ok]
  have hfrom : (core.convert.num.FromU64U16.from field).val = field.val := rfl
  have hsh_lt : row.incarnation.agreed.receive_shift.val < 64 := by omega
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec
    (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from field)
      row.incarnation.agreed.receive_shift hsh_lt)
  rw [hi1, bind_ok]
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
  rw [hedge, bind_ok]
  obtain ⟨edge', hedge', hedge'v⟩ := seq_max64_spec row.incarnation.recv.edge edge
  rw [hedge', bind_ok]
  exact ⟨edge', rfl, by omega⟩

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
  unfold arrive.Conn.offered_syn
  simp only [lift, bind_ok]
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
  rw [hedge, bind_ok]
  obtain ⟨edge', hedge', hedge'v⟩ := seq_max64_spec row.incarnation.recv.edge edge
  rw [hedge', bind_ok]
  rw [hfrom] at hedgev
  exact ⟨edge', rfl, by omega⟩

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
