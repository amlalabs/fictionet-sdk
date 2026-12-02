import TcpLayerTopTimersTickRow

/-! # Phase 4 `output.Conn.sent` sub-helper specifications (`TcpLayerTopTimersEmitSent`)

Exact totality and field-level specifications for all seven 2H-invariant
sub-helpers called inside `output.Conn.sent`:
* `output.Conn.resent`
* `alive.Conn.idle_sent`
* `output.Conn.after_fin_sent`
* `output.Conn.sent_karn`
* `output.Conn.sent_zwp` and `output.Conn.sent_cold`
* `arrive.Conn.offered`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitSent

private theorem bind_eq_of_ok {α β : Type _} {m : Result α} {f : α → Result β}
    (v : α) (hm : m = ok v) : (do let x ← m; f x) = f v := by
  rw [hm, bind_ok]

private theorem bind_exists_of_ok {α β : Type _} {m : Result α} {f : α → Result β}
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

/-- `Conn::sent_cold` past the initial window's count: the body it had
before that count. -/
def sentColdTail
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (plan : output.Plan)
  (prev_max : Std.U64) («end» : Std.U64) (now : Std.U64) :
  Result (conn.Conn B E)
  := do
  let self1 ←
    if self.incarnation.send.window = 0#u64
    then
      output.Conn.sent_zwp coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self plan prev_max «end» now
    else ok self
  let (e, b) ←
    match self1.incarnation.agreed.ecn with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let i1 ← lift (plan.flags &&& arrive.SYN)
  let i2 ← lift (core.num.U64.saturating_add plan.seq plan.text)
  let self2 ←
    if ((((self1.incarnation.ecn.cwr_owed && b) && (i1 = 0#u8)) && (plan.text > 0#u64))
      && (i2 > prev_max)) && (self1.incarnation.send.window > 0#u64)
    then
      conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst
        {
          self1
            with
            incarnation.agreed := { self1.incarnation.agreed with ecn := e },
            incarnation.ecn := { self1.incarnation.ecn with cwr_owed := false }
        }
    else ok { self1 with incarnation.agreed := { self1.incarnation.agreed with ecn := e } }
  let (r, b1) ←
    match self2.incarnation.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)
  let i3 ← lift (plan.flags &&& arrive.SYN)
  let sc ←
    if ((b1 && (plan.seq < prev_max)) && («end» > plan.seq)) &&
      (((self2.incarnation.send.window > 0#u64) || (i3 != 0#u8)) ||
      (self2.incarnation.send.una = self2.incarnation.send.iss))
    then
      do
      let i4 ← seq.max64 self2.incarnation.send.una self2.incarnation.send_cold.timer_resent_end
      let i5 ←
        if plan.seq <= i4
        then
          do
          let i6 ← seq.min64 «end» prev_max
          seq.max64 self2.incarnation.send_cold.timer_resent_end i6
        else ok self2.incarnation.send_cold.timer_resent_end
      ok { self2.incarnation.send_cold with timer_resent_end := i5 }
    else ok self2.incarnation.send_cold
  let b2 ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok true
    | congestion.Recovery.Timeout => ok false
  let sc1 ←
    if b2 && («end» > plan.seq)
    then
      output.round_sent sc self2.incarnation.rtt self2.incarnation.min_rtt_sample plan.seq now
    else ok sc
  let b3 ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok true
    | congestion.Recovery.Timeout => ok false
  let i4 ←
    if (((sc1.prev_loss_end != 0#u64) && (¬ b3)) && (self2.incarnation.send.una =
      sc1.prev_loss_start)) && (self2.incarnation.send.max > sc1.prev_loss_end)
    then ok self2.incarnation.send.max
    else ok sc1.prev_loss_end
  let (s, b4) ←
    match self2.incarnation.agreed.stamps with
    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
    | conn.Stamps.On => ok (conn.Stamps.On, true)
  if b4 && (plan.text > 0#u64)
  then
    let delta ← lift (UScalar.cast .U32 plan.text)
    if now > sc1.ts_bytes_at
    then
      ok
        {
          self2
            with
            incarnation.agreed := { self2.incarnation.agreed with stamps := s },
            incarnation.congestion := { self2.incarnation.congestion with recovery := r },
            incarnation.send_cold :=
              {
                sc1
                  with
                  prev_loss_end := i4, ts_bytes_at := now, ts_bytes := delta
              }
        }
    else
      let i5 ← lift (core.num.U32.saturating_add sc1.ts_bytes delta)
      ok
        {
          self2
            with
            incarnation.agreed := { self2.incarnation.agreed with stamps := s },
            incarnation.congestion := { self2.incarnation.congestion with recovery := r },
            incarnation.send_cold := { sc1 with prev_loss_end := i4, ts_bytes := i5 }
        }
  else
    ok
      {
        self2
          with
          incarnation.agreed := { self2.incarnation.agreed with stamps := s },
          incarnation.congestion := { self2.incarnation.congestion with recovery := r },
          incarnation.send_cold := { sc1 with prev_loss_end := i4 }
      }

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

private theorem scLimited_frame {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) :
    let sc := scLimited row plan prevMax
    sc.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
    sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
    sc.timer_resent_end = row.incarnation.send_cold.timer_resent_end :=
  ⟨rfl, rfl, rfl⟩

set_option linter.auxLemma false in
/-- Cold transmission spends authorized Limited Transmit credit before the
initial-window count and the remaining transmit bookkeeping. -/
theorem sent_cold_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    let sc := scLimited row plan prev_max
    let counted := { sc with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
    output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now =
      if (row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8 then
        if (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 then
          ok { row with incarnation.send_cold := counted }
        else sentColdTail bR bM eR eM { row with incarnation.send_cold := counted }
          plan prev_max endSeq now
      else sentColdTail bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now := by
  let sc := scLimited row plan prev_max
  let flight := core.num.U64.saturating_sub prev_max row.incarnation.send.una
  have hflight : seq.sub0 prev_max row.incarnation.send.una = ok flight := rfl
  have hlimit :
      (if (((row.incarnation.send_cold.limited_credit > 0#u8) && (plan.text > 0#u64)) &&
           (plan.seq = prev_max)) && (flight ≥ row.incarnation.congestion.cwnd)
       then do
         let credit ← row.incarnation.send_cold.limited_credit - 1#u8
         let sent ← lift (core.num.U64.saturating_add row.incarnation.send_cold.limited_sent plan.text)
         ok (sent, credit)
       else ok (row.incarnation.send_cold.limited_sent, row.incarnation.send_cold.limited_credit)) =
        ok (sc.limited_sent, sc.limited_credit) := by
    dsimp only [sc, scLimited]
    split
    · rename_i h
      have guard := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
      have hcredit : 1#u8 ≤ row.incarnation.send_cold.limited_credit := by
        have hpos := guard.1.1.1
        scalar_tac
      obtain ⟨credit, run, value⟩ := ok_of_spec (UScalar.sub_spec hcredit)
      rw [run, bind_ok]
      have same : credit = core.num.U8.saturating_sub row.incarnation.send_cold.limited_credit 1#u8 := by
        apply UScalar.eq_of_val_eq
        rw [value.1]
        have bound := row.incarnation.send_cold.limited_credit.hBounds
        simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, Nat.zero_le, Nat.max_eq_right,
          UScalar.val, BitVec.toNat_ofNat] at *
        simp only [UScalarTy.numBits] at *
        omega
      simp only [lift, bind_ok, same, h, ↓reduceIte]
    · rename_i h
      simp only [h, ↓reduceIte]
  have hcount :
      (if (plan.text > 0#u64) && (endSeq > prev_max)
       then ok (core.num.U64.saturating_add row.incarnation.send_cold.iw_sent 1#u64)
       else ok row.incarnation.send_cold.iw_sent) =
      ok (scIW row plan prev_max endSeq).iw_sent := by
    unfold scIW
    split <;> rfl
  dsimp only
  unfold output.Conn.sent_cold
  rw [hflight, bind_ok, hlimit, bind_ok, uncurry_apply_pair]
  simp only [lift, bind_ok]
  split
  · rw [hcount, bind_ok]
    split
    · rfl
    · unfold sentColdTail
      simp only [sc, scLimited, lift, bind_ok]
      rfl
  · unfold sentColdTail
    simp only [sc, scLimited, lift, bind_ok]
    rfl

open Classical in
private theorem sent_cold_tail_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    ∃ row',
      sentColdTail bR bM eR eM row plan prev_max endSeq now = ok row' ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row'.incarnation.state = row.incarnation.state ∧
      row'.owes = row.owes ∧
      row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
      row'.incarnation.timers = row.incarnation.timers ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.recv = row.incarnation.recv ∧
      row'.incarnation.congestion = row.incarnation.congestion ∧
      row'.incarnation.rtt = row.incarnation.rtt ∧
      row'.incarnation.agreed = row.incarnation.agreed ∧
      row'.incarnation.karn = row.incarnation.karn ∧
      row'.reports = row.reports ∧
      row'.reopen = row.reopen ∧
      row'.sacked = row.sacked ∧
      row'.incarnation.cc = row.incarnation.cc ∧
      row'.now = row.now ∧
      row'.incarnation.last_send = row.incarnation.last_send ∧
      row'.settings.keep_alive_ms = row.settings.keep_alive_ms ∧
      row'.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
      row'.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      row'.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      (row'.incarnation.retrans.una_since, row'.incarnation.retrans.retry_since) =
        (row.incarnation.retrans.una_since, row.incarnation.retrans.retry_since) ∧
      row'.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
      row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧
      row'.settings.r2_ms = row.settings.r2_ms ∧
      row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧
      row'.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧
      row'.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
      row'.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until ∧
      row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled ∧
      (let clearCwr : Prop :=
        row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
        (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
        prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
        0 < row.incarnation.send.window.val
       row'.incarnation.ecn.cwr_owed = if clearCwr then false else row.incarnation.ecn.cwr_owed) ∧
      (row.incarnation.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
        (row.incarnation.send_cold.ts_bytes_at.val < now.val →
          row'.incarnation.send_cold.ts_bytes_at = now ∧
          row'.incarnation.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
        (now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
          row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
          row'.incarnation.send_cold.ts_bytes =
            core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
      (row.incarnation.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
        row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
        row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at) ∧
      row'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) ∧
      row'.incarnation.retrans.probe_seen =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val
          then true else row.incarnation.retrans.probe_seen) ∧
      row'.incarnation.probe_answered =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val then conn.Answered.No
         else row.incarnation.probe_answered) ∧
      row'.incarnation.retrans.probe_at =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8
          then probeAtAfter row.incarnation plan prev_max else row.incarnation.retrans.probe_at) ∧
      (row'.incarnation.retrans.probe_since = seq.FAR →
        row.incarnation.retrans.probe_since = seq.FAR) := by
  unfold sentColdTail
  set row1 : conn.Conn B E :=
    if row.incarnation.send.window = 0#u64 then
      if (plan.flags &&& arrive.SYN) ≠ 0#u8 then row
      else
        let ps' : U64 :=
          if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
             row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
          then now else row.incarnation.retrans.probe_since
        let pat' : U64 := probeAtAfter row.incarnation plan prev_max
        if 0 < plan.text.val then
          { row with
            incarnation.probe_answered := conn.Answered.No,
            incarnation.retrans := { row.incarnation.retrans with
              probe_since := ps', probe_seen := true, probe_at := pat' } }
        else
          { row with incarnation.retrans := { row.incarnation.retrans with
              probe_since := ps', probe_at := pat' } }
    else row
  have hstep1 :
      (if row.incarnation.send.window = 0#u64
       then output.Conn.sent_zwp bR bM eR eM row plan prev_max endSeq now
       else ok row) = ok row1 := by
    by_cases hw : row.incarnation.send.window = 0#u64
    · simp only [hw, ↓reduceIte, sent_zwp_spec, row1]
    · simp [hw, row1]
  rw [hstep1, bind_ok]
  have hr1_eqs :
      row1.incarnation.cold_mask = row.incarnation.cold_mask ∧ row1.incarnation.state = row.incarnation.state ∧ row1.owes = row.owes ∧
      row1.incarnation.ack_owed = row.incarnation.ack_owed ∧ row1.incarnation.timers = row.incarnation.timers ∧ row1.incarnation.send = row.incarnation.send ∧
      row1.incarnation.recv = row.incarnation.recv ∧ row1.incarnation.congestion = row.incarnation.congestion ∧ row1.incarnation.rtt = row.incarnation.rtt ∧
      row1.incarnation.agreed = row.incarnation.agreed ∧ row1.incarnation.karn = row.incarnation.karn ∧ row1.reports = row.reports ∧
      row1.reopen = row.reopen ∧ row1.sacked = row.sacked ∧ row1.incarnation.cc = row.incarnation.cc ∧
      row1.now = row.now ∧ row1.incarnation.last_send = row.incarnation.last_send ∧
      row1.settings.keep_alive_ms = row.settings.keep_alive_ms ∧ row1.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
      row1.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧ row1.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      row1.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      (row1.incarnation.retrans.una_since, row1.incarnation.retrans.retry_since) =
        (row.incarnation.retrans.una_since, row.incarnation.retrans.retry_since) ∧
      row1.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
      row1.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧ row1.settings.r2_ms = row.settings.r2_ms ∧
      row1.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧ row1.incarnation.ecn = row.incarnation.ecn ∧
      row1.incarnation.send_cold = row.incarnation.send_cold := by
    dsimp only [row1]
    split
    · split
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;>
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  set ecn1On : Bool := match row1.incarnation.agreed.ecn with | .On => true | .Off => false
  have hecn1_iff : ecn1On = true ↔ row1.incarnation.agreed.ecn = conn.Ecn.On := by
    dsimp only [ecn1On]; cases row1.incarnation.agreed.ecn <;> simp
  apply bind_exists_of_ok (row1.incarnation.agreed.ecn, ecn1On)
    (by dsimp only [ecn1On]; cases row1.incarnation.agreed.ecn <;> rfl)
  simp only [uncurry_apply_pair, lift, bind_ok]
  set clearCwr : Prop :=
    row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.incarnation.send.window.val
  have hclear_iff :
      (((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
         decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
        decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
       decide (row1.incarnation.send.window > 0#u64)) = true ↔ clearCwr := by
    simp only [Bool.and_eq_true, hecn1_iff, decide_eq_true_eq, uscalar_gt_iff, u64_sat_add_val,
      hr1_eqs.2.2.2.2.2.1, hr1_eqs.2.2.2.2.2.2.2.2.2.1, hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      clearCwr]
    tauto
  have hstep2 : ∃ row2,
      (if (((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
           decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
          decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
         decide (row1.incarnation.send.window > 0#u64)) = true
       then conn.Conn.refresh_cold_mask bR bM eR eM
         { row1 with incarnation.agreed := { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn },
                     incarnation.ecn := { row1.incarnation.ecn with cwr_owed := false } }
       else ok { row1 with incarnation.agreed := { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn } }) = ok row2 ∧
      ∃ mask : U8,
        (mask.val &&& conn.COLD_DEFERRED.val) = (row1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        row2 = { row1 with
          incarnation.cold_mask := mask,
          incarnation.ecn := { row1.incarnation.ecn with cwr_owed := if clearCwr then false else row1.incarnation.ecn.cwr_owed } } := by
    have hag : { row1.incarnation.agreed with ecn := row1.incarnation.agreed.ecn } = row1.incarnation.agreed := rfl
    by_cases hc : clearCwr
    · have hct := hclear_iff.mpr hc
      simp only [hct, ↓reduceIte, hag, hc]
      obtain ⟨mask, hmask, hcm⟩ := refresh_cold_mask_spec bR bM eR eM
        { row1 with incarnation.ecn := { row1.incarnation.ecn with cwr_owed := false } }
      exact ⟨_, hmask, mask, hcm, rfl⟩
    · have hcf : ¬ ((((((row1.incarnation.ecn.cwr_owed && ecn1On) &&
           decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
          decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
         decide (row1.incarnation.send.window > 0#u64)) = true) := fun ht => hc (hclear_iff.mp ht)
      simp only [hcf, ↓reduceIte, hag, hc]
      exact ⟨row1, rfl, row1.incarnation.cold_mask, rfl, rfl⟩
  obtain ⟨row2, hrow2_eq, mask, hcm2, hrow2_def⟩ := hstep2
  rw [hrow2_eq, bind_ok]
  set rec2Timeout : Bool := match row2.incarnation.congestion.recovery with | .Timeout => true | _ => false
  apply bind_exists_of_ok (row2.incarnation.congestion.recovery, rec2Timeout)
    (by dsimp only [rec2Timeout]; cases row2.incarnation.congestion.recovery <;> rfl)
  simp only [uncurry_apply_pair, lift, bind_ok]
  obtain ⟨timed, timedRun, timedFrame, timedEnd⟩ := timer_resent_end_spec row2.incarnation.send_cold
    row2.incarnation.send.una row2.incarnation.send.iss plan.seq prev_max endSeq row2.incarnation.send.window (plan.flags &&& arrive.SYN) rec2Timeout
  rw [timedRun, bind_ok]
  set rec2Fast : Bool := match row2.incarnation.congestion.recovery with | .Fast => true | _ => false
  apply bind_exists_of_ok rec2Fast
    (by dsimp only [rec2Fast]; cases row2.incarnation.congestion.recovery <;> rfl)
  obtain ⟨rr, hround⟩ := round_sent_spec timed row2.incarnation.rtt row2.incarnation.min_rtt_sample
    plan.seq now
  set sc : conn.SendCold :=
    if (rec2Fast && decide (endSeq > plan.seq)) = true
    then roundSentCold timed row2.incarnation.min_rtt_sample rr plan.seq now
    else timed
  apply bind_exists_of_ok sc (by
    by_cases hc : (rec2Fast && decide (endSeq > plan.seq)) = true
    · rw [ite_eq_left hc]; dsimp only [sc]; rw [ite_eq_left hc]; exact hround
    · rw [ite_eq_right hc]; dsimp only [sc]; rw [ite_eq_right hc])
  have hr2_sc : row2.incarnation.send_cold = row.incarnation.send_cold := by
    rw [hrow2_def]
    exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_end : sc.timer_resent_end.val =
      timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
        (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
    have hsc : sc.timer_resent_end = timed.timer_resent_end := by
      dsimp only [sc]
      split <;> rfl
    have hs : row2.incarnation.send = row.incarnation.send := by
      rw [hrow2_def]
      exact hr1_eqs.2.2.2.2.2.1
    have hc : row2.incarnation.congestion = row.incarnation.congestion := by
      rw [hrow2_def]
      exact hr1_eqs.2.2.2.2.2.2.2.1
    rw [hsc, timedEnd, hr2_sc, hs]
    simp only [rec2Timeout, hc]
  have hsc_ts : sc.ts_bytes = row.incarnation.send_cold.ts_bytes ∧ sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
    dsimp only [sc]; split <;> rw [timedFrame] <;> simp [hr2_sc, roundSentCold]
  apply bind_exists_of_ok rec2Fast
    (by dsimp only [rec2Fast]; cases row2.incarnation.congestion.recovery <;> rfl)
  set pcond : Bool :=
    (((sc.prev_loss_end != 0#u64) && decide (¬ rec2Fast = true)) &&
        decide (row2.incarnation.send.una = sc.prev_loss_start)) && decide (row2.incarnation.send.max > sc.prev_loss_end)
  set ple' : U64 := if pcond = true then row2.incarnation.send.max else sc.prev_loss_end
  apply bind_exists_of_ok ple' (by
    by_cases hp : pcond = true
    · rw [ite_eq_left hp]; dsimp only [ple']; rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; dsimp only [ple']; rw [ite_eq_right hp])
  set st2On : Bool := match row2.incarnation.agreed.stamps with | .On => true | .Off => false
  have hst2_iff : st2On = true ↔ row2.incarnation.agreed.stamps = conn.Stamps.On := by
    dsimp only [st2On]; cases row2.incarnation.agreed.stamps <;> simp
  apply bind_exists_of_ok (row2.incarnation.agreed.stamps, st2On)
    (by dsimp only [st2On]; cases row2.incarnation.agreed.stamps <;> rfl)
  simp only [uncurry_apply_pair]
  have hr2_st : row2.incarnation.agreed.stamps = row.incarnation.agreed.stamps := by
    rw [hrow2_def]; exact congrArg conn.Agreed.stamps hr1_eqs.2.2.2.2.2.2.2.2.2.1
  have hr2_cong : { row2.incarnation.congestion with recovery := row2.incarnation.congestion.recovery } = row2.incarnation.congestion := rfl
  have hr2_ag : { row2.incarnation.agreed with stamps := row2.incarnation.agreed.stamps } = row2.incarnation.agreed := rfl
  have hbase : ∀ (scFinal : conn.SendCold),
      let r := { row2 with incarnation.send_cold := scFinal }
      (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      r.incarnation.state = row.incarnation.state ∧ r.owes = row.owes ∧ r.incarnation.ack_owed = row.incarnation.ack_owed ∧
      r.incarnation.timers = row.incarnation.timers ∧ r.incarnation.send = row.incarnation.send ∧ r.incarnation.recv = row.incarnation.recv ∧
      r.incarnation.congestion = row.incarnation.congestion ∧ r.incarnation.rtt = row.incarnation.rtt ∧ r.incarnation.agreed = row.incarnation.agreed ∧
      r.incarnation.karn = row.incarnation.karn ∧ r.reports = row.reports ∧ r.reopen = row.reopen ∧
      r.sacked = row.sacked ∧ r.incarnation.cc = row.incarnation.cc ∧ r.now = row.now ∧
      r.incarnation.last_send = row.incarnation.last_send ∧ r.settings.keep_alive_ms = row.settings.keep_alive_ms ∧
      r.settings.user_timeout_ms = row.settings.user_timeout_ms ∧ r.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      r.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧ r.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      (r.incarnation.retrans.una_since, r.incarnation.retrans.retry_since) =
        (row.incarnation.retrans.una_since, row.incarnation.retrans.retry_since) ∧
      r.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
      r.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧ r.settings.r2_ms = row.settings.r2_ms ∧
      r.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧
      r.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧ r.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
      r.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until ∧ r.incarnation.ecn.enabled = row.incarnation.ecn.enabled ∧
      r.incarnation.ecn.cwr_owed = (if clearCwr then false else row.incarnation.ecn.cwr_owed) := by
    intro scFinal
    rcases hr1_eqs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, _⟩
    dsimp only
    rw [hrow2_def]
    dsimp only
    exact ⟨hcm2.trans (congrArg (·.val &&& conn.COLD_DEFERRED.val) h1),
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27,
      congrArg conn.EcnState.timer_hold h28,
      congrArg conn.EcnState.ece_owed h28,
      congrArg conn.EcnState.reduced_until h28,
      congrArg conn.EcnState.enabled h28,
      by rw [h28]⟩
  have hseen : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_seen =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val
          then true else row.incarnation.retrans.probe_seen) := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val
        · simp [hw, hs, ht]
        · simp [hw, hs, ht]
      · simp [hw, hs]
    · simp [hw]
  have hpat : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_at =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8
          then probeAtAfter row.incarnation plan prev_max else row.incarnation.retrans.probe_at) := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val
        · simp [hw, hs, ht]
        · simp [hw, hs, ht]
      · simp [hw, hs]
    · simp [hw]
  have hps : ∀ (scFinal : conn.SendCold),
      ({ row2 with incarnation.send_cold := scFinal } : conn.Conn B E).incarnation.retrans.probe_since =
        seq.FAR → row.incarnation.retrans.probe_since = seq.FAR := by
    intro scFinal
    rw [hrow2_def]
    dsimp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64
    · by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8
      · by_cases ht : 0 < plan.text.val
        · simp only [hw, hs, ht, ↓reduceIte, ne_eq, not_true_eq_false]
          split_ifs with hc
          · exact fun _ => hc.2.2.2
          · exact id
        · simp only [hw, hs, ht, ↓reduceIte, ne_eq, not_true_eq_false]
          split_ifs with hc
          · exact fun _ => hc.2.2.2
          · exact id
      · simp [hw, hs]
    · simp [hw]
  -- `sent_zwp` is the one write of `probe_answered` (RFC 9293 section 3.8.6.1).
  have hpa2 : row2.incarnation.probe_answered =
      (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val then conn.Answered.No
       else row.incarnation.probe_answered) := by
    rw [hrow2_def]
    show row1.incarnation.probe_answered = _
    simp only [row1]
    by_cases hw : row.incarnation.send.window = 0#u64 <;>
      by_cases hs : (plan.flags &&& arrive.SYN) = 0#u8 <;>
      by_cases ht : 0 < plan.text.val <;> simp [hw, hs, ht]
  by_cases hts : row.incarnation.agreed.stamps = conn.Stamps.On ∧ 0 < plan.text.val
  · have hts_b : (st2On && decide (plan.text > 0#u64)) = true := by
      simp [hst2_iff, hr2_st, hts.1, uscalar_gt_iff, hts.2]
    simp only [hts_b, ↓reduceIte, lift, bind_ok, hr2_cong, hr2_ag]
    by_cases hnow : row.incarnation.send_cold.ts_bytes_at.val < now.val
    · have hnow_b : now > sc.ts_bytes_at := by simpa [uscalar_gt_iff, hsc_ts.2] using hnow
      simp only [hnow_b, ↓reduceIte]
      have hb := hbase { sc with prev_loss_end := ple', ts_bytes_at := now, ts_bytes := UScalar.cast .U32 plan.text }
      refine ⟨_, rfl, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩,
        fun h => by
          rcases h with h | h
          · rw [hts.1] at h; cases h
          · rw [h] at hts; exact absurd rfl (Nat.ne_of_lt hts.2),
        hsc_end, hseen _, hpa2, hpat _, hps _⟩
    · have hnow_b : ¬ (now > sc.ts_bytes_at) := by simpa [uscalar_gt_iff, hsc_ts.2] using hnow
      simp only [hnow_b, ↓reduceIte]
      have hb := hbase
        { sc with
          prev_loss_end := ple',
          ts_bytes := core.num.U32.saturating_add sc.ts_bytes (UScalar.cast .U32 plan.text) }
      refine ⟨_, rfl, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        fun _ _ => ⟨fun h => absurd h hnow, fun _ => ⟨hsc_ts.2, by rw [hsc_ts.1]⟩⟩,
        fun h => by
          rcases h with h | h
          · rw [hts.1] at h; cases h
          · rw [h] at hts; exact absurd rfl (Nat.ne_of_lt hts.2),
        hsc_end, hseen _, hpa2, hpat _, hps _⟩
  · have hts_b : ¬ ((st2On && decide (plan.text > 0#u64)) = true) := by
      simp only [Bool.and_eq_true, hst2_iff, decide_eq_true_eq, hr2_st, uscalar_gt_iff]; exact hts
    simp only [hts_b, ↓reduceIte, hr2_cong, hr2_ag]
    have hb := hbase { sc with prev_loss_end := ple' }
    refine ⟨_, rfl, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      fun h1 h2 => absurd ⟨h1, h2⟩ hts,
      fun _ => hsc_ts, hsc_end, hseen _, hpa2, hpat _, hps _⟩

open Classical in
theorem sent_cold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (hsound : ColdMaskSound row) :
    ∃ row',
      output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row' ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row'.incarnation.state = row.incarnation.state ∧
      row'.owes = row.owes ∧
      row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
      row'.incarnation.timers = row.incarnation.timers ∧
      row'.incarnation.send = row.incarnation.send ∧
      row'.incarnation.recv = row.incarnation.recv ∧
      row'.incarnation.congestion = row.incarnation.congestion ∧
      row'.incarnation.rtt = row.incarnation.rtt ∧
      row'.incarnation.agreed = row.incarnation.agreed ∧
      row'.incarnation.karn = row.incarnation.karn ∧
      row'.reports = row.reports ∧
      row'.reopen = row.reopen ∧
      row'.sacked = row.sacked ∧
      row'.incarnation.cc = row.incarnation.cc ∧
      row'.now = row.now ∧
      row'.incarnation.last_send = row.incarnation.last_send ∧
      row'.settings.keep_alive_ms = row.settings.keep_alive_ms ∧
      row'.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
      row'.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      row'.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
      row'.incarnation.retrans.una_since = row.incarnation.retrans.una_since ∧
      row'.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
      row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧
      row'.settings.r2_ms = row.settings.r2_ms ∧
      row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧
      row'.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧
      row'.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
      row'.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until ∧
      row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled ∧
      (let clearCwr : Prop :=
        row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
        (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
        prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
        0 < row.incarnation.send.window.val
       row'.incarnation.ecn.cwr_owed = if clearCwr then false else row.incarnation.ecn.cwr_owed) ∧
      (row.incarnation.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
        (row.incarnation.send_cold.ts_bytes_at.val < now.val →
          row'.incarnation.send_cold.ts_bytes_at = now ∧
          row'.incarnation.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
        (now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
          row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
          row'.incarnation.send_cold.ts_bytes =
            core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
      (row.incarnation.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
        row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
        row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at) ∧
      row'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) ∧
      (¬ (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val) →
        row'.incarnation.probe_answered = row.incarnation.probe_answered) ∧
      (row.incarnation.send.window = 0#u64 → (plan.flags &&& arrive.SYN) = 0#u8 → 0 < plan.text.val →
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 →
        row'.incarnation.probe_answered = conn.Answered.No) := by
  -- The initial window's count (`COLD_IW`) changes only `send_cold.iw_sent`; with
  -- `COLD_TX` clear the rest is skipped, and `ColdMaskSound` says nothing of it applies.
  have hsc : ∀ sc : conn.SendCold, sc.ts_bytes = row.incarnation.send_cold.ts_bytes →
      sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at →
      sc.timer_resent_end = row.incarnation.send_cold.timer_resent_end →
      (∃ row', sentColdTail bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now = ok row' ∧
        (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        row'.incarnation.state = row.incarnation.state ∧ row'.owes = row.owes ∧ row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
        row'.incarnation.timers = row.incarnation.timers ∧ row'.incarnation.send = row.incarnation.send ∧ row'.incarnation.recv = row.incarnation.recv ∧
        row'.incarnation.congestion = row.incarnation.congestion ∧ row'.incarnation.rtt = row.incarnation.rtt ∧ row'.incarnation.agreed = row.incarnation.agreed ∧
        row'.incarnation.karn = row.incarnation.karn ∧ row'.reports = row.reports ∧ row'.reopen = row.reopen ∧
        row'.sacked = row.sacked ∧ row'.incarnation.cc = row.incarnation.cc ∧ row'.now = row.now ∧
        row'.incarnation.last_send = row.incarnation.last_send ∧ row'.settings.keep_alive_ms = row.settings.keep_alive_ms ∧
        row'.settings.user_timeout_ms = row.settings.user_timeout_ms ∧ row'.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
        row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
        row'.incarnation.outstanding_since = row.incarnation.outstanding_since ∧
        row'.incarnation.retrans.una_since = row.incarnation.retrans.una_since ∧
        row'.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised ∧
        row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧ row'.settings.r2_ms = row.settings.r2_ms ∧
        row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms ∧
        row'.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold ∧ row'.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed ∧
        row'.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until ∧ row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled ∧
        (let clearCwr : Prop :=
          row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
          (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
          prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
          0 < row.incarnation.send.window.val
         row'.incarnation.ecn.cwr_owed = if clearCwr then false else row.incarnation.ecn.cwr_owed) ∧
        (row.incarnation.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
          (row.incarnation.send_cold.ts_bytes_at.val < now.val →
            row'.incarnation.send_cold.ts_bytes_at = now ∧
            row'.incarnation.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
          (now.val ≤ row.incarnation.send_cold.ts_bytes_at.val →
            row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
            row'.incarnation.send_cold.ts_bytes =
              core.num.U32.saturating_add row.incarnation.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
        (row.incarnation.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
          row'.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
          row'.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at) ∧
        row'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) ∧
        (¬ (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val) →
        row'.incarnation.probe_answered = row.incarnation.probe_answered) ∧
      (row.incarnation.send.window = 0#u64 → (plan.flags &&& arrive.SYN) = 0#u8 → 0 < plan.text.val →
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 →
        row'.incarnation.probe_answered = conn.Answered.No)) := by
    intro sc hb hba hend
    obtain ⟨row', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, -, h36, -⟩ :=
      sent_cold_tail_spec bR bM eR eM { row with incarnation.send_cold := sc } plan prev_max endSeq now
    dsimp only at h33 h34
    rw [hb, hba] at h33 h34
    dsimp only at h35 h36
    rw [timerResentEndAfter_congr (congrArg UScalar.val hend)] at h35
    refine ⟨row', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, (congrArg Prod.fst h23), h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
      fun hn => ?_, fun hw hs ht _ => ?_⟩
    · rw [h36]; simp only [hn, ↓reduceIte]
    · rw [h36]; simp only [hw, hs, ht, and_self, ↓reduceIte]
  rw [sent_cold_eq]
  have limits := scLimited_frame row plan prev_max
  split
  · let sc := { scLimited row plan prev_max with iw_sent := (scIW row plan prev_max endSeq).iw_sent }
    have hb : sc.ts_bytes = row.incarnation.send_cold.ts_bytes := limits.1
    have hba : sc.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := limits.2.1
    have hend : sc.timer_resent_end = row.incarnation.send_cold.timer_resent_end := limits.2.2
    split
    · rename_i htx
      have hctx : coldTx row = false := by
        cases hc : coldTx row with
        | false => rfl
        | true =>
          exfalso
          apply hsound.1 hc
          have := congrArg UScalar.val htx
          simpa [UScalar.val_and] using this
      unfold coldTx at hctx
      simp only [Bool.or_eq_false_iff] at hctx
      have hecn : row.incarnation.agreed.ecn = conn.Ecn.Off := by
        cases he : row.incarnation.agreed.ecn with
        | Off => rfl
        | On => rw [he] at hctx; simp at hctx
      have hstamps : row.incarnation.agreed.stamps = conn.Stamps.Off := by
        cases he : row.incarnation.agreed.stamps with
        | Off => rfl
        | On => rw [he] at hctx; simp at hctx
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
        fun _ => rfl, fun _ _ _ hne => absurd (by
          have := congrArg UScalar.val htx
          simpa [UScalar.val_and] using this) hne⟩
      · dsimp only
        rw [ite_eq_right (fun h => by rw [hecn] at h; exact absurd h.2.1 (by simp))]
      · intro h; rw [hstamps] at h; cases h
      · intro _
        exact ⟨hb, hba⟩
      · have hrec : row.incarnation.congestion.recovery = .None := by
          cases hr : row.incarnation.congestion.recovery <;> simp_all
        rw [hend]
        simp [timerResentEndAfter, hrec]
    · exact hsc sc hb hba hend
  · exact hsc _ limits.1 limits.2.1 limits.2.2

/-- The zero-window probe mark after `Conn::sent_cold` (`sent_zwp`, output.rs): with the cold
tail live (not the initial-window early return), text sent with no SYN into a zero send window
marks a probe seen; otherwise the mark is kept. -/
theorem sent_cold_probe_seen {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (live : row.incarnation.send.window = 0#u64 →
      ¬ (row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
        row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8))
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.probe_seen =
      (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val
        then true else row.incarnation.retrans.probe_seen) := by
  have tail (before : conn.Conn B E)
      (h : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent)
      (hw : before.incarnation.send.window = row.incarnation.send.window)
      (hp : before.incarnation.retrans.probe_seen = row.incarnation.retrans.probe_seen) :
      sent.incarnation.retrans.probe_seen =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val
          then true else row.incarnation.retrans.probe_seen) := by
    obtain ⟨r', h', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hseen, -⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    obtain rfl := ok_inj (h.symm.trans h')
    rw [hseen, hw, hp]
  rw [sent_cold_eq] at run
  split at run
  · split at run
    · rename_i h1 h2
      obtain rfl := ok_inj run
      by_cases hw : row.incarnation.send.window = 0#u64
      · exact absurd ⟨bne_iff_ne.mp h1, h2⟩ (live hw)
      · simp [hw]
    · exact tail _ run rfl rfl
  · exact tail _ run rfl rfl

/-- Cold send bookkeeping preserves both timer origins and the last send clock. -/
theorem sent_cold_history_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧
      sent.incarnation.last_send = row.incarnation.last_send ∧
      sent.incarnation.retrans.una_since = row.incarnation.retrans.una_since := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      sent.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
        sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∧
        sent.incarnation.last_send = before.incarnation.last_send ∧
        sent.incarnation.retrans.una_since = before.incarnation.retrans.una_since := by
    obtain ⟨actual, executed, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      lastSend, _, _, _, _, _, clock, _, count, _⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    exact ⟨congrArg Prod.snd clock, count, lastSend, congrArg Prod.fst clock⟩
  rw [sent_cold_eq] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send keeps the R1 reported mark. -/
theorem sent_cold_r1_advised {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      sent.incarnation.retrans.r1_advised = before.incarnation.retrans.r1_advised := by
    obtain ⟨actual, executed, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, adv, _⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    exact adv
  rw [sent_cold_eq] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      rfl
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send starts the probe clock only from `FAR` and only answers a probe with `No`. -/
theorem sent_cold_probe {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    (sent.incarnation.retrans.probe_since = seq.FAR →
      row.incarnation.retrans.probe_since = seq.FAR) ∧
    (sent.incarnation.probe_answered = .Yes → row.incarnation.probe_answered = .Yes) := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      (sent.incarnation.retrans.probe_since = seq.FAR →
        before.incarnation.retrans.probe_since = seq.FAR) ∧
      (sent.incarnation.probe_answered = .Yes → before.incarnation.probe_answered = .Yes) := by
    obtain ⟨actual, executed, hrest⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    have hps := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hpa := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨hps, fun yes => ?_⟩
    rw [hpa] at yes
    split_ifs at yes with hc
    · exact yes
  rw [sent_cold_eq] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      exact ⟨id, id⟩
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send keeps the retry clock and count. -/
theorem sent_cold_retry_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions := by
  obtain ⟨clock, count, _⟩ := sent_cold_history_fields bR bM eR eM row sent plan prevMax endSeq now run
  exact ⟨clock, count⟩

/-- Cold send bookkeeping leaves the last text-send clock alone. -/
theorem sent_cold_last_send {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.last_send = row.incarnation.last_send :=
  (sent_cold_history_fields bR bM eR eM row sent plan prevMax endSeq now run).2.2.1

/-- The cold send records a persist probe position only through `sent_zwp`: on a non-SYN send
into a zero send window, `probe_at` becomes `probeAtAfter`; otherwise it is kept. -/
theorem sent_cold_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at ∨
      (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
        sent.incarnation.retrans.probe_at = probeAtAfter row.incarnation plan prevMax) := by
  have tail (before : conn.Conn B E)
      (h : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent)
      (hw : before.incarnation.send.window = row.incarnation.send.window)
      (hp : before.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at)
      (hpa : probeAtAfter before.incarnation plan prevMax = probeAtAfter row.incarnation plan prevMax) :
      sent.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at ∨
        (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
          sent.incarnation.retrans.probe_at = probeAtAfter row.incarnation plan prevMax) := by
    obtain ⟨r', h', hrest⟩ := sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    obtain rfl := ok_inj (h.symm.trans h')
    have hat := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hat, hw, hp, hpa]
    by_cases hc : row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8
    · rw [ite_eq_left hc]; exact Or.inr ⟨hc.1, hc.2, rfl⟩
    · rw [ite_eq_right hc]; exact Or.inl rfl
  rw [sent_cold_eq] at run
  split at run
  · split at run
    · obtain rfl := ok_inj run
      exact Or.inl rfl
    · exact tail _ run rfl rfl rfl
  · exact tail _ run rfl rfl rfl

/-- The native cold send updates the timer retransmission frontier unless
initial-window-only work returns before the cold tail. -/
theorem sent_cold_timer_end_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row') :
    row'.incarnation.send_cold.timer_resent_end.val =
      if row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
          row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 then
        row.incarnation.send_cold.timer_resent_end.val
      else timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq
        prev_max endSeq row.incarnation.send.window (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
  have tailEnd : ∀ (c c' : conn.Conn B E),
      sentColdTail bR bM eR eM c plan prev_max endSeq now = ok c' →
      c'.incarnation.send_cold.timer_resent_end.val =
        timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una c.incarnation.send.iss plan.seq prev_max endSeq c.incarnation.send.window
          (plan.flags &&& arrive.SYN)
          (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
    intro c c' h
    obtain ⟨next, hrun, hrest⟩ := sent_cold_tail_spec bR bM eR eM c plan prev_max endSeq now
    obtain rfl := ok_inj (hrun.symm.trans h)
    exact hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [sent_cold_eq] at run
  have hlt := (scLimited_frame row plan prev_max).2.2
  by_cases iw : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8
  · rw [ite_eq_left (bne_iff_ne.mpr iw)] at run
    by_cases tx : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
    · rw [ite_eq_left tx] at run
      obtain rfl := ok_inj run
      rw [ite_eq_left ⟨iw, tx⟩]
      exact congrArg UScalar.val hlt
    · rw [ite_eq_right tx] at run
      rw [ite_eq_right (fun quiet => tx quiet.2)]
      have hend := tailEnd _ _ run
      dsimp only at hend
      have frame : ({ scLimited row plan prev_max with
        iw_sent := (scIW row plan prev_max endSeq).iw_sent } : conn.SendCold).timer_resent_end =
          row.incarnation.send_cold.timer_resent_end := hlt
      rw [timerResentEndAfter_congr (congrArg UScalar.val frame)] at hend
      exact hend
  · rw [ite_eq_right (fun bit => iw (bne_iff_ne.mp bit))] at run
    rw [ite_eq_right (fun quiet => iw quiet.1)]
    have hend := tailEnd _ _ run
    dsimp only at hend
    rw [timerResentEndAfter_congr (congrArg UScalar.val hlt)] at hend
    exact hend

/-- With cold transmission work enabled, the native post-send tail records
exactly the contiguous timer retransmission end. -/
theorem sent_cold_timer_end {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (tx : row.incarnation.cold_mask &&& conn.COLD_TX ≠ 0#u8)
    (run : output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row') :
    row'.incarnation.send_cold.timer_resent_end.val =
      timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prev_max endSeq row.incarnation.send.window
        (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
  simpa only [tx, and_false, ↓reduceIte] using
    sent_cold_timer_end_readback bR bM eR eM row row' plan prev_max endSeq now run

#print axioms sent_cold_last_send
#print axioms sent_cold_timer_end_readback
#print axioms sent_cold_timer_end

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

/-- A native idle restart reports whether it lowered cwnd, with the
same slow-start threshold and maximum segment size. -/
theorem restart_after_idle_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row next : conn.Conn B E) (now : U64) (reduced : Bool)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (run : output.Conn.restart_after_idle bR bM eR eM row now = ok (reduced, next)) :
    ∃ congestionState cc,
      next = { row with incarnation.congestion := congestionState, incarnation.cc := cc } ∧
      reduced = decide (congestionState.cwnd < row.incarnation.congestion.cwnd) ∧
      congestionState.ssthresh = row.incarnation.congestion.ssthresh ∧
      congestionState.mss = row.incarnation.congestion.mss := by
  unfold output.Conn.restart_after_idle at run
  obtain ⟨idle, _, run⟩ := bind_ok_inv run
  obtain ⟨rto, _, run⟩ := bind_ok_inv run
  obtain ⟨⟨window, cc⟩, update, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  refine ⟨window, cc, rfl, rfl, ?_⟩
  cases algorithm : row.settings.algorithm with
  | Reno =>
    obtain ⟨_, read, _, threshold, mss, _⟩ :=
      idle_restart_spec row.incarnation.congestion idle rto mssBound
    rw [algorithm, read, bind_ok] at update
    rw [← (Prod.mk.inj (ok_inj update)).1]
    exact ⟨threshold, mss⟩
  | Cubic =>
    obtain ⟨_, _, read, _, threshold, mss, _⟩ :=
      cubic_idle_restart_spec row.incarnation.congestion row.incarnation.cc.cubic idle rto mssBound
    rw [algorithm, read, bind_ok, uncurry_apply_pair] at update
    rw [← (Prod.mk.inj (ok_inj update)).1]
    exact ⟨threshold, mss⟩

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
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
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
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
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

/-- The initial-only cold callback counts exactly one newly extended text
segment, with the separate Limited Transmit update. The counter saturates natively. -/
theorem sent_cold_initial_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (initial : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8)
    (quiet : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok row') :
    row' = { row with incarnation.send_cold :=
      { scLimited row plan prevMax with iw_sent := (scIW row plan prevMax endSeq).iw_sent } } ∧
    row'.incarnation.send_cold.iw_sent.val =
      if 0 < plan.text.val ∧ prevMax.val < endSeq.val
      then min (row.incarnation.send_cold.iw_sent.val + 1) U64.max
      else row.incarnation.send_cold.iw_sent.val := by
  rw [sent_cold_eq] at run
  rw [ite_eq_left (bne_iff_ne.mpr initial), ite_eq_left quiet] at run
  obtain rfl := ok_inj run
  refine ⟨rfl, ?_⟩
  unfold scIW
  simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff]
  split
  · rw [ite_eq_left (by assumption), core.num.U64.saturating_add_val_eq, Nat.min_comm]
    simp [U64.max]
  · rw [ite_eq_right (by assumption)]

#print axioms sent_cold_initial_count

#print axioms sent_cold_spec
#print axioms initial_window_spec
#print axioms idle_restart_spec
#print axioms cubic_idle_restart_spec
#print axioms restart_after_idle_frame
#print axioms offered_spec

end TcpLayerTopTimersEmitSent
