import TcpLayerTopTimersEmitRow

/-! # Phase 4 `output.Conn.sent` sub-helper specifications (`TcpLayerTopTimersEmitSent`)

Exact totality and field-level specifications for all seven 2H-invariant
sub-helpers called inside `output.Conn.sent`:
* `output.Conn.resent`
* `alive.Conn.idle_sent`
* `output.Conn.after_fin_sent`
* `output.Conn.sent_karn`
* `output.Conn.sent_zwp` and `output.Conn.sent_cold`
* `congestion.initial_window`, `congestion.idle_restart`, `congestion.cubic_idle_restart`,
  and `output.Conn.sent_idle_restart`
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
        row' = { row with resend := conn.Resend.No }) ∧
      (start.val < prev_max.val ∧ text ≠ 0#u64 →
        ∃ (rxt' room' : U64),
          rxt'.val = start.val + text.val ∧
          room'.val = row.send_cold.room.val - text.val ∧
          let sr' : U64 := match row.congestion.repair with
            | .Sack => core.num.U64.saturating_add row.send_cold.sack_resent text
            | .Partial => row.send_cold.sack_resent
          (row.resend = conn.Resend.First →
            row' = { row with
              resend := conn.Resend.No,
              send_cold := { row.send_cold with rxt := rxt', sack_resent := sr' } }) ∧
          (row.resend ≠ conn.Resend.First →
            row' = { row with
              resend := if room'.val < row.congestion.mss.val ∨
                  row.send_cold.ep_seg_budget.val ≤ min (row.send_cold.ep_seg_sent.val + 1) seq.FAR.val
                then conn.Resend.No else row.resend,
              send_cold := { row.send_cold with rxt := rxt', room := room', sack_resent := sr' } })) := by
  unfold output.Conn.resent
  by_cases hskip : prev_max.val ≤ start.val ∨ text = 0#u64
  · have hb : (decide (start >= prev_max) || decide (text = 0#u64)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, uscalar_ge_iff]; exact hskip
    refine ⟨{ row with resend := conn.Resend.No }, by rw [ite_eq_left hb], fun _ => rfl, fun h => ?_⟩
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
    set isSack : Bool := match row.congestion.repair with | .Sack => true | .Partial => false
    apply bind_exists_of_ok (row.congestion.repair, isSack)
      (by dsimp only [isSack]; cases row.congestion.repair <;> rfl)
    simp only [uncurry_apply_pair]
    set sr' : U64 := match row.congestion.repair with
      | .Sack => core.num.U64.saturating_add row.send_cold.sack_resent text
      | .Partial => row.send_cold.sack_resent
    have hsr_eq : (if isSack = true
        then ok (core.num.U64.saturating_add row.send_cold.sack_resent text)
        else ok row.send_cold.sack_resent) = ok sr' := by
      cases hrep : row.congestion.repair <;> simp only [isSack, sr', hrep] <;> rfl
    rw [hsr_eq, bind_ok]
    set isFirst : Bool := match row.resend with | .First => true | _ => false
    apply bind_exists_of_ok (row.resend, isFirst)
      (by dsimp only [isFirst]; cases row.resend <;> rfl)
    simp only [uncurry_apply_pair]
    have hcong_eq : { row.congestion with repair := row.congestion.repair } = row.congestion := rfl
    obtain ⟨room', hroom', hroomv⟩ := seq_sub0_spec row.send_cold.room text
    cases hres : row.resend with
    | First =>
      have hisF : isFirst = true := by dsimp only [isFirst]; rw [hres]
      simp only [hisF, ↓reduceIte, hcong_eq]
      exact ⟨_, rfl, fun h => absurd h hskip, fun _ =>
        ⟨rxt', room', hrxtv, hroomv, fun _ => rfl, fun h => absurd rfl h⟩⟩
    | No | Lost =>
      have hne_f : isFirst = false := by dsimp only [isFirst]; rw [hres]
      simp only [hne_f, Bool.false_eq_true, ↓reduceIte, hroom', bind_ok, lift, hcong_eq]
      set ep1 := core.num.U64.saturating_add row.send_cold.ep_seg_sent 1#u64
      have hep1v : ep1.val = min (row.send_cold.ep_seg_sent.val + 1) seq.FAR.val :=
        u64_sat_add_val row.send_cold.ep_seg_sent 1#u64
      have hcond_iff : (decide (room' < row.congestion.mss) || decide (ep1 >= row.send_cold.ep_seg_budget)) = true ↔
          (room'.val < row.congestion.mss.val ∨
           row.send_cold.ep_seg_budget.val ≤ min (row.send_cold.ep_seg_sent.val + 1) seq.FAR.val) := by
        simp [UScalar.lt_equiv, uscalar_ge_iff, hep1v]
      by_cases hc : room'.val < row.congestion.mss.val ∨
          row.send_cold.ep_seg_budget.val ≤ min (row.send_cold.ep_seg_sent.val + 1) seq.FAR.val
      · have hct := hcond_iff.mpr hc
        simp only [hct, ↓reduceIte]
        refine ⟨_, rfl, fun h => absurd h hskip, fun _ =>
          ⟨rxt', room', hrxtv, hroomv, (fun h => by cases h), fun _ => ?_⟩⟩
        rw [ite_eq_left hc]
      · have hcf : ¬ ((decide (room' < row.congestion.mss) || decide (ep1 >= row.send_cold.ep_seg_budget)) = true) :=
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
    let isKa : Bool := decide (plan.seq.val < row.send.next.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8)
    let occupies : Bool := decide (0 < plan.text.val ∨
      (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    alive.Conn.idle_sent bR bM eR eM row plan now =
      ok { row with
        keep_alive_owed := if isKa then conn.KeepAlive.No else row.keep_alive_owed,
        probes_unanswered := if isKa then core.num.U8.saturating_add row.probes_unanswered 1#u8
          else row.probes_unanswered,
        keep_alive_from := if isKa then now else row.keep_alive_from,
        outstanding_since := if occupies && decide (row.send.max = row.send.una) then now
          else row.outstanding_since } := by
  dsimp only
  unfold alive.Conn.idle_sent
  simp only [lift, bind_ok]
  have hka_eq :
      ((decide (plan.seq < row.send.next) && decide (plan.text = 0#u64)) &&
        decide ((plan.flags &&& arrive.FIN) = 0#u8)) =
      decide (plan.seq.val < row.send.next.val ∧ plan.text = 0#u64 ∧
        (plan.flags &&& arrive.FIN) = 0#u8) := by
    by_cases h1 : plan.seq.val < row.send.next.val <;>
      by_cases h2 : plan.text = 0#u64 <;>
      by_cases h3 : (plan.flags &&& arrive.FIN) = 0#u8 <;>
      simp [h1, h2, h3, UScalar.lt_equiv]
  have hocc_eq :
      ((decide (plan.text > 0#u64) || (plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8)) &&
        decide (row.send.max = row.send.una)) =
      (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
        decide (row.send.max = row.send.una)) := by
    by_cases h1 : 0 < plan.text.val <;>
      by_cases h2 : (plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 <;>
      by_cases h3 : row.send.max = row.send.una <;>
      simp [h1, h2, h3, uscalar_gt_iff]
  rw [hka_eq]
  cases hka : decide (plan.seq.val < row.send.next.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, lift, uncurry_apply_pair] <;>
    rw [hocc_eq] <;>
    cases hocc : (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
      decide (row.send.max = row.send.una)) <;>
    simp

theorem after_fin_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ saved, conn.TimeWaitSaved.NONE = ok saved ∧
      output.Conn.after_fin_sent bR bM eR eM row =
        ok { row with
          state := match row.state with
            | .SynReceived | .Established => conn.State.FinWait1
            | .CloseWait => conn.State.LastAck
            | s => s
          reopen := match row.state with
            | .SynReceived => if row.reopen.from_tw then
                { row.reopen with saved, from_tw := false }
              else row.reopen
            | _ => row.reopen } := by
  obtain ⟨saved, cleared⟩ := timeWaitSaved_none_total
  refine ⟨saved, cleared, ?_⟩
  unfold output.Conn.after_fin_sent
  have unchanged : ∀ s, row.state = s → { row with state := s, reopen := row.reopen } = row := by
    intro s hs
    cases row
    dsimp only at hs
    rw [hs]
  cases hst : row.state <;> simp only [hst]
  all_goals first
    | exact congrArg ok (unchanged _ hst).symm
    | cases htw : row.reopen.from_tw <;> simp [htw, cleared]


open Classical in
theorem sent_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo endSeq prev_max now : U64) :
    output.Conn.sent_karn bR bM eR eM row seqNo endSeq prev_max now =
      ok (if seqNo.val < prev_max.val
          then { row with karn := { row.karn with active := false } }
          else if row.karn.active = false ∧ row.agreed.stamps = conn.Stamps.Off
          then { row with karn := { seq := endSeq, sent_at := now, active := true } }
          else row) := by
  unfold output.Conn.sent_karn
  have hag_eq : ∀ s, row.agreed.stamps = s → { row.agreed with stamps := s } = row.agreed := by
    intro s hs; cases hag : row.agreed; rw [hag] at hs; dsimp only at hs; rw [hs]
  by_cases hlt : seqNo.val < prev_max.val
  · have hb : seqNo < prev_max := by simpa [UScalar.lt_equiv] using hlt
    simp [hlt, hb]
  · have hb : ¬ (seqNo < prev_max) := by simpa [UScalar.lt_equiv] using hlt
    simp only [hlt, hb, ↓reduceIte]
    cases hs : row.agreed.stamps with
    | On => simp [hs, hag_eq _ hs]
    | Off =>
      simp only [bind_ok, Bool.and_true]
      cases ha : row.karn.active with
      | true => simp [ha, hs, hag_eq _ hs]
      | false => simp [ha, hs, hag_eq _ hs]

/-! ## 3. `output.Conn.sent_zwp` and `output.Conn.sent_cold` -/

theorem sent_zwp_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) :
    output.Conn.sent_zwp bR bM eR eM row plan endSeq now =
      ok (if (plan.flags &&& arrive.SYN) ≠ 0#u8 then row
          else
            let ps' : U64 :=
              if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.send.una.val ∧
                 row.send.una.val < endSeq.val ∧ row.retrans.probe_since = seq.FAR
              then now else row.retrans.probe_since
            if 0 < plan.text.val then
              { row with
                probe_answered := conn.Answered.No,
                retrans := { row.retrans with probe_since := ps', probe_seen := true } }
            else
              { row with retrans := { row.retrans with probe_since := ps' } }) := by
  unfold output.Conn.sent_zwp
  simp only [lift, bind_ok]
  by_cases hsyn : (plan.flags &&& arrive.SYN) = 0#u8
  · simp only [hsyn, ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hps_iff :
        (((decide (endSeq > plan.seq) && decide (plan.seq <= row.send.una)) &&
          decide (endSeq > row.send.una)) && decide (row.retrans.probe_since = seq.FAR)) = true ↔
        (plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.send.una.val ∧
         row.send.una.val < endSeq.val ∧ row.retrans.probe_since = seq.FAR) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, UScalar.le_equiv]
      tauto
    set ps' : U64 :=
      if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.send.una.val ∧
         row.send.una.val < endSeq.val ∧ row.retrans.probe_since = seq.FAR
      then now else row.retrans.probe_since
    have hps_eq :
        (if (((decide (endSeq > plan.seq) && decide (plan.seq <= row.send.una)) &&
            decide (endSeq > row.send.una)) && decide (row.retrans.probe_since = seq.FAR)) = true
         then ok now else ok row.retrans.probe_since) = ok ps' := by
      by_cases h : plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.send.una.val ∧
          row.send.una.val < endSeq.val ∧ row.retrans.probe_since = seq.FAR
      · simp [ps', h, hps_iff.mpr h]
      · have hf : ¬ ((((decide (endSeq > plan.seq) && decide (plan.seq <= row.send.una)) &&
            decide (endSeq > row.send.una)) && decide (row.retrans.probe_since = seq.FAR)) = true) :=
          fun ht => h (hps_iff.mp ht)
        simp [ps', h, hf]
    rw [hps_eq, bind_ok]
    by_cases ht : 0 < plan.text.val
    · have hgt : plan.text > 0#u64 := by simpa [uscalar_gt_iff] using ht
      simp [ht, hgt]
    · have hngt : ¬ (plan.text > 0#u64) := by simpa [uscalar_gt_iff] using ht
      simp [ht, hngt]
  · have hb : ((plan.flags &&& arrive.SYN) != 0#u8) = true := by simp [hsyn]
    simp [hsyn, hb]

def timerResentEndAfter (cold : conn.SendCold)
    (una seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) : Nat :=
  if inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
    (0 < window.val ∨ synFlags ≠ 0#u8) ∧ seqNo.val ≤ max una.val cold.timer_resent_end.val
  then max cold.timer_resent_end.val (min endSeq.val prevMax.val)
  else cold.timer_resent_end.val

/-- An outstanding position below the resulting end was recorded earlier or
covered by the new contiguous timer retransmission. -/
theorem timerResentEndAfter_covers (cold : conn.SendCold)
    (una seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool)
    (offset : Nat) (huna : una.val ≤ offset) (hmax : offset < prevMax.val) :
    offset < timerResentEndAfter cold una seqNo prevMax endSeq window synFlags inTimeout ↔
      offset < cold.timer_resent_end.val ∨
        (inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
         (0 < window.val ∨ synFlags ≠ 0#u8) ∧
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
    (una seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    timerResentEndAfter cold una seqNo prevMax endSeq window synFlags inTimeout =
      timerResentEndAfter cold' una seqNo prevMax endSeq window synFlags inTimeout := by
  unfold timerResentEndAfter
  rw [same]

/-- A segment that uses no sequence space leaves the end where it was. -/
theorem timerResentEndAfter_empty (cold : conn.SendCold) (una seqNo prevMax window : U64)
    (synFlags : U8) (inTimeout : Bool) :
    timerResentEndAfter cold una seqNo prevMax seqNo window synFlags inTimeout =
      cold.timer_resent_end.val := by
  unfold timerResentEndAfter
  rw [ite_eq_right (fun h => Nat.lt_irrefl _ h.2.2.1)]

theorem timer_resent_end_spec (cold : conn.SendCold)
    (una seqNo prevMax endSeq window : U64) (synFlags : U8) (inTimeout : Bool) :
    ∃ cold',
      (if (((inTimeout && decide (seqNo < prevMax)) && decide (endSeq > seqNo)) &&
          (decide (window > 0#u64) || (synFlags != 0#u8))) = true then do
        let frontier ← seq.max64 una cold.timer_resent_end
        let resentEnd ← if seqNo <= frontier then do
            let cappedEnd ← seq.min64 endSeq prevMax
            seq.max64 cold.timer_resent_end cappedEnd
          else ok cold.timer_resent_end
        ok { cold with timer_resent_end := resentEnd }
      else ok cold) = ok cold' ∧
      cold' = { cold with timer_resent_end := cold'.timer_resent_end } ∧
      cold'.timer_resent_end.val = timerResentEndAfter cold una seqNo prevMax endSeq window
        synFlags inTimeout := by
  unfold timerResentEndAfter
  have base :
      (((inTimeout && decide (seqNo < prevMax)) && decide (endSeq > seqNo)) &&
          (decide (window > 0#u64) || (synFlags != 0#u8))) = true ↔
        inTimeout = true ∧ seqNo.val < prevMax.val ∧ seqNo.val < endSeq.val ∧
          (0 < window.val ∨ synFlags ≠ 0#u8) := by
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
    if self.send.window = 0#u64
    then
      output.Conn.sent_zwp coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self plan «end» now
    else ok self
  let (e, b) ←
    match self1.agreed.ecn with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let i1 ← lift (plan.flags &&& arrive.SYN)
  let i2 ← lift (core.num.U64.saturating_add plan.seq plan.text)
  let self2 ←
    if ((((self1.ecn.cwr_owed && b) && (i1 = 0#u8)) && (plan.text > 0#u64))
      && (i2 > prev_max)) && (self1.send.window > 0#u64)
    then
      conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst
        {
          self1
            with
            agreed := { self1.agreed with ecn := e },
            ecn := { self1.ecn with cwr_owed := false }
        }
    else ok { self1 with agreed := { self1.agreed with ecn := e } }
  let (r, b1) ←
    match self2.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, false)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, true)
  let i3 ← lift (plan.flags &&& arrive.SYN)
  let sc ←
    if ((b1 && (plan.seq < prev_max)) && («end» > plan.seq)) &&
      ((self2.send.window > 0#u64) || (i3 != 0#u8))
    then
      do
      let i4 ← seq.max64 self2.send.una self2.send_cold.timer_resent_end
      let i5 ←
        if plan.seq <= i4
        then
          do
          let i6 ← seq.min64 «end» prev_max
          seq.max64 self2.send_cold.timer_resent_end i6
        else ok self2.send_cold.timer_resent_end
      ok { self2.send_cold with timer_resent_end := i5 }
    else ok self2.send_cold
  let b2 ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok true
    | congestion.Recovery.Timeout => ok false
  let sc1 ←
    if b2 && («end» > plan.seq)
    then
      do
      let i4 ← lift (core.num.U64.saturating_add sc.ep_seg_sent 1#u64)
      let i5 ←
        if «end» > sc.ep_round_end
        then ok «end»
        else ok sc.ep_round_end
      ok { sc with ep_seg_sent := i4, ep_round_end := i5 }
    else ok sc
  let b3 ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok true
    | congestion.Recovery.Timeout => ok false
  let i4 ←
    if (((sc1.prev_loss_end != 0#u64) && (¬ b3)) && (self2.send.una =
      sc1.prev_loss_start)) && (self2.send.max > sc1.prev_loss_end)
    then ok self2.send.max
    else ok sc1.prev_loss_end
  let (s, b4) ←
    match self2.agreed.stamps with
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
            agreed := { self2.agreed with stamps := s },
            congestion := { self2.congestion with recovery := r },
            send_cold :=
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
            agreed := { self2.agreed with stamps := s },
            congestion := { self2.congestion with recovery := r },
            send_cold := { sc1 with prev_loss_end := i4, ts_bytes := i5 }
        }
  else
    ok
      {
        self2
          with
          agreed := { self2.agreed with stamps := s },
          congestion := { self2.congestion with recovery := r },
          send_cold := { sc1 with prev_loss_end := i4 }
      }

/-- The send state `Conn::sent_cold` leaves in the initial window: one more
segment of new text counted when the segment carries new text. -/
def scIW {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq : U64) :
    conn.SendCold :=
  if (decide (plan.text > 0#u64) && decide (endSeq > prev_max)) = true then
    { row.send_cold with iw_sent := core.num.U64.saturating_add row.send_cold.iw_sent 1#u64 }
  else row.send_cold

/-- `Conn::sent_cold`: with `COLD_IW` set it counts the segment (`scIW`)
and, with `COLD_TX` clear, stops there; otherwise it goes on as before
(`sentColdTail`). -/
theorem sent_cold_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now =
      if (row.cold_mask &&& conn.COLD_IW) != 0#u8 then
        if (row.cold_mask &&& conn.COLD_TX) = 0#u8 then
          ok { row with send_cold := scIW row plan prev_max endSeq }
        else sentColdTail bR bM eR eM { row with send_cold := scIW row plan prev_max endSeq }
          plan prev_max endSeq now
      else sentColdTail bR bM eR eM row plan prev_max endSeq now := by
  unfold output.Conn.sent_cold
  rw [show lift (row.cold_mask &&& conn.COLD_IW) = ok (row.cold_mask &&& conn.COLD_IW) from rfl,
    bind_ok]
  split
  · have hsc_eq : ∀ (c : Bool) (x : U64),
        (if c = true then (do let i1 ← lift x; ok { row.send_cold with iw_sent := i1 })
          else ok row.send_cold) =
          ok (if c = true then { row.send_cold with iw_sent := x } else row.send_cold) := by
      intro c x
      split
      · simp only [lift, bind_ok]
      · rfl
    rw [hsc_eq, bind_ok,
      show lift (row.cold_mask &&& conn.COLD_TX) = ok (row.cold_mask &&& conn.COLD_TX) from rfl,
      bind_ok]
    split
    · rfl
    · rfl
  · rfl

open Classical in
private theorem sent_cold_tail_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
    ∃ row',
      sentColdTail bR bM eR eM row plan prev_max endSeq now = ok row' ∧
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row'.state = row.state ∧
      row'.owes = row.owes ∧
      row'.ack_owed = row.ack_owed ∧
      row'.timers = row.timers ∧
      row'.send = row.send ∧
      row'.recv = row.recv ∧
      row'.congestion = row.congestion ∧
      row'.rtt = row.rtt ∧
      row'.agreed = row.agreed ∧
      row'.karn = row.karn ∧
      row'.reports = row.reports ∧
      row'.reopen = row.reopen ∧
      row'.sacked = row.sacked ∧
      row'.cc = row.cc ∧
      row'.now = row.now ∧
      row'.last_send = row.last_send ∧
      row'.keep_alive_ms = row.keep_alive_ms ∧
      row'.user_timeout_ms = row.user_timeout_ms ∧
      row'.keep_alive_at = row.keep_alive_at ∧
      row'.user_timeout_at = row.user_timeout_at ∧
      row'.outstanding_since = row.outstanding_since ∧
      row'.retrans.una_since = row.retrans.una_since ∧
      row'.retrans.r1_advised = row.retrans.r1_advised ∧
      row'.retrans.r1_ms = row.retrans.r1_ms ∧
      row'.retrans.r2_ms = row.retrans.r2_ms ∧
      row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms ∧
      row'.ecn.timer_hold = row.ecn.timer_hold ∧
      row'.ecn.ece_owed = row.ecn.ece_owed ∧
      row'.ecn.reduced_until = row.ecn.reduced_until ∧
      row'.ecn.enabled = row.ecn.enabled ∧
      (let clearCwr : Prop :=
        row.ecn.cwr_owed = true ∧ row.agreed.ecn = conn.Ecn.On ∧
        (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
        prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
        0 < row.send.window.val
       row'.ecn.cwr_owed = if clearCwr then false else row.ecn.cwr_owed) ∧
      (row.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
        (row.send_cold.ts_bytes_at.val < now.val →
          row'.send_cold.ts_bytes_at = now ∧
          row'.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
        (now.val ≤ row.send_cold.ts_bytes_at.val →
          row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
          row'.send_cold.ts_bytes =
            core.num.U32.saturating_add row.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
      (row.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
        row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at) ∧
      row'.send_cold.timer_resent_end.val =
        timerResentEndAfter row.send_cold row.send.una plan.seq prev_max endSeq row.send.window
          (plan.flags &&& arrive.SYN)
          (match row.congestion.recovery with | .Timeout => true | _ => false) := by
  unfold sentColdTail
  set row1 : conn.Conn B E :=
    if row.send.window = 0#u64 then
      if (plan.flags &&& arrive.SYN) ≠ 0#u8 then row
      else
        let ps' : U64 :=
          if plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.send.una.val ∧
             row.send.una.val < endSeq.val ∧ row.retrans.probe_since = seq.FAR
          then now else row.retrans.probe_since
        if 0 < plan.text.val then
          { row with
            probe_answered := conn.Answered.No,
            retrans := { row.retrans with probe_since := ps', probe_seen := true } }
        else
          { row with retrans := { row.retrans with probe_since := ps' } }
    else row
  have hstep1 :
      (if row.send.window = 0#u64
       then output.Conn.sent_zwp bR bM eR eM row plan endSeq now
       else ok row) = ok row1 := by
    by_cases hw : row.send.window = 0#u64
    · simp only [hw, ↓reduceIte, sent_zwp_spec, row1]
    · simp [hw, row1]
  rw [hstep1, bind_ok]
  have hr1_eqs :
      row1.cold_mask = row.cold_mask ∧ row1.state = row.state ∧ row1.owes = row.owes ∧
      row1.ack_owed = row.ack_owed ∧ row1.timers = row.timers ∧ row1.send = row.send ∧
      row1.recv = row.recv ∧ row1.congestion = row.congestion ∧ row1.rtt = row.rtt ∧
      row1.agreed = row.agreed ∧ row1.karn = row.karn ∧ row1.reports = row.reports ∧
      row1.reopen = row.reopen ∧ row1.sacked = row.sacked ∧ row1.cc = row.cc ∧
      row1.now = row.now ∧ row1.last_send = row.last_send ∧
      row1.keep_alive_ms = row.keep_alive_ms ∧ row1.user_timeout_ms = row.user_timeout_ms ∧
      row1.keep_alive_at = row.keep_alive_at ∧ row1.user_timeout_at = row.user_timeout_at ∧
      row1.outstanding_since = row.outstanding_since ∧
      row1.retrans.una_since = row.retrans.una_since ∧
      row1.retrans.r1_advised = row.retrans.r1_advised ∧
      row1.retrans.r1_ms = row.retrans.r1_ms ∧ row1.retrans.r2_ms = row.retrans.r2_ms ∧
      row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms ∧ row1.ecn = row.ecn ∧
      row1.send_cold = row.send_cold := by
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
  set ecn1On : Bool := match row1.agreed.ecn with | .On => true | .Off => false
  have hecn1_iff : ecn1On = true ↔ row1.agreed.ecn = conn.Ecn.On := by
    dsimp only [ecn1On]; cases row1.agreed.ecn <;> simp
  apply bind_exists_of_ok (row1.agreed.ecn, ecn1On)
    (by dsimp only [ecn1On]; cases row1.agreed.ecn <;> rfl)
  simp only [uncurry_apply_pair, lift, bind_ok]
  set clearCwr : Prop :=
    row.ecn.cwr_owed = true ∧ row.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.send.window.val
  have hclear_iff :
      (((((row1.ecn.cwr_owed && ecn1On) &&
         decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
        decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
       decide (row1.send.window > 0#u64)) = true ↔ clearCwr := by
    simp only [Bool.and_eq_true, hecn1_iff, decide_eq_true_eq, uscalar_gt_iff, u64_sat_add_val,
      hr1_eqs.2.2.2.2.2.1, hr1_eqs.2.2.2.2.2.2.2.2.2.1, hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      clearCwr]
    tauto
  have hstep2 : ∃ row2,
      (if (((((row1.ecn.cwr_owed && ecn1On) &&
           decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
          decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
         decide (row1.send.window > 0#u64)) = true
       then conn.Conn.refresh_cold_mask bR bM eR eM
         { row1 with agreed := { row1.agreed with ecn := row1.agreed.ecn },
                     ecn := { row1.ecn with cwr_owed := false } }
       else ok { row1 with agreed := { row1.agreed with ecn := row1.agreed.ecn } }) = ok row2 ∧
      ∃ mask : U8,
        (mask.val &&& conn.COLD_DEFERRED.val) = (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        row2 = { row1 with
          cold_mask := mask,
          ecn := { row1.ecn with cwr_owed := if clearCwr then false else row1.ecn.cwr_owed } } := by
    have hag : { row1.agreed with ecn := row1.agreed.ecn } = row1.agreed := rfl
    by_cases hc : clearCwr
    · have hct := hclear_iff.mpr hc
      simp only [hct, ↓reduceIte, hag, hc]
      obtain ⟨mask, hmask, hcm⟩ := refresh_cold_mask_spec bR bM eR eM
        { row1 with ecn := { row1.ecn with cwr_owed := false } }
      exact ⟨_, hmask, mask, hcm, rfl⟩
    · have hcf : ¬ ((((((row1.ecn.cwr_owed && ecn1On) &&
           decide ((plan.flags &&& arrive.SYN) = 0#u8)) && decide (plan.text > 0#u64)) &&
          decide (core.num.U64.saturating_add plan.seq plan.text > prev_max)) &&
         decide (row1.send.window > 0#u64)) = true) := fun ht => hc (hclear_iff.mp ht)
      simp only [hcf, ↓reduceIte, hag, hc]
      exact ⟨row1, rfl, row1.cold_mask, rfl, rfl⟩
  obtain ⟨row2, hrow2_eq, mask, hcm2, hrow2_def⟩ := hstep2
  rw [hrow2_eq, bind_ok]
  set rec2Timeout : Bool := match row2.congestion.recovery with | .Timeout => true | _ => false
  apply bind_exists_of_ok (row2.congestion.recovery, rec2Timeout)
    (by dsimp only [rec2Timeout]; cases row2.congestion.recovery <;> rfl)
  simp only [uncurry_apply_pair, lift, bind_ok]
  obtain ⟨timed, timedRun, timedFrame, timedEnd⟩ := timer_resent_end_spec row2.send_cold
    row2.send.una plan.seq prev_max endSeq row2.send.window (plan.flags &&& arrive.SYN) rec2Timeout
  rw [timedRun, bind_ok]
  set rec2Fast : Bool := match row2.congestion.recovery with | .Fast => true | _ => false
  apply bind_exists_of_ok rec2Fast
    (by dsimp only [rec2Fast]; cases row2.congestion.recovery <;> rfl)
  set sc : conn.SendCold :=
    if (rec2Fast && decide (endSeq > plan.seq)) = true
    then { timed with
      ep_seg_sent := core.num.U64.saturating_add timed.ep_seg_sent 1#u64,
      ep_round_end := if endSeq > timed.ep_round_end then endSeq else timed.ep_round_end }
    else timed
  apply bind_exists_of_ok sc (by
    by_cases hc : (rec2Fast && decide (endSeq > plan.seq)) = true
    · rw [ite_eq_left hc]; dsimp only [sc]; rw [ite_eq_left hc]
      by_cases hgt : endSeq > timed.ep_round_end
      · rw [ite_eq_left hgt, ite_eq_left hgt, bind_ok]
      · rw [ite_eq_right hgt, ite_eq_right hgt, bind_ok]
    · rw [ite_eq_right hc]; dsimp only [sc]; rw [ite_eq_right hc])
  have hr2_sc : row2.send_cold = row.send_cold := by
    rw [hrow2_def]
    exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsc_end : sc.timer_resent_end.val =
      timerResentEndAfter row.send_cold row.send.una plan.seq prev_max endSeq row.send.window
        (plan.flags &&& arrive.SYN)
        (match row.congestion.recovery with | .Timeout => true | _ => false) := by
    have hsc : sc.timer_resent_end = timed.timer_resent_end := by
      dsimp only [sc]
      split <;> rfl
    have hs : row2.send = row.send := by
      rw [hrow2_def]
      exact hr1_eqs.2.2.2.2.2.1
    have hc : row2.congestion = row.congestion := by
      rw [hrow2_def]
      exact hr1_eqs.2.2.2.2.2.2.2.1
    rw [hsc, timedEnd, hr2_sc, hs]
    simp only [rec2Timeout, hc]
  have hsc_ts : sc.ts_bytes = row.send_cold.ts_bytes ∧ sc.ts_bytes_at = row.send_cold.ts_bytes_at := by
    dsimp only [sc]; split <;> rw [timedFrame] <;> simp [hr2_sc]
  apply bind_exists_of_ok rec2Fast
    (by dsimp only [rec2Fast]; cases row2.congestion.recovery <;> rfl)
  set pcond : Bool :=
    (((sc.prev_loss_end != 0#u64) && decide (¬ rec2Fast = true)) &&
        decide (row2.send.una = sc.prev_loss_start)) && decide (row2.send.max > sc.prev_loss_end)
  set ple' : U64 := if pcond = true then row2.send.max else sc.prev_loss_end
  apply bind_exists_of_ok ple' (by
    by_cases hp : pcond = true
    · rw [ite_eq_left hp]; dsimp only [ple']; rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; dsimp only [ple']; rw [ite_eq_right hp])
  set st2On : Bool := match row2.agreed.stamps with | .On => true | .Off => false
  have hst2_iff : st2On = true ↔ row2.agreed.stamps = conn.Stamps.On := by
    dsimp only [st2On]; cases row2.agreed.stamps <;> simp
  apply bind_exists_of_ok (row2.agreed.stamps, st2On)
    (by dsimp only [st2On]; cases row2.agreed.stamps <;> rfl)
  simp only [uncurry_apply_pair]
  have hr2_st : row2.agreed.stamps = row.agreed.stamps := by
    rw [hrow2_def]; exact congrArg conn.Agreed.stamps hr1_eqs.2.2.2.2.2.2.2.2.2.1
  have hr2_cong : { row2.congestion with recovery := row2.congestion.recovery } = row2.congestion := rfl
  have hr2_ag : { row2.agreed with stamps := row2.agreed.stamps } = row2.agreed := rfl
  have hbase : ∀ (scFinal : conn.SendCold),
      let r := { row2 with send_cold := scFinal }
      (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      r.state = row.state ∧ r.owes = row.owes ∧ r.ack_owed = row.ack_owed ∧
      r.timers = row.timers ∧ r.send = row.send ∧ r.recv = row.recv ∧
      r.congestion = row.congestion ∧ r.rtt = row.rtt ∧ r.agreed = row.agreed ∧
      r.karn = row.karn ∧ r.reports = row.reports ∧ r.reopen = row.reopen ∧
      r.sacked = row.sacked ∧ r.cc = row.cc ∧ r.now = row.now ∧
      r.last_send = row.last_send ∧ r.keep_alive_ms = row.keep_alive_ms ∧
      r.user_timeout_ms = row.user_timeout_ms ∧ r.keep_alive_at = row.keep_alive_at ∧
      r.user_timeout_at = row.user_timeout_at ∧ r.outstanding_since = row.outstanding_since ∧
      r.retrans.una_since = row.retrans.una_since ∧
      r.retrans.r1_advised = row.retrans.r1_advised ∧
      r.retrans.r1_ms = row.retrans.r1_ms ∧ r.retrans.r2_ms = row.retrans.r2_ms ∧
      r.retrans.r2_syn_ms = row.retrans.r2_syn_ms ∧
      r.ecn.timer_hold = row.ecn.timer_hold ∧ r.ecn.ece_owed = row.ecn.ece_owed ∧
      r.ecn.reduced_until = row.ecn.reduced_until ∧ r.ecn.enabled = row.ecn.enabled ∧
      r.ecn.cwr_owed = (if clearCwr then false else row.ecn.cwr_owed) := by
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
  by_cases hts : row.agreed.stamps = conn.Stamps.On ∧ 0 < plan.text.val
  · have hts_b : (st2On && decide (plan.text > 0#u64)) = true := by
      simp [hst2_iff, hr2_st, hts.1, uscalar_gt_iff, hts.2]
    simp only [hts_b, ↓reduceIte, lift, bind_ok, hr2_cong, hr2_ag]
    by_cases hnow : row.send_cold.ts_bytes_at.val < now.val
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
        hsc_end⟩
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
        hsc_end⟩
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
      fun _ => hsc_ts, hsc_end⟩

open Classical in
theorem sent_cold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (hsound : ColdMaskSound row) :
    ∃ row',
      output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row' ∧
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      row'.state = row.state ∧
      row'.owes = row.owes ∧
      row'.ack_owed = row.ack_owed ∧
      row'.timers = row.timers ∧
      row'.send = row.send ∧
      row'.recv = row.recv ∧
      row'.congestion = row.congestion ∧
      row'.rtt = row.rtt ∧
      row'.agreed = row.agreed ∧
      row'.karn = row.karn ∧
      row'.reports = row.reports ∧
      row'.reopen = row.reopen ∧
      row'.sacked = row.sacked ∧
      row'.cc = row.cc ∧
      row'.now = row.now ∧
      row'.last_send = row.last_send ∧
      row'.keep_alive_ms = row.keep_alive_ms ∧
      row'.user_timeout_ms = row.user_timeout_ms ∧
      row'.keep_alive_at = row.keep_alive_at ∧
      row'.user_timeout_at = row.user_timeout_at ∧
      row'.outstanding_since = row.outstanding_since ∧
      row'.retrans.una_since = row.retrans.una_since ∧
      row'.retrans.r1_advised = row.retrans.r1_advised ∧
      row'.retrans.r1_ms = row.retrans.r1_ms ∧
      row'.retrans.r2_ms = row.retrans.r2_ms ∧
      row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms ∧
      row'.ecn.timer_hold = row.ecn.timer_hold ∧
      row'.ecn.ece_owed = row.ecn.ece_owed ∧
      row'.ecn.reduced_until = row.ecn.reduced_until ∧
      row'.ecn.enabled = row.ecn.enabled ∧
      (let clearCwr : Prop :=
        row.ecn.cwr_owed = true ∧ row.agreed.ecn = conn.Ecn.On ∧
        (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
        prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
        0 < row.send.window.val
       row'.ecn.cwr_owed = if clearCwr then false else row.ecn.cwr_owed) ∧
      (row.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
        (row.send_cold.ts_bytes_at.val < now.val →
          row'.send_cold.ts_bytes_at = now ∧
          row'.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
        (now.val ≤ row.send_cold.ts_bytes_at.val →
          row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
          row'.send_cold.ts_bytes =
            core.num.U32.saturating_add row.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
      (row.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
        row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at) ∧
      row'.send_cold.timer_resent_end.val =
        timerResentEndAfter row.send_cold row.send.una plan.seq prev_max endSeq row.send.window
          (plan.flags &&& arrive.SYN)
          (match row.congestion.recovery with | .Timeout => true | _ => false) := by
  -- The initial window's count (`COLD_IW`) changes only `send_cold.iw_sent`; with
  -- `COLD_TX` clear the rest is skipped, and `ColdMaskSound` says nothing of it applies.
  have hsc : ∀ sc : conn.SendCold, sc.ts_bytes = row.send_cold.ts_bytes →
      sc.ts_bytes_at = row.send_cold.ts_bytes_at →
      sc.timer_resent_end = row.send_cold.timer_resent_end →
      (∃ row', sentColdTail bR bM eR eM { row with send_cold := sc } plan prev_max endSeq now = ok row' ∧
        (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        row'.state = row.state ∧ row'.owes = row.owes ∧ row'.ack_owed = row.ack_owed ∧
        row'.timers = row.timers ∧ row'.send = row.send ∧ row'.recv = row.recv ∧
        row'.congestion = row.congestion ∧ row'.rtt = row.rtt ∧ row'.agreed = row.agreed ∧
        row'.karn = row.karn ∧ row'.reports = row.reports ∧ row'.reopen = row.reopen ∧
        row'.sacked = row.sacked ∧ row'.cc = row.cc ∧ row'.now = row.now ∧
        row'.last_send = row.last_send ∧ row'.keep_alive_ms = row.keep_alive_ms ∧
        row'.user_timeout_ms = row.user_timeout_ms ∧ row'.keep_alive_at = row.keep_alive_at ∧
        row'.user_timeout_at = row.user_timeout_at ∧
        row'.outstanding_since = row.outstanding_since ∧
        row'.retrans.una_since = row.retrans.una_since ∧
        row'.retrans.r1_advised = row.retrans.r1_advised ∧
        row'.retrans.r1_ms = row.retrans.r1_ms ∧ row'.retrans.r2_ms = row.retrans.r2_ms ∧
        row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms ∧
        row'.ecn.timer_hold = row.ecn.timer_hold ∧ row'.ecn.ece_owed = row.ecn.ece_owed ∧
        row'.ecn.reduced_until = row.ecn.reduced_until ∧ row'.ecn.enabled = row.ecn.enabled ∧
        (let clearCwr : Prop :=
          row.ecn.cwr_owed = true ∧ row.agreed.ecn = conn.Ecn.On ∧
          (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
          prev_max.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
          0 < row.send.window.val
         row'.ecn.cwr_owed = if clearCwr then false else row.ecn.cwr_owed) ∧
        (row.agreed.stamps = conn.Stamps.On → 0 < plan.text.val →
          (row.send_cold.ts_bytes_at.val < now.val →
            row'.send_cold.ts_bytes_at = now ∧
            row'.send_cold.ts_bytes = UScalar.cast .U32 plan.text) ∧
          (now.val ≤ row.send_cold.ts_bytes_at.val →
            row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
            row'.send_cold.ts_bytes =
              core.num.U32.saturating_add row.send_cold.ts_bytes (UScalar.cast .U32 plan.text))) ∧
        (row.agreed.stamps = conn.Stamps.Off ∨ plan.text = 0#u64 →
          row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
          row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at) ∧
        row'.send_cold.timer_resent_end.val =
        timerResentEndAfter row.send_cold row.send.una plan.seq prev_max endSeq row.send.window
          (plan.flags &&& arrive.SYN)
          (match row.congestion.recovery with | .Timeout => true | _ => false)) := by
    intro sc hb hba hend
    obtain ⟨row', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩ :=
      sent_cold_tail_spec bR bM eR eM { row with send_cold := sc } plan prev_max endSeq now
    dsimp only at h33 h34
    rw [hb, hba] at h33 h34
    dsimp only at h35
    rw [timerResentEndAfter_congr (congrArg UScalar.val hend)] at h35
    exact ⟨row', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩
  unfold output.Conn.sent_cold
  rw [show lift (row.cold_mask &&& conn.COLD_IW) = ok (row.cold_mask &&& conn.COLD_IW) from rfl,
    bind_ok]
  split
  · rename_i hiw
    have hsc_eq : ∀ (c : Bool) (x : U64),
        (if c = true then (do let i1 ← lift x; ok { row.send_cold with iw_sent := i1 })
          else ok row.send_cold) =
          ok (if c = true then { row.send_cold with iw_sent := x } else row.send_cold) := by
      intro c x
      split
      · simp only [lift, bind_ok]
      · rfl
    rw [hsc_eq, bind_ok,
      show lift (row.cold_mask &&& conn.COLD_TX) = ok (row.cold_mask &&& conn.COLD_TX) from rfl,
      bind_ok]
    generalize hsc_def : (if (decide (plan.text > 0#u64) && decide (endSeq > prev_max)) = true then
      { row.send_cold with iw_sent := core.num.U64.saturating_add row.send_cold.iw_sent 1#u64 }
      else row.send_cold) = sc
    have hb : sc.ts_bytes = row.send_cold.ts_bytes := by rw [← hsc_def]; split <;> rfl
    have hba : sc.ts_bytes_at = row.send_cold.ts_bytes_at := by rw [← hsc_def]; split <;> rfl
    have hend : sc.timer_resent_end = row.send_cold.timer_resent_end := by
      rw [← hsc_def]; split <;> rfl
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
      have hecn : row.agreed.ecn = conn.Ecn.Off := by
        cases he : row.agreed.ecn with
        | Off => rfl
        | On => rw [he] at hctx; simp at hctx
      have hstamps : row.agreed.stamps = conn.Stamps.Off := by
        cases he : row.agreed.stamps with
        | Off => rfl
        | On => rw [he] at hctx; simp at hctx
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [ite_eq_right (fun h => by rw [hecn] at h; exact absurd h.2.1 (by simp))]
      · intro h; rw [hstamps] at h; cases h
      · intro _
        exact ⟨hb, hba⟩
      · have hrec : row.congestion.recovery = .None := by
          cases hr : row.congestion.recovery <;> simp_all
        rw [hend]
        simp [timerResentEndAfter, hrec]
    · exact hsc sc hb hba hend
  · exact sent_cold_tail_spec bR bM eR eM row plan prev_max endSeq now

/-- With cold transmission work enabled, the native post-send tail records
exactly the contiguous timer retransmission end. -/
theorem sent_cold_timer_end {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64)
    (tx : row.cold_mask &&& conn.COLD_TX ≠ 0#u8)
    (run : output.Conn.sent_cold bR bM eR eM row plan prev_max endSeq now = ok row') :
    row'.send_cold.timer_resent_end.val =
      timerResentEndAfter row.send_cold row.send.una plan.seq prev_max endSeq row.send.window
        (plan.flags &&& arrive.SYN)
        (match row.congestion.recovery with | .Timeout => true | _ => false) := by
  have tailEnd : ∀ (c c' : conn.Conn B E),
      sentColdTail bR bM eR eM c plan prev_max endSeq now = ok c' →
      c'.send_cold.timer_resent_end.val =
        timerResentEndAfter c.send_cold c.send.una plan.seq prev_max endSeq c.send.window
          (plan.flags &&& arrive.SYN)
          (match c.congestion.recovery with | .Timeout => true | _ => false) := by
    intro c c' h
    obtain ⟨next, hrun, hrest⟩ := sent_cold_tail_spec bR bM eR eM c plan prev_max endSeq now
    obtain rfl := ok_inj (hrun.symm.trans h)
    exact hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [sent_cold_eq] at run
  split at run
  · have hend := tailEnd _ _ run
    have same : (scIW row plan prev_max endSeq).timer_resent_end = row.send_cold.timer_resent_end := by
      unfold scIW
      split <;> rfl
    dsimp only at hend
    rw [timerResentEndAfter_congr (congrArg UScalar.val same)] at hend
    exact hend
  · exact tailEnd _ _ run

#print axioms sent_cold_timer_end

/-! ## 4. `congestion.initial_window`, `idle_restart`, `cubic_idle_restart`, `sent_idle_restart` -/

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

open Classical in
theorem sent_idle_restart_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (idle rto : U64)
    (hmss : row.congestion.mss.val ≤ 65535) :
    ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (mask : U8),
      output.Conn.sent_idle_restart bR bM eR eM row idle rto = ok
        { row with
          cold_mask := mask,
          congestion := c',
          ecn := { row.ecn with
            cwr_owed := if row.agreed.ecn = conn.Ecn.On ∧ c'.cwnd.val < row.congestion.cwnd.val
              then true else row.ecn.cwr_owed },
          cc := { row.cc with cubic := cb' } } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.cwnd.val = (if rto.val < idle.val then min (initialWindow row.congestion.mss.val) row.congestion.cwnd.val else row.congestion.cwnd.val) ∧
      c'.ssthresh = row.congestion.ssthresh ∧ c'.mss = row.congestion.mss ∧
      c'.recovery = row.congestion.recovery ∧ c'.recover = row.congestion.recover ∧
      c'.duplicate_acks = row.congestion.duplicate_acks ∧ c'.repair = row.congestion.repair ∧
      c'.round_end = row.congestion.round_end := by
  unfold output.Conn.sent_idle_restart
  have hcc : ∃ c' cb',
      (match row.cc.algorithm with
       | .Reno => do let c2 ← congestion.idle_restart row.congestion idle rto; ok (c2, row.cc.cubic)
       | .Cubic => congestion.cubic_idle_restart row.congestion row.cc.cubic idle rto) = ok (c', cb') ∧
      c'.cwnd.val = (if rto.val < idle.val then min (initialWindow row.congestion.mss.val) row.congestion.cwnd.val else row.congestion.cwnd.val) ∧
      c'.ssthresh = row.congestion.ssthresh ∧ c'.mss = row.congestion.mss ∧
      c'.recovery = row.congestion.recovery ∧ c'.recover = row.congestion.recover ∧
      c'.duplicate_acks = row.congestion.duplicate_acks ∧ c'.repair = row.congestion.repair ∧
      c'.round_end = row.congestion.round_end := by
    cases row.cc.algorithm with
    | Reno =>
      obtain ⟨c', hc', h1, h2, h3, h4, h5, h6, h7, h8⟩ := idle_restart_spec row.congestion idle rto hmss
      exact ⟨c', row.cc.cubic, by simp [hc'], h1, h2, h3, h4, h5, h6, h7, h8⟩
    | Cubic =>
      obtain ⟨c', cb', hc', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        cubic_idle_restart_spec row.congestion row.cc.cubic idle rto hmss
      exact ⟨c', cb', hc', h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨c', cb', hcc_eq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcc
  set ecnOn : Bool := match row.agreed.ecn with | .On => true | .Off => false
  have hecn_iff : ecnOn = true ↔ row.agreed.ecn = conn.Ecn.On := by
    dsimp only [ecnOn]; cases row.agreed.ecn <;> simp
  have hag : { row.agreed with ecn := row.agreed.ecn } = row.agreed := rfl
  by_cases hcond : row.agreed.ecn = conn.Ecn.On ∧ c'.cwnd.val < row.congestion.cwnd.val
  · have hb : (ecnOn && decide (c'.cwnd < row.congestion.cwnd)) = true := by
      simp [hecn_iff, hcond.1, UScalar.lt_equiv, hcond.2]
    obtain ⟨mask, hmask, hcm⟩ := refresh_cold_mask_spec bR bM eR eM
      { row with congestion := c', ecn := { row.ecn with cwr_owed := true }, cc := { row.cc with cubic := cb' } }
    refine ⟨c', cb', mask,
      Eq.trans (bind_eq_of_ok (c', cb') hcc_eq) ?_,
      hcm, h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [uncurry_apply_pair]
    refine Eq.trans (bind_eq_of_ok (row.agreed.ecn, ecnOn)
      (by dsimp only [ecnOn]; cases row.agreed.ecn <;> rfl)) ?_
    simp only [uncurry_apply_pair, hb, ↓reduceIte, hag]
    rw [ite_eq_left hcond]
    exact hmask
  · have hb : ¬ ((ecnOn && decide (c'.cwnd < row.congestion.cwnd)) = true) := by
      simp only [Bool.and_eq_true, hecn_iff, decide_eq_true_eq, UScalar.lt_equiv]; exact hcond
    refine ⟨c', cb', row.cold_mask,
      Eq.trans (bind_eq_of_ok (c', cb') hcc_eq) ?_,
      rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [uncurry_apply_pair]
    refine Eq.trans (bind_eq_of_ok (row.agreed.ecn, ecnOn)
      (by dsimp only [ecnOn]; cases row.agreed.ecn <;> rfl)) ?_
    simp only [uncurry_apply_pair, hb, ↓reduceIte, hag]
    rw [ite_eq_right hcond]
    rfl

/-! ## 5. `arrive.Conn.offered` -/

theorem offered_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (field : U16)
    (hsh : row.agreed.receive_shift.val ≤ 14)
    (hnext : row.recv.next.val < seq.LIMIT.val - 1) :
    ∃ edge' : U64,
      arrive.Conn.offered bR bM eR eM row field =
        ok { row with recv := { row.recv with edge := edge' } } ∧
      edge'.val = max row.recv.edge.val (row.recv.next.val + field.val * 2 ^ row.agreed.receive_shift.val) := by
  unfold arrive.Conn.offered
  simp only [lift, bind_ok]
  have hfrom : (core.convert.num.FromU64U16.from field).val = field.val := rfl
  have hsh_lt : row.agreed.receive_shift.val < 64 := by omega
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec
    (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from field)
      row.agreed.receive_shift hsh_lt)
  rw [hi1, bind_ok]
  have hpow : 2 ^ row.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega) hsh
  have hf_le : field.val ≤ 65535 := by have := field.hBounds; simp [U16.max] at this; omega
  have hi1_exact : i1.val = field.val * 2 ^ row.agreed.receive_shift.val := by
    have hlt264 : field.val * 2 ^ row.agreed.receive_shift.val < 2 ^ 64 := by
      have : field.val * 2 ^ row.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf_le hpow
      omega
    have hsize : U64.size = 2 ^ 64 := by rw [U64.size, U64.numBits]; rfl
    rw [hi1v, hfrom, Nat.shiftLeft_eq, hsize]
    exact Nat.mod_eq_of_lt hlt264
  have hadd_ok : row.recv.next.val + i1.val ≤ UScalar.max UScalarTy.U64 := by
    rw [hi1_exact]
    have h1 : field.val * 2 ^ row.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf_le hpow
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp only [UScalar.max, UScalarTy.numBits]; omega
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    rw [hmax]; omega
  obtain ⟨edge, hedge, hedgev⟩ := ok_of_spec (UScalar.add_spec (x := row.recv.next) (y := i1) hadd_ok)
  rw [hedge, bind_ok]
  obtain ⟨edge', hedge', hedge'v⟩ := seq_max64_spec row.recv.edge edge
  rw [hedge', bind_ok]
  exact ⟨edge', rfl, by omega⟩

#print axioms resent_spec
#print axioms idle_sent_spec
#print axioms after_fin_sent_spec
#print axioms sent_karn_spec
#print axioms sent_zwp_spec

private theorem sent_finish_total {B E : Type} (row : conn.Conn B E) (moreText : Bool) :
    ∃ after, (do
      let (f1, b8) ←
        match row.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (row.send.fin, false)
      let (r7, b9) ←
        match row.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ←
        match row.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r8, b11) ←
        match row.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
      if ((((((¬ row.ack_owed) && (¬ moreText)) && b8) && b9) && (¬ b10)) &&
        b11) && (row.send.next != row.send.iss)
      then
        ok
          {
            row
              with
              owes := false,
              resend := r7,
              keep_alive_owed := ka1,
              send := { row.send with fin := f1 },
              reset := r8
          }
      else
        ok
          {
            row
              with
              resend := r7,
              keep_alive_owed := ka1,
              send := { row.send with fin := f1 },
              reset := r8
          }
    ) = ok after := by
  split <;> simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> exact ⟨_, rfl⟩

set_option maxRecDepth 8192 in
/-- A non-occupying ACK with no resend pending completes the actual sent
callback, including window bookkeeping and the idle and persist timers. -/
theorem sent_ack_total {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (built : output.Built) (now : U64)
    (noResend : row.resend = .No)
    (flags : built.plan.flags = arrive.ACK) (noText : built.plan.text = 0#u64)
    (seqMax : built.plan.seq ≤ row.send.max)
    (recvShift : row.agreed.receive_shift.val ≤ 14)
    (recvNext : row.recv.next.val < seq.LIMIT.val - 1)
    (sendOrder : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) :
    ∃ after, output.Conn.sent iR iM eR eM row built now = ok after := by
  let idle : Bool := match row.idle with | .Off => false | .On => true
  let afterIdle : conn.Conn B E := if idle then
    { row with
      keep_alive_owed := if built.plan.seq.val < row.send.next.val then .No else row.keep_alive_owed,
      probes_unanswered := if built.plan.seq.val < row.send.next.val
        then core.num.U8.saturating_add row.probes_unanswered 1#u8 else row.probes_unanswered,
      keep_alive_from := if built.plan.seq.val < row.send.next.val then now else row.keep_alive_from }
    else row
  have idleOn : alive.Conn.idle_on iR iM eR eM row = ok idle := by
    unfold alive.Conn.idle_on idle
    cases row.idle <;> rfl
  have ackNoFin : arrive.ACK &&& arrive.FIN = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.val_and, arrive.ACK, arrive.FIN]
  have ackNoOccupancy : arrive.ACK &&& (arrive.SYN ||| arrive.FIN) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.val_and, UScalar.val_or, arrive.ACK, arrive.SYN, arrive.FIN]
  have idleRun : (if idle then alive.Conn.idle_sent iR iM eR eM row built.plan now else ok row) =
      ok afterIdle := by
    unfold afterIdle
    by_cases active : idle = true
    · simp only [active, ↓reduceIte]
      rw [idle_sent_spec]
      simp [flags, noText, ackNoFin, ackNoOccupancy]
    · simp [active]
  have frame : afterIdle.send = row.send ∧ afterIdle.recv = row.recv ∧
      afterIdle.agreed = row.agreed ∧ afterIdle.state = row.state := by
    unfold afterIdle
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  let timerChanged : Bool := if afterIdle.timers.ack != seq.FAR then true else idle
  have ackTimer :
      (if afterIdle.timers.ack != seq.FAR then ok (seq.FAR, true) else ok (afterIdle.timers.ack, idle)) =
        ok (seq.FAR, timerChanged) := by
    unfold timerChanged
    by_cases moving : afterIdle.timers.ack = seq.FAR <;> simp [moving]
  let acked : conn.Conn B E :=
    { afterIdle with
      ack_owed := false
      last_ack_sent := afterIdle.recv.next
      timers := { afterIdle.timers with ack := seq.FAR }
      recv := { afterIdle.recv with unacknowledged := 0#u8 } }
  obtain ⟨edge, offered, _⟩ := offered_spec iR iM eR eM acked built.window
    (by change afterIdle.agreed.receive_shift.val ≤ 14; rw [frame.2.2.1]; exact recvShift)
    (by change afterIdle.recv.next.val < seq.LIMIT.val - 1; rw [frame.2.1]; exact recvNext)
  let next : conn.Conn B E := { acked with recv := { acked.recv with edge := edge } }
  obtain ⟨unsent, unsentRun, _⟩ :=
    TcpLayerTopTimersTickRto.conn_unsent_spec iR iM eR eM next
  obtain ⟨rto, rtoRun, _⟩ := conn_rto_ms_spec iR iM eR eM next
  let persistChoice : U64 × Bool :=
    if (unsent = 0#u64) || (next.send.next != next.send.una) then
      if next.timers.persist != seq.FAR then (seq.FAR, true) else (next.timers.persist, timerChanged)
    else if next.timers.persist = seq.FAR then
      (core.num.U64.saturating_add now rto, true)
    else (next.timers.persist, timerChanged)
  have persistRun :
      (if (unsent = 0#u64) || (next.send.next != next.send.una) then
        if next.timers.persist != seq.FAR then ok (seq.FAR, true) else ok (next.timers.persist, timerChanged)
      else if next.timers.persist = seq.FAR then do
        let timeout ← conn.Conn.rto_ms iR iM eR eM next
        ok (core.num.U64.saturating_add now timeout, true)
      else ok (next.timers.persist, timerChanged)) = ok persistChoice := by
    unfold persistChoice
    rw [rtoRun]
    simp only [bind_ok, lift]
    split <;> split <;> rfl
  have persistEta : (persistChoice.1, persistChoice.2) = persistChoice := by
    cases persistChoice
    rfl
  let withPersist : conn.Conn B E := { next with timers := { next.timers with persist := persistChoice.1 } }
  obtain ⟨keepAlive, userTimeout, idleTime, wake, arm, _, _, _, _⟩ :=
    arm_idle_spec iR iM eR eM withPersist (by
      change HasFourTuple afterIdle.state → afterIdle.send.iss.val ≤ afterIdle.send.una.val
      rw [frame.1, frame.2.2.2]
      exact sendOrder)
  let armed : conn.Conn B E := if idle then
    { withPersist with
      timers := { withPersist.timers with idle := idleTime, wake := wake }
      keep_alive_at := keepAlive
      user_timeout_at := userTimeout }
    else withPersist
  have armRun : (if idle then alive.Conn.arm_idle iR iM eR eM withPersist else ok withPersist) = ok armed := by
    unfold armed
    rw [arm]
    split <;> rfl
  obtain ⟨settled, settleRun, _⟩ := timers_settle_spec armed.timers
  let settledRow : conn.Conn B E := if persistChoice.2 then
    { armed with timers := { armed.timers with wake := settled } }
    else armed
  have settle : (if persistChoice.2 then do
      let timers ← conn.Timers.settle armed.timers
      ok { armed with timers := timers }
    else ok armed) = ok settledRow := by
    unfold settledRow
    rw [settleRun]
    simp only [bind_ok]
    split <;> rfl
  have noFlags : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
    rw [flags]
    exact ackNoOccupancy
  have hasAck : (built.plan.flags &&& arrive.ACK != 0#u8) = true := by
    apply bne_iff_ne.mpr
    intro zero
    have bad := congrArg UScalar.val zero
    simp [flags, UScalar.val_and, arrive.ACK] at bad
  have addEmpty : built.plan.seq + built.plan.text = ok built.plan.seq := by
    rw [noText]
    obtain ⟨endPos, sum, value⟩ := ok_of_spec (UScalar.add_spec (x := built.plan.seq) (y := 0#u64)
      (by
        rw [UScalar.max_def]
        have bound := built.plan.seq.hBounds
        simp [UScalarTy.numBits] at bound ⊢
        omega))
    rw [sum]
    congr
    apply UScalar.eq_of_val_eq
    simpa using value
  have notHigher : ¬ built.plan.seq > afterIdle.send.max := by
    rw [frame.1]
    exact Nat.not_lt_of_ge seqMax
  unfold output.Conn.sent
  simp only [noResend, bind_ok, uncurry_apply_pair, ↓reduceIte]
  have restored : ({ row with resend := .No } : conn.Conn B E) = row := by rw [← noResend]
  simp only [restored, idleOn, idleRun, lift, bind_ok, uncurry_apply_pair, noFlags, ↓reduceIte, addEmpty]
  have zeroSyn : (0#u8 &&& arrive.SYN) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.val_and]
  have offeredMatch (mode : conn.Stamps) (stamped : afterIdle.agreed.stamps = mode) :
      arrive.Conn.offered iR iM eR eM
        { acked with
          agreed := { afterIdle.agreed with stamps := mode }
          send := { afterIdle.send with next := afterIdle.send.next, max := afterIdle.send.max } } built.window =
        ok next := by
    rw [← stamped]
    exact offered
  cases stamped : afterIdle.agreed.stamps
  all_goals
    have offeredHere := offeredMatch _ stamped
    unfold acked at offeredHere
    simp only [stamped, bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, notHigher, hasAck, ackTimer, zeroSyn,
      offeredHere, noText, lt_irrefl, decide_false, Bool.false_or]
    simp only [unsentRun, bind_ok, uncurry_apply_pair]
    rw [persistRun, ← persistEta]
    simp only [bind_ok, uncurry_apply_pair]
    rw [armRun]
    simp only [bind_ok]
    rw [settle]
    simp only [bind_ok, seq_reached_eq, lift]
    generalize hFinal : settledRow = finalRow
    clear hFinal
    split
    · cases mode : finalRow.nagle <;>
        simp only [mode, bind_ok, uncurry_apply_pair] <;>
        rw [← mode] <;>
        exact sent_finish_total finalRow _
    · simp only [bind_ok, uncurry_apply_pair]
      exact sent_finish_total finalRow false

#print axioms sent_ack_total

/-- The initial-only cold callback counts exactly one newly extended text
segment and retains every other row field. The counter saturates natively. -/
theorem sent_cold_initial_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (initial : row.cold_mask &&& conn.COLD_IW ≠ 0#u8)
    (quiet : row.cold_mask &&& conn.COLD_TX = 0#u8)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok row') :
    row' = { row with send_cold := scIW row plan prevMax endSeq } ∧
    row'.send_cold.iw_sent.val =
      if 0 < plan.text.val ∧ prevMax.val < endSeq.val
      then min (row.send_cold.iw_sent.val + 1) U64.max
      else row.send_cold.iw_sent.val := by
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
#print axioms sent_idle_restart_spec
#print axioms offered_spec

end TcpLayerTopTimersEmitSent
