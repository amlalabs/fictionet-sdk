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
    exact ⟨{ row with resend := conn.Resend.No }, by simp [hb], fun _ => rfl,
      fun h => by rcases hskip with h1 | h2; omega; exact absurd h2 h.2⟩
  · have hlt : start.val < prev_max.val := by
      by_contra hc; exact hskip (Or.inl (by omega))
    have hnz : text ≠ 0#u64 := fun h => hskip (Or.inr h)
    have htpos : 0 < text.val := by
      by_contra hc
      have : text.val = 0 := by omega
      exact hnz (UScalar.eq_of_val_eq this)
    have hb : ¬ ((decide (start >= prev_max) || decide (text = 0#u64)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, uscalar_ge_iff]; exact hskip
    simp only [hb, ↓reduceIte]
    obtain ⟨rxt', hrxt', hrxtv⟩ := ok_of_spec (UScalar.add_spec (x := start) (y := text) (hadd hlt htpos))
    rw [hrxt', bind_ok]
    set isSack : Bool := match row.congestion.repair with | .Sack => true | .Partial => false
    have hrep_m : (match row.congestion.repair with
        | .Partial => ok (congestion.Repair.Partial, false)
        | .Sack => ok (congestion.Repair.Sack, true)) =
        ok (row.congestion.repair, isSack) := by
      dsimp only [isSack]; cases row.congestion.repair <;> rfl
    rw [hrep_m, bind_ok]
    set sr' : U64 := match row.congestion.repair with
      | .Sack => core.num.U64.saturating_add row.send_cold.sack_resent text
      | .Partial => row.send_cold.sack_resent
    have hsr_eq : (if isSack = true
        then ok (core.num.U64.saturating_add row.send_cold.sack_resent text)
        else ok row.send_cold.sack_resent) = ok sr' := by
      dsimp only [isSack, sr']; cases row.congestion.repair <;> rfl
    rw [hsr_eq, bind_ok]
    set isFirst : Bool := match row.resend with | .First => true | _ => false
    have hres_m : (match row.resend with
        | .No => ok (conn.Resend.No, false)
        | .First => ok (conn.Resend.First, true)
        | .Lost => ok (conn.Resend.Lost, false)) =
        ok (row.resend, isFirst) := by
      dsimp only [isFirst]; cases row.resend <;> rfl
    rw [hres_m, bind_ok]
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
          ⟨rxt', room', hrxtv, hroomv, fun h => by rw [hres] at h; cases h, fun _ => ?_⟩⟩
        simp [hc]
      · have hcf : ¬ ((decide (room' < row.congestion.mss) || decide (ep1 >= row.send_cold.ep_seg_budget)) = true) :=
          fun ht => hc (hcond_iff.mp ht)
        simp only [hcf, ↓reduceIte]
        refine ⟨_, rfl, fun h => absurd h hskip, fun _ =>
          ⟨rxt', room', hrxtv, hroomv, fun h => by rw [hres] at h; cases h, fun _ => ?_⟩⟩
        simp [hc, hres]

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
      ((decide (plan.text > 0#u64) || decide ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) &&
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
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, lift] <;>
    rw [hocc_eq] <;>
    cases hocc : (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
      decide (row.send.max = row.send.una)) <;>
    simp

theorem after_fin_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    output.Conn.after_fin_sent bR bM eR eM row =
      ok { row with state := match row.state with
        | .SynReceived | .Established => conn.State.FinWait1
        | .CloseWait => conn.State.LastAck
        | s => s } := by
  unfold output.Conn.after_fin_sent
  cases row.state <;> rfl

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
  by_cases hlt : seqNo.val < prev_max.val
  · have hb : seqNo < prev_max := by simpa [UScalar.lt_equiv] using hlt
    simp [hlt, hb]
  · have hb : ¬ (seqNo < prev_max) := by simpa [UScalar.lt_equiv] using hlt
    simp only [hlt, hb, ↓reduceIte]
    cases hs : row.agreed.stamps with
    | On => simp [hs]
    | Off =>
      simp only [bind_ok, Bool.and_true]
      cases ha : row.karn.active with
      | true => simp [ha, hs]
      | false => simp [ha, hs]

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

theorem sent_cold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (prev_max endSeq now : U64) :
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
        row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at) := by
  unfold output.Conn.sent_cold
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
  have hecn_m : (match row1.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)) =
      ok (row1.agreed.ecn, ecn1On) := by
    dsimp only [ecn1On]; cases row1.agreed.ecn <;> rfl
  rw [hecn_m, bind_ok]
  simp only [lift, bind_ok]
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
  set rec2Fast : Bool := match row2.congestion.recovery with | .Fast => true | _ => false
  have hrec_m : (match row2.congestion.recovery with
      | .None => ok (congestion.Recovery.None, false)
      | .Fast => ok (congestion.Recovery.Fast, true)
      | .Timeout => ok (congestion.Recovery.Timeout, false)) =
      ok (row2.congestion.recovery, rec2Fast) := by
    dsimp only [rec2Fast]; cases row2.congestion.recovery <;> rfl
  rw [hrec_m, bind_ok]
  set sc : conn.SendCold :=
    if (rec2Fast && decide (endSeq > plan.seq)) = true
    then { row2.send_cold with
      ep_seg_sent := core.num.U64.saturating_add row2.send_cold.ep_seg_sent 1#u64,
      ep_round_end := if endSeq > row2.send_cold.ep_round_end then endSeq else row2.send_cold.ep_round_end }
    else row2.send_cold
  have hsc_eq :
      (if (rec2Fast && decide (endSeq > plan.seq)) = true
       then do
         let i2 ← lift (core.num.U64.saturating_add row2.send_cold.ep_seg_sent 1#u64)
         let i3 ← if endSeq > row2.send_cold.ep_round_end then ok endSeq else ok row2.send_cold.ep_round_end
         ok { row2.send_cold with ep_seg_sent := i2, ep_round_end := i3 }
       else ok row2.send_cold) = ok sc := by
    by_cases hc : (rec2Fast && decide (endSeq > plan.seq)) = true
    · simp only [hc, ↓reduceIte, lift, bind_ok, sc]
      by_cases hgt : endSeq > row2.send_cold.ep_round_end <;> simp [hgt]
    · simp [hc, sc]
  rw [hsc_eq, bind_ok]
  have hsc_ts : sc.ts_bytes = row.send_cold.ts_bytes ∧ sc.ts_bytes_at = row.send_cold.ts_bytes_at := by
    have hr2_sc : row2.send_cold = row.send_cold := by rw [hrow2_def]; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [sc]; split <;> simp [hr2_sc]
  have hb2_m : (match row2.congestion.recovery with | .None => ok false | .Fast => ok true | .Timeout => ok false) =
      ok rec2Fast := by
    dsimp only [rec2Fast]; cases row2.congestion.recovery <;> rfl
  rw [hb2_m, bind_ok]
  set ple' : U64 :=
    if (((decide (sc.prev_loss_end != 0#u64) && !rec2Fast) &&
        decide (row2.send.una = sc.prev_loss_start)) && decide (row2.send.max > sc.prev_loss_end)) = true
    then row2.send.max else sc.prev_loss_end
  have hple_eq :
      (if (((decide (sc.prev_loss_end != 0#u64) && !rec2Fast) &&
          decide (row2.send.una = sc.prev_loss_start)) && decide (row2.send.max > sc.prev_loss_end)) = true
       then ok row2.send.max else ok sc.prev_loss_end) = ok ple' := by
    split <;> simp [ple', *]
  rw [hple_eq, bind_ok]
  set st2On : Bool := match row2.agreed.stamps with | .On => true | .Off => false
  have hst2_iff : st2On = true ↔ row2.agreed.stamps = conn.Stamps.On := by
    dsimp only [st2On]; cases row2.agreed.stamps <;> simp
  have hst_m : (match row2.agreed.stamps with | .Off => ok (conn.Stamps.Off, false) | .On => ok (conn.Stamps.On, true)) =
      ok (row2.agreed.stamps, st2On) := by
    dsimp only [st2On]; cases row2.agreed.stamps <;> rfl
  rw [hst_m, bind_ok]
  have hr2_st : row2.agreed.stamps = row.agreed.stamps := by
    rw [hrow2_def]; exact congrArg conn.Agreed.stamps hr1_eqs.2.2.2.2.2.2.2.2.2.1
  have hr2_cong : { row2.congestion with recovery := row2.congestion.recovery } = row2.congestion := rfl
  have hr2_ag : { row2.agreed with stamps := row2.agreed.stamps } = row2.agreed := rfl
  by_cases hts : row.agreed.stamps = conn.Stamps.On ∧ 0 < plan.text.val
  · have hts_b : (st2On && decide (plan.text > 0#u64)) = true := by
      simp [hst2_iff, hr2_st, hts.1, uscalar_gt_iff, hts.2]
    simp only [hts_b, ↓reduceIte, lift, bind_ok, hr2_cong, hr2_ag]
    by_cases hnow : row.send_cold.ts_bytes_at.val < now.val
    · have hnow_b : now > sc.ts_bytes_at := by simpa [uscalar_gt_iff, hsc_ts.2] using hnow
      simp only [hnow_b, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (rw [hrow2_def]; exact hcm2.trans (congrArg (·.val &&& conn.COLD_DEFERRED.val) hr1_eqs.1))
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.timer_hold hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.ece_owed hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.reduced_until hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.enabled hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; rw [hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        | (intro _ _; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩)
        | (rintro (h | h); rw [hts.1] at h; cases h; rw [h] at hts; exact absurd rfl (Nat.ne_of_lt hts.2))
    · have hnow_b : ¬ (now > sc.ts_bytes_at) := by simpa [uscalar_gt_iff, hsc_ts.2] using hnow
      simp only [hnow_b, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (rw [hrow2_def]; exact hcm2.trans (congrArg (·.val &&& conn.COLD_DEFERRED.val) hr1_eqs.1))
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.timer_hold hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.ece_owed hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.reduced_until hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.enabled hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        | (rw [hrow2_def]; dsimp only; rw [hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        | (intro _ _; exact ⟨fun h => absurd h hnow, fun _ => ⟨hsc_ts.2, by rw [hsc_ts.1]⟩⟩)
        | (rintro (h | h); rw [hts.1] at h; cases h; rw [h] at hts; exact absurd rfl (Nat.ne_of_lt hts.2))
  · have hts_b : ¬ ((st2On && decide (plan.text > 0#u64)) = true) := by
      simp only [Bool.and_eq_true, hst2_iff, decide_eq_true_eq, hr2_st, uscalar_gt_iff]; exact hts
    simp only [hts_b, ↓reduceIte, hr2_cong, hr2_ag]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hrow2_def]; exact hcm2.trans (congrArg (·.val &&& conn.COLD_DEFERRED.val) hr1_eqs.1))
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.timer_hold hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.ece_owed hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.reduced_until hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; exact congrArg conn.EcnState.enabled hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rw [hrow2_def]; dsimp only; rw [hr1_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      | (intro h1 h2; exact absurd ⟨h1, h2⟩ hts)
      | (intro _; exact hsc_ts)

/-! ## 4. `congestion.initial_window`, `idle_restart`, `cubic_idle_restart`, `sent_idle_restart` -/

theorem initial_window_spec (mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ iw : U64, congestion.initial_window mss = ok iw ∧
      iw.val = initialWindow mss.val := by
  unfold congestion.initial_window initialWindow initialWindowSegments
  by_cases h1 : 2190 < mss.val
  · have hgt : mss > 2190#u64 := by simpa [uscalar_gt_iff] using h1
    have hle : (2#u64).val * mss.val ≤ U64.max := by simp [U64.max, UScalar.max, U64.numBits]; omega
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hle)
    exact ⟨v, by simp [hgt, hv], by simp [h1, hvv]⟩
  · have hngt : ¬ (mss > 2190#u64) := by simpa [uscalar_gt_iff] using h1
    by_cases h2 : 1095 < mss.val
    · have hgt2 : mss > 1095#u64 := by simpa [uscalar_gt_iff] using h2
      have hle : (3#u64).val * mss.val ≤ U64.max := by simp [U64.max, UScalar.max, U64.numBits]; omega
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) hle)
      exact ⟨v, by simp [hngt, hgt2, hv], by simp [h1, h2, hvv]⟩
    · have hngt2 : ¬ (mss > 1095#u64) := by simpa [uscalar_gt_iff] using h2
      have hle : (4#u64).val * mss.val ≤ U64.max := by simp [U64.max, UScalar.max, U64.numBits]; omega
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

theorem sent_idle_restart_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (idle rto : U64)
    (hmss : row.congestion.mss.val ≤ 65535) :
    ∃ c' cb' (mask : U8),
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
  rw [hcc_eq, bind_ok]
  set ecnOn : Bool := match row.agreed.ecn with | .On => true | .Off => false
  have hecn_iff : ecnOn = true ↔ row.agreed.ecn = conn.Ecn.On := by
    dsimp only [ecnOn]; cases row.agreed.ecn <;> simp
  have hecn_m : (match row.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)) =
      ok (row.agreed.ecn, ecnOn) := by
    dsimp only [ecnOn]; cases row.agreed.ecn <;> rfl
  rw [hecn_m, bind_ok]
  have hag : { row.agreed with ecn := row.agreed.ecn } = row.agreed := rfl
  by_cases hcond : row.agreed.ecn = conn.Ecn.On ∧ c'.cwnd.val < row.congestion.cwnd.val
  · have hb : (ecnOn && decide (c'.cwnd < row.congestion.cwnd)) = true := by
      simp [hecn_iff, hcond.1, UScalar.lt_equiv, hcond.2]
    simp only [hb, ↓reduceIte, hag, hcond, and_self]
    obtain ⟨mask, hmask, hcm⟩ := refresh_cold_mask_spec bR bM eR eM
      { row with congestion := c', ecn := { row.ecn with cwr_owed := true }, cc := { row.cc with cubic := cb' } }
    exact ⟨c', cb', mask, hmask, hcm, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · have hb : ¬ ((ecnOn && decide (c'.cwnd < row.congestion.cwnd)) = true) := by
      simp only [Bool.and_eq_true, hecn_iff, decide_eq_true_eq, UScalar.lt_equiv]; exact hcond
    simp only [hb, ↓reduceIte, hag, hcond]
    exact ⟨c', cb', row.cold_mask, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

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
    (UScalar.ShiftLeft_UScalar_spec (core.convert.num.FromU64U16.from field)
      row.agreed.receive_shift (by simpa [UScalar.size] using hsh_lt))
  rw [hi1, bind_ok]
  have hpow : 2 ^ row.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega) hsh
  have hf_le : field.val ≤ 65535 := by have := field.hBounds; simp [U16.max] at this; omega
  have hi1_exact : i1.val = field.val * 2 ^ row.agreed.receive_shift.val := by
    have hlt264 : field.val * 2 ^ row.agreed.receive_shift.val < 2 ^ 64 := by
      have : field.val * 2 ^ row.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf_le hpow
      omega
    rw [hi1v, hfrom, Nat.shiftLeft_eq]
    simpa [UScalar.size] using Nat.mod_eq_of_lt hlt264
  have hadd_ok : row.recv.next.val + i1.val ≤ U64.max := by
    rw [hi1_exact]
    have : field.val * 2 ^ row.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf_le hpow
    simp [seq.LIMIT, U64.max] at hnext ⊢; omega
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
#print axioms sent_cold_spec
#print axioms initial_window_spec
#print axioms idle_restart_spec
#print axioms cubic_idle_restart_spec
#print axioms sent_idle_restart_spec
#print axioms offered_spec

end TcpLayerTopTimersEmitSent
