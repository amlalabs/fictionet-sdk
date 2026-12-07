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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Effect.Conn.Constants

/-! # TcpLayerTopTimersBurstSent: SentCursor, the cold end of sent and the state sent finishes in -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- The timer resend end `Conn::sent_cold` leaves (`layers/tcp/src/output.rs`, `sent_cold`). -/
private theorem sent_cold_end {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (tx : row.incarnation.cold_mask &&& conn.COLD_TX ≠ 0#u8)
    (h : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok row') :
    row'.send_cold.timer_resent_end.val =
      TcpLayerTopTimersEmitSent.timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una row.incarnation.send.iss plan.seq prevMax endSeq
        row.incarnation.send.window (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
  exact TcpLayerTopTimersEmitSent.sent_cold_timer_end iR iM eR eM row row' plan prevMax endSeq now tx h

/-- The sender state `output.Conn.sent` leaves (`layers/tcp/src/output.rs`, `Conn::sent`).
`endSeq` is the end of the sequence space the planned segment `pl` uses. SND.UNA and the
window stay; SND.NXT moves to `endSeq` only when the segment uses sequence space; SND.MAX
covers `endSeq`; the recovery phase stays; no resend is owed again; and the timer resend
end is the one `Conn::sent_cold` computes when the row's `COLD_TX` bit calls it. -/
structure SentCursor {B E : Type} (c : conn.Conn B E) (pl : output.Plan) (c1 : conn.Conn B E)
    (endSeq : U64) : Prop where
  end_val : endSeq.val = pl.seq.val + pl.text.val +
    (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
    (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0)
  end_ne : endSeq ≠ pl.seq ↔ (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
  una : c1.incarnation.send.una = c.incarnation.send.una
  next_val : c1.incarnation.send.next.val =
    if endSeq = pl.seq then c.incarnation.send.next.val else max endSeq.val c.incarnation.send.next.val
  max_val : c1.incarnation.send.max.val = max endSeq.val c.incarnation.send.max.val
  window : c1.incarnation.send.window = c.incarnation.send.window
  recovery : c1.incarnation.congestion.recovery = c.incarnation.congestion.recovery
  resend_no : c.incarnation.resend = .No → c1.incarnation.resend = .No
  resent_end : c1.incarnation.send_cold.timer_resent_end.val =
    if (0 < pl.text.val ∧ textColdTail c.incarnation.cold_mask) ∨
        (¬ 0 < pl.text.val ∧ (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) then
      TcpLayerTopTimersEmitSent.timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una c.incarnation.send.iss pl.seq c.incarnation.send.max endSeq
        c.incarnation.send.window (pl.flags &&& arrive.SYN)
        (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false)
    else c.incarnation.send_cold.timer_resent_end.val
  /-- A resend still pending after the send was pending before: kept by an empty ACK, or a
  `Lost` resend kept only with room in the round for one more segment (`Conn::resent`). -/
  resend_kept : c1.incarnation.resend ≠ .No → c1.incarnation.resend = c.incarnation.resend ∧
    ((pl.flags = arrive.ACK ∧ pl.text = 0#u64) ∨ (c.incarnation.resend = .Lost ∧
      c.incarnation.send_cold.ep_seg_sent.val + 1 < c.incarnation.send_cold.ep_seg_budget.val ∧
      pl.seq.val < c.incarnation.send.max.val ∧ pl.text ≠ 0#u64))

theorem SentCursor.before_clock {B E : Type} {old after : conn.Conn B E}
    {clock endSeq : U64} {plan : output.Plan}
    (cursor : SentCursor (rowAtClock clock old) plan after endSeq) :
    SentCursor old plan after endSeq :=
  ⟨cursor.end_val, cursor.end_ne, cursor.una, cursor.next_val, cursor.max_val,
    cursor.window, cursor.recovery, cursor.resend_no, cursor.resent_end,
    cursor.resend_kept⟩

/-- The SYN/FIN-only call of `Conn::sent_cold` in `output.Conn.sent` (no text, `COLD_TX` set). -/
theorem sent_syn_fin_cold {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (cp k : conn.Conn B E) (plan : output.Plan) (sf : U8) (prevMax end1 now : U64)
    (h : (if sf != 0#u8 then
            if plan.text = 0#u64 then
              if (cp.cold_mask &&& conn.COLD_TX) != 0#u8 then
                output.Conn.sent_cold iR iM eR eM cp plan prevMax end1 now
              else ok cp
            else ok cp
          else ok cp) = ok k) :
    k.congestion.recovery = cp.congestion.recovery ∧ k.send = cp.send ∧ k.resend = cp.resend ∧
    k.send_cold.timer_resent_end.val =
      (if sf ≠ 0#u8 ∧ plan.text = 0#u64 ∧ (cp.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 then
        TcpLayerTopTimersEmitSent.timerResentEndAfter cp.send_cold cp.send.una cp.send.iss plan.seq prevMax end1
          cp.send.window (plan.flags &&& arrive.SYN)
          (match cp.congestion.recovery with | .Timeout => true | _ => false)
      else cp.send_cold.timer_resent_end.val) ∧
    k.send_cold.iw_sent = cp.send_cold.iw_sent := by
  split at h
  · rename_i hsf
    split at h
    · rename_i ht0
      split at h
      · rename_i htx
        have hf := (sent_cold_fields iR iM eR eM cp k plan prevMax end1 now h).1
        refine ⟨by rw [hf], by rw [hf], by rw [hf], ?_, ?_⟩
        · rw [sent_cold_end iR iM eR eM cp k plan prevMax end1 now (bne_iff_ne.mp htx) h,
          ite_eq_left ⟨bne_iff_ne.mp hsf, ht0, (cold_tx_ne_iff _).mp htx⟩]
        · have count := sent_cold_count iR iM eR eM cp k plan prevMax end1 now h
          have same : (TcpLayerTopTimersEmitSent.scIW cp plan prevMax end1).iw_sent =
              cp.send_cold.iw_sent := by
            unfold TcpLayerTopTimersEmitSent.scIW
            have notText : ¬ (0#u64 : U64) > 0#u64 := by decide
            simp only [ht0, notText, decide_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
          rw [same] at count
          simpa only [ite_self] using count
      · rename_i htx
        obtain rfl := ok_inj h
        exact ⟨rfl, rfl, rfl, (ite_eq_right (fun hc => htx ((cold_tx_ne_iff _).mpr hc.2.2))).symm, rfl⟩
    · rename_i ht0
      obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, (ite_eq_right (fun hc => ht0 hc.2.1)).symm, rfl⟩
  · rename_i hsf
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl, rfl, (ite_eq_right (fun hc => hsf (bne_iff_ne.mpr hc.1))).symm, rfl⟩

/-- `Conn::arm_idle`, when `output.Conn.sent` calls it, keeps the sender. -/
theorem sent_arm_idle_keep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (idle : Bool) (pre self6 : conn.Conn B E)
    (h : (if idle = true then alive.Conn.arm_idle iR iM eR eM pre else ok pre) = ok self6) :
    self6.incarnation.congestion = pre.incarnation.congestion ∧ self6.incarnation.send = pre.incarnation.send ∧ self6.incarnation.resend = pre.incarnation.resend ∧
    self6.incarnation.send_cold = pre.incarnation.send_cold := by
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    have ha := arm_idle_spec iR iM eR eM pre self6 h
    exact ⟨arm_idle_congestion iR iM eR eM pre self6 h, ha.send, ha.resend,
      ha.send_cold⟩

/-- The sequence-space arithmetic of `output.Conn.sent`, once: the cursor from the facts of
each step (`resent`, the `next`/`max` update, the text block, the SYN/FIN `sent_cold`,
`arm_idle`, and the tail). -/
theorem sent_cursor_assemble {B E : Type}
    (c self1 self5 cp k pre self6 s7 c1 : conn.Conn B E) (pl : output.Plan) (end1 next1 max1 : U64)
    (hend1_v : end1.val = pl.seq.val + pl.text.val +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (hend1_ne : end1 ≠ pl.seq ↔
      (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8))
    (hnext1_v : next1.val =
      if end1 = pl.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val)
    (hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (hs1_no : c.incarnation.resend = .No → self1.incarnation.resend = .No)
    (rec5 : self5.incarnation.congestion.recovery = c.incarnation.congestion.recovery)
    (end5 : self5.incarnation.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val)
    (cm5 : self5.incarnation.cold_mask = c.incarnation.cold_mask)
    (s5_una : self5.incarnation.send.una = c.incarnation.send.una)
    (s5_iss : self5.incarnation.send.iss = c.incarnation.send.iss) (s5_nxt : self5.incarnation.send.next = next1)
    (s5_max : self5.incarnation.send.max = max1) (s5_win : self5.incarnation.send.window = c.incarnation.send.window)
    (s5_res : self5.incarnation.resend = self1.incarnation.resend)
    (hs1_resend : SendResendFrame c self1 pl)
    (tp : cp.congestion.recovery = self5.incarnation.congestion.recovery ∧ cp.send = self5.incarnation.send ∧
      cp.resend = self5.incarnation.resend ∧ (pl.text = 0#u64 → cp.cold_mask = self5.incarnation.cold_mask) ∧
      cp.send_cold.timer_resent_end.val =
        (if 0 < pl.text.val ∧ textColdTail self5.incarnation.cold_mask then
          TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una self5.incarnation.send.iss pl.seq
            c.incarnation.send.max end1 self5.incarnation.send.window (pl.flags &&& arrive.SYN)
            (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
        else self5.incarnation.send_cold.timer_resent_end.val))
    (hk : k.congestion.recovery = cp.congestion.recovery ∧ k.send = cp.send ∧
      k.resend = cp.resend ∧
      k.send_cold.timer_resent_end.val =
        (if (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 ∧ pl.text = 0#u64 ∧
            (cp.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 then
          TcpLayerTopTimersEmitSent.timerResentEndAfter cp.send_cold cp.send.una cp.send.iss pl.seq
            c.incarnation.send.max end1 cp.send.window (pl.flags &&& arrive.SYN)
            (match cp.congestion.recovery with | .Timeout => true | _ => false)
        else cp.send_cold.timer_resent_end.val))
    (hpre : pre.incarnation.congestion = k.congestion ∧ pre.incarnation.send = k.send ∧ pre.incarnation.resend = k.resend ∧
      pre.incarnation.send_cold = k.send_cold)
    (h6 : self6.incarnation.congestion = pre.incarnation.congestion ∧ self6.incarnation.send = pre.incarnation.send ∧ self6.incarnation.resend = pre.incarnation.resend ∧
      self6.incarnation.send_cold = pre.incarnation.send_cold)
    (hc1 : c1 = { s7 with owes := c1.owes })
    (hs7 : s7 = { self6 with incarnation.timers := s7.timers }) :
    SentCursor c pl c1 end1 := by
  obtain ⟨tp_rec, tp_snd, tp_res, tp_cm0, tp_end⟩ := tp
  obtain ⟨k_rec, k_snd, k_res, k_end⟩ := hk
  have c1_cong : c1.incarnation.congestion = pre.incarnation.congestion := by rw [hc1, hs7]; exact h6.1
  have c1_send : c1.incarnation.send = self5.incarnation.send := by
    rw [hc1, hs7]; exact h6.2.1.trans (hpre.2.1.trans (k_snd.trans tp_snd))
  have c1_res : c1.incarnation.resend = pre.incarnation.resend := by rw [hc1, hs7]; exact h6.2.2.1
  have c1_sc : c1.incarnation.send_cold = pre.incarnation.send_cold := by rw [hc1, hs7]; exact h6.2.2.2
  have Fc : ∀ x : conn.Conn B E,
      x.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val →
      x.send.una = c.incarnation.send.una → x.send.iss = c.incarnation.send.iss →
      x.send.window = c.incarnation.send.window →
      x.congestion.recovery = c.incarnation.congestion.recovery →
      TcpLayerTopTimersEmitSent.timerResentEndAfter x.send_cold x.send.una x.send.iss pl.seq
          c.incarnation.send.max end1 x.send.window (pl.flags &&& arrive.SYN)
          (match x.congestion.recovery with | .Timeout => true | _ => false) =
        TcpLayerTopTimersEmitSent.timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una c.incarnation.send.iss pl.seq
          c.incarnation.send.max end1 c.incarnation.send.window (pl.flags &&& arrive.SYN)
          (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
    intro x e1 e2 e5 e3 e4
    rw [TcpLayerTopTimersEmitSent.timerResentEndAfter_congr e1, e2, e5, e3, e4]
  refine ⟨hend1_v, hend1_ne, by rw [c1_send, s5_una], by rw [c1_send, s5_nxt]; exact hnext1_v,
    by rw [c1_send, s5_max]; exact hmax1_v, by rw [c1_send, s5_win],
    by rw [c1_cong, hpre.1]; exact k_rec.trans (tp_rec.trans rec5),
    fun hno => by rw [c1_res, hpre.2.2.1, k_res, tp_res, s5_res]; exact hs1_no hno, ?_, ?_⟩
  rotate_left
  · have hres : c1.incarnation.resend = self1.incarnation.resend := by
      rw [c1_res, hpre.2.2.1, k_res, tp_res, s5_res]
    intro hne
    rw [hres] at hne ⊢
    rcases hs1_resend with ⟨kept, -, -, ack, t0⟩ | ⟨hno, hfirst, hlost, -⟩
    · exact ⟨kept, Or.inl ⟨ack, t0⟩⟩
    · cases hc : c.incarnation.resend with
      | No => exact absurd (hno hc) hne
      | First => exact absurd (hfirst hc) hne
      | Lost =>
        rcases hlost hc with h0 | ⟨hl, ht, -, hb, hlt⟩
        · exact absurd h0 hne
        · exact ⟨hl, Or.inr ⟨rfl, hb, hlt, ht⟩⟩
  rw [c1_sc, hpre.2.2.2, k_end]
  by_cases ht : 0 < pl.text.val
  · have ht0 : pl.text ≠ 0#u64 := fun h0 => by simp [h0] at ht
    rw [ite_eq_right (fun hc => ht0 hc.2.1), tp_end, cm5]
    simp only [ht, true_and, not_true_eq_false, false_and, or_false]
    by_cases hx : textColdTail c.incarnation.cold_mask
    · rw [ite_eq_left hx]
      exact (Fc self5 end5 s5_una s5_iss s5_win rec5).trans (ite_eq_left hx).symm
    · rw [ite_eq_right hx]
      exact end5.trans (ite_eq_right hx).symm
  · simp only [ht, false_and, not_false_eq_true, true_and, false_or]
    have ht0 : pl.text = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have zero : (0#u64 : U64).val = 0 := rfl
      omega
    have tend : cp.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val := by
      rw [tp_end, ite_eq_right (fun hc => ht hc.1)]
      exact end5
    have tcm : cp.cold_mask = c.incarnation.cold_mask := (tp_cm0 ht0).trans cm5
    have tuna : cp.send.una = c.incarnation.send.una := by rw [tp_snd, s5_una]
    have tiss : cp.send.iss = c.incarnation.send.iss := by rw [tp_snd, s5_iss]
    have twin : cp.send.window = c.incarnation.send.window := by rw [tp_snd, s5_win]
    have trec : cp.congestion.recovery = c.incarnation.congestion.recovery := tp_rec.trans rec5
    by_cases hsf : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · by_cases hx : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
      · rw [ite_eq_left ⟨hsf, ht0, by rw [tcm]; exact hx⟩, ite_eq_left hx]
        exact Fc cp tend tuna tiss twin trec
      · rw [ite_eq_right (fun hc => hx (by rw [← tcm]; exact hc.2.2)), ite_eq_right hx]
        exact tend
    · have hes : end1 = pl.seq := by
        by_contra hne
        rcases hend1_ne.1 hne with h' | h'
        · exact ht h'
        · exact hsf h'
      rw [ite_eq_right (fun hc => hsf hc.1)]
      split
      · rw [hes, TcpLayerTopTimersEmitSent.timerResentEndAfter_empty]
        exact tend
      · exact tend

theorem sent_established_finish {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c afterFlags afterCursor pre self6 self7 after : conn.Conn B E} {idle : Bool}
    (flags : afterFlags.state = .Established →
      c.incarnation.state = .Established ∧ afterFlags.send.fin = c.incarnation.send.fin)
    (cursorState : afterCursor.state = afterFlags.state)
    (cursorFin : afterCursor.send.fin = afterFlags.send.fin)
    (preState : pre.incarnation.state = afterCursor.state) (preSend : pre.incarnation.send = afterCursor.send)
    (arm : (if idle = true then alive.Conn.arm_idle iR iM eR eM pre else ok pre) = ok self6)
    (armSend : self6.incarnation.send = pre.incarnation.send)
    (settled : self7 = { self6 with incarnation.timers := self7.incarnation.timers })
    (tailShape : after = { self7 with owes := after.owes })
    (established : after.incarnation.state = .Established) :
    c.incarnation.state = .Established ∧ after.incarnation.send.fin = c.incarnation.send.fin := by
  have armState : self6.incarnation.state = pre.incarnation.state := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte] at arm
      rw [← ok_inj arm]
    · simp only [↓reduceIte] at arm
      exact (arm_idle_spec iR iM eR eM pre self6 arm).state
  have beforeState : after.incarnation.state = afterFlags.state := by
    rw [tailShape, settled]
    exact armState.trans (preState.trans cursorState)
  obtain ⟨oldState, fin⟩ := flags (beforeState.symm.trans established)
  refine ⟨oldState, ?_⟩
  rw [tailShape, settled]
  change self6.incarnation.send.fin = c.incarnation.send.fin
  rw [armSend, preSend, cursorFin, fin]

/-- The state the send's tail leaves is the state its flags step set: arming the idle
timer, settling the timers and the final `owes` keep it. -/
theorem sent_finish_state {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {afterFlags afterCursor pre self6 self7 after : conn.Conn B E} {idle : Bool}
    (cursorState : afterCursor.state = afterFlags.state)
    (preState : pre.incarnation.state = afterCursor.state)
    (arm : (if idle = true then alive.Conn.arm_idle iR iM eR eM pre else ok pre) = ok self6)
    (settled : self7 = { self6 with incarnation.timers := self7.incarnation.timers })
    (tailShape : after = { self7 with owes := after.owes }) :
    after.incarnation.state = afterFlags.state := by
  have armState : self6.incarnation.state = pre.incarnation.state := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte] at arm
      rw [← ok_inj arm]
    · simp only [↓reduceIte] at arm
      exact (arm_idle_spec iR iM eR eM pre self6 arm).state
  rw [tailShape, settled]
  exact armState.trans (preState.trans cursorState)

theorem iw_count_cold_guard (mask : U8) (before after : U64) (text : U64) :
    (if text > 0#u64 then
      if (mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED)) != 0#u8 then
        if (mask &&& conn.COLD_IW) != 0#u8 then after else before
      else before
     else before) =
    (if text > 0#u64 then
      if (mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
        if (mask &&& conn.COLD_IW) != 0#u8 then after else before
      else before
     else before) := by
  by_cases hw : (mask &&& conn.COLD_IW) != 0#u8
  · have includes (bits : U8) (h : bits.val &&& conn.COLD_IW.val = conn.COLD_IW.val) :
        (mask &&& bits) != 0#u8 := by
      apply bne_iff_ne.mpr
      intro zero
      apply bne_iff_ne.mp hw
      apply UScalar.eq_of_val_eq
      have hz : mask.val &&& bits.val = 0 := congrArg UScalar.val zero
      rw [show (mask &&& conn.COLD_IW).val = mask.val &&& conn.COLD_IW.val from UScalar.val_and _ _,
        ← h, ← Nat.and_assoc, hz, Nat.zero_and]
      rfl
    have old := includes (conn.COLD_TX ||| conn.COLD_IW) (by
      simp only [UScalar.val_or]
      rewrite [conn.COLD_TX_eq, conn.COLD_IW_eq]
      decide)
    have new := includes (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) (by
      simp only [UScalar.val_or]
      rewrite [conn.COLD_TX_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
      decide)
    simp only [old, new, hw, ite_true]
  · simp only [hw, Bool.false_eq_true, ite_false, ite_self]

def sentTupChanged {B E : Type} : SentTup B E → Bool
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, changedTimer) => changedTimer

/-- The native send continuation after its text and retransmit step. -/
def sentAfterTuple {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (synFin : U8) (prevMax endSeq now : U64)
    (idle timerChanged : Bool) : Result (conn.Conn B E) := do
  let cold ←
    if synFin != 0#u8 then
      if plan.text = 0#u64 then
        if (row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
          output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now
        else ok row
      else ok row
    else ok row
  let unsent ← conn.Conn.unsent iR iM eR eM cold
  let (persist, timerChanged) ←
    if (unsent = 0#u64) || (cold.incarnation.send.max != cold.incarnation.send.una) then
      if cold.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
      else ok (cold.incarnation.timers.persist, timerChanged)
    else if cold.incarnation.timers.persist = seq.FAR then do
      let delay ← output.Conn.persist_ms iR iM eR eM cold
      ok (core.num.U64.saturating_add now delay, true)
    else ok (cold.incarnation.timers.persist, timerChanged)
  let pre := { cold with incarnation.timers.persist := persist }
  let armed ← if idle then alive.Conn.arm_idle iR iM eR eM pre else ok pre
  let settled ←
    if timerChanged then do
      let timers ← conn.Timers.settle armed.incarnation.timers
      ok { armed with incarnation.timers := timers }
    else ok armed
  let (afterText, more_text) ←
    if unsent > 0#u64
    then
      do
      let (n, b8) ←
        match settled.settings.nagle with
        | conn.Nagle.On => ok (conn.Nagle.On, false)
        | conn.Nagle.Off => ok (conn.Nagle.Off, true)
      let b9 ← seq.reached settled.incarnation.timers.persist settled.now
      ok ({ settled with settings := { settled.settings with nagle := n } },
        (((unsent >= settled.incarnation.agreed.send_mss) || b8) ||
        (settled.incarnation.send.next = settled.incarnation.send.una)) || b9)
    else ok (settled, false)
  let (f1, b8) ←
    match afterText.incarnation.send.fin with
    | conn.Fin.None => ok (conn.Fin.None, true)
    | conn.Fin.Queued => ok (conn.Fin.Queued, false)
    | conn.Fin.Sent _ => ok (afterText.incarnation.send.fin, false)
  let (r9, b9) ←
    match afterText.incarnation.resend with
    | conn.Resend.No => ok (conn.Resend.No, true)
    | conn.Resend.First => ok (conn.Resend.First, false)
    | conn.Resend.Lost => ok (conn.Resend.Lost, false)
  let (ka1, b10) ←
    match afterText.incarnation.keep_alive_owed with
    | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
    | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
  let (r10, b11) ←
    match afterText.reset with
    | conn.Reset.None => ok (conn.Reset.None, true)
    | conn.Reset.Owed _ _ _ _ _ _ _ => ok (afterText.reset, false)
  if ((((((¬ afterText.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
    (¬ b10)) && b11) && (afterText.incarnation.send.next !=
    afterText.incarnation.send.iss)
  then
    ok
      {
        afterText
          with
          incarnation :=
            {
              afterText.incarnation
                with
                resend := r9,
                keep_alive_owed := ka1,
                send := { afterText.incarnation.send with fin := f1 }
            },
          owes := false,
          reset := r10
      }
  else
    ok
      {
        afterText
          with
          incarnation :=
            {
              afterText.incarnation
                with
                resend := r9,
                keep_alive_owed := ka1,
                send := { afterText.incarnation.send with fin := f1 }
            },
          reset := r10
      }

end TcpLayerTopTimersBurstSent
