import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (PlanFacts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section PlanNoRst

theorem plan_ecn_hold_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  have ackFacts : ∀ q : output.Plan, q.flags = arrive.ACK →
      q.flags.val.testBit 2 = false ∧ q.flags.val.testBit 1 = false ∧
      (q.flags.val.testBit 0 = true → q.seq = c.incarnation.send.next) ∧
      (q.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        q.seq.val + q.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      q.flags.val.testBit 4 = true := by
    intro q hq
    rw [hq]
    exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
      (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
  have go : ∀ out, TcpEffect.PlanEcnHoldRun bR bM eR eM c u out → out = .Segment pl →
      pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
      (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
      (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      pl.flags.val.testBit 4 = true := by
    have tail : ∀ {out}, TcpEffect.PlanEcnHoldTail bR bM eR eM c u out → out = .Segment pl →
        pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
        (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
        (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
          pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
        pl.flags.val.testBit 4 = true := by
      intro out htail heq
      match htail with
      | .bare_fin (fin_ok := hfg) (send_fin := hsb) .. =>
        obtain rfl := output.Planned.Segment.inj heq
        exact ⟨or_bit2_false ack_bit2_false fin_bit2_false, or_bit_false ack_bit1_false fin_bit1_false,
          (fun _ => rfl), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c 0#u64 u at0
            (((Bool.and_eq_true _ _).mp hsb).2 ▸ hfg) hs)),
          or_bit_true_left ack_bit4_true⟩
      | .ask (ask_ok := hk) .. =>
        obtain rfl := output.Planned.Segment.inj heq
        exact ackFacts _ (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.2
      | .ack (ack_ok := ho) .. =>
        obtain rfl := output.Planned.Segment.inj heq
        obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
        exact ackFacts _ rfl
      | .no_ack .. => exact absurd heq TcpEffect.held_or_nothing_ne_segment
    intro out run heq
    match run with
    | .data (fin_ok := hfg) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      dsimp only
      split
      · rename_i hsb
        exact ⟨or_bit2_false (or_bit2_false ack_bit2_false psh_bit2_false) fin_bit2_false,
          or_bit_false (or_bit_false ack_bit1_false psh_bit1_false) fin_bit1_false, (fun _ => rfl),
          (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c _ u at0
            (((Bool.and_eq_true _ _).mp hsb).2 ▸ hfg) hs)),
          or_bit_true_left (or_bit_true_left ack_bit4_true)⟩
      · exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    | .zero_text (tail_run := ht) .. => exact tail ht heq
    | .no_room (tail_run := ht) .. => exact tail ht heq
  exact go _ ((TcpEffect.plan_ecn_hold_effect bR bM eR eM c u (.Segment pl)).mp h) rfl

theorem plan_syn_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (p : output.Plan)
    (hfl2 : fl.val.testBit 2 = false) (hfl0 : fl.val.testBit 0 = false)
    (hfl1 : fl.val.testBit 1 = true)
    (h : output.Conn.plan_syn bR bM eR eM c fl = ok (some p)) :
    p.flags.val.testBit 2 = false ∧
    (p.flags.val.testBit 1 = true → p.seq = c.incarnation.send.iss ∧ p.text = 0#u64 ∧ p.flags.val.testBit 0 = false) ∧
    p.text = 0#u64 ∧ p.flags.val.testBit 0 = false ∧
    (p.flags.val.testBit 1 = true → p.flags = fl) ∧
    (p.flags.val.testBit 1 = false → p.flags.val.testBit 4 = true) ∧
    (c.incarnation.state = .SynSent → p.flags.val.testBit 1 = true) ∧
    (c.incarnation.state = .SynSent → c.incarnation.send.next = c.incarnation.send.iss) := by
  cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp h with
  | syn hni =>
    exact ⟨hfl2, fun _ => ⟨rfl, rfl, hfl0⟩, rfl, hfl0, fun _ => rfl,
      (fun h1 => by rw [hfl1] at h1; cases h1), fun _ => hfl1, fun _ => hni⟩
  | ack _ h =>
    have hf := plan_ack_flag_facts bR bM eR eM c p h
    obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
    exact ⟨hf.no_rst, hf.syn_at_iss, rfl, ack_bit0_false,
      (fun hs => by rw [ack_bit1_false] at hs; cases hs), (fun _ => ack_bit4_true),
      (fun hss => (hf.synSent_only hss).2.2), hf.synSent_next_iss⟩

private theorem room_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : RoomOk c pl := by
  have tail : ∀ {out}, TcpEffect.PlanEcnHoldTail bR bM eR eM c u out → out = .Segment pl →
      RoomOk c pl := by
    intro out htail heq
    match htail with
    | .bare_fin .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact roomOk_zero rfl
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact roomOk_zero (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.1
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
    | .no_ack .. => exact absurd heq TcpEffect.held_or_nothing_ne_segment
  have go : ∀ out, TcpEffect.PlanEcnHoldRun bR bM eR eM c u out → out = .Segment pl →
      RoomOk c pl := by
    intro out run heq
    match run with
    | .data (tsRoom := tsRoom) (ts_ok := hroom) (min2_ok := htext) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact room_of_min bR bM eR eM c _ _ tsRoom hroom htext
    | .zero_text (tail_run := ht) .. => exact tail ht heq
    | .no_room (tail_run := ht) .. => exact tail ht heq
  exact go _ ((TcpEffect.plan_ecn_hold_effect bR bM eR eM c u (.Segment pl)).mp h) rfl

theorem room_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : RoomOk c pl := by
  have tail_room : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      output.Conn.ts_byte_room bR bM eR eM c = ok tsRoom →
      TcpEffect.PlanNewTxTail bR bM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → RoomOk c pl := by
    intro mss tsRoom epHolds out hroom htail heq
    match htail with
    | .persist_text (min_ok := hfits) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact room_of_min bR bM eR eM c _ _ tsRoom hroom hfits
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact roomOk_zero (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.1
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
    | .no_ack .. =>
      exact absurd heq TcpEffect.held_or_nothing_ne_segment
  have text_le : ∀ {mss tsRoom text : U64},
      TcpEffect.PlanNewTxText bR bM eR eM c u counted mss tsRoom text →
      text.val ≤ tsRoom.val := by
    intro mss tsRoom text htr
    match htr with
    | .no_room .. => exact Nat.zero_le _
    | .direct _ _ hraw _ =>
      rw [TcpEffect.min64_val hraw]
      exact Nat.min_le_right _ _
    | .sack_cwnd_full .. => exact Nat.zero_le _
    | .sack_capped (raw := raw) _ _ hraw _ _ _ _ _ _ hcap =>
      have hraw_le : raw.val ≤ tsRoom.val := by
        rw [TcpEffect.min64_val hraw]
        exact Nat.min_le_right _ _
      rw [TcpEffect.min64_val hcap]
      exact le_trans (Nat.min_le_left _ _) hraw_le
  have go : ∀ out, TcpEffect.PlanNewTxRun bR bM eR eM c u counted out →
      out = .Segment pl → RoomOk c pl := by
    intro out run heq
    match run with
    | .ecn_hold _ hecn =>
      rw [heq] at hecn
      exact room_ecn_hold bR bM eR eM c u pl hecn
    | .send _ _ hroom _ _ _ htext _ _ =>
      obtain rfl := output.Planned.Segment.inj heq
      exact roomOk_of_room bR bM eR eM c _ _ hroom (fun _ => text_le htext)
    | .zero_text _ _ hroom _ _ _ _ _ _ htail =>
      exact tail_room hroom htail heq
    | .held_by_ep _ _ hroom _ _ _ htail =>
      exact tail_room hroom htail heq
  exact go _ ((TcpEffect.plan_new_tx_effect bR bM eR eM c u counted (.Segment pl)).mp h) rfl

private theorem held_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail : ∀ {out}, TcpEffect.PlanEcnHoldTail bR bM eR eM c u out → out = .Segment pl →
      pl.seq.val < c.incarnation.send.max.val := by
    intro out htail heq
    match htail with
    | .bare_fin (fg := b) (fin_ok := hfg) (send_fin := hsb) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      obtain ⟨hs, rfl⟩ := (Bool.and_eq_true _ _).mp hsb
      show c.incarnation.send.next.val < c.incarnation.send.max.val
      cases hc : c.incarnation.send.fin with
      | None => rw [hc] at hs; cases hs
      | Queued => rw [hc] at hs; cases hs
      | Sent at0 =>
        have hle := fin_goes_sent_le bR bM eR eM c 0#u64 u at0 hfg hc
        have hlt := finLt at0 hc
        omega
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      obtain ⟨-, -, htext, hfl⟩ := TcpEffect.plan_ask_some bR bM eR eM hk
      exact (quiet_not_occ htext (by rw [hfl]; exact ack_no_syn_fin) occ).elim
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
    | .no_ack .. => exact absurd heq TcpEffect.held_or_nothing_ne_segment
  have go : ∀ out, TcpEffect.PlanEcnHoldRun bR bM eR eM c u out → out = .Segment pl →
      pl.seq.val < c.incarnation.send.max.val := by
    intro out run heq
    match run with
    | .data (retransmitRoom := room) (room_ok := hroom) (can_send := hcond) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      obtain ⟨room', hroom', hroomv⟩ :=
        ok_of_spec (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
      rw [hroom] at hroom'; obtain rfl := ok_inj hroom'
      have hpos : 0 < room.val := by
        unfold TcpEffect.ecnHoldCanSend at hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.1.1
      show c.incarnation.send.next.val < c.incarnation.send.max.val
      omega
    | .zero_text (tail_run := ht) .. => exact tail ht heq
    | .no_room (tail_run := ht) .. => exact tail ht heq
  exact go _ ((TcpEffect.plan_ecn_hold_effect bR bM eR eM c u (.Segment pl)).mp h) rfl

private theorem held_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have go : ∀ out, TcpEffect.PlanNewTxRun bR bM eR eM c u counted out →
      out = .Segment pl → pl.seq.val < c.incarnation.send.max.val := by
    intro out run heq
    match run with
    | .ecn_hold _ hecn =>
      rw [heq] at hecn
      exact held_ecn_hold bR bM eR eM c u pl finLt occ hecn
    | .send (no_hold := hnh) ..
    | .zero_text (no_hold := hnh) ..
    | .held_by_ep (no_hold := hnh) .. =>
      rw [hold] at hnh
      cases hnh
  exact go _ ((TcpEffect.plan_new_tx_effect bR bM eR eM c u counted (.Segment pl)).mp h) rfl

private theorem held_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl))
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  cases (TcpEffect.plan_new_cold_effect bR bM eR eM c u (.Segment pl)).mp h with
  | awaits_ack _ ack => exact (plan_ack_not_occ bR bM eR eM c pl ack occ).elim
  | limited_transmit _ hlt =>
    obtain ⟨bounds, _, _⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds bR bM eR eM c u pl hlt
    have free : c.incarnation.ecn.timer_hold = false := bounds.2.2.1
    rw [hold] at free; cases free
  | initial _ _ hiw hinit =>
    cases (TcpEffect.plan_new_initial_effect bR bM eR eM c u (.Segment pl)).mp hinit with
    | cold_tx _ htx => exact held_new_tx bR bM eR eM c u true pl hold finLt occ htx
    | hot_pos hclear _ _ _ => exact (tail.right ⟨hiw, hclear⟩).elim
    | hot_zero hclear _ _ => exact (tail.right ⟨hiw, hclear⟩).elim
  | tx _ _ _ htx => exact held_new_tx bR bM eR eM c u false pl hold finLt occ htx

theorem held_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_no_resend bR bM eR eM c = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  match (TcpEffect.plan_no_resend_effect bR bM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) _ _ _ ho hseg =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases ok_inj hseg
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      exact (plan_ack_not_occ bR bM eR eM c p ho occ).elim
  | .cold _ _ _ hcold => exact held_new_cold bR bM eR eM c _ pl hcold hold cold finLt occ
  | .warm_zero _ _ hnc _ => exact absurd hnc (bne_iff_ne.mp tail.left)
  | .warm_pos _ _ hnc _ _ => exact absurd hnc (bne_iff_ne.mp tail.left)

private theorem last_unsent {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c : conn.Conn B E} {u : U64} (h : conn.Conn.unsent bR bM eR eM c = ok u)
    {text : U64} (last : textStart c + c.send_buffer.len.val ≤
      c.incarnation.send.next.val + text.val) : u.val ≤ text.val := by
  rw [TcpLayerSegmentOut.unsent_val bR bM eR eM c u h]
  simp only [textStart, conn.Conn.send, TcpLayerSegmentOut.unsentLength] at last ⊢
  omega

private theorem psh_new_text {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (unsent : conn.Conn.unsent bR bM eR eM c = ok u)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) : PshOk c pl := by
  have go : ∀ out, TcpEffect.PlanNewTextRun bR bM eR eM c u text out →
      out = .Segment pl → PshOk c pl := by
    intro out run heq
    match run with
    | .segment (fg := fg) _ _ =>
      obtain rfl := output.Planned.Segment.inj heq
      intro hp last
      exact (psh_new_text_flags u text fg).mpr ⟨hp, last_unsent bR bM eR eM unsent last⟩
    | .persist .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact fun _ _ => ackPsh_bit3
    | .keep_alive .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero rfl
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
    | .no_ack .. =>
      exact absurd heq TcpEffect.held_or_nothing_ne_segment
  exact go _ ((TcpEffect.plan_new_text_effect bR bM eR eM c u text (.Segment pl)).mp h) rfl

private theorem psh_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : PshOk c pl := by
  have tail : ∀ {out}, TcpEffect.PlanEcnHoldTail bR bM eR eM c u out → out = .Segment pl →
      PshOk c pl := by
    intro out htail heq
    match htail with
    | .bare_fin .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero rfl
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.1
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
    | .no_ack .. => exact absurd heq TcpEffect.held_or_nothing_ne_segment
  have go : ∀ out, TcpEffect.PlanEcnHoldRun bR bM eR eM c u out → out = .Segment pl →
      PshOk c pl := by
    intro out run heq
    match run with
    | .data .. =>
      obtain rfl := output.Planned.Segment.inj heq
      intro _ _
      dsimp only
      split
      · exact or_bit_true_left ackPsh_bit3
      · exact ackPsh_bit3
    | .zero_text (tail_run := ht) .. => exact tail ht heq
    | .no_room (tail_run := ht) .. => exact tail ht heq
  exact go _ ((TcpEffect.plan_ecn_hold_effect bR bM eR eM c u (.Segment pl)).mp h) rfl

private theorem psh_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (unsent : conn.Conn.unsent bR bM eR eM c = ok u)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : PshOk c pl := by
  have tail_psh : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail bR bM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → PshOk c pl := by
    intro mss tsRoom epHolds out htail heq
    match htail with
    | .persist_text .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact fun _ _ => ackPsh_bit3
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.1
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
    | .no_ack .. =>
      exact absurd heq TcpEffect.held_or_nothing_ne_segment
  have go : ∀ out, TcpEffect.PlanNewTxRun bR bM eR eM c u counted out →
      out = .Segment pl → PshOk c pl := by
    intro out run heq
    match run with
    | .ecn_hold _ hecn =>
      rw [heq] at hecn
      exact psh_ecn_hold bR bM eR eM c u pl hecn
    | .send (text := text) (fin := fin) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      intro hp last
      exact (psh_new_tx_flags u text fin).mpr ⟨hp, last_unsent bR bM eR eM unsent last⟩
    | .zero_text (tail_run := htail) .. => exact tail_psh htail heq
    | .held_by_ep (tail_run := htail) .. => exact tail_psh htail heq
  exact go _ ((TcpEffect.plan_new_tx_effect bR bM eR eM c u counted (.Segment pl)).mp h) rfl

private theorem psh_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (unsent : conn.Conn.unsent bR bM eR eM c = ok u)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) : PshOk c pl := by
  cases (TcpEffect.plan_new_cold_effect bR bM eR eM c u (.Segment pl)).mp h with
  | awaits_ack _ ack => exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c pl ack).1
  | limited_transmit _ hlt =>
    obtain ⟨seq, iff⟩ := psh_limited_transmit bR bM eR eM c u pl hlt
    intro _ last
    rw [seq] at last
    exact iff.mpr (last_unsent bR bM eR eM unsent last)
  | initial _ _ _ hinit =>
    cases (TcpEffect.plan_new_initial_effect bR bM eR eM c u (.Segment pl)).mp hinit with
    | cold_tx _ htx => exact psh_new_tx bR bM eR eM c u true pl unsent htx
    | hot_pos _ _ _ htxt => exact psh_new_text bR bM eR eM c u _ pl unsent htxt
    | hot_zero _ _ htxt => exact psh_new_text bR bM eR eM c u 0#u64 pl unsent htxt
  | tx _ _ _ htx => exact psh_new_tx bR bM eR eM c u false pl unsent htx

theorem psh_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_no_resend bR bM eR eM c = ok (.Segment pl)) : PshOk c pl := by
  match (TcpEffect.plan_no_resend_effect bR bM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) _ _ _ ho hseg =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases ok_inj hseg
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1
  | .cold unsent _ _ hcold => exact psh_new_cold bR bM eR eM c _ pl unsent hcold
  | .warm_zero unsent _ _ htxt => exact psh_new_text bR bM eR eM c 0#u64 0#u64 pl unsent htxt
  | .warm_pos unsent _ _ _ htxt => exact psh_new_text bR bM eR eM c _ _ pl unsent htxt

end PlanNoRst
end TcpLayerTopTimersRowEmitResidual
