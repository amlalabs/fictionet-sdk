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
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.RoomNewTx
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.StampHeld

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

private theorem plan_new_tx_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  have htail_facts : ∀ {mss ts_room : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail bR bM eR eM c u mss ts_room epHolds out → out = .Segment pl →
      pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
      (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
      (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      pl.flags.val.testBit 4 = true := by
    intro mss ts_room epHolds out ht heq
    match ht with
    | .persist_text .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
        or_bit_true_left ack_bit4_true⟩
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      rw [(TcpEffect.plan_ask_some bR bM eR eM hk).2.2.2]
      exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
        (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
    | .ack _ _ _ ho =>
      obtain rfl := output.Planned.Segment.inj heq
      obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
      exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
        (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
    | .no_ack .. =>
      split at heq <;> cases heq
  match (TcpEffect.plan_new_tx_effect bR bM eR eM c u counted (.Segment pl)).mp h with
  | .ecn_hold _ hecn => exact plan_ecn_hold_flag_facts bR bM eR eM c u pl hecn
  | .send (text := text) (fin := fin) _ _ _ _ _ _ _ hfg _ =>
    have hbase : (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 2 = false ∧
        (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 1 = false ∧
        (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 0 = false ∧
        (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 4 = true := by
      split
      · exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
      · exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
    unfold TcpEffect.planNewTxFlags
    cases fin with
    | true =>
      simp only [↓reduceIte]
      exact ⟨or_bit2_false hbase.1 fin_bit2_false, or_bit_false hbase.2.1 fin_bit1_false,
        (fun _ => trivial),
        (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM _ text u at0 hfg hs)),
        or_bit_true_left hbase.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hbase.1, hbase.2.1, (fun _ => trivial),
        (fun hb _ _ => by rw [hbase.2.2.1] at hb; cases hb), hbase.2.2.2⟩
  | .zero_text _ _ _ _ _ _ _ _ _ htail => exact htail_facts htail rfl
  | .held_by_ep _ _ _ _ _ _ htail => exact htail_facts htail rfl

private theorem plan_new_cold_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  cases (TcpEffect.plan_new_cold_effect bR bM eR eM c u (.Segment pl)).mp h with
  | awaits_ack _ ack =>
    obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ack
    exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
      (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
  | limited_transmit _ ho => exact plan_limited_transmit_flag_facts bR bM eR eM c u pl ho
  | initial _ _ _ hinit =>
    match (TcpEffect.plan_new_initial_effect bR bM eR eM c u (.Segment pl)).mp hinit with
    | .cold_tx _ htx => exact plan_new_tx_flag_facts bR bM eR eM c u true pl htx
    | .hot_pos (text := text) _ _ _ htxt => exact plan_new_text_flag_facts bR bM eR eM c u text pl htxt
    | .hot_zero _ _ htxt => exact plan_new_text_flag_facts bR bM eR eM c u 0#u64 pl htxt
  | tx _ _ _ htx => exact plan_new_tx_flag_facts bR bM eR eM c u false pl htx

private theorem plan_no_resend_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_no_resend bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  match (TcpEffect.plan_no_resend_effect bR bM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) _ _ _ ho hseg =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases ok_inj hseg
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
      exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
        (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
  | .cold (unsent := u) _ _ _ hcold => exact plan_new_cold_flag_facts bR bM eR eM c u pl hcold
  | .warm_zero _ _ _ htxt => exact plan_new_text_flag_facts bR bM eR eM c 0#u64 0#u64 pl htxt
  | .warm_pos (unsent := u) (text := text) _ _ _ _ htxt =>
    exact plan_new_text_flag_facts bR bM eR eM c u text pl htxt

private theorem plan_open_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_open bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧
    (pl.flags.val.testBit 1 = true → pl.seq = c.incarnation.send.iss ∧ pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false) ∧
    (pl.flags.val.testBit 0 = true → c.incarnation.send.fin = conn.Fin.Queued →
      pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    (pl.flags.val.testBit 1 = true → c.incarnation.send.next = c.incarnation.send.iss) ∧
    (pl.flags.val.testBit 1 = true → pl.flags = arrive.SYN ||| arrive.ACK) ∧
    (pl.flags.val.testBit 1 = false → pl.flags.val.testBit 4 = true) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨
        (pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss)) := by
  cases (TcpEffect.plan_open_effect bR bM eR eM c _).mp h with
  | syn heq_ni ho h =>
    cases TcpEffect.segment_or_nothing_segment.mp h
    obtain ⟨h2, hs, _, hf0, synFlags, h4, -⟩ := plan_syn_flag_facts bR bM eR eM c _ pl
      (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
      (or_bit_true_left syn_bit1_true) ho
    exact ⟨h2, hs, (fun h0 _ => by rw [hf0] at h0; cases h0),
      (fun h0 _ _ => by rw [hf0] at h0; cases h0), (fun _ => heq_ni), synFlags, h4,
      (fun h0 _ _ => by rw [hf0] at h0; cases h0)⟩
  | pathRetry hne_ni _ _ retry _ =>
    obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_path_retry_flag_facts bR bM eR eM _ pl retry
    exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht),
      (fun hb hq => by obtain ⟨a, ha⟩ := h0 hb; rw [hq] at ha; cases ha),
      (fun hb at0 hs => Or.inl (hfs hb at0 hs)),
      (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
      (fun hb at0 hs => Or.inl (hfs hb at0 hs))⟩
  | pathRetryAck _ _ _ _ _ ho1 =>
    have hf := plan_ack_flag_facts bR bM eR eM _ pl ho1
    have noSyn : pl.flags.val.testBit 1 = false := by
      obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho1
      exact ack_bit1_false
    exact ⟨hf.no_rst, hf.syn_at_iss, hf.fin_queued_at_next, hf.fin_sent_at_ge,
      (fun ht => by rw [noSyn] at ht; cases ht), (fun ht => by rw [noSyn] at ht; cases ht),
      hf.ack_unless_syn, hf.fin_sent_fresh⟩
  | fresh hne_ni _ _ h =>
    obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_no_resend_flag_facts bR bM eR eM _ pl h
    exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
      (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
      (fun hb _ _ => Or.inr ⟨h0 hb, hne_ni⟩)⟩
  | owed hne_ni _ h =>
    cases (TcpEffect.plan_owed_effect bR bM eR eM c (.Segment pl)).mp h with
    | none _ hnew =>
      obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_no_resend_flag_facts bR bM eR eM _ pl hnew
      exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
        (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
        (fun hb _ _ => Or.inr ⟨h0 hb, hne_ni⟩)⟩
    | held_ack _ _ ho1 =>
      have hf := plan_ack_flag_facts bR bM eR eM _ pl ho1
      have noSyn : pl.flags.val.testBit 1 = false := by
        obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho1
        exact ack_bit1_false
      exact ⟨hf.no_rst, hf.syn_at_iss, hf.fin_queued_at_next, hf.fin_sent_at_ge,
        (fun ht => by rw [noSyn] at ht; cases ht), (fun ht => by rw [noSyn] at ht; cases ht),
        hf.ack_unless_syn, hf.fin_sent_fresh⟩
    | direct ho _ =>
      obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_resend_flag_facts bR bM eR eM _ pl ho
      exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht),
        (fun hb hq => by obtain ⟨a, ha⟩ := h0 hb; rw [hq] at ha; cases ha),
        (fun hb at0 hs => Or.inl (hfs hb at0 hs)),
        (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
        (fun hb at0 hs => Or.inl (hfs hb at0 hs))⟩

private theorem room_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl))
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) : RoomOk c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  cases (TcpEffect.plan_new_cold_effect bR bM eR eM c u (.Segment pl)).mp h with
  | awaits_ack _ ack => exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c pl ack).1
  | limited_transmit _ ho => exact room_limited_transmit bR bM eR eM c u pl ho
  | initial _ _ hiw hinit =>
    match (TcpEffect.plan_new_initial_effect bR bM eR eM c u (.Segment pl)).mp hinit with
    | .cold_tx _ htx => exact room_new_tx bR bM eR eM c u true pl htx
    | .hot_pos (clear := hz) .. => exact (tail.2 ⟨hiw, hz⟩).elim
    | .hot_zero (clear := hz) .. => exact (tail.2 ⟨hiw, hz⟩).elim
  | tx _ _ _ htx => exact room_new_tx bR bM eR eM c u false pl htx

private theorem room_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan_no_resend bR bM eR eM c = ok (.Segment pl)) : RoomOk c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  match (TcpEffect.plan_no_resend_effect bR bM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) _ _ _ ho hseg =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases ok_inj hseg
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho).1
  | .cold (unsent := u) _ _ _ hcold => exact room_new_cold bR bM eR eM c u pl hcold cold
  | .warm_zero _ _ hnc _ => exact ((bne_iff_ne.mp tail.1) hnc).elim
  | .warm_pos _ _ hnc _ _ => exact ((bne_iff_ne.mp tail.1) hnc).elim

/-- **`RoomOk` for `output.Conn.plan`** with `COLD_TX` set. -/
theorem plan_room_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : RoomOk c pl := by
  have ackTail : ∀ (c1 : conn.Conn B E) (o : Option output.Plan),
      output.Conn.plan_ack bR bM eR eM c1 = ok o → output.segment_or_nothing o = ok (.Segment pl) → RoomOk c pl := by
    intro c1 o ho ht
    rw [TcpEffect.segment_or_nothing_eq] at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  have synTail : ∀ (fl : U8), fl.val.testBit 2 = false → fl.val.testBit 0 = false →
      fl.val.testBit 1 = true → ∀ (o : Option output.Plan),
      output.Conn.plan_syn bR bM eR eM c fl = ok o → output.segment_or_nothing o = ok (.Segment pl) → RoomOk c pl := by
    intro fl h2 h0 h1 o ho ht
    rw [TcpEffect.segment_or_nothing_eq] at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero (plan_syn_flag_facts bR bM eR eM c fl p h2 h0 h1 ho).2.2.1
  cases (TcpEffect.plan_effect bR bM eR eM c _).mp h with
  | ack _ ho h => exact ackTail c _ ho h
  | syn _ ho h => exact synTail _ syn_bit2_false syn_bit0_false syn_bit1_true _ ho h
  | synReceived _ h =>
    cases (TcpEffect.plan_syn_received_effect bR bM eR eM c _).mp h with
    | syn _ ho h =>
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) _ ho h
    | fin _ _ _ =>
      exact roomOk_zero rfl
    | ack _ _ ho h => exact ackTail _ _ ho h
  | opened _ h =>
    cases (TcpEffect.plan_open_effect bR bM eR eM c _).mp h with
    | syn _ ho h =>
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) _ ho h
    | pathRetry _ _ _ _ hsh =>
      have hrun : ∃ room, output.Conn.ts_byte_room bR bM eR eM c = ok room ∧
          (decide (pl.text > 0#u64) && decide (pl.text > room)) = false := by
        have readback (held : Bool) (run : TcpEffect.StampHeldRun bR bM eR eM c pl held) :
            ∃ room, output.Conn.ts_byte_room bR bM eR eM c = ok room ∧
              (decide (pl.text > 0#u64) && decide (pl.text > room)) = held := by
          cases run with
          | mk hroom => exact ⟨_, hroom, rfl⟩
        exact readback false ((TcpEffect.stamp_held_effect bR bM eR eM c pl false).mp hsh)
      obtain ⟨room, hroom, hns⟩ := hrun
      refine roomOk_of_room bR bM eR eM c pl room hroom (fun hpos => ?_)
      have hp0 : pl.text > 0#u64 := hpos
      have hnot : ¬ pl.text > room := fun hg => by simp [hp0, hg] at hns
      have : ¬ room.val < pl.text.val := hnot
      omega
    | pathRetryAck _ _ _ _ _ ho1 =>
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho1).1
    | fresh _ _ _ h => exact room_new bR bM eR eM c pl cold h
    | owed _ _ h =>
      cases (TcpEffect.plan_owed_effect bR bM eR eM c (.Segment pl)).mp h with
      | none _ hnew => exact room_new bR bM eR eM c pl cold hnew
      | held_ack _ _ ho1 =>
        exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho1).1
      | direct _ hsh =>
        have hrun : ∃ room, output.Conn.ts_byte_room bR bM eR eM c = ok room ∧
            (decide (pl.text > 0#u64) && decide (pl.text > room)) = false := by
          have readback (held : Bool) (run : TcpEffect.StampHeldRun bR bM eR eM c pl held) :
              ∃ room, output.Conn.ts_byte_room bR bM eR eM c = ok room ∧
                (decide (pl.text > 0#u64) && decide (pl.text > room)) = held := by
            cases run with
            | mk hroom => exact ⟨_, hroom, rfl⟩
          exact readback false ((TcpEffect.stamp_held_effect bR bM eR eM c pl false).mp hsh)
        obtain ⟨room, hroom, hns⟩ := hrun
        refine roomOk_of_room bR bM eR eM c pl room hroom (fun hpos => ?_)
        have hp0 : pl.text > 0#u64 := hpos
        have hnot : ¬ pl.text > room := fun hg => by simp [hp0, hg] at hns
        have : ¬ room.val < pl.text.val := hnot
        omega

theorem held_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (occ : 0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) :
    p.seq.val < c.incarnation.send.max.val := by
  obtain ⟨_, b1, finSent, finAt, _⟩ := plan_resend_flag_facts bR bM eR eM c p h
  by_cases tp : 0 < p.text.val
  · cases (TcpEffect.plan_resend_effect bR bM eR eM c (some p)).mp h with
    | lost lost hlost_ok =>
      obtain ⟨lw, hap, hle⟩ := hlost lost
      have hpl := TcpLayerSackRecovery.plan_lost_within bR bM eR eM lw _ p hlost_ok hap hle
      try simp only [conn.Conn.send] at hpl
      omega
    | first _ hfirst =>
      have hok := TcpLayerSegmentOut.plan_first_ok bR bM eR eM _ p hfirst
      have := hok.2.1
      omega
  · have t0 : p.text = 0#u64 := by
      apply UScalar.eq_of_val_eq; show p.text.val = 0; omega
    by_cases f0 : p.flags.val.testBit 0 = true
    · obtain ⟨at0, hs⟩ := finSent f0
      have e := finAt f0 at0 hs
      have lt := finLt at0 hs
      omega
    · exact (quiet_not_occ t0 (syn_fin_zero_of_bits p.flags (by simpa using f0) b1) occ).elim

/-- **PSH on every plan with text** (`output.Conn.plan`). -/
theorem plan_psh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : PshOk c pl := by
  have ackTail : ∀ (c1 : conn.Conn B E) (o : Option output.Plan),
      output.Conn.plan_ack bR bM eR eM c1 = ok o → output.segment_or_nothing o = ok (.Segment pl) → PshOk c pl := by
    intro c1 o ho ht
    rw [TcpEffect.segment_or_nothing_eq] at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  have synTail : ∀ (fl : U8), fl.val.testBit 2 = false → fl.val.testBit 0 = false →
      fl.val.testBit 1 = true → ∀ (o : Option output.Plan),
      output.Conn.plan_syn bR bM eR eM c fl = ok o → output.segment_or_nothing o = ok (.Segment pl) → PshOk c pl := by
    intro fl h2 h0 h1 o ho ht
    rw [TcpEffect.segment_or_nothing_eq] at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero (plan_syn_flag_facts bR bM eR eM c fl p h2 h0 h1 ho).2.2.1
  cases (TcpEffect.plan_effect bR bM eR eM c _).mp h with
  | ack _ ho h => exact ackTail c _ ho h
  | syn _ ho h => exact synTail _ syn_bit2_false syn_bit0_false syn_bit1_true _ ho h
  | synReceived _ h =>
    cases (TcpEffect.plan_syn_received_effect bR bM eR eM c _).mp h with
    | syn _ ho h =>
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) _ ho h
    | fin _ _ _ =>
      exact pshOk_zero rfl
    | ack _ _ ho h => exact ackTail _ _ ho h
  | opened _ h =>
    cases (TcpEffect.plan_open_effect bR bM eR eM c _).mp h with
    | syn _ ho h =>
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) _ ho h
    | pathRetry _ _ _ retry _ => exact psh_path_retry bR bM eR eM c pl retry
    | pathRetryAck _ _ _ _ _ ho1 =>
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho1).1
    | fresh _ _ _ h => exact psh_new bR bM eR eM c pl h
    | owed _ _ h =>
      cases (TcpEffect.plan_owed_effect bR bM eR eM c (.Segment pl)).mp h with
      | none _ hnew => exact psh_new bR bM eR eM _ pl hnew
      | held_ack _ _ ho1 =>
        exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho1).1
      | direct hop _ => exact psh_resend bR bM eR eM _ pl hop

/-- **Unconditional `PlanFlagFacts` for `output.Conn.plan`**. -/
theorem plan_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    PlanFlagFacts c pl := by
  have hpsh := plan_psh bR bM eR eM c pl h
  cases (TcpEffect.plan_effect bR bM eR eM c _).mp h with
  | ack _ ho h =>
    cases TcpEffect.segment_or_nothing_segment.mp h
    exact plan_ack_flag_facts bR bM eR eM c pl ho
  | syn hst ho h =>
    cases TcpEffect.segment_or_nothing_segment.mp h
    obtain ⟨h2, hs, ht0, hf0, synFlags, h4, hss1, hnx⟩ := plan_syn_flag_facts bR bM eR eM c arrive.SYN pl syn_bit2_false syn_bit0_false
      syn_bit1_true ho
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => ⟨ht0, hf0, hss1 hss⟩),
      (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun _ => Or.inl hst),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun h0 _ _ => by rw [hf0] at h0; cases h0), hnx, hpsh⟩
  | synReceived hst h =>
    cases (TcpEffect.plan_syn_received_effect bR bM eR eM c _).mp h with
    | syn heq_ni ho h =>
      cases TcpEffect.segment_or_nothing_segment.mp h
      obtain ⟨h2, hs, ht0, hf0, synFlags, h4, -⟩ := plan_syn_flag_facts bR bM eR eM c _ pl
        (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) ho
      have hsa : pl.flags.val.testBit 1 = true → (pl.flags &&& arrive.ACK) ≠ 0#u8 := by
        intro _
        rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ heq_ni] at ho
        obtain rfl := Option.some.inj (ok_inj ho)
        exact syn_ack_has_ack
      exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss),
        (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
        (fun _ h1 => hsa h1), (fun _ => Or.inr heq_ni),
        (fun _ => ht0), (fun hs => by rw [hst]; exact synFlags hs), h4,
        (fun _ h0 => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
        (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
    | fin hne_ni hq hlen0 =>
      exact ⟨or_bit2_false fin_bit2_false ack_bit2_false,
        (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
        (fun htw => by rw [hst] at htw; cases htw),
        (fun hss => by rw [hst] at hss; cases hss),
        (fun _ _ => ⟨rfl, hne_ni⟩),
        (fun _ _ hs => by rw [hq] at hs; cases hs),
        (fun _ h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
        (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
        (fun _ => rfl), (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
        (fun _ => fin_ack_bit4_true), (fun _ _ => hlen0),
        (fun _ _ hs => by rw [hq] at hs; cases hs), (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
    | ack hne_ni _ ho h =>
      cases TcpEffect.segment_or_nothing_segment.mp h
      have hf := plan_ack_flag_facts bR bM eR eM _ pl ho
      exact ⟨hf.no_rst, hf.syn_at_iss, (fun htw => by rw [hst] at htw; cases htw),
        (fun hss => by rw [hst] at hss; cases hss),
        (fun h0 hq0 => hf.fin_queued_at_next h0 hq0),
        (fun h0 at0 hs0 => hf.fin_sent_at_ge h0 at0 hs0),
        (fun hsr h1 => hf.syn_recv_syn_has_ack hsr h1),
        (fun h1 => hf.syn_only_at_unacked h1), hf.synRecv_no_text, hf.syn_flags,
        hf.ack_unless_syn, (fun hsr h0 => hf.synRecv_fin_empty hsr h0),
        (fun h0 at0 hs0 => hf.fin_sent_fresh h0 at0 hs0),
      (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  | opened state h =>
    obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    rcases state with hst | hst | hst | hst | hst | hst <;>
      exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
        (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
        (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
        (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩

end PlanNoRst

#print axioms plan_flag_facts

end TcpLayerTopTimersRowEmitResidual
