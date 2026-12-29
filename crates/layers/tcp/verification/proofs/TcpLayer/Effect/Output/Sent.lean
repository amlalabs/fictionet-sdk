import TcpLayer.Effect.Output.Sent.Helpers

/-! # `Conn::sent`, the one place proofs read it

`sent` updates a connection row after transmitting `built` at `now` across ten stages:
0. Path-MTU retry repair (`SentRepairRun`),
1. The end of the wait for an address, and retransmission tracking (`SentResendRun`),
2. Idle tracking (`SentIdleRun`),
3. Sequence end and `FIN` (`SentEndRun`),
4. Karn RTT tracking (`SentKarnRun`),
5. Flight recording (`SentFlightRecordRun`),
6. Send pointers and ACK state (`SentAckRun`),
7. Payload cold tracking and retransmit timer (`SentRetransRun`),
8. Control `SYN`/`FIN` cold tracking (`SentSynFinColdRun`),
9. Tail persist (`sentPersist`), idle rearm, settle, `more_text`, and `owes` clearing (`SentTailRun`).

`sent_effect` states all outcomes as `SentRun`. This is the only file that unfolds `output.Conn.sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Stage 1 of `Conn::sent`: updating retransmission tracking for `plan`. -/
inductive SentResendRun (self : conn.Conn B E) (plan : output.Plan) : conn.Conn B E → Prop
  | no_resend (no_resend : self.incarnation.resend = .No) : SentResendRun self plan self
  | resent_text {self1 : conn.Conn B E} (has_resend : self.incarnation.resend ≠ .No)
      (has_text : plan.text > 0#u64) (resent_ok : output.Conn.resent iR iM eR eM self plan.seq plan.text self.incarnation.send.max = ok self1) :
      SentResendRun self plan self1
  | waits (has_resend : self.incarnation.resend ≠ .No) (no_text : ¬ (plan.text > 0#u64))
      (waits_ok : output.Conn.resend_waits iR iM eR eM self plan = ok true) : SentResendRun self plan self
  | resent_empty {self1 : conn.Conn B E} (has_resend : self.incarnation.resend ≠ .No)
      (no_text : ¬ (plan.text > 0#u64)) (not_waits : output.Conn.resend_waits iR iM eR eM self plan = ok false)
      (resent_ok : output.Conn.resent iR iM eR eM self plan.seq plan.text self.incarnation.send.max = ok self1) :
      SentResendRun self plan self1
/-- Stage 2 of `Conn::sent`: checking `idle_on` and calling `idle_sent` when active. -/
inductive SentIdleRun (self1 : conn.Conn B E) (plan : output.Plan) (now : U64) : Bool → conn.Conn B E → Prop
  | on {self2 : conn.Conn B E} (idle_ok : alive.Conn.idle_on iR iM eR eM self1 = ok true)
      (idle_sent_ok : alive.Conn.idle_sent iR iM eR eM self1 plan now = ok self2) : SentIdleRun self1 plan now true self2
  | off (idle_ok : alive.Conn.idle_on iR iM eR eM self1 = ok false) : SentIdleRun self1 plan now false self1
/-- Stage 3 of `Conn::sent`: advancing `dataEnd` and `endSeq` across payload, `SYN`, and `FIN`, calling `after_fin_sent` on `FIN`. -/
inductive SentEndRun (self2 : conn.Conn B E) (plan : output.Plan) (header : Usize)
    (repairsFin again : Bool) : conn.Conn B E → U64 → U64 → Prop
  | plain {dataEnd : U64} (no_syn_fin : sentSynFin plan = 0#u8) (text_end_ok : plan.seq + plan.text = ok dataEnd) :
      SentEndRun self2 plan header repairsFin again self2 dataEnd dataEnd
  | syn_only {dataEnd synEnd endSeq : U64} (has_syn_fin : sentSynFin plan ≠ 0#u8) (no_fin : sentHasFin plan = 0#u64)
      (text_end_ok : plan.seq + plan.text = ok dataEnd) (syn_end_ok : dataEnd + sentHasSyn plan = ok synEnd)
      (end_ok : synEnd + sentHasFin plan = ok endSeq) : SentEndRun self2 plan header repairsFin again self2 dataEnd endSeq
  | with_fin {dataEnd synEnd endSeq packetLen : U64} {f : flight.Flight E} {self3 : conn.Conn B E}
      (has_syn_fin : sentSynFin plan ≠ 0#u8) (has_fin : sentHasFin plan ≠ 0#u64)
      (text_end_ok : plan.seq + plan.text = ok dataEnd)
      (packet_len_ok : plan.text + UScalar.cast .U64 header = ok packetLen)
      (record_fin_ok : flight.Flight.record_fin eR eM self2.flight packetLen repairsFin again = ok f)
      (after_fin_ok : output.Conn.after_fin_sent iR iM eR eM
        { self2 with incarnation.send.fin := .Sent dataEnd, flight := f } = ok self3)
      (syn_end_ok : dataEnd + sentHasSyn plan = ok synEnd) (end_ok : synEnd + sentHasFin plan = ok endSeq) :
      SentEndRun self2 plan header repairsFin again self3 dataEnd endSeq
/-- Stage 4 of `Conn::sent`: updating Karn RTT tracking when sequence space advances. -/
inductive SentKarnRun (self3 : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) : conn.Conn B E → Prop
  | karn {self4 : conn.Conn B E} (advances : endSeq ≠ plan.seq)
      (karn_ok : output.Conn.sent_karn iR iM eR eM self3 plan.seq endSeq prevMax now = ok self4) :
      SentKarnRun self3 plan endSeq prevMax now self4
  | skip (skip : endSeq = plan.seq) : SentKarnRun self3 plan endSeq prevMax now self3
/-- Stage 6 of `Conn::sent`: SND.NXT moves past the text the peer reported since the timeout. -/
inductive SentSkipRun (self4 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : conn.Conn B E → Prop
  | skips {moved : conn.Conn B E} (skips : sentSkips self4 plan endSeq = true)
      (skip_ok : output.Conn.skip_sacked iR iM eR eM self4 = ok moved) : SentSkipRun self4 plan endSeq moved
  | stays (stays : sentSkips self4 plan endSeq = false) : SentSkipRun self4 plan endSeq self4
/-- A row at SND.MAX has no reported text ahead of the segment it sends. -/
theorem SentSkipRun.of_newest {self4 : conn.Conn B E} {plan : output.Plan} {endSeq : U64} {f1 : flight.Flight E}
    (newest : self4.incarnation.send.next = self4.incarnation.send.max) :
    SentSkipRun iR iM eR eM (sentWithSend self4 plan endSeq f1) plan endSeq (sentWithSend self4 plan endSeq f1) := by
  refine .stays ?_
  by_cases empty : endSeq = plan.seq <;> simp [sentSkips, sentNextSeq, sentMaxSeq, empty, newest]
/-- Stage 6 of `Conn::sent`: calling `offered_syn` or `offered` on `ACK`. -/
inductive SentAckRun (moved : conn.Conn B E) (plan : output.Plan) (window : U16) (prevMax : U64)
    (idle : Bool) : conn.Conn B E → Bool → Prop
  | no_ack (no_ack : (plan.flags &&& arrive.ACK) = 0#u8) : SentAckRun moved plan window prevMax idle moved idle
  | ack_syn {self5 : conn.Conn B E} (has_ack : (plan.flags &&& arrive.ACK) ≠ 0#u8)
      (has_syn : (sentSynFin plan &&& arrive.SYN) ≠ 0#u8)
      (offered_ok : arrive.Conn.offered_syn iR iM eR eM (sentPreOfferedSyn moved plan prevMax) window = ok self5) :
      SentAckRun moved plan window prevMax idle self5 (sentAckTimerChanged moved idle)
  | ack {self5 : conn.Conn B E} (has_ack : (plan.flags &&& arrive.ACK) ≠ 0#u8)
      (no_syn : (sentSynFin plan &&& arrive.SYN) = 0#u8)
      (offered_ok : arrive.Conn.offered iR iM eR eM (sentPreOffered moved) window = ok self5) :
      SentAckRun moved plan window prevMax idle self5 (sentAckTimerChanged moved idle)
/-- Stage 6 of `Conn::sent`: updating cold-flight tracking, `last_send`, and the retransmission timer and limits. -/
inductive SentRetransRun (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) (timerChanged : Bool) :
    conn.Conn B E → Bool → Prop
  | skip (no_retrans : sentNeedsRetrans self self5 plan endSeq = false) :
      SentRetransRun self self5 plan endSeq now timerChanged self5 timerChanged
  | empty {rto : U64} (needs_retrans : sentNeedsRetrans self self5 plan endSeq = true)
      (no_text : ¬ (plan.text > 0#u64)) (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto) :
      SentRetransRun self self5 plan endSeq now timerChanged (sentArmRow self self5 self5 plan endSeq now rto timerChanged)
        (sentArmFields self self5 self5 plan endSeq now rto timerChanged).timerChanged
  | text_hot {rto largest : U64} (has_text : plan.text > 0#u64) (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto)
      (largest_ok : seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text = ok largest)
      (not_cold : (self5.incarnation.cold_mask &&& sentColdPayloadMask) = 0#u8) :
      SentRetransRun self self5 plan endSeq now timerChanged
        (sentArmRow self self5 (sentTextRow (sentWithLargest self5 largest) now) plan endSeq now rto
          timerChanged)
        (sentArmFields self self5 (sentTextRow (sentWithLargest self5 largest) now) plan endSeq now rto
          timerChanged).timerChanged
  | text_cold {rto largest : U64} {selfCold : conn.Conn B E}
      (has_text : plan.text > 0#u64) (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto)
      (largest_ok : seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text = ok largest)
      (is_cold : (self5.incarnation.cold_mask &&& sentColdPayloadMask) ≠ 0#u8)
      (cold_ok : output.Conn.sent_cold iR iM eR eM (sentWithLargest self5 largest) plan
        self.incarnation.send.max endSeq now = ok selfCold) :
      SentRetransRun self self5 plan endSeq now timerChanged
        (sentArmRow self self5 (sentTextRow selfCold now) plan endSeq now rto timerChanged)
        (sentArmFields self self5 (sentTextRow selfCold now) plan endSeq now rto timerChanged).timerChanged
/-- Stage 7 of `Conn::sent`: calling `sent_cold` for pure control `SYN`/`FIN` segments when `COLD_TX` is set. -/
inductive SentSynFinColdRun (self6 : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64) : conn.Conn B E → Prop
  | cold {self7 : conn.Conn B E} (has_syn_fin : sentSynFin plan ≠ 0#u8) (no_text : plan.text = 0#u64)
      (cold_tx : (self6.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
      (cold_ok : output.Conn.sent_cold iR iM eR eM self6 plan prevMax endSeq now = ok self7) :
      SentSynFinColdRun self6 plan prevMax endSeq now self7
  | skip (skip : sentSynFin plan = 0#u8 ∨ plan.text ≠ 0#u64 ∨ (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
      SentSynFinColdRun self6 plan prevMax endSeq now self6
/-- Idle-rearm sub-step in the tail of `Conn::sent`. -/
inductive SentIdleArmRun (self : conn.Conn B E) (idle : Bool) : conn.Conn B E → Prop
  | on {out : conn.Conn B E} (is_idle : idle = true) (arm_ok : alive.Conn.arm_idle iR iM eR eM self = ok out) :
      SentIdleArmRun self idle out
  | off (not_idle : idle = false) : SentIdleArmRun self idle self
/-- Stage 8 of `Conn::sent`: updating the persist timer, rearming idle, settling timers, `more_text`, and `owes`. -/
inductive SentTailRun (self7 : conn.Conn B E) (plan : output.Plan) (now : U64) (idle timerChanged2 : Bool) :
    conn.Conn B E → Prop
  | mk {unsent : U64} {moreText : Bool} {self8 self9 : conn.Conn B E}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self7 = ok unsent)
      (arm_idle_run : SentIdleArmRun iR iM eR eM (sentPersist self7 plan unsent now timerChanged2).1 idle self8)
      (settle_run : SentSettleRun self8 (sentPersist self7 plan unsent now timerChanged2).2 self9) (more_text_run : SentMoreTextRun self9 unsent moreText) :
      SentTailRun self7 plan now idle timerChanged2 (sentFinalRow self9 moreText)
/-- What a run of `Conn::sent` on `self` after transmitting `built` at `now` answers. -/
inductive SentRun (self : conn.Conn B E) (built : output.Built) (now : U64) : conn.Conn B E → Prop
  | mk {f0 f1 : flight.Flight E} {self1 self2 self3 self4 moved self5 self6 self7 out : conn.Conn B E}
      {dataEnd endSeq : U64} {idle timerChanged1 timerChanged2 : Bool}
      (repair_run : SentRepairRun eR eM self built.plan f0)
      (resend_run : SentResendRun iR iM eR eM { self with flight := f0, incarnation.wait_v6 := 0#u128 } built.plan self1)
      (idle_run : SentIdleRun iR iM eR eM self1 built.plan now idle self2)
      (end_run : SentEndRun iR iM eR eM self2 built.plan built.header
        (sentRepairsFin self built.plan) (decide (built.plan.seq < self.incarnation.send.max)) self3 dataEnd endSeq)
      (karn_run : SentKarnRun iR iM eR eM self3 built.plan endSeq self.incarnation.send.max now self4)
      (flight_record_run : SentFlightRecordRun eR eM self self4 built.plan dataEnd endSeq now f1)
      (skip_run : SentSkipRun iR iM eR eM (sentWithSend self4 built.plan endSeq f1) built.plan endSeq moved)
      (ack_run : SentAckRun iR iM eR eM moved built.plan built.window self.incarnation.send.max idle self5 timerChanged1)
      (retrans_run : SentRetransRun iR iM eR eM self self5 built.plan endSeq now timerChanged1 self6 timerChanged2)
      (syn_fin_cold_run : SentSynFinColdRun iR iM eR eM self6 built.plan self.incarnation.send.max endSeq now self7)
      (tail_run : SentTailRun iR iM eR eM self7 built.plan now idle timerChanged2 out) :
      SentRun self built now out

/-- The choice of the send time in the translated code. -/
private theorem once_step_eq (self : conn.Conn B E) (plan : output.Plan) (now : U64) :
    (if plan.seq < self.incarnation.send.max then ok flight.RESENT else ok now) =
      ok (sentOnceAt self plan now) := by
  unfold sentOnceAt
  split <;> rfl

theorem sent_to_run {self : conn.Conn B E} {built : output.Built} {now : U64}
    {out : conn.Conn B E} (h : output.Conn.sent iR iM eR eM self built now = ok out) :
    SentRun iR iM eR eM self built now out := by
  unfold output.Conn.sent at h
  replace h := Library.bind_ok_inv h
  obtain ⟨dataEnd, hdata_end, h⟩ := h
  replace h := Library.bind_ok_inv h
  obtain ⟨⟨r, a, cg, f0, repairsFin⟩, hrep, h⟩ := h
  have ⟨hr0, ha0, hcg0, hrep_run, hfin0⟩ :
      r = self.incarnation.resend ∧ a = self.incarnation.agreed ∧ cg = self.incarnation.congestion ∧
        SentRepairRun eR eM self built.plan f0 ∧ repairsFin = sentRepairsFin self built.plan := by
    have unchanged {mode : congestion.Recovery}
        (recovery : self.incarnation.congestion.recovery = mode) :
        { self.incarnation.congestion with recovery := mode } = self.incarnation.congestion := by
      rw [← recovery]
    clear h
    by_cases before : built.plan.seq < self.incarnation.send.max
    · by_cases text : built.plan.text > 0#u64
      case' neg =>
        by_cases fin : ((built.plan.flags &&& arrive.FIN) != 0#u8) = true
        case neg =>
          simp only [before, text, fin, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
          (try simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
           obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
           exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
             .skip (by first | exact fun hh => text hh.2 | exact fun hh => before hh.1),
             by simp [sentRepairsFin, sentRepairReady, *]⟩)
        simp only [before, text, fin, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
      all_goals
        by_cases pending : (self.flight.retry_end != 0#u64) = true
        · by_cases next : built.plan.seq < self.incarnation.send.next
          · by_cases window : self.incarnation.send.window > 0#u64
            · cases resend : self.incarnation.resend <;>
                cases recovery : self.incarnation.congestion.recovery <;>
                simp only [before, text, pending, next, window, resend, recovery, unchanged recovery, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
              all_goals
                first
                | (try simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
                   obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
                   exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                     .skip (by first | exact fun hh => text hh.2 | exact fun hh => before hh.1),
                     by simp [sentRepairsFin, sentRepairReady, *]⟩)
                | (simp only [Aeneas.Std.bind_assoc, bind_ok, uncurry_apply_pair] at hrep
                   obtain ⟨i, hi, hrep⟩ := Library.bind_ok_inv hrep
                   obtain ⟨f, hf, hrep⟩ := Library.bind_ok_inv hrep
                   simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
                   obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
                   exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                     .retransmitted before text (by simp [sentRepairCond, sentRepairReady, *]) hdata_end hi hf,
                     by simp [sentRepairsFin, sentRepairReady, *]⟩)
                | (simp only [Aeneas.Std.bind_assoc, bind_ok, uncurry_apply_pair] at hrep
                   obtain ⟨f, hf, hrep⟩ := Library.bind_ok_inv hrep
                   simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
                   obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
                   exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                     .repaired (by simp [sentRepairCond, sentRepairReady, *]) hdata_end hf,
                     by simp [sentRepairsFin, sentRepairReady, *]⟩)
            · simp only [before, text, pending, next, window, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
              first
              | (try simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
                 obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
                 exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                   .skip (by first | exact fun hh => text hh.2 | exact fun hh => before hh.1),
                   by simp [sentRepairsFin, sentRepairReady, *]⟩)
              | (simp only [Aeneas.Std.bind_assoc, bind_ok, uncurry_apply_pair] at hrep
                 obtain ⟨i, hi, hrep⟩ := Library.bind_ok_inv hrep
                 obtain ⟨f, hf, hrep⟩ := Library.bind_ok_inv hrep
                 simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
                 obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
                 exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                   .retransmitted before text (by simp [sentRepairCond, sentRepairReady, *]) hdata_end hi hf,
                   by simp [sentRepairsFin, sentRepairReady, *]⟩)
          · simp only [before, text, pending, next, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
            first
            | (try simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
               obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
               exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                 .skip (by first | exact fun hh => text hh.2 | exact fun hh => before hh.1),
                 by simp [sentRepairsFin, sentRepairReady, *]⟩)
            | (simp only [Aeneas.Std.bind_assoc, bind_ok, uncurry_apply_pair] at hrep
               obtain ⟨i, hi, hrep⟩ := Library.bind_ok_inv hrep
               obtain ⟨f, hf, hrep⟩ := Library.bind_ok_inv hrep
               simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
               obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
               exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
                 .retransmitted before text (by simp [sentRepairCond, sentRepairReady, *]) hdata_end hi hf,
                 by simp [sentRepairsFin, sentRepairReady, *]⟩)
        · simp only [before, text, pending, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
          first
          | (try simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
             obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
             exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
               .skip (by first | exact fun hh => text hh.2 | exact fun hh => before hh.1),
               by simp [sentRepairsFin, sentRepairReady, *]⟩)
          | (simp only [Aeneas.Std.bind_assoc, bind_ok, uncurry_apply_pair] at hrep
             obtain ⟨i, hi, hrep⟩ := Library.bind_ok_inv hrep
             obtain ⟨f, hf, hrep⟩ := Library.bind_ok_inv hrep
             simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
             obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
             exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
               .retransmitted before text (by simp [sentRepairCond, sentRepairReady, *]) hdata_end hi hf,
               by simp [sentRepairsFin, sentRepairReady, *]⟩)
    · simp only [before, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at hrep
      (try simp only [Result.ok.injEq, Prod.mk.injEq] at hrep
       obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrep
       exact ⟨by first | rfl | exact resend.symm, rfl, rfl,
         .skip (by first | exact fun hh => text hh.2 | exact fun hh => before hh.1),
         by simp [sentRepairsFin, sentRepairReady, *]⟩)
  subst hr0; subst ha0; subst hcg0; subst hfin0
  rw [uncurry_apply_pair] at h
  obtain ⟨b1, hb1_eq, h⟩ := Library.bind_ok_inv h
  have hb1 : b1 = isNoResend self.incarnation.resend := by
    cases hres : self.incarnation.resend <;> (rw [hres, Result.ok.injEq] at hb1_eq; exact hb1_eq.symm)
  rw [hb1, with_stage0_flight_eq self f0] at h
  obtain ⟨self1, h1, h⟩ := Library.bind_ok_inv h
  have hres_run : SentResendRun iR iM eR eM { self with flight := f0, incarnation.wait_v6 := 0#u128 } built.plan self1 := by
    by_cases hno : self.incarnation.resend = .No
    · have none_ : isNoResend self.incarnation.resend = true := by rw [hno, isNoResend_no]
      simp only [none_, ↓reduceIte, Result.ok.injEq] at h1
      subst h1; exact .no_resend hno
    · simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases htxt : built.plan.text > 0#u64
      · simp only [htxt, ↓reduceIte] at h1; exact .resent_text hno htxt h1
      · simp only [htxt, ↓reduceIte] at h1
        obtain ⟨b2, hb2, hc1⟩ := Library.bind_ok_inv h1
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hc1; exact .resent_empty hno htxt hb2 hc1
        | true => simp only [↓reduceIte, Result.ok.injEq] at hc1; subst hc1; exact .waits hno htxt hb2
  obtain ⟨_, bits, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, masked, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj bits
  obtain rfl := Library.ok_inj masked
  obtain ⟨idle, hidle, h⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨self2, hidle_sent, h⟩ := Library.bind_ok_inv h
  have hidle_run : SentIdleRun iR iM eR eM self1 built.plan now idle self2 := by
    cases idle with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hidle_sent; subst hidle_sent; exact .off hidle
    | true => simp only [↓reduceIte] at hidle_sent; exact .on hidle hidle_sent
  obtain ⟨⟨self3, endSeq⟩, hend, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hend_run : SentEndRun iR iM eR eM self2 built.plan built.header
        (sentRepairsFin self built.plan) (decide (built.plan.seq < self.incarnation.send.max)) self3 dataEnd endSeq := by
    by_cases hsf : sentSynFin built.plan = 0#u8
    · simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 from hsf, ↓reduceIte,
        Result.ok.injEq, Prod.mk.injEq] at hend
      obtain ⟨rfl, rfl⟩ := hend; exact .plain hsf hdata_end
    · simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) ≠ 0#u8 from hsf, ↓reduceIte] at hend
      obtain ⟨self4, hfin_step, hend1⟩ := Library.bind_ok_inv hend
      obtain ⟨i3, hi3, hend2⟩ := Library.bind_ok_inv hend1
      obtain ⟨end1, he1, hok⟩ := Library.bind_ok_inv hend2
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      by_cases hfin : sentHasFin built.plan = 0#u64
      · have hne := bne_eq_false_iff_eq.mpr hfin; simp only [sentHasFin, sentSynFin] at hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hfin_step
        subst hfin_step; exact .syn_only hsf hfin hdata_end hi3 he1
      · have hne := bne_iff_ne.mpr hfin; simp only [sentHasFin, sentSynFin] at hne
        simp only [hne, ↓reduceIte] at hfin_step
        obtain ⟨packetLen, hlen, hfin_step⟩ := Library.bind_ok_inv hfin_step
        obtain ⟨f, hrecord, hafter⟩ := Library.bind_ok_inv hfin_step
        exact .with_fin hsf hfin hdata_end hlen hrecord hafter hi3 he1
  obtain ⟨self4, hkarn, h⟩ := Library.bind_ok_inv h
  have hkarn_run : SentKarnRun iR iM eR eM self3 built.plan endSeq self.incarnation.send.max now self4 := by
    by_cases hadv : endSeq = built.plan.seq
    · simp only [hadv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hkarn
      subst hkarn; exact .skip hadv
    · simp only [bne_iff_ne.mpr hadv, ↓reduceIte] at hkarn; exact .karn hadv hkarn
  rw [next_seq_step_eq self4 built.plan endSeq, bind_ok] at h
  obtain ⟨⟨maxOut, f1⟩, hfrec, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, hfrec_run⟩ : maxOut = sentMaxSeq self4 endSeq ∧
      SentFlightRecordRun eR eM self self4 built.plan dataEnd endSeq now f1 := by
    by_cases hgt : endSeq > self4.incarnation.send.max
    · simp only [hgt, ↓reduceIte, max64_eq, bind_ok, sentMaxSeq] at hfrec ⊢
      obtain ⟨f2, hf2, hok⟩ := Library.bind_ok_inv hfrec
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      refine ⟨rfl, ?_⟩
      split at hf2
      · rename_i fresh
        rw [once_step_eq self built.plan now, bind_ok] at hf2
        exact .recorded hgt fresh hf2
      · rename_i none
        cases Library.ok_inj hf2
        exact .kept fun both => none both.2
    · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, sentMaxSeq] at hfrec ⊢
      obtain ⟨rfl, rfl⟩ := hfrec
      exact ⟨rfl, .kept fun both => hgt both.1⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨moved, hskip, h⟩ := Library.bind_ok_inv h
  have hskip_run : SentSkipRun iR iM eR eM (sentWithSend self4 built.plan endSeq f1) built.plan endSeq moved := by
    split at hskip
    · exact .skips ‹_› hskip
    · cases Library.ok_inj hskip
      exact .stays (Bool.eq_false_iff.mpr ‹_›)
  obtain ⟨⟨self5, timerChanged1⟩, hack, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hack_run : SentAckRun iR iM eR eM moved built.plan built.window self.incarnation.send.max idle self5 timerChanged1 := by
    by_cases haf : (built.plan.flags &&& arrive.ACK) = 0#u8
    · simp only [bne_eq_false_iff_eq.mpr haf, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hack
      obtain ⟨rfl, rfl⟩ := hack; exact .no_ack haf
    · simp only [bne_iff_ne.mpr haf, ↓reduceIte] at hack
      rw [ack_timer_step_eq moved idle, bind_ok] at hack; simp only [uncurry_apply_pair] at hack
      obtain ⟨c, hc, hok⟩ := Library.bind_ok_inv hack; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      by_cases hsf : (sentSynFin built.plan &&& arrive.SYN) = 0#u8
      · have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc; exact .ack haf hsf hc
      · have hne := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hne
        simp only [hne, ↓reduceIte] at hc
        rw [sentSynAckFields_eq iR iM eR eM (sentPreOffered moved)
          built.plan.seq self.incarnation.send.max, bind_ok] at hc
        exact .ack_syn haf hsf hc
  obtain ⟨tuple, hretrans, h⟩ := Library.bind_ok_inv h
  have ⟨self6, timerChanged2, htuple, hretrans_run⟩ :
      ∃ self6 timerChanged2, tuple = sentPack self6 (self6.early, timerChanged2) ∧
        SentRetransRun iR iM eR eM self self5 built.plan endSeq now timerChanged1 self6 timerChanged2 := by
    rw [needs_retrans_eq] at hretrans
    cases hneed : sentNeedsRetrans self self5 built.plan endSeq with
    | false => simp only [hneed, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hretrans
               exact ⟨self5, timerChanged1, hretrans.symm, .skip hneed⟩
    | true =>
      simp only [hneed, ↓reduceIte] at hretrans
      obtain ⟨rto, hrto, hretrans1⟩ := Library.bind_ok_inv hretrans
      obtain ⟨tupleMid, hmid, hretrans2⟩ := Library.bind_ok_inv hretrans1
      have ⟨selfMid, hmid_eq, harm_mk⟩ : ∃ selfMid, tupleMid = sentPack selfMid selfMid.early ∧
            SentRetransRun iR iM eR eM self self5 built.plan endSeq now timerChanged1
              (sentArmRow self self5 selfMid built.plan endSeq now rto timerChanged1)
              (sentArmFields self self5 selfMid built.plan endSeq now rto timerChanged1).timerChanged := by
        by_cases htxt : built.plan.text > 0#u64
        · simp only [htxt, ↓reduceIte] at hmid
          obtain ⟨largest, hlargest, hmid1⟩ := Library.bind_ok_inv hmid
          obtain ⟨selfCold, hcold, hmid2⟩ := Library.bind_ok_inv hmid1
          by_cases hc : (self5.incarnation.cold_mask &&& sentColdPayloadMask) = 0#u8
          · have hne := bne_eq_false_iff_eq.mpr hc; simp only [sentColdPayloadMask] at hne
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hcold; subst hcold
            simp only [uncurry_apply_pair, Result.ok.injEq] at hmid2
            have hm_eq : tupleMid = sentPack (sentTextRow (sentWithLargest self5 largest) now) self5.early := hmid2.symm
            exact ⟨_, hm_eq, .text_hot htxt hrto hlargest hc⟩
          · have hne := bne_iff_ne.mpr hc; simp only [sentColdPayloadMask] at hne
            simp only [hne, ↓reduceIte] at hcold
            obtain ⟨selfCold, ran, hpack⟩ := Library.bind_ok_inv hcold
            obtain rfl := Library.ok_inj hpack
            simp only [uncurry_apply_pair, Result.ok.injEq] at hmid2
            have hm_eq : tupleMid = sentPack (sentTextRow selfCold now) selfCold.early := hmid2.symm
            exact ⟨_, hm_eq, .text_cold htxt hrto hlargest hc ran⟩
        · simp only [htxt, ↓reduceIte, Result.ok.injEq] at hmid
          have hm_eq : tupleMid = sentPack self5 self5.early := hmid.symm
          exact ⟨self5, hm_eq, .empty hneed htxt hrto⟩
      subst hmid_eq; simp only [sentPack, uncurry_apply_pair] at hretrans2
      cases hcond : ((endSeq != built.plan.seq) &&
          (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
            decide (self.incarnation.send.max = self5.incarnation.send.una))) with
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hretrans2
        rw [sent_arm_false_step_eq self self5 selfMid built.plan endSeq now rto timerChanged1 hcond,
          bind_ok] at hretrans2
        simp only [uncurry_apply_pair, Result.ok.injEq] at hretrans2
        have hr_eq : tuple = sentPack (sentArmRow self self5 selfMid built.plan endSeq now rto timerChanged1)
            (selfMid.early, (sentArmFields self self5 selfMid built.plan endSeq now rto timerChanged1).timerChanged) := hretrans2.symm
        exact ⟨_, _, hr_eq, harm_mk⟩
      | true =>
        simp only [hcond, ↓reduceIte] at hretrans2
        cases hfh : selfMid.incarnation.retrans.first_handoff with
        | None =>
          rw [hfh, bind_ok, uncurry_apply_pair] at hretrans2
          rw [sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerChanged1 hcond
            .None false (Or.inl ⟨rfl, rfl, hfh⟩), bind_ok] at hretrans2
          simp only [uncurry_apply_pair, Result.ok.injEq] at hretrans2
          have hr_eq : tuple = sentPack (sentArmRow self self5 selfMid built.plan endSeq now rto timerChanged1)
              (selfMid.early, (sentArmFields self self5 selfMid built.plan endSeq now rto timerChanged1).timerChanged) := hretrans2.symm
          exact ⟨_, _, hr_eq, harm_mk⟩
        | Deferred =>
          rw [hfh, bind_ok, uncurry_apply_pair] at hretrans2
          rw [sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerChanged1 hcond
            .Deferred true (Or.inr ⟨rfl, rfl, hfh⟩), bind_ok] at hretrans2
          simp only [uncurry_apply_pair, Result.ok.injEq] at hretrans2
          have hr_eq : tuple = sentPack (sentArmRow self self5 selfMid built.plan endSeq now rto timerChanged1)
              (selfMid.early, (sentArmFields self self5 selfMid built.plan endSeq now rto timerChanged1).timerChanged) := hretrans2.symm
          exact ⟨_, _, hr_eq, harm_mk⟩
  subst htuple; simp only [sentPack, uncurry_apply_pair] at h; rw [conn_eta self6] at h
  obtain ⟨self7, hsf_cold, h⟩ := Library.bind_ok_inv h
  have hsf_cold_run :
      SentSynFinColdRun iR iM eR eM self6 built.plan self.incarnation.send.max endSeq now self7 := by
    by_cases hsf : sentSynFin built.plan = 0#u8
    · have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsf_cold
      subst hsf_cold; exact .skip (Or.inl hsf)
    · have hne := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hne
      simp only [hne, ↓reduceIte] at hsf_cold
      by_cases htxt0 : built.plan.text = 0#u64
      · simp only [htxt0, ↓reduceIte] at hsf_cold
        by_cases hctx : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · simp only [bne_eq_false_iff_eq.mpr hctx, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsf_cold
          subst hsf_cold; exact .skip (Or.inr (Or.inr hctx))
        · simp only [bne_iff_ne.mpr hctx, ↓reduceIte] at hsf_cold; exact .cold hsf htxt0 hctx hsf_cold
      · simp only [htxt0, ↓reduceIte, Result.ok.injEq] at hsf_cold; subst hsf_cold; exact .skip (Or.inr (Or.inl htxt0))
  obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
  rw [waits_step_eq, bind_ok] at h
  obtain ⟨⟨persistRow, moved⟩, hpersist, h⟩ := Library.bind_ok_inv h
  have persistIs : (persistRow, moved) = sentPersist self7 built.plan unsent now timerChanged2 :=
    Library.ok_inj (hpersist.symm.trans (by sent_persist_step self7 built.plan unsent))
  simp only [uncurry_apply_pair] at h
  obtain ⟨self8, harm, h⟩ := Library.bind_ok_inv h
  have harm_run : SentIdleArmRun iR iM eR eM
      (sentPersist self7 built.plan unsent now timerChanged2).1 idle self8 := by
    rw [← persistIs]
    cases idle with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at harm; subst harm; exact .off rfl
    | true => simp only [↓reduceIte] at harm; exact .on rfl harm
  obtain ⟨self9, hsettle, h⟩ := Library.bind_ok_inv h
  have hsettle_run : SentSettleRun self8 (sentPersist self7 built.plan unsent now timerChanged2).2 self9 := by
    rw [← persistIs]
    cases moved with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsettle; subst hsettle; exact .unchanged rfl
    | true =>
      simp only [↓reduceIte] at hsettle; obtain ⟨t1, ht1, hok⟩ := Library.bind_ok_inv hsettle
      have hok' := Library.ok_inj hok; subst hok'; exact .settle rfl ht1
  obtain ⟨⟨self10, moreText⟩, hmore, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have ⟨hmore_run, hself10⟩ : SentMoreTextRun self9 unsent moreText ∧ self10 = self9 := by
    by_cases hpos : unsent > 0#u64
    · simp only [hpos, ↓reduceIte] at hmore
      obtain ⟨⟨nag, bnag⟩, hnag_eq, hmore⟩ := Library.bind_ok_inv hmore
      simp only [uncurry_apply_pair] at hmore
      have ⟨hnag, hbnag⟩ : nag = self9.settings.nagle ∧
          bnag = (match self9.settings.nagle with | .On => false | .Off => true) := by
        cases hnag_v : self9.settings.nagle <;>
          · rw [hnag_v] at hnag_eq; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hnag_eq; exact ⟨h1.symm, h2.symm⟩
      rw [hnag, hbnag] at hmore
      obtain ⟨b9, hb9, hok⟩ := Library.bind_ok_inv hmore; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      rw [with_nagle_eq self9]; exact ⟨.has_unsent hpos hb9, rfl⟩
    · simp only [hpos, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hmore
      obtain ⟨rfl, rfl⟩ := hmore; exact ⟨.no_unsent hpos, rfl⟩
  rw [hself10] at h
  cases moreText with
  | true =>
    simp only [↓reduceIte] at h
    have hout : sentFinalRow self9 true = out := by
      rw [← Library.ok_inj h]
      simp [sentFinalRow, sentClearsOwes]
    subst hout
    exact .mk hrep_run hres_run hidle_run hend_run hkarn_run hfrec_run hskip_run hack_run hretrans_run hsf_cold_run
      (.mk hunsent harm_run hsettle_run hmore_run)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [flight_has_retry_eq, bind_ok] at h
  obtain ⟨⟨r9, b9⟩, hrm, h⟩ := Library.bind_ok_inv h
  have ⟨hr9, hb9⟩ : r9 = self9.incarnation.resend ∧
      b9 = (match self9.incarnation.resend with | .No => true | _ => false) := by
    cases hr_v : self9.incarnation.resend <;> (rw [hr_v] at hrm; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hrm; exact ⟨h1.symm, h2.symm⟩)
  obtain ⟨⟨ka1, b10⟩, hkam, h⟩ := Library.bind_ok_inv h
  have ⟨hka1, hb10⟩ : ka1 = self9.incarnation.keep_alive_owed ∧
      b10 = (match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
    cases hka_v : self9.incarnation.keep_alive_owed <;> (rw [hka_v] at hkam; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hkam; exact ⟨h1.symm, h2.symm⟩)
  obtain ⟨⟨r10, b11⟩, hrsm, h⟩ := Library.bind_ok_inv h
  have ⟨hr10, hb11⟩ : r10 = self9.reset ∧
      b11 = (match self9.reset with | .None => true | _ => false) := by
    cases hrs_v : self9.reset <;> (rw [hrs_v] at hrsm; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hrsm; exact ⟨h1.symm, h2.symm⟩)
  simp only [uncurry_apply_pair] at h
  rw [hr9, hka1, hr10, sent_final_owes_after_matches iR iM eR eM self9 _ b9 b10 b11 rfl hb9 hb10 hb11] at h
  have hout := Library.ok_inj h; subst hout
  exact .mk hrep_run hres_run hidle_run hend_run hkarn_run hfrec_run hskip_run hack_run hretrans_run hsf_cold_run
    (.mk hunsent harm_run hsettle_run hmore_run)

/-- The row `mid` before the retransmission timer is armed: `self5`, or `self5` with the text recorded. -/
private inductive SentTextMid {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) : conn.Conn B E → Prop where
  | empty (no_text : ¬ plan.text > 0#u64) : SentTextMid iR iM eR eM self self5 plan endSeq now self5
  | hot {largest : U64} (text : plan.text > 0#u64)
      (largest_ok : seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text = ok largest)
      (mask : self5.incarnation.cold_mask &&& sentColdPayloadMask = 0#u8) :
      SentTextMid iR iM eR eM self self5 plan endSeq now (sentTextRow (sentWithLargest self5 largest) now)
  | cold {largest : U64} {selfCold : conn.Conn B E} (text : plan.text > 0#u64)
      (largest_ok : seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text = ok largest)
      (mask : self5.incarnation.cold_mask &&& sentColdPayloadMask ≠ 0#u8)
      (cold_ok : output.Conn.sent_cold iR iM eR eM (sentWithLargest self5 largest) plan
        self.incarnation.send.max endSeq now = ok selfCold) :
      SentTextMid iR iM eR eM self self5 plan endSeq now (sentTextRow selfCold now)

private inductive SentRetransMid {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self self5 self6 : conn.Conn B E) (plan : output.Plan) (endSeq now : U64)
    (timerChanged1 timerChanged2 : Bool) : Prop where
  | mk {rto : U64} {selfMid : conn.Conn B E}
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto)
      (mid : SentTextMid iR iM eR eM self self5 plan endSeq now selfMid)
      (self6_eq : self6 = sentArmRow self self5 selfMid plan endSeq now rto timerChanged1)
      (tc2_eq : timerChanged2 = (sentArmFields self self5 selfMid plan endSeq now rto timerChanged1).timerChanged) :
      SentRetransMid iR iM eR eM self self5 self6 plan endSeq now timerChanged1 timerChanged2

private theorem sent_retrans_mid_of_run {self self5 self6 : conn.Conn B E} {plan : output.Plan}
    {endSeq now : U64} {timerChanged1 timerChanged2 : Bool}
    (hretrans : SentRetransRun iR iM eR eM self self5 plan endSeq now timerChanged1 self6 timerChanged2)
    (hnot_skip : sentNeedsRetrans self self5 plan endSeq = true) :
    SentRetransMid iR iM eR eM self self5 self6 plan endSeq now timerChanged1 timerChanged2 := by
  cases hretrans with
  | skip hnr => rw [hnr] at hnot_skip; cases hnot_skip
  | empty _ htxt hrto => exact .mk hrto (.empty htxt) rfl rfl
  | text_hot htxt hrto hlargest hc => exact .mk hrto (.hot htxt hlargest hc) rfl rfl
  | text_cold htxt hrto hlargest hc hcold => exact .mk hrto (.cold htxt hlargest hc hcold) rfl rfl

theorem sent_of_run {self : conn.Conn B E} {built : output.Built} {now : U64}
    {out : conn.Conn B E} (run : SentRun iR iM eR eM self built now out) :
    output.Conn.sent iR iM eR eM self built now = ok out := by
  unfold output.Conn.sent
  match run with
  | .mk (f0 := f0) (f1 := f1) (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4)
      (moved := moved) (self5 := self5) (self6 := self6) (self7 := self7) (dataEnd := dataEnd) (endSeq := endSeq)
      (idle := idle) (timerChanged1 := timerChanged1) (timerChanged2 := timerChanged2)
      hrep hres hidle hend hkarn hfrec hskip hack hretrans hsf_cold
      (.mk (unsent := unsent) (moreText := moreText) (self8 := self8) (self9 := self9)
        hunsent harm hsettle hmore) =>
    have hde : built.plan.seq + built.plan.text = ok dataEnd := by
      match hend with | .plain _ hde | .syn_only _ _ hde _ _ | .with_fin _ _ hde _ _ _ _ _ => exact hde
    rw [hde, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (self.incarnation.resend, self.incarnation.agreed, self.incarnation.congestion,
        f0, sentRepairsFin self built.plan))).trans ?_
    · have unchanged {mode : congestion.Recovery}
          (recovery : self.incarnation.congestion.recovery = mode) :
          { self.incarnation.congestion with recovery := mode } = self.incarnation.congestion := by
        rw [← recovery]
      clear hres hidle hend hkarn hfrec hskip hack hretrans hsf_cold hunsent harm hsettle hmore
      by_cases before : built.plan.seq < self.incarnation.send.max
      · by_cases text : built.plan.text > 0#u64
        case' neg =>
          by_cases fin : ((built.plan.flags &&& arrive.FIN) != 0#u8) = true
          case neg =>
            simp only [before, text, fin, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
            cases hrep with
            | skip no_retx =>
              first
              | (simp only [before, text, and_self, not_true_eq_false] at no_retx; done)
              | simp [sentRepairsFin, sentRepairReady, *]
            | repaired cond added rep =>
              obtain rfl := Library.ok_inj (hde.symm.trans added)
              first
              | (simp [sentRepairCond, sentRepairReady, *] at cond; done)
              | simp [Aeneas.Std.bind_assoc, rep, sentRepairsFin, sentRepairReady, *]
            | retransmitted b t nr added mn rt =>
              obtain rfl := Library.ok_inj (hde.symm.trans added)
              first
              | (simp only [b, not_true_eq_false] at before; done)
              | (simp only [t, not_true_eq_false] at text; done)
              | (simp [sentRepairCond, sentRepairReady, *] at nr; done)
              | simp [Aeneas.Std.bind_assoc, mn, rt, sentRepairsFin, sentRepairReady, *]
          simp only [before, text, fin, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        all_goals
          by_cases pending : (self.flight.retry_end != 0#u64) = true
          · by_cases next : built.plan.seq < self.incarnation.send.next
            · by_cases window : self.incarnation.send.window > 0#u64
              · cases resend : self.incarnation.resend <;>
                  cases recovery : self.incarnation.congestion.recovery <;>
                  simp only [before, text, pending, next, window, resend, recovery, unchanged recovery, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
                all_goals
                  cases hrep with
                  | skip no_retx =>
                    first
                    | (simp only [before, text, and_self, not_true_eq_false] at no_retx; done)
                    | simp [sentRepairsFin, sentRepairReady, *]
                  | repaired cond added rep =>
                    obtain rfl := Library.ok_inj (hde.symm.trans added)
                    first
                    | (simp [sentRepairCond, sentRepairReady, *] at cond; done)
                    | simp [Aeneas.Std.bind_assoc, rep, sentRepairsFin, sentRepairReady, *]
                  | retransmitted b t nr added mn rt =>
                    obtain rfl := Library.ok_inj (hde.symm.trans added)
                    first
                    | (simp only [b, not_true_eq_false] at before; done)
                    | (simp only [t, not_true_eq_false] at text; done)
                    | (simp [sentRepairCond, sentRepairReady, *] at nr; done)
                    | simp [Aeneas.Std.bind_assoc, mn, rt, sentRepairsFin, sentRepairReady, *]
              · simp only [before, text, pending, next, window, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
                cases hrep with
                | skip no_retx =>
                  first
                  | (simp only [before, text, and_self, not_true_eq_false] at no_retx; done)
                  | simp [sentRepairsFin, sentRepairReady, *]
                | repaired cond added rep =>
                  obtain rfl := Library.ok_inj (hde.symm.trans added)
                  first
                  | (simp [sentRepairCond, sentRepairReady, *] at cond; done)
                  | simp [Aeneas.Std.bind_assoc, rep, sentRepairsFin, sentRepairReady, *]
                | retransmitted b t nr added mn rt =>
                  obtain rfl := Library.ok_inj (hde.symm.trans added)
                  first
                  | (simp only [b, not_true_eq_false] at before; done)
                  | (simp only [t, not_true_eq_false] at text; done)
                  | (simp [sentRepairCond, sentRepairReady, *] at nr; done)
                  | simp [Aeneas.Std.bind_assoc, mn, rt, sentRepairsFin, sentRepairReady, *]
            · simp only [before, text, pending, next, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
              cases hrep with
              | skip no_retx =>
                first
                | (simp only [before, text, and_self, not_true_eq_false] at no_retx; done)
                | simp [sentRepairsFin, sentRepairReady, *]
              | repaired cond added rep =>
                obtain rfl := Library.ok_inj (hde.symm.trans added)
                first
                | (simp [sentRepairCond, sentRepairReady, *] at cond; done)
                | simp [Aeneas.Std.bind_assoc, rep, sentRepairsFin, sentRepairReady, *]
              | retransmitted b t nr added mn rt =>
                obtain rfl := Library.ok_inj (hde.symm.trans added)
                first
                | (simp only [b, not_true_eq_false] at before; done)
                | (simp only [t, not_true_eq_false] at text; done)
                | (simp [sentRepairCond, sentRepairReady, *] at nr; done)
                | simp [Aeneas.Std.bind_assoc, mn, rt, sentRepairsFin, sentRepairReady, *]
          · simp only [before, text, pending, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
            cases hrep with
            | skip no_retx =>
              first
              | (simp only [before, text, and_self, not_true_eq_false] at no_retx; done)
              | simp [sentRepairsFin, sentRepairReady, *]
            | repaired cond added rep =>
              obtain rfl := Library.ok_inj (hde.symm.trans added)
              first
              | (simp [sentRepairCond, sentRepairReady, *] at cond; done)
              | simp [Aeneas.Std.bind_assoc, rep, sentRepairsFin, sentRepairReady, *]
            | retransmitted b t nr added mn rt =>
              obtain rfl := Library.ok_inj (hde.symm.trans added)
              first
              | (simp only [b, not_true_eq_false] at before; done)
              | (simp only [t, not_true_eq_false] at text; done)
              | (simp [sentRepairCond, sentRepairReady, *] at nr; done)
              | simp [Aeneas.Std.bind_assoc, mn, rt, sentRepairsFin, sentRepairReady, *]
      · simp only [before, ↓reduceIte, flight_has_retry_eq, flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        cases hrep with
        | skip no_retx =>
          first
          | (simp only [before, text, and_self, not_true_eq_false] at no_retx; done)
          | simp [sentRepairsFin, sentRepairReady, *]
        | repaired cond added rep =>
          obtain rfl := Library.ok_inj (hde.symm.trans added)
          first
          | (simp [sentRepairCond, sentRepairReady, *] at cond; done)
          | simp [Aeneas.Std.bind_assoc, rep, sentRepairsFin, sentRepairReady, *]
        | retransmitted b t nr added mn rt =>
          obtain rfl := Library.ok_inj (hde.symm.trans added)
          first
          | (simp only [b, not_true_eq_false] at before; done)
          | (simp only [t, not_true_eq_false] at text; done)
          | (simp [sentRepairCond, sentRepairReady, *] at nr; done)
          | simp [Aeneas.Std.bind_assoc, mn, rt, sentRepairsFin, sentRepairReady, *]
    rw [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (isNoResend self.incarnation.resend))).trans ?_
    · cases self.incarnation.resend <;> rfl
    rw [bind_ok, with_stage0_flight_eq self f0]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self1)).trans ?_
    · match hres with
      | .no_resend hno =>
        have none_ : isNoResend self.incarnation.resend = true :=
          (congrArg isNoResend hno).trans isNoResend_no
        simp only [none_, ↓reduceIte]
      | .resent_text hno htxt hrc => simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte, htxt, hrc]
      | .waits hno htxt hw => simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte, htxt, hw, bind_ok]
      | .resent_empty hno htxt hnw hrc => simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte, htxt, hnw, bind_ok, hrc]
    rw [bind_ok]; simp only [lift, bind_ok]
    have ⟨hidle_eq, his_eq⟩ : alive.Conn.idle_on iR iM eR eM self1 = ok idle ∧
        (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now else ok self1) = ok self2 := by
      match hidle with | .on hi hsent => exact ⟨hi, by simp [hsent]⟩ | .off hi => exact ⟨hi, by simp⟩
    rw [hidle_eq, bind_ok, his_eq, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self3, endSeq))).trans ?_
    · match hend with
      | .plain hsf _ => simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 from hsf, ↓reduceIte]
      | .syn_only hsf hfin _ hse he =>
        have hne := bne_eq_false_iff_eq.mpr hfin; simp only [sentHasFin, sentSynFin] at hne he; simp only [sentHasSyn, sentSynFin] at hse
        simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) ≠ 0#u8 from hsf, ↓reduceIte, bind_ok, hne, Bool.false_eq_true, hse, he]
      | .with_fin hsf hfin _ plen hrecord haf hse he =>
        have hne := bne_iff_ne.mpr hfin; simp only [sentHasFin, sentSynFin] at hne he; simp only [sentHasSyn, sentSynFin] at hse
        simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) ≠ 0#u8 from hsf, ↓reduceIte, bind_ok, hne, plen, hrecord, haf, hse, he]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self4)).trans ?_
    · match hkarn with
      | .karn hadv hk => simp only [bne_iff_ne.mpr hadv, ↓reduceIte, hk]
      | .skip heq => simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok, next_seq_step_eq self4 built.plan endSeq, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (sentMaxSeq self4 endSeq, f1))).trans ?_
    · cases hfrec with
      | kept none =>
        by_cases hgt : endSeq > self4.incarnation.send.max
        · have old : ¬ dataEnd > greater built.plan.seq self.incarnation.send.max :=
            fun fresh => none ⟨hgt, fresh⟩
          simp only [hgt, ↓reduceIte, max64_eq, bind_ok, old, sentMaxSeq]
        · simp only [hgt, ↓reduceIte, sentMaxSeq]
      | recorded hgt fresh hf2 =>
        simp only [hgt, ↓reduceIte, max64_eq, bind_ok, fresh, once_step_eq, hf2, sentMaxSeq]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok moved)).trans ?_
    · match hskip with
      | .skips skips moves => exact (ite_eq_left skips).trans moves
      | .stays stays => exact ite_eq_right (Bool.eq_false_iff.mp stays)
    rw [bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self5, timerChanged1))).trans ?_
    · match hack with
      | .no_ack haf => simp only [bne_eq_false_iff_eq.mpr haf, Bool.false_eq_true, ↓reduceIte]
      | .ack_syn haf hsf hof =>
        have hne := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hne
        simp only [bne_iff_ne.mpr haf, ↓reduceIte, ack_timer_step_eq, bind_ok, uncurry_apply_pair, hne]
        rw [sentSynAckFields_eq iR iM eR eM (sentPreOffered moved)
          built.plan.seq self.incarnation.send.max, bind_ok]
        simp only [uncurry_apply_pair, hof, bind_ok]
      | .ack haf hsf hof =>
        have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne
        simp only [bne_iff_ne.mpr haf, ↓reduceIte, ack_timer_step_eq, bind_ok, uncurry_apply_pair, hne, Bool.false_eq_true, hof]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (sentPack self6 (self6.early, timerChanged2)))).trans ?_
    · rw [needs_retrans_eq]
      by_cases hneed : sentNeedsRetrans self self5 built.plan endSeq = true
      · cases sent_retrans_mid_of_run iR iM eR eM hretrans hneed with
        | @mk rto selfMid hrto_ok hmid hself6_eq htc2_eq =>
          simp only [hneed, ↓reduceIte, hrto_ok, bind_ok]; rw [hself6_eq, htc2_eq]
          refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (sentPack selfMid selfMid.early))).trans ?_
          · cases hmid with
            | empty htxt => simp only [htxt, ↓reduceIte]; rfl
            | hot htxt hlargest hc =>
              have hne := bne_eq_false_iff_eq.mpr hc; simp only [sentColdPayloadMask] at hne
              simp only [htxt, ↓reduceIte, hlargest, bind_ok, hne, Bool.false_eq_true, uncurry_apply_pair]; rfl
            | cold htxt hlargest hc hcold =>
              have hne := bne_iff_ne.mpr hc; simp only [sentColdPayloadMask] at hne
              simp only [htxt, ↓reduceIte, hlargest, bind_ok, hne, hcold, uncurry_apply_pair]; rfl
          rw [bind_ok]; simp only [sentPack, uncurry_apply_pair]
          cases hcond : ((endSeq != built.plan.seq) &&
              (decide (self5.incarnation.timers.retransmit = seq.FAR) || decide (self.incarnation.send.max = self5.incarnation.send.una))) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [sent_arm_false_step_eq self self5 selfMid built.plan endSeq now rto timerChanged1 hcond, bind_ok]; rfl
          | true =>
            simp only [↓reduceIte]
            cases hfh : selfMid.incarnation.retrans.first_handoff with
            | None =>
              rw [bind_ok, uncurry_apply_pair, sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerChanged1 hcond .None false (Or.inl ⟨rfl, rfl, hfh⟩), bind_ok]; rfl
            | Deferred =>
              rw [bind_ok, uncurry_apply_pair, sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerChanged1 hcond .Deferred true (Or.inr ⟨rfl, rfl, hfh⟩), bind_ok]; rfl
      · have hnr := Bool.eq_false_iff.mpr hneed
        cases hretrans with
        | skip _ => simp only [hnr, Bool.false_eq_true, ↓reduceIte]; rfl
        | empty h1 _ _ => rw [h1] at hnr; cases hnr
        | text_hot htxt _ _ _ | text_cold htxt _ _ _ _ =>
          have h1 : sentNeedsRetrans self self5 built.plan endSeq = true := by simp [sentNeedsRetrans, htxt]
          rw [h1] at hnr; cases hnr
    rw [bind_ok]; simp only [sentPack, uncurry_apply_pair]; rw [conn_eta self6]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self7)).trans ?_
    · match hsf_cold with
      | .cold hsf htxt0 hctx hcold =>
        have hsf' := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hsf'
        simp only [hsf', ↓reduceIte, htxt0, bne_iff_ne.mpr hctx, hcold]
      | .skip (Or.inl hsf) =>
        have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
      | .skip (Or.inr (Or.inl htxt0)) =>
        cases (built.plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8) <;> simp only [Bool.false_eq_true, ↓reduceIte, htxt0]
      | .skip (Or.inr (Or.inr hctx)) =>
        cases (built.plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true => simp only [↓reduceIte]; by_cases htxt0 : built.plan.text = 0#u64
                  · simp only [htxt0, ↓reduceIte, bne_eq_false_iff_eq.mpr hctx, Bool.false_eq_true]
                  · simp only [htxt0, ↓reduceIte]
    rw [bind_ok, hunsent, bind_ok, waits_step_eq, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _)
      (?_ : _ = ok (sentPersist self7 built.plan unsent now timerChanged2))).trans ?_
    · sent_persist_step self7 built.plan unsent
    cases persistIs : sentPersist self7 built.plan unsent now timerChanged2 with | mk persistRow moved =>
    rw [persistIs] at harm hsettle
    dsimp only at harm hsettle
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self8)).trans ?_
    · match harm with | .on hi ha => simp only [hi, ↓reduceIte, ha] | .off hni => simp only [hni, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self9)).trans ?_
    · match hsettle with | .settle hc hs => simp only [hc, ↓reduceIte, hs, bind_ok] | .unchanged hnc => simp only [hnc, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9, moreText))).trans ?_
    · match hmore with
      | .has_unsent hpos hpd =>
        simp only [hpos, ↓reduceIte]
        refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.settings.nagle, match self9.settings.nagle with | .On => false | .Off => true))).trans ?_
        · cases self9.settings.nagle <;> rfl
        rw [bind_ok]; simp only [uncurry_apply_pair]; rw [with_nagle_eq self9, hpd, bind_ok]; rfl
      | .no_unsent hzero => simp only [hzero, ↓reduceIte]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    cases moreText with
    | true => simp [sentFinalRow, sentClearsOwes]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [flight_has_retry_eq, bind_ok]
      refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.incarnation.resend, match self9.incarnation.resend with | .No => true | _ => false))).trans ?_
      · cases self9.incarnation.resend <;> rfl
      rw [bind_ok]; simp only [uncurry_apply_pair]
      refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.incarnation.keep_alive_owed, match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true))).trans ?_
      · cases self9.incarnation.keep_alive_owed <;> rfl
      rw [bind_ok]; simp only [uncurry_apply_pair]
      refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.reset, match self9.reset with | .None => true | _ => false))).trans ?_
      · cases self9.reset <;> rfl
      rw [bind_ok]; simp only [uncurry_apply_pair]
      exact sent_final_owes_after_matches iR iM eR eM self9 _ _ _ _ rfl rfl rfl rfl

/-- The effect lemma of `Conn::sent`, the only proof that unfolds it. -/
theorem sent_effect (self : conn.Conn B E) (built : output.Built) (now : U64)
    (out : conn.Conn B E) :
    output.Conn.sent iR iM eR eM self built now = ok out ↔
      SentRun iR iM eR eM self built now out :=
  ⟨sent_to_run iR iM eR eM, sent_of_run iR iM eR eM⟩

/-- `SentRun` is deterministic. -/
theorem SentRun.det {self : conn.Conn B E} {built : output.Built} {now : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : SentRun iR iM eR eM self built now r1)
    (h2 : SentRun iR iM eR eM self built now r2) : r1 = r2 := by
  have e1 := sent_of_run iR iM eR eM h1
  have e2 := sent_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

end TcpEffect
