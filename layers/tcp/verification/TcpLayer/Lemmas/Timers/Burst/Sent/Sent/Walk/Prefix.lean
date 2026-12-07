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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentStep6Idle
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Output.Sent

/-! # TcpLayerTopTimersBurstSent: the walk prefix of sent: last send and retry fields -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

private def sentTupOfConn {B E : Type} (c : conn.Conn B E) (tc : Bool) : SentTup B E :=
  (c.incarnation.state, c.incarnation.ack_owed, c.incarnation.idle, c.incarnation.resend,
   c.incarnation.keep_alive_owed, c.incarnation.ts_recent, c.incarnation.cold_mask,
   c.incarnation.has_rx_ack_window, c.incarnation.last_rx_ack_window, c.incarnation.last_ack_sent,
   c.incarnation.last_send, c.incarnation.ends, c.incarnation.tx_base_sum, c.incarnation.tx_max_len,
   c.incarnation.agreed, c.incarnation.timers.retransmit, c.incarnation.timers.persist,
   c.incarnation.timers.time_wait, c.incarnation.timers.ack, c.incarnation.timers.idle,
   c.incarnation.timers.wake, c.incarnation.send, c.incarnation.recv, c.incarnation.congestion,
   c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.rtt_config, c.incarnation.opened,
   c.incarnation.isn, c.incarnation.probes_unanswered, c.incarnation.probe_answered,
   c.incarnation.tw_at_far, c.incarnation.last_heard, c.incarnation.keep_alive_from,
   c.incarnation.last_keep_alive, c.incarnation.outstanding_since, c.incarnation.keep_alive_at,
   c.incarnation.user_timeout_at, c.incarnation.soft_error, c.incarnation.retrans,
   c.incarnation.karn, c.incarnation.challenge, c.incarnation.ecn, c.incarnation.send_cold,
   c.incarnation.recv_cold, c.incarnation.cc, c.incarnation.isn_chosen_at, c.recovery_exit,
   c.settings, c.owes, c.changed, c.now, c.bound, c.reset, c.generation, c.reports, c.reopen,
   c.sacked, c.send_buffer, c.recv_buffer, c.early, tc)

private theorem tupToConn_sentTupOfConn {B E : Type} (c : conn.Conn B E) (tc : Bool) :
    tupToConn (sentTupOfConn c tc) = c := rfl

private theorem sentTupChanged_sentTupOfConn {B E : Type} (c : conn.Conn B E) (tc : Bool) :
    sentTupChanged (sentTupOfConn c tc) = tc := rfl

private theorem tup_ite_ok_eq {α : Type} (c : Bool) (x y : α) :
    (if c then ok x else ok y) = ok (if c then x else y) := by cases c <;> rfl

private theorem tup_if_ok_eq {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then ok x else ok y) = ok (if c then x else y) := by by_cases h : c <;> simp [h]

private theorem tup_ite_pair_ok_eq {α β : Type} (c : Bool) (x1 y1 : α) (x2 y2 : β) :
    (if c then ok (x1, x2) else ok (y1, y2)) = ok (if c then (x1, x2) else (y1, y2)) := by
  cases c <;> rfl

private theorem tup_decide_not_eq_not (b : Bool) : decide (¬ (b = true)) = !b := by cases b <;> rfl

private theorem tup_una_since_step_eq (c1 c2 : Prop) [Decidable c1] [Decidable c2] (a b : U64) :
    (if c1 then (if c2 then ok a else ok b) else ok b) =
    ok (if c1 then (if c2 then a else b) else b) := by
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp [h1, h2]

private theorem tup_none_retrans_step_eq {α β : Type} (c : Bool) (now r1 : U64) (r2 : U8)
    (r3 : Bool) (fh : α) (ecn : β) :
    (do
      let (i57, i58, b16) ← if c then ok (now, 0#u8, false) else ok (r1, r2, r3)
      ok (i57, i58, fh, b16, ecn)) =
    ok (if c then now else r1, if c then 0#u8 else r2, fh, if c then false else r3, ecn) := by
  cases c with
  | true => simp only [↓reduceIte, bind_ok]; rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl

private theorem tup_text_persist_step_eq {B E : Type} (selfCold : conn.Conn B E) (timerChanged : Bool) :
    (if selfCold.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
     else ok (selfCold.incarnation.timers.persist, timerChanged)) =
    ok (TcpEffect.sentTextPersist selfCold, TcpEffect.sentTextTimerChanged selfCold timerChanged) := by
  unfold TcpEffect.sentTextPersist TcpEffect.sentTextTimerChanged
  cases selfCold.incarnation.timers.persist != seq.FAR <;> rfl

private theorem tup_final_owes_after_matches {B E : Type}
    (self9 : conn.Conn B E) (moreText b8 b9 b10 b11 : Bool)
    (hb8 : b8 = match self9.incarnation.send.fin with | .None => true | _ => false)
    (hb9 : b9 = match self9.incarnation.resend with | .No => true | _ => false)
    (hb10 : b10 = match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true)
    (hb11 : b11 = match self9.reset with | .None => true | _ => false) :
    (if ((((((¬ self9.incarnation.ack_owed) && (¬ moreText)) && b8) && b9) &&
          (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss)
      then ok { self9 with
          incarnation := { self9.incarnation with
            resend := self9.incarnation.resend, keep_alive_owed := self9.incarnation.keep_alive_owed,
            send := { self9.incarnation.send with fin := self9.incarnation.send.fin } },
          owes := false, reset := self9.reset }
      else ok { self9 with
          incarnation := { self9.incarnation with
            resend := self9.incarnation.resend, keep_alive_owed := self9.incarnation.keep_alive_owed,
            send := { self9.incarnation.send with fin := self9.incarnation.send.fin } },
          reset := self9.reset }) =
    ok (TcpEffect.sentFinalRow self9 moreText) := by
  subst hb8 hb9 hb10 hb11
  unfold TcpEffect.sentFinalRow TcpEffect.sentClearsOwes
  simp only [tup_decide_not_eq_not]
  exact tup_ite_ok_eq _ _ _

private def sentTupArm {B E : Type}
    (self self5 selfMid : conn.Conn B E) (plan : output.Plan)
    (endSeq now rto : U64) (timerMid : Bool) :
    Result (U64 × conn.Sending × conn.RetransLimits × conn.EcnState × Bool) :=
  if (endSeq != plan.seq) && ((self5.incarnation.timers.retransmit =
    seq.FAR) || (self.incarnation.send.max = self5.incarnation.send.una))
  then
    do
    let (fh, first_deferred) ←
      match selfMid.incarnation.retrans.first_handoff with
      | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
      | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
    let wireSince ←
      if self.incarnation.send.max = selfMid.incarnation.send.una then
        if endSeq > self.incarnation.send.max then ok now else ok selfMid.incarnation.retrans.una_since
      else ok selfMid.incarnation.retrans.una_since
    let (i50, i51, fh1, b16, es3) ←
      if first_deferred then do
        let fh2 ← if endSeq > self.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
        ok (selfMid.incarnation.retrans.retry_since, selfMid.incarnation.retrans.retransmissions,
          fh2, selfMid.incarnation.retrans.r1_advised, selfMid.incarnation.ecn)
      else do
        let (i52, i53, b17) ←
          if ((selfMid.incarnation.timers.retransmit = seq.FAR) || selfMid.incarnation.ecn.timer_hold) &&
              (self.incarnation.send.max = selfMid.incarnation.send.una)
          then ok (now, 0#u8, false)
          else ok (selfMid.incarnation.retrans.retry_since, selfMid.incarnation.retrans.retransmissions,
            selfMid.incarnation.retrans.r1_advised)
        ok (i52, i53, fh, b17, selfMid.incarnation.ecn)
    let (es4, at1) ←
      if first_deferred then do
        let i52 ← if es3.timer_hold then ok selfMid.incarnation.timers.retransmit
          else ok (core.num.U64.saturating_add now rto)
        ok (es3, i52)
      else do
        let at2 ← lift (core.num.U64.saturating_add now rto)
        ok (es3, at2)
    let (i52, b17) ←
      if ((selfMid.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
          (at1 > selfMid.incarnation.timers.retransmit)
      then ok (at1, true)
      else ok (selfMid.incarnation.timers.retransmit, timerMid)
    ok (i52, selfMid.incarnation.send,
      { selfMid.incarnation.retrans with
        una_since := wireSince, retry_since := i50, retransmissions := i51,
        first_handoff := fh1, r1_advised := b16 }, es4, b17)
  else do
    let (i50, b16) ←
      if ((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) && (plan.seq < self.incarnation.send.max)
      then do
        let at1 ← lift (core.num.U64.saturating_add now rto)
        if at1 > selfMid.incarnation.timers.retransmit then ok (at1, true)
        else ok (selfMid.incarnation.timers.retransmit, timerMid)
      else ok (selfMid.incarnation.timers.retransmit, timerMid)
    ok (i50, selfMid.incarnation.send, selfMid.incarnation.retrans, selfMid.incarnation.ecn, b16)

private theorem sentTupStep_of_arm {B E : Type}
    {self self5 selfMid : conn.Conn B E} {plan : output.Plan}
    {endSeq now rto : U64} {timerMid : Bool} :
    (do
      let (i49, s7, rl2, es2, b15) ←
        sentTupArm self self5 selfMid plan endSeq now rto timerMid
      ok (selfMid.incarnation.state, selfMid.incarnation.ack_owed,
        selfMid.incarnation.idle, selfMid.incarnation.resend,
        selfMid.incarnation.keep_alive_owed, selfMid.incarnation.ts_recent,
        selfMid.incarnation.cold_mask, selfMid.incarnation.has_rx_ack_window,
        selfMid.incarnation.last_rx_ack_window, selfMid.incarnation.last_ack_sent,
        selfMid.incarnation.last_send, selfMid.incarnation.ends, selfMid.incarnation.tx_base_sum,
        selfMid.incarnation.tx_max_len, selfMid.incarnation.agreed, i49,
        selfMid.incarnation.timers.persist, selfMid.incarnation.timers.time_wait,
        selfMid.incarnation.timers.ack, selfMid.incarnation.timers.idle,
        selfMid.incarnation.timers.wake, s7, selfMid.incarnation.recv, selfMid.incarnation.congestion,
        selfMid.incarnation.rtt, selfMid.incarnation.min_rtt_sample, selfMid.incarnation.rtt_config,
        selfMid.incarnation.opened, selfMid.incarnation.isn,
        selfMid.incarnation.probes_unanswered, selfMid.incarnation.probe_answered,
        selfMid.incarnation.tw_at_far, selfMid.incarnation.last_heard,
        selfMid.incarnation.keep_alive_from, selfMid.incarnation.last_keep_alive,
        selfMid.incarnation.outstanding_since, selfMid.incarnation.keep_alive_at,
        selfMid.incarnation.user_timeout_at, selfMid.incarnation.soft_error, rl2,
        selfMid.incarnation.karn, selfMid.incarnation.challenge, es2, selfMid.incarnation.send_cold,
        selfMid.incarnation.recv_cold, selfMid.incarnation.cc, selfMid.incarnation.isn_chosen_at,
        selfMid.recovery_exit, selfMid.settings, selfMid.owes, selfMid.changed, selfMid.now,
        selfMid.bound, selfMid.reset, selfMid.generation, selfMid.reports, selfMid.reopen,
        selfMid.sacked, selfMid.send_buffer, selfMid.recv_buffer, selfMid.early, b15)) =
      ok (sentTupOfConn (TcpEffect.sentArmRow self self5 selfMid plan endSeq now rto timerMid)
        (TcpEffect.sentArmFields self self5 selfMid plan endSeq now rto timerMid).timerChanged) := by
  have harm : sentTupArm self self5 selfMid plan endSeq now rto timerMid =
      ok ((TcpEffect.sentArmFields self self5 selfMid plan endSeq now rto timerMid).retransAt,
        selfMid.incarnation.send,
        (TcpEffect.sentArmFields self self5 selfMid plan endSeq now rto timerMid).retrans,
        selfMid.incarnation.ecn,
        (TcpEffect.sentArmFields self self5 selfMid plan endSeq now rto timerMid).timerChanged) := by
    unfold sentTupArm TcpEffect.sentArmFields
    cases hcond : ((endSeq != plan.seq) &&
        (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
          decide (self.incarnation.send.max = self5.incarnation.send.una))) with
    | true =>
      simp only [hcond, ↓reduceIte]
      cases hfh : selfMid.incarnation.retrans.first_handoff with
      | None =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift]
        rw [tup_una_since_step_eq, bind_ok, tup_none_retrans_step_eq, bind_ok]
        simp only [uncurry_apply_pair, bind_ok, tup_decide_not_eq_not]
        rw [tup_ite_pair_ok_eq, bind_ok]
        cases ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) || selfMid.incarnation.ecn.timer_hold) &&
            decide (self.incarnation.send.max = selfMid.incarnation.send.una)) <;>
          cases (decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
            decide (core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit) <;>
          rfl
      | Deferred =>
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
        rw [tup_una_since_step_eq, bind_ok, tup_if_ok_eq, bind_ok]
        simp only [uncurry_apply_pair, bind_ok]
        rw [tup_ite_ok_eq, bind_ok]
        simp only [uncurry_apply_pair, bind_ok, tup_decide_not_eq_not]
        rw [tup_ite_pair_ok_eq, bind_ok]
        cases (decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
          decide ((if selfMid.incarnation.ecn.timer_hold then selfMid.incarnation.timers.retransmit
            else core.num.U64.saturating_add now rto) > selfMid.incarnation.timers.retransmit) <;>
          rfl
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      cases ((endSeq != plan.seq) && decide (plan.seq = self5.incarnation.send.una)) &&
          decide (plan.seq < self.incarnation.send.max) with
      | true =>
        simp only [↓reduceIte]
        by_cases hat : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit <;>
          (simp only [hat, ↓reduceIte, bind_ok]; rfl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl
  rw [harm, bind_ok]
  simp only [uncurry_apply_pair]
  rfl

private theorem sentTupStep_of_retrans_run {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {self self5 self6 : conn.Conn B E} {plan : output.Plan}
    {endSeq now : U64} {tc1 tc2 : Bool}
    (h : TcpEffect.SentRetransRun iR iM eR eM self self5 plan endSeq now tc1 self6 tc2) :
    sentTupStep iR iM eR eM self5 plan endSeq self.incarnation.send.max now tc1 =
      ok (sentTupOfConn self6 tc2) := by
  unfold sentTupStep
  cases h with
  | skip hnr =>
    have hnr' : ((plan.text > 0#u64 || ((endSeq != plan.seq) &&
        ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (self.incarnation.send.max = self5.incarnation.send.una)))) ||
        (((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
          (plan.seq < self.incarnation.send.max))) = false := by
      simpa [TcpEffect.sentNeedsRetrans] using hnr
    simp only [hnr', Bool.false_eq_true, ↓reduceIte, sentTupOfConn]
  | empty hneed htxt hrto =>
    have hneed' : ((plan.text > 0#u64 || ((endSeq != plan.seq) &&
        ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (self.incarnation.send.max = self5.incarnation.send.una)))) ||
        (((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
          (plan.seq < self.incarnation.send.max))) = true := by
      simpa [TcpEffect.sentNeedsRetrans] using hneed
    rw [ite_eq_left hneed']
    simp only [↓reduceIte, hrto, bind_ok, htxt, uncurry_apply_pair]
    exact sentTupStep_of_arm
  | @text_hot rto largest htxt hrto hlargest hc =>
    have hneed' : ((plan.text > 0#u64 || ((endSeq != plan.seq) &&
        ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (self.incarnation.send.max = self5.incarnation.send.una)))) ||
        (((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
          (plan.seq < self.incarnation.send.max))) = true := by simp [htxt]
    have hc_f : (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED) != 0#u8) = false := by
      simpa [TcpEffect.sentColdPayloadMask] using bne_eq_false_iff_eq.mpr hc
    rw [ite_eq_left hneed']
    simp only [↓reduceIte, hrto, bind_ok, htxt, hlargest, lift, hc_f, Bool.false_eq_true]
    erw [tup_text_persist_step_eq (TcpEffect.sentWithLargest self5 largest) tc1, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
    refine Eq.trans ?_
      (sentTupStep_of_arm (self := self) (self5 := self5)
      (selfMid := TcpEffect.sentTextRow (TcpEffect.sentWithLargest self5 largest) now)
      (plan := plan) (endSeq := endSeq) (now := now) (rto := rto)
      (timerMid := TcpEffect.sentTextTimerChanged (TcpEffect.sentWithLargest self5 largest) tc1))
    simp only [sentTupArm, lift, bind_ok, uncurry_apply_pair]
    rfl
  | @text_cold rto largest selfCold htxt hrto hlargest hc hcold =>
    have hneed' : ((plan.text > 0#u64 || ((endSeq != plan.seq) &&
        ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (self.incarnation.send.max = self5.incarnation.send.una)))) ||
        (((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
          (plan.seq < self.incarnation.send.max))) = true := by simp [htxt]
    have hc_t : (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED) != 0#u8) = true := by
      simpa [TcpEffect.sentColdPayloadMask] using bne_iff_ne.mpr hc
    rw [ite_eq_left hneed']
    simp only [↓reduceIte, hrto, bind_ok, htxt, hlargest, lift, hc_t, hcold]
    erw [tup_text_persist_step_eq selfCold tc1, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
    refine Eq.trans ?_
      (sentTupStep_of_arm (self := self) (self5 := self5)
      (selfMid := TcpEffect.sentTextRow selfCold now)
      (plan := plan) (endSeq := endSeq) (now := now) (rto := rto)
      (timerMid := TcpEffect.sentTextTimerChanged selfCold tc1))
    simp only [sentTupArm, lift, bind_ok, uncurry_apply_pair]
    rfl

private theorem sentAfterTuple_of_runs {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {self6 self7 out : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64} {idle tc2 : Bool}
    (hsf_cold : TcpEffect.SentSynFinColdRun iR iM eR eM self6 plan prevMax endSeq now self7)
    (htail : TcpEffect.SentTailRun iR iM eR eM self7 now idle tc2 out) :
    sentAfterTuple iR iM eR eM self6 plan (plan.flags &&& (arrive.SYN ||| arrive.FIN))
      prevMax endSeq now idle tc2 = ok out := by
  unfold sentAfterTuple
  have hcold_eq : (if (plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8 then
      if plan.text = 0#u64 then
        if (self6.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
          output.Conn.sent_cold iR iM eR eM self6 plan prevMax endSeq now
        else ok self6
      else ok self6
    else ok self6) = ok self7 := by
    cases hsf_cold with
    | cold hsf htxt0 hctx hcold =>
      have hsf' := bne_iff_ne.mpr hsf; simp only [TcpEffect.sentSynFin] at hsf'
      simp only [hsf', ↓reduceIte, htxt0, bne_iff_ne.mpr hctx, hcold]
    | skip hsk =>
      rcases hsk with hsf | htxt0 | hctx
      · have hne := bne_eq_false_iff_eq.mpr hsf; simp only [TcpEffect.sentSynFin] at hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      · cases ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, htxt0]
      · cases ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          by_cases htxt0 : plan.text = 0#u64
          · simp only [htxt0, ↓reduceIte, bne_eq_false_iff_eq.mpr hctx, Bool.false_eq_true]
          · simp only [htxt0, ↓reduceIte]
  rw [hcold_eq, bind_ok]
  match htail with
  | .mk (unsent := unsent) (persistTimer := persistTimer) (timerChanged3 := timerChanged3)
      (moreText := moreText) (self8 := self8) (self9 := self9)
      hunsent hpersist harm hsettle hmore =>
    rw [hunsent, bind_ok]
    have hpers_eq : (if (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) then
          if self7.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self7.incarnation.timers.persist, tc2)
        else if self7.incarnation.timers.persist = seq.FAR then do
          let delay ← output.Conn.persist_ms iR iM eR eM self7
          ok (core.num.U64.saturating_add now delay, true)
        else ok (self7.incarnation.timers.persist, tc2)) = ok (persistTimer, timerChanged3) := by
      cases hpersist with
      | arm hpa hpMs =>
        simp only [TcpEffect.sentNeedsPersistArm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpa
        obtain ⟨hc1, hc2⟩ := hpa
        simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2, hpMs, bind_ok]
      | no_arm hna =>
        cases hc1 : decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) with
        | true =>
          by_cases hpf : self7.incarnation.timers.persist = seq.FAR <;>
            simp [hc1, hpf, bne_iff_ne, TcpEffect.sentPersistNoArm, TcpEffect.sentPersistNoArmChanged]
        | false =>
          have hpf : self7.incarnation.timers.persist ≠ seq.FAR := by
            intro he; simp [TcpEffect.sentNeedsPersistArm, hc1, he] at hna
          simp [hc1, hpf, TcpEffect.sentPersistNoArm, TcpEffect.sentPersistNoArmChanged]
    rw [hpers_eq, bind_ok]; simp only [uncurry_apply_pair]
    have harm_eq : (if idle then alive.Conn.arm_idle iR iM eR eM
        { self7 with incarnation.timers.persist := persistTimer }
      else ok { self7 with incarnation.timers.persist := persistTimer }) = ok self8 := by
      cases harm with
      | on hi ha => simp only [hi, ↓reduceIte, ha]
      | off hni => simp only [hni, Bool.false_eq_true, ↓reduceIte]
    rw [harm_eq, bind_ok]
    have hsettle_eq : (if timerChanged3 then do
        let timers ← conn.Timers.settle self8.incarnation.timers
        ok { self8 with incarnation.timers := timers }
      else ok self8) = ok self9 := by
      cases hsettle with
      | settle hc hs => simp only [hc, ↓reduceIte, hs, bind_ok]
      | unchanged hnc => simp only [hnc, Bool.false_eq_true, ↓reduceIte]
    rw [hsettle_eq, bind_ok]
    have hmore_eq : (if unsent > 0#u64 then do
        let (n, b8) ← match self9.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self9.incarnation.timers.persist self9.now
        ok ({ self9 with settings := { self9.settings with nagle := n } },
          (((unsent >= self9.incarnation.agreed.send_mss) || b8) ||
          (self9.incarnation.send.next = self9.incarnation.send.una)) || b9)
      else ok (self9, false)) = ok (self9, moreText) := by
      cases hmore with
      | has_unsent hpos hpd =>
        simp only [hpos, ↓reduceIte]
        have hnag_step : (match self9.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)) =
            ok (self9.settings.nagle, match self9.settings.nagle with | .On => false | .Off => true) := by
          cases self9.settings.nagle <;> rfl
        rw [hnag_step, bind_ok]
        simp only [uncurry_apply_pair, hpd, bind_ok]
        have hn_id : { self9 with settings := { self9.settings with nagle := self9.settings.nagle } } = self9 := rfl
        rw [hn_id]
        rfl
      | no_unsent hzero =>
        simp only [hzero, ↓reduceIte]
    erw [hmore_eq, bind_ok]
    simp only [uncurry_apply_pair]
    have final := tup_final_owes_after_matches self9 moreText _ _ _ _ rfl rfl rfl rfl
    cases hfin : self9.incarnation.send.fin <;>
      cases hres : self9.incarnation.resend <;>
      cases hka : self9.incarnation.keep_alive_owed <;>
      cases hrst : self9.reset <;>
      simpa only [hfin, hres, hka, hrst, bind_ok, uncurry_apply_pair] using final

open Classical in
theorem sent_walk_prefix_karn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 : conn.Conn B E)
      (idle tc1 : Bool) (end1 next1 max1 : U64) (tup : SentTup B E)
    (_hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } })
    (_hs1_keeps :
      (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First))
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (_hs2_lka : self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive)
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup)
    (_remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) c.incarnation.send.max end1 now idle
      (sentTupChanged tup) = ok c1)
    (_hs1_cold : self1.incarnation.send_cold.largest_flight_segment =
        c.incarnation.send_cold.largest_flight_segment ∧
      self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
      self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
      self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd)
    (_hs4_karn : self4.incarnation.karn =
      if end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off then
        if built.plan.seq.val < c.incarnation.send.max.val then
          { c.incarnation.karn with active := false }
        else if c.incarnation.karn.active = false then
          { seq := end1, sent_at := now, active := true }
        else c.incarnation.karn
      else c.incarnation.karn)
    (_hs1_cong : ResentCongKeep c self1), P) : P := by
  match (TcpEffect.sent_effect iR iM eR eM c built now c1).mp h with
  | .mk (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6) (endSeq := end1) (idle := idle)
      (timerChanged1 := tc1) (timerChanged2 := tc2)
      hres_run hidle_run hend_run hkarn_run hack_run hretrans_run hsf_cold_run htail_run =>
    -- Step 1: `resent`
    let r0 := c.incarnation.resend
    let b0 := decide (c.incarnation.resend = .No)
    have hr0_eq : r0 = c.incarnation.resend := rfl
    have hb0_iff : b0 = true ↔ c.incarnation.resend = conn.Resend.No := by simp [b0]
    have hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
        else do
          let self2 ←
            if built.plan.text > 0#u64 then
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
            else do
              let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
              if kept then ok { c with incarnation.resend := r0 }
              else
                output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                  built.plan.seq built.plan.text c.incarnation.send.max
          ok (self2, built.plan)) = ok (self1, built.plan) := by
      cases hres_run with
      | no_resend hno =>
        have hbt : (b0 = true) = true := by simp [b0, hno]
        have hce : { c with incarnation.resend := r0 } = c := rfl
        simp only [hbt, ↓reduceIte, hce]
      | resent_text hno htxt hrc =>
        have hbf : (b0 = true) = false := by simp [b0, hno]
        have hce : { c with incarnation.resend := r0 } = c := rfl
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hce, htxt, hrc, bind_ok]
      | waits hno htxt hw =>
        have hbf : (b0 = true) = false := by simp [b0, hno]
        have hce : { c with incarnation.resend := r0 } = c := rfl
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hce, htxt, hw, bind_ok]
      | resent_empty hno htxt hnw hrc =>
        have hbf : (b0 = true) = false := by simp [b0, hno]
        have hce : { c with incarnation.resend := r0 } = c := rfl
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hce, htxt, hnw, bind_ok, hrc]
    have hs1_cold := sent_resent_cold iR iM eR eM c self1 built built.plan r0 b0 hr0_eq hs1
    have hs1_cong := sent_resent_cong iR iM eR eM c self1 built built.plan r0 b0 hr0_eq hs1
    obtain ⟨_, hs1_eq, hs1_keeps, hs1_resend, hs1_cur⟩ :=
      sent_resent_facts iR iM eR eM c self1 built built.plan r0 b0 hr0_eq hb0_iff hs1
    -- Step 2: `idle_on` + `idle_sent`
    have hidle_on : alive.Conn.idle_on iR iM eR eM self1 = ok idle := by
      cases hidle_run with | on hi _ => exact hi | off hi => exact hi
    have hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On := by
      simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at hidle_on
      rw [hs1_eq] at hidle_on
      cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> obtain rfl := ok_inj hidle_on <;> simp
    have hs2 : (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now
        else ok self1) = ok self2 := by
      cases hidle_run with
      | on _ hsent => simpa using hsent
      | off _ => rfl
    have hs2_facts := sent_idle_facts iR iM eR eM c self1 self2 built now idle hs1_eq hidle_iff hs2
    obtain ⟨hs2_eq, hs2_ka, hs2_idle, hs2_lka⟩ := hs2_facts
    -- Step 3: `end` + `after_fin_sent`
    have hs3 : (if (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 then do
          let end1 ← built.plan.seq + built.plan.text
          ok (self2, end1)
        else do
          let self4 ←
            if (core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) != 0#u64) = true
            then do
              let i3 ← built.plan.seq + built.plan.text
              output.Conn.after_fin_sent iR iM eR eM
                { self2 with incarnation.send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } }
            else ok self2
          let i3 ← built.plan.seq + built.plan.text
          let i4 ← i3 + core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
          let end1 ← i4 + core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
          ok (self4, end1)) = ok (self3, end1) := by
      cases hend_run with
      | plain hsf he =>
        have hsf0 : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := hsf
        simp only [hsf0, ↓reduceIte, he, bind_ok]
      | syn_only hsf hfin hte hse he =>
        have hsf_ne : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := hsf
        have hfin0 : (core.convert.num.FromU64Bool.from
            (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) != 0#u64) = false := by
          simpa [TcpEffect.sentHasFin, TcpEffect.sentSynFin] using bne_eq_false_iff_eq.mpr hfin
        simp only [hsf_ne, ↓reduceIte, hfin0, Bool.false_eq_true, bind_ok]
        change (do
          let i3 ← built.plan.seq + built.plan.text
          let i4 ← i3 + TcpEffect.sentHasSyn built.plan
          let end1 ← i4 + TcpEffect.sentHasFin built.plan
          ok (self2, end1)) = ok (self2, end1)
        rw [hte, bind_ok, hse, bind_ok, he, bind_ok]
      | with_fin hsf hfin hte haf hse he =>
        have hsf_ne : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := hsf
        have hfin_ne : (core.convert.num.FromU64Bool.from
            (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) != 0#u64) = true := by
          simpa [TcpEffect.sentHasFin, TcpEffect.sentSynFin] using bne_iff_ne.mpr hfin
        simp only [hsf_ne, ↓reduceIte, hfin_ne]
        change (do
          let self4 ← do
            let i3 ← built.plan.seq + built.plan.text
            output.Conn.after_fin_sent iR iM eR eM
              { self2 with incarnation.send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } }
          let i3 ← built.plan.seq + built.plan.text
          let i4 ← i3 + TcpEffect.sentHasSyn built.plan
          let end1 ← i4 + TcpEffect.sentHasFin built.plan
          ok (self4, end1)) = ok (self3, end1)
        rw [hte, bind_ok, haf, bind_ok, bind_ok, hse, bind_ok, he, bind_ok]
    have hs3_facts := sent_end_facts iR iM eR eM c self1 self2 self3 built end1 hs1_eq hs2_eq hs3
    obtain ⟨hs3_eq, hs3_st, hs3_reopen, hend1_v, hend1_ne, hs3_established, hs3_fin⟩ := hs3_facts
    -- Step 4: `sent_karn`
    have hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn } := by
      cases hkarn_run with
      | karn _ _ hk => exact sent_karn_fields iR iM eR eM self3 self4 _ _ _ _ hk
      | skip _ => rfl
    have hs4_karn : self4.incarnation.karn =
        if end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off then
          if built.plan.seq.val < c.incarnation.send.max.val then
            { c.incarnation.karn with active := false }
          else if c.incarnation.karn.active = false then
            { seq := end1, sent_at := now, active := true }
          else c.incarnation.karn
        else c.incarnation.karn := by
      have hk3 : self3.incarnation.karn = c.incarnation.karn := by rw [hs3_eq, hs2_eq, hs1_eq]
      have hst3 : self3.incarnation.agreed.stamps = c.incarnation.agreed.stamps := by
        rw [hs3_eq, hs2_eq, hs1_eq]
      cases hkarn_run with
      | karn hadv hst hk =>
        have hcond' : end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off :=
          ⟨hadv, hst3 ▸ hst⟩
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hk
        obtain rfl := ok_inj hk
        simp only [hcond', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        by_cases hlt : built.plan.seq.val < c.incarnation.send.max.val
        · simp only [hlt, ↓reduceIte, hk3]
        · simp only [hlt, ↓reduceIte]
          by_cases ha : c.incarnation.karn.active = false
          · simp only [hk3, hst3, ha, hcond'.2, and_self, ↓reduceIte]
          · simp only [hk3, hst3, ha, Bool.not_eq_false, Bool.true_eq_false, false_and, ↓reduceIte]
      | skip hsk =>
        have hn : ¬ (end1 ≠ built.plan.seq ∧ c.incarnation.agreed.stamps = .Off) := by
          rintro ⟨h1, h2⟩
          rcases hsk with heq | hst
          · exact h1 heq
          · rw [hst3, h2] at hst; cases hst
        simp only [hn, ↓reduceIte, hk3]
    -- Step 5: `next` / `max` + `ACK` / `offer_window` / `offered`
    set next1 : U64 := TcpEffect.sentNextSeq self4 built.plan end1
    set max1 : U64 := TcpEffect.sentMaxSeq self4 end1
    have hnext1_v : next1.val =
        if end1 = built.plan.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val := by
      have hsn : self4.incarnation.send.next = c.incarnation.send.next := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      dsimp only [next1, TcpEffect.sentNextSeq]; rw [hsn]
      by_cases advances : ((end1 != built.plan.seq) && decide (end1 > c.incarnation.send.next)) = true
      · simp only [advances, ↓reduceIte]
        obtain ⟨used, ahead⟩ := (Bool.and_eq_true _ _).mp advances
        rw [ite_eq_right (bne_iff_ne.mp used)]
        have : c.incarnation.send.next.val < end1.val := of_decide_eq_true ahead
        exact (Nat.max_eq_left (Nat.le_of_lt this)).symm
      · have advances_f : ((end1 != built.plan.seq) && decide (end1 > c.incarnation.send.next)) = false :=
          Bool.eq_false_iff.mpr advances
        simp only [advances_f, Bool.false_eq_true, ↓reduceIte]
        by_cases empty : end1 = built.plan.seq
        · rw [ite_eq_left empty]
        · rw [ite_eq_right empty]
          have ahead : ¬ c.incarnation.send.next < end1 := by
            intro greater
            apply advances
            exact (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr empty, decide_eq_true greater⟩
          exact (Nat.max_eq_right (Nat.le_of_not_gt ahead)).symm
    have hmax1_v : max1.val = max end1.val c.incarnation.send.max.val := by
      have hsm : self4.incarnation.send.max = c.incarnation.send.max := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      dsimp only [max1, TcpEffect.sentMaxSeq]; rw [hsm]
      by_cases hgt : end1 > c.incarnation.send.max
      · simp only [hgt, ↓reduceIte]; have : c.incarnation.send.max.val < end1.val := hgt; omega
      · simp only [hgt, ↓reduceIte]; have : ¬ c.incarnation.send.max.val < end1.val := hgt; omega
    have hs5_facts : self5 = { self4 with
          incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
          incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
          incarnation.send := { self4.incarnation.send with next := next1, max := max1 },
          incarnation.recv := self5.incarnation.recv, incarnation.send_cold := { self4.incarnation.send_cold with
            first_syn_ack := self5.incarnation.send_cold.first_syn_ack } } ∧
        ((built.plan.flags &&& arrive.ACK) ≠ 0#u8 → self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR) ∧
        ((built.plan.flags &&& arrive.ACK) = 0#u8 → self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
          self5.incarnation.recv = c.incarnation.recv) := by
      cases hack_run with
      | no_ack hack_0 =>
        exact ⟨by cases self4; rfl, fun hne => absurd hack_0 hne,
          fun _ => ⟨by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq],
            by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]⟩⟩
      | ack_syn hack_ne _ hc_ack =>
        have hf := offered_syn_fields iR iM eR eM _ self5 _ hc_ack
        refine ⟨by rw [hf], fun _ => ⟨by rw [hf], by rw [hf]⟩, fun h0 => absurd h0 hack_ne⟩
      | ack hack_ne _ hc_ack =>
        have hf := offered_fields iR iM eR eM _ self5 _ hc_ack
        refine ⟨by rw [hf], fun _ => ⟨by rw [hf], by rw [hf]⟩, fun h0 => absurd h0 hack_ne⟩
    obtain ⟨hs5_eq, hs5_ack_t, hs5_ack_f⟩ := hs5_facts
    -- Step 6-8: bridge `SentRetransRun`, `SentSynFinColdRun`, `SentTailRun` to `sentTupStep` and `sentAfterTuple`.
    set tup := sentTupOfConn self6 tc2
    have tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup :=
      sentTupStep_of_retrans_run iR iM eR eM hretrans_run
    have remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan
        (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) c.incarnation.send.max end1 now idle
        (sentTupChanged tup) = ok c1 := by
      rw [tupToConn_sentTupOfConn, sentTupChanged_sentTupOfConn]
      exact sentAfterTuple_of_runs iR iM eR eM hsf_cold_run htail_run
    exact finish self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
      hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_keeps hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle hs2_lka
      hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder
      hs1_cold hs4_karn hs1_cong

open Classical in
theorem sent_walk_prefix {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 : conn.Conn B E)
      (idle tc1 : Bool) (end1 next1 max1 : U64) (tup : SentTup B E)
    (_hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } })
    (_hs1_keeps :
      (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First))
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (_hs2_lka : self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive)
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup)
    (_remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) c.incarnation.send.max end1 now idle
      (sentTupChanged tup) = ok c1)
    (_hs1_cold : self1.incarnation.send_cold.largest_flight_segment =
        c.incarnation.send_cold.largest_flight_segment ∧
      self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
      self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
      self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd), P) : P := by
  apply sent_walk_prefix_karn iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 _ _
  exact finish self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25

private theorem sent_tuple_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.last_send =
      if plan.text > 0#u64 then now else row.incarnation.last_send := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨selected, read, write⟩ := bind_ok_inv run
    by_cases text : plan.text > 0#u64
    case' pos =>
      rw [ite_eq_left text] at read ⊢
      obtain ⟨_, _, read⟩ := bind_ok_inv read
      simp only [lift, bind_ok] at read
      obtain ⟨_, _, read⟩ := bind_ok_inv read
      obtain ⟨⟨_, _⟩, _, read⟩ := bind_ok_inv read
      simp only [uncurry_apply_pair] at read
      obtain rfl := ok_inj read
    case' neg =>
      rw [ite_eq_right text] at read ⊢
      obtain rfl := ok_inj read
    all_goals
      simp only [uncurry_apply_pair] at write
      obtain ⟨⟨_, _, _, _⟩, _, write⟩ := bind_ok_inv write
      simp only [uncurry_apply_pair] at write
      exact (congrArg (fun fields : SentTup B E =>
        (tupToConn fields).incarnation.last_send) (ok_inj write)).symm
  · rename_i skipped
    obtain rfl := ok_inj run
    have noText : ¬ plan.text > 0#u64 := by
      intro text
      apply skipped
      simp only [text, decide_true, Bool.true_or]
    rw [ite_eq_right noText]
    rfl

private theorem sent_after_tuple_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.last_send = before.incarnation.last_send := by
  unfold sentAfterTuple at remainder
  obtain ⟨cold, coldRun, tail⟩ := bind_ok_inv remainder
  have coldClock : cold.incarnation.last_send = before.incarnation.last_send := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact TcpLayerTopTimersEmitSent.sent_cold_last_send iR iM eR eM before cold
            plan prevMax endSeq now coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨armed, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨settled, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨queued, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape armed settled queued sent tc2 more unsent settleRun queuedRun tail
  rw [tailShape.1, tailShape.2.1]
  let beforeIdle := { cold with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok armed := idleRun
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
    obtain rfl := ok_inj idleRun'
    exact coldClock
  | true =>
    simp only [↓reduceIte] at idleRun'
    obtain ⟨_, _, _, _, executed, _⟩ :=
      TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
    rw [idleRun'] at executed
    obtain rfl := ok_inj executed
    exact coldClock

/-- A completed positive-text send records the handoff clock. A control-only
send retains the previous text-send clock. -/
theorem sent_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.last_send =
      if built.plan.text > 0#u64 then now else old.incarnation.last_send := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun remainder _hs1cold
  rw [sent_after_tuple_last_send iR iM eR eM (tupToConn tuple) sent built.plan
    _ _ _ _ _ _ remainder]
  rw [sent_tuple_last_send iR iM eR eM self5 built.plan end1 old.incarnation.send.max
    now tc1 tuple tupleRun]
  rw [shape5, shape4, shape3, shape2, shape1]

#print axioms sent_last_send

/-- The send tail keeps the retry fields after selecting the deadline. -/
private theorem sent_after_tuple_retry_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (noText : plan.text = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
      coldRow.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
    have noChange (kept : ok before = ok coldRow) :
        coldRow.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
          coldRow.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
      obtain rfl := ok_inj kept
      exact ⟨rfl, rfl⟩
    simp only [noText, ↓reduceIte] at coldRun
    split at coldRun
    · split at coldRun
      · exact TcpLayerTopTimersEmitSent.sent_cold_retry_fields iR iM eR eM before
          coldRow plan prevMax endSeq now coldRun
      · exact noChange coldRun
    · exact noChange coldRun
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok self6 := idleRun
  have idleKept : self6.incarnation.retrans = coldRow.incarnation.retrans := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentRetry : sent.incarnation.retrans = coldRow.incarnation.retrans := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentRetry]
  exact coldKept

/-- Sending an armed control segment keeps the waiting retry clock and count. -/
theorem sent_keeps_armed_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (noText : built.plan.text = 0#u64)
    (armed : old.incarnation.timers.retransmit ≠ seq.FAR)
    (unheld : old.incarnation.ecn.timer_hold = false)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun remainder _hs1cold
  have armed5 : self5.incarnation.timers.retransmit ≠ seq.FAR := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact armed
  have unheld5 : self5.incarnation.ecn.timer_hold = false := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact unheld
  have tupleKept := sent_tup_keeps_armed_stall iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText armed5 unheld5 tupleRun
  have nativeRetry : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨clock, count⟩ := sent_after_tuple_retry_fields iR iM eR eM (tupToConn tuple)
    sent built.plan _ _ _ _ _ _ noText remainder
  exact ⟨clock.trans (tupleKept.1.trans (congrArg conn.RetransLimits.retry_since nativeRetry)),
    count.trans (tupleKept.2.trans (congrArg conn.RetransLimits.retransmissions nativeRetry))⟩

/-- The first wire control send records its own clock and starts with no retries. -/
theorem sent_starts_wire_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (noText : built.plan.text = 0#u64)
    (control : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (unarmed : old.incarnation.timers.retransmit = seq.FAR)
    (stopped : old.incarnation.send.max = old.incarnation.send.una)
    (fresh : old.retrans.first_handoff = .None)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.retry_since = now ∧
      sent.incarnation.retrans.retransmissions = 0#u8 := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end occupied _next _max _acked _unacked tupleRun remainder _hs1cold
  have unarmed5 : self5.incarnation.timers.retransmit = seq.FAR := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact unarmed
  have fresh5 : self5.retrans.first_handoff = .None := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact fresh
  have stopped5 : old.incarnation.send.max = self5.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact stopped
  obtain ⟨origin, retries⟩ := sent_tup_starts_wire_retry iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText (occupied.mpr (Or.inr control)) unarmed5 stopped5
    fresh5 tupleRun
  obtain ⟨clock, count⟩ := sent_after_tuple_retry_fields iR iM eR eM (tupToConn tuple)
    sent built.plan _ _ _ _ _ _ noText remainder
  exact ⟨clock.trans origin, count.trans retries⟩

end TcpLayerTopTimersBurstSent
