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
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields

/-! # `Conn::sent` on the wire clock `una_since` and the idle clock `outstanding_since`

Facts of the translated `output.Conn.sent` alone, with no row invariant and no log.

* `sent_wire_cases`: the wire clock is kept when data was outstanding before the send, and set to
  `now` when nothing was outstanding and the send grows SND.MAX (`output.rs`, `sent`: `una_since`
  is written only under `rearm`, `idle_before && end > prev_max`), with or without a deferred first
  handoff.
* `sent_outstanding_cases`: with the idle state on, `outstanding_since` is set to `now` by a send
  that occupies sequence space with nothing outstanding, and kept otherwise (`alive.rs`,
  `idle_sent`); no later step of `sent` writes it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape sent_cold_fields sent_tup_facts_with_timer)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopEmitSentClocksNative

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The tail of `sent` after the tuple step keeps `outstanding_since` and the send state. -/
theorem after_tuple_outstanding (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.outstanding_since = before.incarnation.outstanding_since ∧
      sent.incarnation.send = before.incarnation.send := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.outstanding_since = before.incarnation.outstanding_since ∧
      coldRow.incarnation.send = before.incarnation.send := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · have F := sent_cold_fields iR iM eR eM before coldRow plan prevMax endSeq now coldRun
          rw [F.1]
          exact ⟨rfl, rfl⟩
        · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl⟩
      · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl⟩
    · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl⟩
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.outstanding_since = coldRow.incarnation.outstanding_since ∧
      self6.incarnation.send = coldRow.incarnation.send := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      exact ⟨rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      exact ⟨rfl, rfl⟩
  have sentKept : sent.incarnation.outstanding_since = self6.incarnation.outstanding_since ∧
      sent.incarnation.send = self6.incarnation.send := by
    rw [tailShape.1, tailShape.2.1]
    exact ⟨rfl, rfl⟩
  exact ⟨sentKept.1.trans (idleKept.1.trans coldKept.1),
    sentKept.2.trans (idleKept.2.trans coldKept.2)⟩

/-- The retry block of `sent` on the wire clock: kept when data was outstanding before the send,
`now` when nothing was and the send grows SND.MAX. -/
theorem tup_wire_cases (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    (prev_max ≠ self5.incarnation.send.una →
      (tupToConn tup).incarnation.retrans.una_since = self5.incarnation.retrans.una_since) ∧
    (prev_max = self5.incarnation.send.una → end1 ≠ plan.seq → prev_max.val < end1.val →
      (tupToConn tup).incarnation.retrans.una_since = now) := by
  unfold sentTupStep at run
  split at run
  · rename_i hbig
    obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (tupToConn t1).incarnation.retrans.una_since =
          self5.incarnation.retrans.una_since ∧
        (tupToConn t1).incarnation.send.una = self5.incarnation.send.una := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.retrans.una_since = self5.incarnation.retrans.una_since ∧
            self6.incarnation.send.una = self5.incarnation.send.una := by
          split at hs6
          · have F := sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            have H := TcpLayerTopTimersEmitSent.sent_cold_history_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            exact ⟨H.2.2.2, by rw [F.1]⟩
          · obtain rfl := ok_inj hs6; exact ⟨rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        exact ⟨rfl, rfl⟩
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35,
      x36, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53,
      x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at marker
    obtain ⟨mwire, muna⟩ := marker
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, hquad, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    dsimp only [tupToConn]
    split at hquad
    · rename_i hc
      obtain ⟨⟨fh, fd⟩, hh, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨wire, wireRun, hquad⟩ := bind_ok_inv hquad
      obtain ⟨⟨i50, i51, fh1, b16, es3⟩, h50, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨es4, at1⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨i52, b17⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      refine ⟨fun hne => ?_, fun heq _ grows => ?_⟩
      · have hne' : ¬ prev_max = x22.una := fun e => hne (e.trans muna)
        rw [ite_eq_right hne'] at wireRun
        exact (ok_inj wireRun).symm.trans mwire
      · show wire = now
        have heq' : prev_max = x22.una := heq.trans muna.symm
        rw [ite_eq_left heq', ite_eq_left (show end1 > prev_max from grows)] at wireRun
        exact (ok_inj wireRun).symm
    · rename_i hnr
      obtain ⟨⟨i50, b16⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      refine ⟨fun _ => mwire, fun heq hne _ => ?_⟩
      exfalso
      apply hnr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨hne, Or.inr heq⟩
  · rename_i hbig
    obtain rfl := ok_inj run
    refine ⟨fun _ => rfl, fun heq hne _ => ?_⟩
    exfalso
    apply hbig
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨hne, Or.inr heq⟩)

/-- **`Conn::sent` on the wire clock `una_since`.** A send with data outstanding before it keeps
the clock; a send with nothing outstanding before it that grows SND.MAX starts it at `now`. -/
theorem sent_wire_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (hseq : built.plan.seq.val ≤ old.incarnation.send.max.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    (old.incarnation.send.max ≠ old.incarnation.send.una →
      sent.incarnation.retrans.una_since = old.incarnation.retrans.una_since) ∧
    (old.incarnation.send.max = old.incarnation.send.una →
      old.incarnation.send.una.val < sent.incarnation.send.max.val →
      sent.incarnation.retrans.una_since = now) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState endVal endNe _next hmax1 _acked _unacked tupleRun
    remainder _hs1cold
  have retry5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have tailKept := (TcpLayerTopRowEmitRecords.after_tuple_stall iR iM eR eM _ sent built.plan _ _ _
    _ _ _ remainder).2.2
  obtain ⟨keep, start⟩ := tup_wire_cases iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun
  rw [una5] at keep start
  rw [retry5] at keep
  refine ⟨fun hne => tailKept.trans (keep hne), fun heq grows => tailKept.trans ?_⟩
  -- `sent` keeps SND.MAX after the tuple step: the new SND.MAX is `max end1 prev_max`.
  have maxTup : (tupToConn tuple).incarnation.send.max = self5.incarnation.send.max := by
    have := TcpLayerTopTimersBurstSent.sent_tup_cursor iR iM eR eM self5 built.plan end1
      old.incarnation.send.max now tc1 tuple tupleRun
    exact congrArg conn.Sending.max this.2.1
  have maxSent : sent.incarnation.send.max = (tupToConn tuple).incarnation.send.max :=
    congrArg conn.Sending.max (after_tuple_outstanding iR iM eR eM _ sent built.plan _ _ _ _ _ _
      remainder).2
  have max5 : self5.incarnation.send.max = max1 := by rw [shape5]
  rw [maxSent, maxTup, max5] at grows
  have hv : old.incarnation.send.max.val = old.incarnation.send.una.val := by rw [heq]
  have big : old.incarnation.send.max.val < end1.val := by
    rw [Nat.max_def] at hmax1
    split at hmax1 <;> omega
  have ne : end1 ≠ built.plan.seq := by
    intro e
    rw [e] at big
    omega
  exact start heq ne big

/-- **`Conn::sent` on `outstanding_since`.** With the idle state on, a send that occupies
sequence space with nothing outstanding before it starts the clock at `now`; any other send keeps
it. -/
theorem sent_outstanding_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (hrto : 1000 ≤ old.incarnation.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    old.incarnation.idle = .On →
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧
          old.incarnation.send.max = old.incarnation.send.una) →
        sent.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧
          old.incarnation.send.max = old.incarnation.send.una) →
        sent.incarnation.outstanding_since = old.incarnation.outstanding_since) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe idleFields _lka
    _newState _reopen _established _finState _endVal _endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold hon
  have os5 : self5.incarnation.outstanding_since = self2.incarnation.outstanding_since := by
    rw [shape5, shape4, shape3]
  have rto5 : 1000 ≤ self5.incarnation.rtt.rto.val := by
    have e : self5.incarnation.rtt = old.incarnation.rtt := by
      rw [shape5, shape4, shape3, shape2, shape1]
    rw [e]; exact hrto
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, osTup, _, -⟩ :=
    (sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1
      rto5 tuple tupleRun).1
  have osSent := (after_tuple_outstanding iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder).1
  have chain : sent.incarnation.outstanding_since = self2.incarnation.outstanding_since :=
    osSent.trans (osTup.trans os5)
  obtain ⟨_, start, keep⟩ := idleFields hon
  exact ⟨fun h => chain.trans (start h), fun h => chain.trans (keep h)⟩

end Native

end TcpLayerTopEmitSentClocksNative
