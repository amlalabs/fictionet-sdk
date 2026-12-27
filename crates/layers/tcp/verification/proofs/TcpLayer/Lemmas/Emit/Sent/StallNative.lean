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
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields

/-! # `Conn::sent` on the stall clock, the R1 mark and the zero-window probe clock

Facts of the translated `output.Conn.sent` alone, with no row invariant and no log:
`sent_stall_cases` (the stall clock `retry_since`, its count, and the wire clock `una_since`),
`sent_advised_cases` (the R1 reported mark), `sent_probe_cases` (the probe clock is only started
from `FAR`) and `sent_since_cases`. The row emit proofs on both sides of the emit assembly use
them (`TcpLayerTopEmitRetransSync` before it, `TcpLayerTopRowEmitRecords*` after it). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape sent_cold_fields)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-! ## Native facts of `output.Conn.sent` on the stall clock -/

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The tail of `sent` after the tuple step keeps the stall clock and its count. -/
theorem after_tuple_stall (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∧
      sent.incarnation.retrans.una_since = before.incarnation.retrans.una_since := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.retry_since =
        before.incarnation.retrans.retry_since ∧
      coldRow.incarnation.retrans.retransmissions =
        before.incarnation.retrans.retransmissions ∧
      coldRow.incarnation.retrans.una_since = before.incarnation.retrans.una_since := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · obtain ⟨retry, count, _, wire⟩ := TcpLayerTopTimersEmitSent.sent_cold_history_fields
            iR iM eR eM before coldRow plan prevMax endSeq now coldRun
          exact ⟨retry, count, wire⟩
        · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl, rfl⟩
      · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl, rfl⟩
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

/-- A fresh retry arm restarts the retry clock and count. If the send extends SND.MAX,
it also records the wire clock. An existing flight or deferred first handoff keeps the
retry clock and count. -/
private theorem tup_stall_cases (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    ((self5.incarnation.retrans.first_handoff = .None ∧
        (self5.incarnation.timers.retransmit = seq.FAR ∨
          self5.incarnation.ecn.timer_hold = true) ∧
        prev_max = self5.incarnation.send.una ∧ end1 ≠ plan.seq) →
      (tupToConn tup).incarnation.retrans.retry_since = now ∧
        (tupToConn tup).incarnation.retrans.retransmissions = 0#u8 ∧
        (prev_max.val < end1.val → (tupToConn tup).incarnation.retrans.una_since = now)) ∧
    ((prev_max ≠ self5.incarnation.send.una ∨
        self5.incarnation.retrans.first_handoff = .Deferred) →
      (tupToConn tup).incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since ∧
        (tupToConn tup).incarnation.retrans.retransmissions =
          self5.incarnation.retrans.retransmissions) := by
  unfold sentTupStep at run
  split at run
  · rename_i hbig
    obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (tupToConn t1).incarnation.retrans.first_handoff =
          self5.incarnation.retrans.first_handoff ∧
        (tupToConn t1).incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since ∧
        (tupToConn t1).incarnation.retrans.retransmissions =
          self5.incarnation.retrans.retransmissions ∧
        (tupToConn t1).incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∧
        (tupToConn t1).incarnation.send.una = self5.incarnation.send.una ∧
        (tupToConn t1).incarnation.ecn.timer_hold = self5.incarnation.ecn.timer_hold := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.retrans.first_handoff =
              self5.incarnation.retrans.first_handoff ∧
            self6.incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since ∧
            self6.incarnation.retrans.retransmissions =
              self5.incarnation.retrans.retransmissions ∧
            self6.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∧
            self6.incarnation.send.una = self5.incarnation.send.una ∧
            self6.incarnation.ecn.timer_hold = self5.incarnation.ecn.timer_hold := by
          split at hs6
          · have F := sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            have R := TcpLayerTopTimersEmitSent.sent_cold_retry_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            exact ⟨F.2.2.2.2.1, R.1, R.2, by rw [F.1], by rw [F.1], F.2.2.2.2.2⟩
          · obtain rfl := ok_inj hs6; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, _, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35,
      _, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53,
      x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at marker
    obtain ⟨mfh, msince, mcount, mtimer, muna, mhold⟩ := marker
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
      cases observed : rl1.first_handoff <;> simp [observed] at hh
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [Bool.false_eq_true, ↓reduceIte] at h50
        obtain ⟨⟨i53, i54, b18⟩, hin, h50⟩ := bind_ok_inv h50
        simp only [uncurry_apply_pair] at h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, -, -⟩ := e
        have none5 : self5.incarnation.retrans.first_handoff = .None := mfh.symm.trans observed
        split at hin
        · rename_i hreset
          have r := ok_inj hin
          simp only [Prod.mk.injEq] at r
          obtain ⟨r1, r2, -⟩ := r
          refine ⟨fun hcond => ⟨?_, ?_, ?_⟩, fun hk => ?_⟩
          · show i50 = now; rw [← e1, ← r1]
          · show i51 = 0#u8; rw [← e2, ← r2]
          · intro grows
            have start := hcond.2.2.1.trans muna.symm
            rw [ite_eq_left start, ite_eq_left (show end1 > prev_max from grows)] at wireRun
            exact (ok_inj wireRun).symm
          · exfalso
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hreset
            rcases hk with hk | hk
            · exact hk (hreset.2.trans muna)
            · rw [none5] at hk; cases hk
        · rename_i hkeep
          have r := ok_inj hin
          simp only [Prod.mk.injEq] at r
          obtain ⟨r1, r2, -⟩ := r
          refine ⟨fun hcond => ?_, fun _ => ⟨?_, ?_⟩⟩
          · exfalso
            obtain ⟨_, hfar, hprev, _⟩ := hcond
            apply hkeep
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            refine ⟨?_, hprev.trans muna.symm⟩
            rcases hfar with f | f
            · exact Or.inl (mtimer.trans f)
            · exact Or.inr (mhold.trans f)
          · show i50 = _; rw [← e1, ← r1, msince]
          · show i51 = _; rw [← e2, ← r2, mcount]
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [↓reduceIte] at h50
        obtain ⟨fh2, _, h50⟩ := bind_ok_inv h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        refine ⟨fun hcond => ?_, fun _ => ⟨?_, ?_⟩⟩
        · exfalso
          have := mfh.symm.trans observed
          rw [hcond.1] at this; cases this
        · show i50 = _; rw [← e.1, msince]
        · show i51 = _; rw [← e.2.1, mcount]
    · rename_i hnr
      obtain ⟨⟨i50, b16⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      refine ⟨fun hcond => ?_, fun _ => ⟨msince, mcount⟩⟩
      exfalso
      apply hnr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨hcond.2.2.2, Or.inr hcond.2.2.1⟩
  · rename_i hbig
    obtain rfl := ok_inj run
    refine ⟨fun hcond => ?_, fun _ => ⟨rfl, rfl⟩⟩
    exfalso
    apply hbig
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨hcond.2.2.2, Or.inr hcond.2.2.1⟩)


/-- The steps of `Conn::sent` after the retry block keep the R1 reported mark. -/
private theorem after_tuple_advised (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.r1_advised = before.incarnation.retrans.r1_advised := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.r1_advised =
      before.incarnation.retrans.r1_advised := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact TcpLayerTopTimersEmitSent.sent_cold_r1_advised iR iM eR eM before coldRow plan
            prevMax endSeq now coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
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

private theorem tup_advised_cases (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    ((self5.incarnation.retrans.first_handoff = .None ∧
        (self5.incarnation.timers.retransmit = seq.FAR ∨
          self5.incarnation.ecn.timer_hold = true) ∧
        prev_max = self5.incarnation.send.una ∧ end1 ≠ plan.seq) →
      (tupToConn tup).incarnation.retrans.r1_advised = false) ∧
    ((prev_max ≠ self5.incarnation.send.una ∨
        self5.incarnation.retrans.first_handoff = .Deferred) →
      (tupToConn tup).incarnation.retrans.r1_advised = self5.incarnation.retrans.r1_advised) := by
  unfold sentTupStep at run
  split at run
  · rename_i hbig
    obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (tupToConn t1).incarnation.retrans.first_handoff =
          self5.incarnation.retrans.first_handoff ∧
        (tupToConn t1).incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since ∧
        (tupToConn t1).incarnation.retrans.retransmissions =
          self5.incarnation.retrans.retransmissions ∧
        (tupToConn t1).incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∧
        (tupToConn t1).incarnation.send.una = self5.incarnation.send.una ∧
        (tupToConn t1).incarnation.ecn.timer_hold = self5.incarnation.ecn.timer_hold ∧
        (tupToConn t1).incarnation.retrans.r1_advised = self5.incarnation.retrans.r1_advised := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.retrans.first_handoff =
              self5.incarnation.retrans.first_handoff ∧
            self6.incarnation.retrans.retry_since = self5.incarnation.retrans.retry_since ∧
            self6.incarnation.retrans.retransmissions =
              self5.incarnation.retrans.retransmissions ∧
            self6.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∧
            self6.incarnation.send.una = self5.incarnation.send.una ∧
            self6.incarnation.ecn.timer_hold = self5.incarnation.ecn.timer_hold ∧
            self6.incarnation.retrans.r1_advised = self5.incarnation.retrans.r1_advised := by
          split at hs6
          · have F := sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            have R := TcpLayerTopTimersEmitSent.sent_cold_retry_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
            exact ⟨F.2.2.2.2.1, R.1, R.2, by rw [F.1], by rw [F.1], F.2.2.2.2.2,
              TcpLayerTopTimersEmitSent.sent_cold_r1_advised iR iM eR eM
                { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
                prev_max end1 now hs6⟩
          · obtain rfl := ok_inj hs6; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, _, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35,
      _, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53,
      x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at marker
    obtain ⟨mfh, msince, mcount, mtimer, muna, mhold, madv⟩ := marker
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
      cases observed : rl1.first_handoff <;> simp [observed] at hh
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [Bool.false_eq_true, ↓reduceIte] at h50
        obtain ⟨⟨i53, i54, b18⟩, hin, h50⟩ := bind_ok_inv h50
        simp only [uncurry_apply_pair] at h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, e4, -⟩ := e
        have none5 : self5.incarnation.retrans.first_handoff = .None := mfh.symm.trans observed
        split at hin
        · rename_i hreset
          have r := ok_inj hin
          simp only [Prod.mk.injEq] at r
          obtain ⟨r1, r2, r3⟩ := r
          refine ⟨fun hcond => ?_, fun hk => ?_⟩
          · show b16 = false; rw [← e4, ← r3]
          · exfalso
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hreset
            rcases hk with hk | hk
            · exact hk (hreset.2.trans muna)
            · rw [none5] at hk; cases hk
        · rename_i hkeep
          have r := ok_inj hin
          simp only [Prod.mk.injEq] at r
          obtain ⟨r1, r2, r3⟩ := r
          refine ⟨fun hcond => ?_, fun _ => ?_⟩
          · exfalso
            obtain ⟨_, hfar, hprev, _⟩ := hcond
            apply hkeep
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            refine ⟨?_, hprev.trans muna.symm⟩
            rcases hfar with f | f
            · exact Or.inl (mtimer.trans f)
            · exact Or.inr (mhold.trans f)
          · show b16 = _; rw [← e4, ← r3, madv]
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [↓reduceIte] at h50
        obtain ⟨fh2, _, h50⟩ := bind_ok_inv h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        refine ⟨fun hcond => ?_, fun _ => ?_⟩
        · exfalso
          have := mfh.symm.trans observed
          rw [hcond.1] at this; cases this
        · show b16 = _; rw [← e.2.2.2.1, madv]
    · rename_i hnr
      obtain ⟨⟨i50, b16⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      refine ⟨fun hcond => ?_, fun _ => madv⟩
      exfalso
      apply hnr
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨hcond.2.2.2, Or.inr hcond.2.2.1⟩
  · rename_i hbig
    obtain rfl := ok_inj run
    refine ⟨fun hcond => ?_, fun _ => rfl⟩
    exfalso
    apply hbig
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨hcond.2.2.2, Or.inr hcond.2.2.1⟩)

/-- The retry block of `Conn::sent` starts the probe clock only from `FAR` and only answers a
probe with `No`. -/
private theorem tup_probe (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    ((tupToConn tup).incarnation.retrans.probe_since = self5.incarnation.retrans.probe_since ∨
      self5.incarnation.retrans.probe_since = seq.FAR ∧ (tupToConn tup).incarnation.retrans.probe_since = now) ∧
    ((tupToConn tup).incarnation.probe_answered = .Yes →
      self5.incarnation.probe_answered = .Yes) := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : ((tupToConn t1).incarnation.retrans.probe_since = self5.incarnation.retrans.probe_since ∨
          self5.incarnation.retrans.probe_since = seq.FAR ∧ (tupToConn t1).incarnation.retrans.probe_since = now) ∧
        ((tupToConn t1).incarnation.probe_answered = .Yes →
          self5.incarnation.probe_answered = .Yes) := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : (self6.incarnation.retrans.probe_since = self5.incarnation.retrans.probe_since ∨
              self5.incarnation.retrans.probe_since = seq.FAR ∧ self6.incarnation.retrans.probe_since = now) ∧
            (self6.incarnation.probe_answered = .Yes →
              self5.incarnation.probe_answered = .Yes) := by
          split at hs6
          · exact TcpLayerTopTimersEmitSent.sent_cold_probe iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6
          · obtain rfl := ok_inj hs6; exact ⟨.inl rfl, id⟩
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        exact ⟨.inl rfl, id⟩
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, _, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35,
      _, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53,
      x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at marker
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, hquad, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    dsimp only [tupToConn]
    have hps2 : rl2.probe_since = rl1.probe_since := by
      split at hquad
      · obtain ⟨⟨fh, fd⟩, hh, hquad⟩ := bind_ok_inv hquad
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
      · obtain ⟨⟨i50, b16⟩, _, hquad⟩ := bind_ok_inv hquad
        simp only [uncurry_apply_pair] at hquad
        have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
        rw [← hrl]
    rw [hps2]
    exact marker
  · obtain rfl := ok_inj run
    exact ⟨.inl rfl, id⟩

/-- The steps of `Conn::sent` after the retry block start the probe clock only from `FAR` and
only answer a probe with `No`. -/
private theorem after_tuple_probe (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    (sent.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∨
      before.incarnation.retrans.probe_since = seq.FAR ∧ sent.incarnation.retrans.probe_since = now) ∧
    (sent.incarnation.probe_answered = .Yes → before.incarnation.probe_answered = .Yes) := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : (coldRow.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∨
        before.incarnation.retrans.probe_since = seq.FAR ∧ coldRow.incarnation.retrans.probe_since = now) ∧
      (coldRow.incarnation.probe_answered = .Yes → before.incarnation.probe_answered = .Yes) := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact TcpLayerTopTimersEmitSent.sent_cold_probe iR iM eR eM before coldRow plan
            prevMax endSeq now coldRun
        · obtain rfl := ok_inj coldRun; exact ⟨.inl rfl, id⟩
      · obtain rfl := ok_inj coldRun; exact ⟨.inl rfl, id⟩
    · obtain rfl := ok_inj coldRun; exact ⟨.inl rfl, id⟩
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
  have idleKept : self6.incarnation.retrans = coldRow.incarnation.retrans ∧
      self6.incarnation.probe_answered = coldRow.incarnation.probe_answered := by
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
  have sentRetry : sent.incarnation.retrans = coldRow.incarnation.retrans ∧
      sent.incarnation.probe_answered = coldRow.incarnation.probe_answered := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentRetry.1, sentRetry.2]
  exact coldKept

/-- **`Conn::sent` on the zero-window probe clock and the answered mark**: the clock is started
only from `FAR`, and a probe is only ever answered `No`. -/
theorem sent_probe_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    (sent.incarnation.retrans.probe_since = old.incarnation.retrans.probe_since ∨
      old.incarnation.retrans.probe_since = seq.FAR ∧ sent.incarnation.retrans.probe_since = now) ∧
    (sent.incarnation.probe_answered = .Yes → old.incarnation.probe_answered = .Yes) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState endVal endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have retry5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have answered5 : self5.incarnation.probe_answered = old.incarnation.probe_answered := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨a1, a2⟩ := after_tuple_probe iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  obtain ⟨t1, t2⟩ := tup_probe iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1
    tuple tupleRun
  rw [retry5] at t1
  rw [answered5] at t2
  exact ⟨by grind, fun h => t2 (a2 h)⟩

/-- **`Conn::sent` on the R1 reported mark**: a send that starts a stall from nothing
outstanding with no deferred first handoff and the timer stopped or held clears it; a send with
data outstanding before it, or with a deferred first handoff, keeps it. -/
theorem sent_advised_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    ((old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.ecn.timer_hold = true) ∧
        old.incarnation.send.max = old.incarnation.send.una ∧
        (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) →
      sent.incarnation.retrans.r1_advised = false) ∧
    ((old.incarnation.send.max ≠ old.incarnation.send.una ∨
        old.incarnation.retrans.first_handoff = .Deferred) →
      sent.incarnation.retrans.r1_advised = old.incarnation.retrans.r1_advised) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState endVal endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have retry5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have timer5 : self5.incarnation.timers.retransmit = old.incarnation.timers.retransmit := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hold5 : self5.incarnation.ecn.timer_hold = old.incarnation.ecn.timer_hold := by
    rw [shape5, shape4, shape3, shape2, shape1]
  rw [after_tuple_advised iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder]
  obtain ⟨reset, keep⟩ := tup_advised_cases iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun
  rw [retry5, timer5, una5, hold5] at reset
  rw [retry5, una5] at keep
  exact ⟨fun ⟨n, f, m, occ⟩ => reset ⟨n, f, m, endNe.mpr occ⟩, keep⟩

/-- **`Conn::sent` on the stall clock and its count**. A send that occupies
sequence space with nothing outstanding before it, no deferred first handoff, and the
retransmission timer stopped (`seq.FAR`) or the ECN hold on restarts the stall at `now` with no
expiries counted; a send with data outstanding before it, or with a deferred first handoff,
keeps the stall clock and the count. -/
theorem sent_stall_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    ((old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.ecn.timer_hold = true) ∧
        old.incarnation.send.max = old.incarnation.send.una ∧
        (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) →
      sent.incarnation.retrans.retry_since = now ∧
        sent.incarnation.retrans.retransmissions = 0#u8 ∧
        (old.incarnation.send.max.val < built.plan.seq.val + built.plan.text.val +
          (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
          (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) →
          sent.incarnation.retrans.una_since = now)) ∧
    ((old.incarnation.send.max ≠ old.incarnation.send.una ∨
        old.incarnation.retrans.first_handoff = .Deferred) →
      sent.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∧
        sent.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState endVal endNe _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have retry5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have timer5 : self5.incarnation.timers.retransmit = old.incarnation.timers.retransmit := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hold5 : self5.incarnation.ecn.timer_hold = old.incarnation.ecn.timer_hold := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tailSince, tailCount, tailWire⟩ :=
    after_tuple_stall iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  rw [tailSince, tailCount, tailWire]
  obtain ⟨reset, keep⟩ := tup_stall_cases iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun
  rw [retry5, timer5, una5, hold5] at reset
  rw [retry5, una5] at keep
  refine ⟨fun ⟨n, f, m, occ⟩ => ?_, keep⟩
  obtain ⟨retry, count, wire⟩ := reset ⟨n, f, m, endNe.mpr occ⟩
  refine ⟨retry, count, fun grows => wire ?_⟩
  rw [endVal]
  exact grows

/-- The ordinary retry origin is preserved outside a fresh retry arm. -/
theorem sent_since_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∨
      (old.incarnation.retrans.first_handoff = .None ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.send.max = old.incarnation.send.una)) := by
  obtain ⟨_, keep⟩ := sent_stall_cases iR iM eR eM now old sent built run
  by_cases hm : old.incarnation.send.max = old.incarnation.send.una
  · cases hfh : old.incarnation.retrans.first_handoff
    · exact Or.inr ⟨rfl, Or.inr hm⟩
    · exact Or.inl (keep (Or.inr hfh)).1
  · exact Or.inl (keep (Or.inl hm)).1

end Native

end TcpLayerTopRowEmitRecords
