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
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupleKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd

/-! # TcpLayerTopTimersBurstSent: a SYN-only send: the row fields a SYN-SENT row's reads name -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! ### A SYN-only send: the row fields a SYN-SENT row's reads name -/

/-- `Conn::sent_cold` on a SYN without text keeps the timers, the receive side, the
zero-window probe clock (`sent_zwp` returns a SYN's row unchanged), the ECN echo and
timer hold (no CWR clear without text), the timestamp byte count and its clock (they
move only with text), and, with no previous loss end, that end. -/
private theorem sent_cold_syn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (syn : (pl.flags &&& arrive.SYN) ≠ 0#u8) (noText : pl.text = 0#u64)
    (noLoss : c.incarnation.send_cold.prev_loss_end = 0#u64)
    (h : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c'.incarnation.timers = c.incarnation.timers ∧
    c'.incarnation.recv = c.incarnation.recv ∧
    c'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
    c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
    c'.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
    c'.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit := by
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  have tail : ∀ sc : conn.SendCold,
      TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM
        { c with incarnation.send_cold := sc } pl pm endSeq now = ok c' →
      sc.ts_bytes = c.incarnation.send_cold.ts_bytes →
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at →
      sc.prev_loss_end = c.incarnation.send_cold.prev_loss_end →
      sc.limited_credit = c.incarnation.send_cold.limited_credit →
      c'.incarnation.timers = c.incarnation.timers ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      c'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
      c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
      c'.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
      c'.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit := by
    intro sc run hts hat hple credit
    unfold TcpLayerTopTimersEmitSent.sentColdTail at run
    obtain ⟨self1, hs1, run⟩ := bind_ok_inv run
    have hs1_eq : self1 = { c with incarnation.send_cold := sc } := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        exact (ok_inj hs1).symm.trans (by simp only [ne_eq, syn, not_false_eq_true, ↓reduceIte])
      · exact (ok_inj hs1).symm
    obtain ⟨⟨e, b⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    simp only [lift, bind_ok] at run
    obtain ⟨self2, hs2, run⟩ := bind_ok_inv run
    have hs2_eq : self2 = { self1 with incarnation.agreed := { self1.incarnation.agreed with ecn := e } } := by
      split at hs2
      · rename_i cond
        exfalso
        simp [noText, noMore] at cond
      · exact (ok_inj hs2).symm
    have keep2 : self2.incarnation.timers = c.incarnation.timers ∧
        self2.incarnation.recv = c.incarnation.recv ∧
        self2.incarnation.retrans = c.incarnation.retrans ∧
        self2.incarnation.ecn = c.incarnation.ecn ∧
        self2.incarnation.send_cold = sc := by
      subst hs2_eq
      subst hs1_eq
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨⟨r, b1⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨timed, timedRun, timedFrame, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_spec
      self2.incarnation.send_cold self2.incarnation.send.una self2.incarnation.send.iss pl.seq pm endSeq
      self2.incarnation.send.window (pl.flags &&& arrive.SYN) b1
    rw [timedRun, bind_ok] at run
    have t1 : timed.ts_bytes = self2.incarnation.send_cold.ts_bytes :=
      (congrArg conn.SendCold.ts_bytes timedFrame).trans rfl
    have t2 : timed.ts_bytes_at = self2.incarnation.send_cold.ts_bytes_at :=
      (congrArg conn.SendCold.ts_bytes_at timedFrame).trans rfl
    have t3 : timed.prev_loss_end = self2.incarnation.send_cold.prev_loss_end :=
      (congrArg conn.SendCold.prev_loss_end timedFrame).trans rfl
    have t4 : timed.limited_credit = self2.incarnation.send_cold.limited_credit :=
      (congrArg conn.SendCold.limited_credit timedFrame).trans rfl
    have sc2 := keep2.2.2.2.2
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨sc1, hsc1, run⟩ := bind_ok_inv run
    have hsc1_f : sc1.ts_bytes = timed.ts_bytes ∧ sc1.ts_bytes_at = timed.ts_bytes_at ∧
        sc1.prev_loss_end = timed.prev_loss_end ∧ sc1.limited_credit = timed.limited_credit := by
      split at hsc1 <;> first
        | (obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; exact ⟨rfl, rfl, rfl, rfl⟩)
        | (obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl, rfl⟩)
    have ts1 : sc1.ts_bytes = c.incarnation.send_cold.ts_bytes := by
      rw [hsc1_f.1, t1, sc2, hts]
    have at1 : sc1.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at := by
      rw [hsc1_f.2.1, t2, sc2, hat]
    have loss1 : sc1.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
      rw [hsc1_f.2.2.1, t3, sc2, hple]
    have credit1 : sc1.limited_credit = c.incarnation.send_cold.limited_credit := by
      rw [hsc1_f.2.2.2, t4, sc2, credit]
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨i4, hi4, run⟩ := bind_ok_inv run
    have hi4_eq : i4 = sc1.prev_loss_end := by
      split at hi4
      · rename_i cond
        exfalso
        have zero : sc1.prev_loss_end = 0#u64 := loss1.trans noLoss
        simp [zero] at cond
      · exact (ok_inj hi4).symm
    obtain ⟨⟨st, b4⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · rename_i cond
      exfalso
      simp [noText, noMore] at cond
    · obtain rfl := ok_inj run
      exact ⟨keep2.1, keep2.2.1, congrArg conn.RetransLimits.probe_since keep2.2.2.1,
        congrArg conn.EcnState.ece_owed keep2.2.2.2.1, congrArg conn.EcnState.timer_hold keep2.2.2.2.1,
        ts1, at1, hi4_eq.trans loss1, credit1⟩
  obtain ⟨counted, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM h
  have noSpend : (TcpLayerTopTimersEmitSent.scLimited c pl pm counted).limited_credit =
      c.incarnation.send_cold.limited_credit := by
    simp [TcpLayerTopTimersEmitSent.scLimited, noText, noMore]
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq iR iM eR eM c pl pm endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, noSpend⟩
    · exact tail _ h rfl rfl rfl noSpend
  · exact tail _ h rfl rfl rfl noSpend

/-- The text and retransmit step of a send without text keeps the delayed-ACK timer, the
receive side, the cold send fields, the ECN state and the zero-window probe clock. -/
private theorem sent_tup_noText_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E) (noText : plan.text = 0#u64)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.timers.ack = row.incarnation.timers.ack ∧
      (tupToConn tuple).incarnation.recv = row.incarnation.recv ∧
      (tupToConn tuple).incarnation.send_cold = row.incarnation.send_cold ∧
      (tupToConn tuple).incarnation.ecn = row.incarnation.ecn ∧
      (tupToConn tuple).incarnation.retrans.probe_since = row.incarnation.retrans.probe_since := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  simp only [noText, noMore, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
  split at run
  · rename_i armRun
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    simp only [bind_ok, uncurry_apply_pair, armRun, ↓reduceIte, decide_false,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, lift] at run
    obtain ⟨⟨deadline, sendT, retrans, ecn, changed⟩, selected, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    cases marker : row.retrans.first_handoff
    all_goals
      simp only [marker, bind_ok, uncurry_apply_pair, decide_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, lift] at selected
      repeat' (split at selected <;> (try simp only [bind_ok, uncurry_apply_pair, lift] at selected))
      all_goals
        have eqR := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).2).1
        have eqE := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).2).2).1
        rw [← eqR, ← eqE]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain rfl := ok_inj run
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The send tail after the text step, on a SYN without text from a row with no previous
loss end: the cold send (`sent_cold_syn_fields`), the persist deadline, the idle
deadlines, the timer settle and the queue flags keep the delayed-ACK timer, the receive
side, the probe clock, the ECN echo and timer hold, the timestamp byte count and its
clock, and the previous loss end. -/
private theorem sent_after_tuple_syn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (syn : (plan.flags &&& arrive.SYN) ≠ 0#u8) (noText : plan.text = 0#u64)
    (noLoss : before.incarnation.send_cold.prev_loss_end = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.timers.ack = before.incarnation.timers.ack ∧
    sent.incarnation.recv = before.incarnation.recv ∧
    sent.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∧
    sent.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
    sent.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
    sent.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
    sent.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
    sent.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end ∧
    sent.incarnation.send_cold.limited_credit = before.incarnation.send_cold.limited_credit := by
  unfold sentAfterTuple at remainder
  obtain ⟨cold, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : cold.incarnation.timers = before.incarnation.timers ∧
      cold.incarnation.recv = before.incarnation.recv ∧
      cold.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∧
      cold.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
      cold.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
      cold.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
      cold.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
      cold.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end ∧
      cold.incarnation.send_cold.limited_credit = before.incarnation.send_cold.limited_credit := by
    have noChange (kept : ok before = ok cold) :
        cold.incarnation.timers = before.incarnation.timers ∧
        cold.incarnation.recv = before.incarnation.recv ∧
        cold.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∧
        cold.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
        cold.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
        cold.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
        cold.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
        cold.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end ∧
        cold.incarnation.send_cold.limited_credit = before.incarnation.send_cold.limited_credit := by
      obtain rfl := ok_inj kept
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [noText, ↓reduceIte] at coldRun
    split at coldRun
    · split at coldRun
      · exact sent_cold_syn_fields iR iM eR eM before cold plan prevMax endSeq now syn noText
          noLoss coldRun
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
  let beforeIdle := { cold with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok self6 := idleRun
  have idleKept : self6.incarnation.timers.ack = cold.incarnation.timers.ack ∧
      self6.incarnation.recv = cold.incarnation.recv ∧
      self6.incarnation.retrans = cold.incarnation.retrans ∧
      self6.incarnation.ecn = cold.incarnation.ecn ∧
      self6.incarnation.send_cold = cold.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have s76 : self7.incarnation.recv = self6.incarnation.recv ∧
      self7.incarnation.retrans = self6.incarnation.retrans ∧
      self7.incarnation.ecn = self6.incarnation.ecn ∧
      self7.incarnation.send_cold = self6.incarnation.send_cold :=
    ⟨(congrArg (fun x : conn.Conn B E => x.incarnation.recv) tailShape.2.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.retrans) tailShape.2.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.ecn) tailShape.2.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.send_cold) tailShape.2.1).trans rfl⟩
  have s7 : sent.incarnation.timers.ack = self7.incarnation.timers.ack ∧
      sent.incarnation.recv = self7.incarnation.recv ∧
      sent.incarnation.retrans = self7.incarnation.retrans ∧
      sent.incarnation.ecn = self7.incarnation.ecn ∧
      sent.incarnation.send_cold = self7.incarnation.send_cold :=
    ⟨(congrArg (fun x : conn.Conn B E => x.incarnation.timers.ack) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.recv) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.retrans) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.ecn) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.send_cold) tailShape.1).trans rfl⟩
  have ecn6 : sent.incarnation.ecn = cold.incarnation.ecn :=
    s7.2.2.2.1.trans (s76.2.2.1.trans idleKept.2.2.2.1)
  have cold6 : sent.incarnation.send_cold = cold.incarnation.send_cold :=
    s7.2.2.2.2.trans (s76.2.2.2.trans idleKept.2.2.2.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact s7.1.trans (tailShape.2.2.2.2.2.trans (idleKept.1.trans
      (congrArg conn.Timers.ack coldKept.1)))
  · exact s7.2.1.trans (s76.1.trans (idleKept.2.1.trans coldKept.2.1))
  · exact (congrArg conn.RetransLimits.probe_since
      (s7.2.2.1.trans (s76.2.1.trans idleKept.2.2.1))).trans coldKept.2.2.1
  · exact (congrArg conn.EcnState.ece_owed ecn6).trans coldKept.2.2.2.1
  · exact (congrArg conn.EcnState.timer_hold ecn6).trans coldKept.2.2.2.2.1
  · exact (congrArg conn.SendCold.ts_bytes cold6).trans coldKept.2.2.2.2.2.1
  · exact (congrArg conn.SendCold.ts_bytes_at cold6).trans coldKept.2.2.2.2.2.2.1
  · exact (congrArg conn.SendCold.prev_loss_end cold6).trans coldKept.2.2.2.2.2.2.2.1
  · exact (congrArg conn.SendCold.limited_credit cold6).trans coldKept.2.2.2.2.2.2.2.2

/-- **A SYN-only send** (`crates/layers/tcp/src/output.rs`, `Conn::sent`). On a plan with a SYN,
no ACK and no text, from a row with no previous loss end, `output.Conn.sent` keeps the
delayed-ACK timer, the unacknowledged count, RCV.WND's edge, the timestamp byte count
and its clock, the previous loss end, the ECN echo and timer hold, and the zero-window
probe clock: only an ACK-carrying send clears the delayed ACK and the unacknowledged
count and offers a window, only text moves the timestamp bytes, the loss end moves only
from a nonzero one, the ECN state moves only with text, and `sent_zwp` returns a SYN's
row unchanged. -/
theorem sent_synOnly_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (syn : (built.plan.flags &&& arrive.SYN) ≠ 0#u8)
    (noAck : (built.plan.flags &&& arrive.ACK) = 0#u8)
    (noText : built.plan.text = 0#u64)
    (noLoss : c.incarnation.send_cold.prev_loss_end = 0#u64)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1) :
    c1.incarnation.timers.ack = c.incarnation.timers.ack ∧
    c1.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
    c1.incarnation.recv.edge = c.incarnation.recv.edge ∧
    c1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
    c1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
    c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
    c1.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
    c1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit := by
  apply sent_walk_prefix iR iM eR eM now c c1 built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked unacked tupleRun remainder hs1cold
  obtain ⟨_, ack5, recv5⟩ := unacked noAck
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have ece5 : self5.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hold5 : self5.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have retrans5 : self5.incarnation.retrans = c.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tAck, tRecv, tCold, tEcn, tProbe⟩ := sent_tup_noText_fields iR iM eR eM self5 built.plan
    end1 c.incarnation.send.max now tc1 tuple noText tupleRun
  have tupCold := tCold.trans cold5
  have loss0 : (tupToConn tuple).incarnation.send_cold.prev_loss_end = 0#u64 :=
    (congrArg conn.SendCold.prev_loss_end tupCold).trans (cursor.2.2.2.2.2.trans noLoss)
  obtain ⟨fAck, fRecv, fProbe, fEce, fHold, fTs, fAt, fLoss, fCredit⟩ := sent_after_tuple_syn_fields iR iM eR eM
    (tupToConn tuple) c1 built.plan _ _ _ _ _ _ syn noText loss0 remainder
  have recvAll := fRecv.trans (tRecv.trans recv5)
  exact ⟨fAck.trans (tAck.trans ack5),
    congrArg conn.Receiving.unacknowledged recvAll,
    congrArg conn.Receiving.edge recvAll,
    fTs.trans ((congrArg conn.SendCold.ts_bytes tupCold).trans cursor.2.2.2.1),
    fAt.trans ((congrArg conn.SendCold.ts_bytes_at tupCold).trans cursor.2.2.2.2.1),
    fLoss.trans ((congrArg conn.SendCold.prev_loss_end tupCold).trans cursor.2.2.2.2.2),
    fEce.trans ((congrArg conn.EcnState.ece_owed tEcn).trans ece5),
    fHold.trans ((congrArg conn.EcnState.timer_hold tEcn).trans hold5),
    fProbe.trans (tProbe.trans (congrArg conn.RetransLimits.probe_since retrans5)),
    fCredit.trans ((congrArg conn.SendCold.limited_credit tupCold).trans hs1cold.2.2.1)⟩

#print axioms sent_synOnly_fields

end TcpLayerTopTimersBurstSent
