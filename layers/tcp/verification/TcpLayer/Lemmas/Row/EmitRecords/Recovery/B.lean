import TcpLayer.Lemmas.Row.EmitRecords.Ctx
/-! # TcpLayerTopRowEmitRecordsRecoveryB: `RowRecovery` clauses of the changed row across a row emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe
  DeferredOriginRowInv UnaSinceFar FlightCover ResentSync)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape sent_cold_fields)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-! ## Native facts of `output.Conn.sent` on the retry record -/

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The tail of `sent` after the tuple step keeps the first-handoff marker, and with no
SYN or FIN the whole retry record. -/
private theorem after_tuple_retrans (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.first_handoff = before.incarnation.retrans.first_handoff ∧
      (synFin = 0#u8 → sent.incarnation.retrans = before.incarnation.retrans) := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.first_handoff =
        before.incarnation.retrans.first_handoff ∧
      (synFin = 0#u8 → coldRow.incarnation.retrans = before.incarnation.retrans) := by
    split at coldRun
    · rename_i hsf
      refine ⟨?_, fun h0 => by subst h0; exact absurd hsf (by decide)⟩
      split at coldRun
      · split at coldRun
        · exact (sent_cold_fields iR iM eR eM before coldRow plan prevMax endSeq now
            coldRun).2.2.2.2.1
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; exact ⟨rfl, fun _ => rfl⟩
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

/-- The tuple step of a segment that uses no sequence space and carries no text keeps the
retry record. -/
private theorem tup_retrans_quiet (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
    (noText : plan.text = 0#u64) (quiet : end1 = plan.seq) :
    (tupToConn tup).incarnation.retrans = self5.incarnation.retrans := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  split at run
  · rename_i hc
    exfalso
    simp [noText, noMore, quiet] at hc
  · obtain rfl := ok_inj run
    rfl

/-- The tuple step of a segment that uses sequence space past SND.MAX, sent with nothing
outstanding (SND.MAX = SND.UNA), ends any deferred first handoff. -/
private theorem tup_handoff_cleared (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
    (occ : end1 ≠ plan.seq) (eqp : prev_max = self5.incarnation.send.una)
    (gt : prev_max.val < end1.val) :
    (tupToConn tup).incarnation.retrans.first_handoff = .None := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (tupToConn t1).incarnation.retrans.first_handoff =
        self5.incarnation.retrans.first_handoff := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.retrans.first_handoff =
            self5.incarnation.retrans.first_handoff := by
          split at hs6
          · exact (sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6).2.2.2.2.1
          · obtain rfl := ok_inj hs6; rfl
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        rfl
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35, x36, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at marker
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, hquad, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    dsimp only [tupToConn]
    split at hquad
    · obtain ⟨⟨fh, fd⟩, hh, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨_, _, hquad⟩ := bind_ok_inv hquad
      obtain ⟨⟨i50, i51, fh1, b16, es3⟩, h50, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨es4, at1⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨i52, b17⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      show fh1 = .None
      cases observed : rl1.first_handoff <;> simp [observed] at hh
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [Bool.false_eq_true, ↓reduceIte] at h50
        obtain ⟨⟨a, b, c⟩, _, h50⟩ := bind_ok_inv h50
        simp only [uncurry_apply_pair] at h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        exact e.2.2.1.symm
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [↓reduceIte] at h50
        obtain ⟨fh2, hfh2, h50⟩ := bind_ok_inv h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        rw [← e.2.2.1]
        split at hfh2
        · exact (ok_inj hfh2).symm
        · rename_i hng
          exact absurd gt hng
    · rename_i hc
      exfalso
      simp [bne_iff_ne, occ, eqp] at hc
  · rename_i hc
    exfalso
    simp [bne_iff_ne, occ, eqp] at hc

/-- A sent segment with no text, SYN or FIN keeps the retry record. -/
theorem sent_quiet_retrans (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (t0 : built.plan.text = 0#u64)
    (f0 : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    sent.incarnation.retrans = old.incarnation.retrans := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have quiet : end1 = built.plan.seq := by
    by_contra hne
    have z : (0#u64 : U64).val = 0 := rfl
    rcases occupied.mp hne with p | p
    · rw [t0, z] at p; exact absurd p (Nat.lt_irrefl 0)
    · exact p f0
  have tupleKept := tup_retrans_quiet iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun t0 quiet
  have nativeRetry : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  rw [(after_tuple_retrans iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder).2 f0,
    tupleKept, nativeRetry]

/-- A segment that uses sequence space from SND.UNA on, sent with nothing outstanding, ends
any deferred first handoff. -/
theorem sent_handoff_cleared (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (idle : old.incarnation.send.una = old.incarnation.send.max)
    (occ : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (seqGe : old.incarnation.send.una.val ≤ built.plan.seq.val) :
    sent.incarnation.retrans.first_handoff = .None := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle' tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState hend occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have hne : end1 ≠ built.plan.seq := occupied.mpr occ
  have hge : built.plan.seq.val ≤ end1.val := by
    rw [hend]; split <;> split <;> omega
  have hne' : end1.val ≠ built.plan.seq.val := fun h => hne (UScalar.eq_of_val_eq h)
  have hmax : old.incarnation.send.max.val = old.incarnation.send.una.val := by rw [idle]
  have hgt : old.incarnation.send.max.val < end1.val := by omega
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have eqp : old.incarnation.send.max = self5.incarnation.send.una := by rw [una5, idle]
  have cleared := tup_handoff_cleared iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun hne eqp hgt
  rw [(after_tuple_retrans iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder).1, cleared]

/-! ### A send without text: the cold send fields, the ECN echo and hold, the probe mark

`Conn::sent` of a plan with no text moves no timestamp byte count, sets no zero-window probe
mark (`sent_zwp` marks only text), clears no CWR or ECN-Echo state and changes the previous
loss end only from a nonzero one (`sent_cold`). -/

/-- The cold send of a plan without text. -/
private theorem sent_cold_noText (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (noText : pl.text = 0#u64)
    (noLoss : c.incarnation.send_cold.prev_loss_end = 0#u64)
    (h : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
    c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
    c'.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  have noPos : ¬ (0 < pl.text.val) := by rw [noText]; decide
  have tail : ∀ sc : conn.SendCold,
      TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM
        { c with incarnation.send_cold := sc } pl pm endSeq now = ok c' →
      sc.ts_bytes = c.incarnation.send_cold.ts_bytes →
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at →
      sc.prev_loss_end = c.incarnation.send_cold.prev_loss_end →
      c'.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
      c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
      c'.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
    intro sc run hts hat hple
    unfold TcpLayerTopTimersEmitSent.sentColdTail at run
    obtain ⟨self1, hs1, run⟩ := bind_ok_inv run
    have hs1f : self1.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
        self1.incarnation.ecn = c.incarnation.ecn ∧ self1.incarnation.send_cold = sc := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · exact ⟨rfl, rfl, rfl⟩
        · simp [noPos]
      · obtain rfl := ok_inj hs1; exact ⟨rfl, rfl, rfl⟩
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
    have keep2 : self2.incarnation.retrans.probe_seen = c.incarnation.retrans.probe_seen ∧
        self2.incarnation.ecn = c.incarnation.ecn ∧
        self2.incarnation.send_cold = sc := by
      subst hs2_eq
      exact hs1f
    obtain ⟨⟨r, b1⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨timed, timedRun, timedFrame, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
      self2.incarnation.send_cold self2.incarnation.send.una self2.incarnation.send.iss pl.seq pm endSeq
      self2.incarnation.send.window (pl.flags &&& arrive.SYN) b1
    rw [timedRun, bind_ok] at run
    have t1 : timed.ts_bytes = self2.incarnation.send_cold.ts_bytes :=
      (congrArg conn.SendCold.ts_bytes timedFrame).trans rfl
    have t2 : timed.ts_bytes_at = self2.incarnation.send_cold.ts_bytes_at :=
      (congrArg conn.SendCold.ts_bytes_at timedFrame).trans rfl
    have t3 : timed.prev_loss_end = self2.incarnation.send_cold.prev_loss_end :=
      (congrArg conn.SendCold.prev_loss_end timedFrame).trans rfl
    have sc2 := keep2.2.2
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨sc1, hsc1, run⟩ := bind_ok_inv run
    have hsc1_f : sc1.ts_bytes = timed.ts_bytes ∧ sc1.ts_bytes_at = timed.ts_bytes_at ∧
        sc1.prev_loss_end = timed.prev_loss_end := by
      split at hsc1 <;> first
        | (obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; exact ⟨rfl, rfl, rfl⟩)
        | (obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl⟩)
    have ts1 : sc1.ts_bytes = c.incarnation.send_cold.ts_bytes := by
      rw [hsc1_f.1, t1, sc2, hts]
    have at1 : sc1.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at := by
      rw [hsc1_f.2.1, t2, sc2, hat]
    have loss1 : sc1.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
      rw [hsc1_f.2.2, t3, sc2, hple]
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
      exact ⟨keep2.1, congrArg conn.EcnState.ece_owed keep2.2.1,
        congrArg conn.EcnState.timer_hold keep2.2.1, ts1, at1, hi4_eq.trans loss1⟩
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact tail _ h rfl rfl rfl
  · exact tail _ h rfl rfl rfl

/-- The text and retransmit step of a send without text keeps the cold send fields, the
ECN state and the probe mark. -/
private theorem tup_noText (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64)
    (timerChanged : Bool) (tuple : TcpLayerTopTimersBurstSent.SentTup B E)
    (noText : plan.text = 0#u64)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.send_cold = row.incarnation.send_cold ∧
      (tupToConn tuple).incarnation.ecn = row.incarnation.ecn ∧
      (tupToConn tuple).incarnation.retrans.probe_seen = row.incarnation.retrans.probe_seen := by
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
        exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := ok_inj run
    exact ⟨rfl, rfl, rfl⟩

/-- The tail of a send without text after the tuple step. -/
private theorem after_tuple_noText (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (noText : plan.text = 0#u64)
    (noLoss : before.incarnation.send_cold.prev_loss_end = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.probe_seen = before.incarnation.retrans.probe_seen ∧
    sent.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
    sent.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
    sent.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
    sent.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
    sent.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end := by
  unfold sentAfterTuple at remainder
  obtain ⟨cold, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : cold.incarnation.retrans.probe_seen = before.incarnation.retrans.probe_seen ∧
      cold.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
      cold.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
      cold.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
      cold.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
      cold.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end := by
    simp only [noText, ↓reduceIte] at coldRun
    split at coldRun
    · split at coldRun
      · exact sent_cold_noText iR iM eR eM before cold plan prevMax endSeq now noText noLoss coldRun
      · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj coldRun; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { cold with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.retrans = cold.incarnation.retrans ∧
      self6.incarnation.ecn = cold.incarnation.ecn ∧
      self6.incarnation.send_cold = cold.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      exact ⟨rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      exact ⟨rfl, rfl, rfl⟩
  have rAll : sent.incarnation.retrans = cold.incarnation.retrans := by
    rw [tailShape.1, tailShape.2.1]; exact idleKept.1
  have eAll : sent.incarnation.ecn = cold.incarnation.ecn := by
    rw [tailShape.1, tailShape.2.1]; exact idleKept.2.1
  have cAll : sent.incarnation.send_cold = cold.incarnation.send_cold := by
    rw [tailShape.1, tailShape.2.1]; exact idleKept.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rAll]; exact coldKept.1
  · rw [eAll]; exact coldKept.2.1
  · rw [eAll]; exact coldKept.2.2.1
  · rw [cAll]; exact coldKept.2.2.2.1
  · rw [cAll]; exact coldKept.2.2.2.2.1
  · rw [cAll]; exact coldKept.2.2.2.2.2

/-- **A send without text** (`Conn::sent`) keeps the zero-window probe mark, the ECN-Echo
owed and the ECN timer hold, the timestamp byte count and its clock, and a zero previous
loss end. -/
theorem sent_noText_fields (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (noText : built.plan.text = 0#u64)
    (noLoss : old.incarnation.send_cold.prev_loss_end = 0#u64) :
    sent.incarnation.retrans.probe_seen = old.incarnation.retrans.probe_seen ∧
    sent.incarnation.ecn.ece_owed = old.incarnation.ecn.ece_owed ∧
    sent.incarnation.ecn.timer_hold = old.incarnation.ecn.timer_hold ∧
    sent.incarnation.send_cold.ts_bytes = old.incarnation.send_cold.ts_bytes ∧
    sent.incarnation.send_cold.ts_bytes_at = old.incarnation.send_cold.ts_bytes_at ∧
    sent.incarnation.send_cold.prev_loss_end = old.incarnation.send_cold.prev_loss_end := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have cold5 : self5.incarnation.send_cold = { self1.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } := by
    rw [shape5, shape4, shape3, shape2]
  have ecn5 : self5.incarnation.ecn = old.incarnation.ecn := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have retrans5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tCold, tEcn, tSeen⟩ := tup_noText iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText tupleRun
  have tupCold := tCold.trans cold5
  have loss0 : (tupToConn tuple).incarnation.send_cold.prev_loss_end = 0#u64 :=
    (congrArg conn.SendCold.prev_loss_end tupCold).trans (cursor.2.2.2.2.2.trans noLoss)
  obtain ⟨fSeen, fEce, fHold, fTs, fAt, fLoss⟩ := after_tuple_noText iR iM eR eM
    (tupToConn tuple) sent built.plan _ _ _ _ _ _ noText loss0 remainder
  have ecnAll := tEcn.trans ecn5
  exact ⟨fSeen.trans (tSeen.trans (congrArg conn.RetransLimits.probe_seen retrans5)),
    fEce.trans (congrArg conn.EcnState.ece_owed ecnAll),
    fHold.trans (congrArg conn.EcnState.timer_hold ecnAll),
    fTs.trans ((congrArg conn.SendCold.ts_bytes tupCold).trans cursor.2.2.2.1),
    fAt.trans ((congrArg conn.SendCold.ts_bytes_at tupCold).trans cursor.2.2.2.2.1),
    fLoss.trans ((congrArg conn.SendCold.prev_loss_end tupCold).trans cursor.2.2.2.2.2)⟩

/-- The tail of `sent` after the tuple step of a segment with text keeps the retry record:
the cold call there is for a SYN or FIN without text. -/
private theorem after_tuple_text (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (text : 0 < plan.text.val)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans = before.incarnation.retrans := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow = before := by
    split at coldRun
    · split at coldRun
      · rename_i h0
        rw [h0] at text
        exact absurd text (by decide)
      · exact (ok_inj coldRun).symm
    · exact (ok_inj coldRun).symm
  subst coldKept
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
  rw [tailShape.1, tailShape.2.1]
  exact idleKept

/-- The tuple step of a segment with text, the cold tail live: the zero-window probe mark is
set by text with no SYN into a zero send window (`sent_zwp`), else kept. -/
private theorem tup_probe_text (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
    (text : 0 < plan.text.val)
    (cold : self5.incarnation.send.window = 0#u64 →
      TcpLayerTopTimersBurstSent.textColdTail self5.incarnation.cold_mask) :
    (tupToConn tup).incarnation.retrans.probe_seen =
      (if self5.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
          0 < plan.text.val then true else self5.incarnation.retrans.probe_seen) := by
  have textP : plan.text > 0#u64 := by
    simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using text
  unfold sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have seen1 : (tupToConn t1).incarnation.retrans.probe_seen =
        (if self5.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
          0 < plan.text.val then true else self5.incarnation.retrans.probe_seen) := by
      obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
      simp only [lift, bind_ok] at ht1
      obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
      have m6 : self6.incarnation.retrans.probe_seen =
          (if self5.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
            0 < plan.text.val then true else self5.incarnation.retrans.probe_seen) := by
        split at hs6
        · exact TcpLayerTopTimersEmitSent.sent_cold_probe_seen iR iM eR eM
            { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
            prev_max end1 now (fun hw => (cold hw).2) hs6
        · rename_i gate
          by_cases hw : self5.incarnation.send.window = 0#u64
          · exact absurd (cold hw).1 gate
          · obtain rfl := ok_inj hs6
            simp [hw]
      obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
      simp only [uncurry_apply_pair] at ht1
      obtain rfl := ok_inj ht1
      exact m6
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35, x36, x36b, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at seen1
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, hquad, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    dsimp only [tupToConn]
    split at hquad
    · obtain ⟨⟨fh, fd⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨_, _, hquad⟩ := bind_ok_inv hquad
      obtain ⟨⟨i50, i51, fh1, b16, es3⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨es4, at1⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨i52, b17⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      exact seen1
    · obtain ⟨⟨i50, b16⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      exact seen1
  · rename_i noStep
    exact absurd (by simp [textP]) noStep

/-- **A send with text** (`Conn::sent`), the cold tail live: the zero-window probe mark is
set by text with no SYN into a zero send window (`sent_zwp`, RFC 9293 section 3.8.6.1),
else kept. -/
theorem sent_probe_seen_text (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (text : 0 < built.plan.text.val)
    (cold : old.incarnation.send.window = 0#u64 →
      TcpLayerTopTimersBurstSent.textColdTail old.incarnation.cold_mask) :
    sent.incarnation.retrans.probe_seen =
      (if old.incarnation.send.window = 0#u64 ∧ (built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          0 < built.plan.text.val then true else old.incarnation.retrans.probe_seen) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have mask5 : self5.incarnation.cold_mask = old.incarnation.cold_mask := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have win5 : self5.incarnation.send.window = old.incarnation.send.window := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have seen5 : self5.incarnation.retrans.probe_seen = old.incarnation.retrans.probe_seen := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have tupSeen := tup_probe_text iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1
    tuple tupleRun text (fun hw => by rw [mask5]; exact cold (by rw [← win5]; exact hw))
  have kept := after_tuple_text iR iM eR eM (tupToConn tuple) sent built.plan _ _ _ _ _ _ text remainder
  rw [kept, tupSeen, win5, seen5]

/-- The tail of `sent` after the tuple step of a segment without text keeps the zero-window
probe mark: a cold call there sends no text (`sent_zwp` marks only text). -/
private theorem after_tuple_noText_seen (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (noText : plan.text = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.probe_seen = before.incarnation.retrans.probe_seen := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.probe_seen = before.incarnation.retrans.probe_seen := by
    split at coldRun
    · split at coldRun
      · rename_i htx
        rw [TcpLayerTopTimersEmitSent.sent_cold_probe_seen iR iM eR eM before coldRow plan prevMax
          endSeq now (fun _ h => bne_iff_ne.mp htx h.2) coldRun]
        simp [noText]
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

/-- **A send without text** (`Conn::sent`) keeps the zero-window probe mark. -/
theorem sent_probe_seen_noText (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (noText : built.plan.text = 0#u64) :
    sent.incarnation.retrans.probe_seen = old.incarnation.retrans.probe_seen := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have seen5 : self5.incarnation.retrans.probe_seen = old.incarnation.retrans.probe_seen := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨_, _, tSeen⟩ := tup_noText iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText tupleRun
  rw [after_tuple_noText_seen iR iM eR eM (tupToConn tuple) sent built.plan _ _ _ _ _ _ noText
    remainder, tSeen, seen5]

end Native


section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-! ## Facts of the emit read by the retry clauses -/

/-- Nothing outstanding on a matched row: no earliest outstanding position. -/
theorem eo_none_of_rm {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l0 : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {i : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l0 nm r i) (hf : HasFourTuple r.state)
    (heq : r.send.una = r.send.max) (hle : r.send.iss.val ≤ r.send.max.val) :
    earliestOutstanding i.agreed (proj (entries i.log)) = none := by
  by_cases hlt : r.send.iss.val < r.send.max.val
  · obtain ⟨_, hu, hn, _⟩ := hrm.snd_sync hf hlt
    change earliestOutstanding i.agreed i.proto = none
    simp [earliestOutstanding, hu, hn, heq]
  · have hmi : r.send.max.val = r.send.iss.val := by omega
    obtain ⟨hnil, _⟩ := hrm.unsent_syn_no_syns hf hmi
    change earliestOutstanding i.agreed i.proto = none
    simp [earliestOutstanding, TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil]

/-- A row emit that leaves nothing outstanding sent no text, SYN or FIN, at SND.UNA = SND.MAX. -/
theorem emit_quiet (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row'.send.una = row'.send.max) :
    row.send.una = row.send.max ∧ s'.built.plan.text = 0#u64 ∧
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧ end1 = s'.built.plan.seq ∧
      row'.send.max = row.send.max := by
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hm := C.hcur.max_val
  have hv : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg (·.val) h
  have una_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
  have nocc : ¬ (0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    intro occ
    have hne := C.hcur.end_ne.mpr occ
    have hend := C.hcur.end_val
    have hge : s'.built.plan.seq.val ≤ end1.val := by
      rw [hend]; split <;> split <;> omega
    have hne' : end1.val ≠ s'.built.plan.seq.val := fun e => hne (UScalar.eq_of_val_eq e)
    have una_next := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
    have next_max := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
    have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
    rw [hu] at hv
    omega
  have hend1 : end1 = s'.built.plan.seq := by
    by_contra hne; exact nocc (C.hcur.end_ne.mp hne)
  have hmax' : row'.incarnation.send.max.val = row.incarnation.send.max.val := by
    rw [hm, hend1]; omega
  refine ⟨?_, ?_, ?_, hend1, UScalar.eq_of_val_eq hmax'⟩
  · apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val = row.incarnation.send.max.val
    rw [hu] at hv; omega
  · apply UScalar.eq_of_val_eq
    have z : (0#u64 : U64).val = 0 := rfl
    rw [z]; omega
  · by_contra hf; exact nocc (Or.inr hf)

/-- An emit that sends no FIN keeps the row's state. -/
private theorem emit_state_of_noFin (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (f0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    row'.state = row.state := by
  have hst := C.hpost.state_eq
  have z : ((0#u8 &&& arrive.FIN) != 0#u8) = false := by
    rw [TcpLayerTopTimersDeferred.zero_and_u8]; simp
  rw [f0, z] at hst
  simpa using hst

/-- A row emit leaves a CLOSED, LISTEN, TIME-WAIT or FIN-WAIT-2 row in its state. -/
private theorem emit_state_back (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row'.state = .Closed ∨ row'.state = .Listen ∨ row'.state = .TimeWait ∨
      row'.state = .FinWait2) :
    row.state = row'.state := by
  change row'.incarnation.state = _ ∨ row'.incarnation.state = _ ∨ row'.incarnation.state = _ ∨
    row'.incarnation.state = _ at h
  change row.incarnation.state = row'.incarnation.state
  rcases C.hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · exact e.symm
  all_goals rw [e] at h; simp at h

/-- After the emit the deferred first handoff is the old one, or none. -/
private theorem emit_handoff_none (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row.retrans.first_handoff = .None) : row'.retrans.first_handoff = .None := by
  rcases C.hpost.first_handoff_cleared_or_kept with e | e
  · exact e
  · exact e.trans h

/- `RowRecovery.retrans_origin_sync` across the emit: a retransmission timeout at a clock where
`now + RTO` saturates (`RtoProgressClock`) leaves the timer at FAR with data outstanding. Since
native 437341df5e (`Conn::sent`, output.rs) the resend at SND.UNA then resets `una_since` and
`retransmissions` only when the timer was stopped (`timers.retransmit == FAR` and nothing was
outstanding, `prev_max == send.una`) or under the ECN hold, so the stall and its timeout count
go on, as the log has them (`stalledSince_sent_keep`; `retransmissionTimeouts_snoc_other`).
Native run: `layers/tcp/tests/timer_witness.rs` `a_late_clock_resend_keeps_the_timeout_count`. -/

theorem emit_handoff_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.una = row'.send.max →
      (row'.retrans.first_handoff = .Deferred →
        ∃ o, deferredRtoOrigin (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some o ∧
          o.seq = UInt32.ofNat row'.send.una.val ∧ o.time = row'.retrans.retry_since.val ∧
          earliestRtoPosition (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some (UInt32.ofNat row'.send.una.val) ∧
          row'.retrans.retransmissions.val =
            min (retransmissionTimeouts (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) (UInt32.ofNat row'.send.una.val))
              U8.max) ∧
      (row'.retrans.first_handoff = .None → deferredRtoOrigin (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none) := by
  intro _ heq
  obtain ⟨huna_max, t0, f0, _, hmax'⟩ := emit_quiet C heq
  have hret : row'.incarnation.retrans = row.incarnation.retrans :=
    sent_quiet_retrans _ _ _ _ s'.clock row row' s'.built C.hsent t0 f0
  have hfh : row'.retrans.first_handoff = row.retrans.first_handoff :=
    congrArg conn.RetransLimits.first_handoff hret
  have hsince : row'.retrans.retry_since = row.retrans.retry_since :=
    congrArg conn.RetransLimits.retry_since hret
  have hcount : row'.retrans.retransmissions = row.retrans.retransmissions :=
    congrArg conn.RetransLimits.retransmissions hret
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  obtain ⟨hD, hN⟩ := h.handoff_sync C.hfour huna_max
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hdef := TcpProtoSpec.deferredRtoOrigin_snoc_sent inc.agreed (entries inc.log) tx more
  have hle : row.send.iss.val ≤ row.send.max.val := by
    have := C.ready.iss_una; have := C.ready.una_max; omega
  have eoOld := eo_none_of_rm C.hrm0 C.hfour huna_max hle
  have eoNew : earliestOutstanding inc.agreed (proj (entries inc.log ++ [.sent tx more])) = none := by
    have e := eo_none_of_rm C.hrm' (C.hcore.hasFourTuple_iff.mpr C.hfour) heq
      (by rw [hiss, hmax']; exact hle)
    rw [hent, hag] at e
    exact e
  have erp : earliestRtoPosition inc.agreed (entries inc.log ++ [.sent tx more]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    unfold earliestRtoPosition
    rw [eoOld, eoNew, hdef]
  rw [hag, hent, hdef, erp, hfh, hsince, hcount, hu]
  refine ⟨fun hdf => ?_, hN⟩
  obtain ⟨o, ho, hs, ht, hp, hc⟩ := hD hdf
  refine ⟨o, ho, hs, ht, hp, ?_⟩
  rw [retransmissionTimeouts_snoc_other _ _ _ (.sent tx more) (by intro t hh; cases hh)
    (by intro r n hh; cases hh), erp, hp]
  simpa using hc

theorem emit_deferred_origin (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _
  have d := h.deferred_origin C.hfour
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hdef := TcpProtoSpec.deferredRtoOrigin_snoc_sent inc.agreed (entries inc.log) tx more
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hwin : row'.send.window = row.send.window := C.hcur.window
  have hhold : row'.ecn.timer_hold = row.ecn.timer_hold := C.hpost.ecn_hold_kept
  -- the facts of a quiet emit (nothing outstanding after it)
  have quietFacts : row'.send.una = row'.send.max →
      row.send.una = row.send.max ∧ row'.state = row.state ∧
        row'.retrans = row.retrans ∧ row'.timers.retransmit = row.timers.retransmit := by
    intro heq
    obtain ⟨huna_max, t0, f0, hend1, _⟩ := emit_quiet C heq
    exact ⟨huna_max, emit_state_of_noFin C f0,
      sent_quiet_retrans _ _ _ _ s'.clock row row' s'.built C.hsent t0 f0,
      C.hpost.retransmit_kept_empty hend1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c0 l0 t0 heq armed held
    obtain ⟨huna_max, hst, hret, htimer⟩ := quietFacts heq
    rw [hst] at c0 l0 t0
    rw [htimer] at armed
    rw [hhold] at held
    rw [hret]
    exact d.unheld_deferred c0 l0 t0 huna_max armed held
  · intro hlt
    by_cases hflight : row.send.una.val < row.send.max.val
    · exact emit_handoff_none C (d.flight_no_handoff hflight)
    · have hidle : row.send.una = row.send.max := by
        apply UScalar.eq_of_val_eq
        have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
        change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hflight
        change row.incarnation.send.una.val = row.incarnation.send.max.val
        omega
      by_cases occ : 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · obtain ⟨_, _, una_next, next_max, _⟩ :=
          (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
        have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
        exact sent_handoff_cleared _ _ _ _ s'.clock row row' s'.built C.hsent hidle occ hseq
      · exfalso
        have hend1 : end1 = s'.built.plan.seq := by
          by_contra hne; exact occ (C.hcur.end_ne.mp hne)
        have hm := C.hcur.max_val
        have hu' : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
        have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
          C.ready.plan_facts.seq_le_max
        have hv : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg (·.val) hidle
        change row'.incarnation.send.una.val < row'.incarnation.send.max.val at hlt
        rw [hu', hm, hend1] at hlt
        omega
  · intro nl
    have hst := emit_state_back C (by rcases nl with e | e | e <;> simp [e])
    rw [← hst] at nl
    exact emit_handoff_none C (d.non_live_no_handoff nl)
  · intro fw
    have hst := emit_state_back C (Or.inr (Or.inr (Or.inr fw)))
    rw [← hst] at fw
    exact emit_handoff_none C (d.fin_acked_no_handoff fw)
  · intro pre hpre o ho
    rw [hag] at ho ⊢
    rw [hent] at hpre
    rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
    · exact d.syn_prefix_sync pre hp o ho
    · rw [hdef] at ho
      rw [TcpLayerTopRowRecovery.proj_snoc_sent, TcpLayerTopTimersSendRfc.sndState_synAcked_snoc_sent]
      exact d.syn_prefix_sync _ (List.prefix_refl _) o ho
  · intro _ heq hdf o ho
    obtain ⟨huna_max, _, hret, htimer⟩ := quietFacts heq
    have hps : row'.retrans.probe_since = row.retrans.probe_since := by rw [hret]
    rw [hret] at hdf
    rw [hag, hent, hdef] at ho
    rw [hu, hiss, hwin, hps, htimer]
    exact d.idle_probe_sync C.hfour huna_max hdf o ho
  · -- a quiet emit keeps every field `IdleProbeFar` reads; otherwise data is outstanding
    intro hf heq
    obtain ⟨huna_max, hst, hret, -⟩ := quietFacts heq
    have hmax : row'.send.max = row.send.max := by rw [← heq, hu, huna_max]
    exact d.idle_probe_far.of_same (fun f => hst ▸ f) hu hmax hiss hwin (by rw [hret]) (by rw [hret])
      hf heq

end Emit

#print axioms sent_noText_fields
#print axioms emit_handoff_sync
#print axioms emit_deferred_origin

end TcpLayerTopRowEmitRecords
