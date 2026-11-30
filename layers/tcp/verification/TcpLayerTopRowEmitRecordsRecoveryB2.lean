import TcpLayerTopRowEmitRecordsRecoveryB

/-! # TcpLayerTopRowEmitRecordsRecoveryB2: more `RowRecovery` clauses of the changed row across a row emit

`una_since_far`: a stall clock at the clock's last value (`una_since = seq.FAR`) still has no
retransmission timer armed after the emit. A send moves `una_since` only to `now`
(`sent_since_cases`), so `una_since = seq.FAR` after it means `now = seq.FAR`, where every arm
saturates to `seq.FAR`; a send that keeps the old stall clock keeps a timer the old row had at
`seq.FAR`, or (from nothing outstanding) arms one at `now + RTO = seq.FAR`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery KarnBefore KarnAfter RtoEst LastSendLe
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

/-! ## Native facts of `output.Conn.sent` on the stall clock -/

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The tail of `sent` after the tuple step keeps the stall clock and its count. -/
private theorem after_tuple_stall (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.una_since = before.incarnation.retrans.una_since ∧
      sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.una_since =
        before.incarnation.retrans.una_since ∧
      coldRow.incarnation.retrans.retransmissions =
        before.incarnation.retrans.retransmissions := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact TcpLayerTopTimersEmitSent.sent_cold_retry_fields iR iM eR eM before coldRow
            plan prevMax endSeq now coldRun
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

/-- The tuple step on the stall clock and its count: a rearm (something occupied, the timer at
`seq.FAR` or nothing outstanding) with no deferred first handoff restarts both at `now` and 0
when the timer was at `seq.FAR` or under the ECN hold, with nothing outstanding before the send
(native 5b83662f75); a send with data outstanding before it, or with a deferred first handoff,
keeps both. -/
private theorem tup_stall_cases (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup) :
    ((self5.incarnation.retrans.first_handoff = .None ∧
        (self5.incarnation.timers.retransmit = seq.FAR ∨
          self5.incarnation.ecn.timer_hold = true) ∧
        prev_max = self5.incarnation.send.una ∧ end1 ≠ plan.seq) →
      (tupToConn tup).incarnation.retrans.una_since = now ∧
        (tupToConn tup).incarnation.retrans.retransmissions = 0#u8) ∧
    ((prev_max ≠ self5.incarnation.send.una ∨
        self5.incarnation.retrans.first_handoff = .Deferred) →
      (tupToConn tup).incarnation.retrans.una_since = self5.incarnation.retrans.una_since ∧
        (tupToConn tup).incarnation.retrans.retransmissions =
          self5.incarnation.retrans.retransmissions) := by
  unfold sentTupStep at run
  split at run
  · rename_i hbig
    obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (tupToConn t1).incarnation.retrans.first_handoff =
          self5.incarnation.retrans.first_handoff ∧
        (tupToConn t1).incarnation.retrans.una_since = self5.incarnation.retrans.una_since ∧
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
            self6.incarnation.retrans.una_since = self5.incarnation.retrans.una_since ∧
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
            exact ⟨F.2.2.2.2.1, R.1, R.2,
              congrArg (fun c : conn.Conn B E => c.incarnation.timers.retransmit) F.1,
              congrArg (fun c : conn.Conn B E => c.incarnation.send.una) F.1, F.2.2.2.2.2⟩
          · obtain rfl := ok_inj hs6; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
      x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35,
      x36, rl1, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53,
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
          refine ⟨fun _ => ⟨?_, ?_⟩, fun hk => ?_⟩
          · show i50 = now; rw [← e1, ← r1]
          · show i51 = 0#u8; rw [← e2, ← r2]
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hreset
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

/-- **`Conn::sent` on the stall clock and its count** (native 5b83662f75). A send that occupies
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
      sent.incarnation.retrans.una_since = now ∧
        sent.incarnation.retrans.retransmissions = 0#u8) ∧
    ((old.incarnation.send.max ≠ old.incarnation.send.una ∨
        old.incarnation.retrans.first_handoff = .Deferred) →
      sent.incarnation.retrans.una_since = old.incarnation.retrans.una_since ∧
        sent.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions) := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState _end endNe _next _max _acked _unacked tupleRun
    remainder
  have retry5 : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have timer5 : self5.incarnation.timers.retransmit = old.incarnation.timers.retransmit := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have hold5 : self5.incarnation.ecn.timer_hold = old.incarnation.ecn.timer_hold := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tailSince, tailCount⟩ :=
    after_tuple_stall iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder
  rw [tailSince, tailCount]
  obtain ⟨reset, keep⟩ := tup_stall_cases iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun
  rw [retry5, timer5, una5, hold5] at reset
  rw [retry5, una5] at keep
  rw [retry5] at keep
  exact ⟨fun ⟨n, f, m, occ⟩ => reset ⟨n, f, m, endNe.mpr occ⟩, keep⟩

/-- **`Conn::sent` on the stall clock**: it keeps `una_since`, or restarts it at a rearm with no
deferred first handoff (the timer at `seq.FAR`, or nothing outstanding before the send). -/
theorem sent_since_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.una_since = old.incarnation.retrans.una_since ∨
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

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery.una_since_far` across the emit.** -/
theorem emit_una_since_far (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    UnaSinceFar row' := by
  intro _ hcase hfar
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ft0⟩ :=
    C.hRowsP.1.slot_wf at_ row C.hslot
  obtain ⟨_, _, una_next, next_max, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, f_rto_lo, _, _, f_us, _⟩ := w_ft0 C.hfour
  have farMax : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersWake.far_val
  -- the stall clock is at most the clock, so a stall clock at `seq.FAR` puts the clock there
  have hus : row.incarnation.retrans.una_since.val ≤ s'.clock.val := by
    rw [← C.hnow]; exact f_us
  have hus' := C.hpost.una_since_le hus
  have hclk : s'.clock.val = 18446744073709551615 := by
    have hb : s'.clock.val < 2 ^ 64 := by have := s'.clock.hBounds; simpa using this
    have hv : row'.incarnation.retrans.una_since.val = seq.FAR.val := congrArg (·.val) hfar
    omega
  obtain ⟨e2, cur2, timer, _, _, _, alloc⟩ :=
    TcpLayerTopTimersBurstSent.sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built f_rto_lo
      C.hsent
  have satur : min (s'.clock.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max =
      18446744073709551615 := by
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    rw [this, hclk]; omega
  by_contra hne
  have hneV : row'.incarnation.timers.retransmit.val ≠ 18446744073709551615 := by
    intro e; apply hne; apply UScalar.eq_of_val_eq; rw [farMax]; exact e
  have kept : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit := by
    rcases timer with k | a
    · exact k
    · exact absurd (a.trans satur) hneV
  have oldNe : row.incarnation.timers.retransmit ≠ seq.FAR := by
    intro e; exact hne (kept.trans e)
  -- the old row had nothing outstanding and no deferred first handoff
  have idleNone : row.incarnation.send.una = row.incarnation.send.max ∧
      row.incarnation.retrans.first_handoff = .None := by
    have cases := sent_since_cases _ _ _ _ s'.clock row row' s'.built C.hsent
    rcases cases with k | ⟨n, c⟩
    · have hsince : row.retrans.una_since = seq.FAR := by
        change row'.incarnation.retrans.una_since = seq.FAR at hfar
        rw [k] at hfar; exact hfar
      by_cases stall : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
      · exact absurd (h.una_since_far C.hfour stall hsince) oldNe
      · have hu : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
        have nf : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val :=
          fun x => stall (Or.inl x)
        refine ⟨UScalar.eq_of_val_eq ?_, ?_⟩
        · omega
        · cases hfh : row.incarnation.retrans.first_handoff
          · rfl
          · exact absurd (Or.inr hfh) stall
    · rcases c with c | c
      · exact absurd c oldNe
      · exact ⟨c.symm, n⟩
  obtain ⟨idle, none⟩ := idleNone
  have hfh' : row'.incarnation.retrans.first_handoff = .None := by
    rcases C.hpost.first_handoff_cleared_or_kept with e | e
    · exact e
    · exact e.trans none
  have flight' : row'.incarnation.send.una.val < row'.incarnation.send.max.val := by
    rcases hcase with f | d
    · exact f
    · change row'.incarnation.retrans.first_handoff = .Deferred at d
      rw [hfh'] at d; cases d
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hm := C.hcur.max_val
  have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have hidle : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg (·.val) idle
  have occ : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    by_contra nocc
    have hend1 : end1 = s'.built.plan.seq := by
      by_contra hne1; exact nocc (C.hcur.end_ne.mp hne1)
    rw [hu, hm, hend1] at flight'
    omega
  have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
  have seqUna : s'.built.plan.seq = row.incarnation.send.una := by
    apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val ≤ s'.built.plan.seq.val at hseq
    omega
  have lower := alloc (cur2.end_ne.mpr occ) seqUna (by omega)
    (fun _ d => by rw [none] at d; cases d) hne
  rw [satur] at lower
  have hb : row'.incarnation.timers.retransmit.val < 2 ^ 64 := by
    have := row'.incarnation.timers.retransmit.hBounds; simpa using this
  omega

/-- The largest of `f` over a list bounds each member's value. -/
private theorem foldl_max_ge_of_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) (x : α), x ∈ xs → f x ≤ xs.foldl (fun n t => max n (f t)) init
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | y :: ys, init, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine Nat.le_trans (Nat.le_max_right init (f x)) ?_
      clear hx
      have hmono : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun n t => max n (f t)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left a (f z)) (ih _)
      exact hmono ys (max init (f x))
    · exact foldl_max_ge_of_mem f ys (max init (f y)) x hmem

/-- A log with an initial SYN of ours sent: SND.MAX is past the ISS (`OurSynIss`: the
first one is at the ISS and spans at most SND.MAX - ISS, and a SYN spans at least one). -/
private theorem iss_lt_max_of_ourSyn {Bf Rn : Type} {row : conn.Conn Bf Rn} {p : List Event}
    (ours : TcpLayerTopRowReads.OurSynIss row p)
    (one : 1 ≤ ((ourSyns p).filter (·.isInitialSyn)).length) :
    row.send.iss.val < row.send.max.val := by
  obtain ⟨sg, hsg⟩ := List.exists_mem_of_length_pos (by omega :
    0 < ((ourSyns p).filter (·.isInitialSyn)).length)
  obtain ⟨hmem, hinit⟩ := List.mem_filter.mp hsg
  unfold ourSyns at hmem
  obtain ⟨hmap, _⟩ := List.mem_filter.mp hmem
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
  obtain ⟨o, ho⟩ : ∃ o, (txs p).find? (·.seg.isInitialSyn) = some o := by
    cases hf : (txs p).find? (·.seg.isInitialSyn) with
    | some o => exact ⟨o, rfl⟩
    | none => exact absurd hinit (by simpa using List.find?_eq_none.mp hf u hu)
  obtain ⟨_, span⟩ := ours o ho
  have hoMem : o ∈ txs p := List.mem_of_find?_eq_some ho
  have hoInit : o.seg.isInitialSyn = true := by
    have e := List.find?_some ho
    simpa using e
  have hoSyn : o.seg.isSyn = true := by
    unfold Segment.isInitialSyn at hoInit
    unfold Segment.isSyn
    simp only [Bool.and_eq_true] at hoInit
    exact hoInit.1
  have hfmem : o ∈ (txs p).filter
      (fun t => t.seg.isSyn && t.seg.header.seq == o.seg.header.seq) :=
    List.mem_filter.mpr ⟨hoMem, by simp [hoSyn]⟩
  have hge := foldl_max_ge_of_mem (fun t : Tx => t.seg.segLen) _ 0 o hfmem
  have hpos : 1 ≤ o.seg.segLen := by
    have hs : o.seg.header.flags.syn = true := by
      unfold Segment.isSyn at hoSyn; simpa using hoSyn
    unfold Segment.segLen
    simp only [hs, ↓reduceIte]
    omega
  omega

/-- **`RowRecovery.syn_resent_timeout` across the emit.** A SYN-SENT row sends only its SYN, at
SND.NXT = ISS (`PlanFlagFacts.synSent_next_iss`). A log that now has two initial SYNs had one
before: our SYN was out (`OurSynIss`) and SND.NXT was back at the ISS, which only the SYN-SENT
retransmission timeout does, in timeout recovery (`SynSentFresh.rewound_timeout`); the send keeps
the recovery state (`SentCursor.recovery`). -/
theorem emit_syn_resent_timeout (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    row'.state = .SynSent →
      1 < ((ourSyns (Inc.appendOwn inc [.entry (.sent tx more)]).proto).filter
        (·.isInitialSyn)).length →
      row'.congestion.recovery = .Timeout := by
  intro st more'
  have st0 : row.state = .SynSent := by
    have st' : row'.incarnation.state = .SynSent := st
    rcases C.hcore.state_step with same | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact same.symm.trans st'
    · exact absurd (e.symm.trans st') (by intro q; cases q)
    · exact absurd (e.symm.trans st') (by intro q; cases q)
    · exact absurd (e.symm.trans st') (by intro q; cases q)
  have hrec : row'.congestion.recovery = row.congestion.recovery := C.hcur.recovery
  rw [hrec]
  by_cases old2 : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length
  · exact h.syn_resent_timeout st0 old2
  · have proto : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
      show proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = _
      rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
      exact TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent _ tx more
    rw [proto] at more'
    have grow : ((ourSyns (inc.proto ++ [.sent tx])).filter (·.isInitialSyn)).length ≤
        ((ourSyns inc.proto).filter (·.isInitialSyn)).length + 1 := by
      have e : ourSyns (inc.proto ++ [.sent tx]) =
          ourSyns inc.proto ++ ([tx.seg].filter (·.isSyn)) := by
        simp [ourSyns, txs, List.filter_append, List.map_append, List.filterMap_append, Event.tx?]
      rw [e, List.filter_append, List.length_append]
      have : (([tx.seg].filter (·.isSyn)).filter (·.isInitialSyn)).length ≤ 1 := by
        simp only [List.filter_cons, List.filter_nil]
        split <;> simp only [List.filter_cons, List.filter_nil] <;> (try split) <;> simp
      omega
    have one : 1 ≤ ((ourSyns inc.proto).filter (·.isInitialSyn)).length := by omega
    have reads : RowReads row inc := C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)
    have fresh := reads.syn_sent st0
    exact fresh.rewound_timeout (iss_lt_max_of_ourSyn fresh.our_syn one)
      (C.hplan.1.synSent_next_iss st0)

end Emit

#print axioms sent_since_cases
#print axioms emit_una_since_far
#print axioms emit_syn_resent_timeout

end TcpLayerTopRowEmitRecords
