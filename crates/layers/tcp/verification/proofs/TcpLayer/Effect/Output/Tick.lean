import TcpLayer.Effect.Output.ProbeStep
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.Waits
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Conn.EndTimeWait
import FictionetLayerTcp.Groups.output_Conn_fin_unsent
import TcpLayer.Effect.Seq.Reached
import Library
import FictionetLayerTcp.Groups.output_Conn_tick
import FictionetLayerTcp.Groups.output_Conn_waits

/-! # `Conn::tick`, the one place proofs read it

`tick` advances the row's clock to `max self.now now`, checks `time_wait_due`
and whether `timers.wake` is reached, and either leaves the row quiet at the
stepped clock, closes an expired TIME-WAIT row via `close_row`, delegates to
`idle_due` (returning early if it closes the row), or handles retransmission
(releasing an idle ECN timer hold if active, firing `retransmit_timeout` when
due), delayed ACK, the persist timer (while `probing`, `probe_timeout` or the
time of the first probe, `ProbingTail`; else clearing it when nothing waits
for it), and `Timers::settle`.

`tick_effect` states all outcomes as `TickRun` (with `TickRetransRun` for the
retransmission stage and `TickTailRun` for the delayed-ACK, persist, and
settle tail). This is the only file that unfolds `output.Conn.tick`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

section Helpers

variable {B E : Type}

/-- Clock value after advancing to at least `now`. -/
def tickClock (self : conn.Conn B E) (now : U64) : U64 :=
  if now > self.now then now else self.now

/-- Row with `now` updated to `tickClock self now`. -/
abbrev tickClocked (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { self with now := tickClock self now }

/-- Row with `owes := true` and `now := tickClock self now`. -/
abbrev tickOwedRow (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { self with owes := true, now := tickClock self now }

/-- Row passed to `close_row` when TIME-WAIT is due. -/
abbrev tickTwCloseRow (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { self with
    owes := true,
    now := tickClock self now,
    reports := { self.reports with close := .Normal, pending := true } }

/-- Row passed to `rto_ms` when releasing an ECN timer hold. -/
abbrev tickEcnUnhold (self1 : conn.Conn B E) : conn.Conn B E :=
  { self1 with incarnation := { self1.incarnation with
      ecn := { self1.incarnation.ecn with timer_hold := false } } }

/-- Row passed to `refresh_cold_mask` when releasing an ECN timer hold. -/
abbrev tickEcnReleased (self1 : conn.Conn B E) (retransmit reducedUntil : U64) :
    conn.Conn B E :=
  { self1 with incarnation := { self1.incarnation with
      timers := { self1.incarnation.timers with retransmit := retransmit },
      ecn := { self1.incarnation.ecn with reduced_until := reducedUntil, timer_hold := false } } }

/-- Updated `ack_owed` after checking the delayed-ACK timer. -/
def tickAckOwed (self2 : conn.Conn B E) (ackDue : Bool) : Bool :=
  if ackDue then true else self2.incarnation.ack_owed

/-- Updated `timers.ack` after checking the delayed-ACK timer. -/
def tickAckTimer (self2 : conn.Conn B E) (ackDue : Bool) : U64 :=
  if ackDue then seq.FAR else self2.incarnation.timers.ack

/-- Row passed to `unsent` after the delayed-ACK update. -/
abbrev tickAcked (self2 : conn.Conn B E) (ackDue : Bool) : conn.Conn B E :=
  { self2 with incarnation := { self2.incarnation with
      ack_owed := tickAckOwed self2 ackDue,
      timers := { self2.incarnation.timers with ack := tickAckTimer self2 ackDue } } }

/-- The exact closing deadline represented by the last clock value. -/
def closingAtFar (self : conn.Conn B E) (now : U64) : Bool :=
  decide (now = seq.FAR) && self.incarnation.tw_at_far

/-- Whether the round has reached a scheduled deadline. -/
def tickWakeDue (self : conn.Conn B E) (now : U64) : Bool :=
  decide (self.incarnation.timers.wake.val < seq.FAR.val ∧
    self.incarnation.timers.wake.val ≤ now.val) || closingAtFar self now

theorem tickWakeDue_iff {self : conn.Conn B E} {now : U64} :
    tickWakeDue self now = true ↔
      (self.incarnation.timers.wake.val ≤ now.val ∧
        self.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ self.incarnation.tw_at_far = true) := by
  simp only [tickWakeDue, closingAtFar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> exact h.imp And.symm id

/-- Whether a released FIN-WAIT-2 row's deadline is due at `now`. -/
def isFinWait2Due (self : conn.Conn B E) (now : U64) : Bool :=
  (self.orphaned && finWait2State self.incarnation.state) &&
    (decide (self.incarnation.timers.time_wait.val < seq.FAR.val ∧
      self.incarnation.timers.time_wait.val ≤ now.val) || closingAtFar self now)

theorem isFinWait2Due_iff {self : conn.Conn B E} {now : U64} :
    isFinWait2Due self now = true ↔
      self.orphaned = true ∧ self.incarnation.state = .FinWait2 ∧
      ((self.incarnation.timers.time_wait.val ≤ now.val ∧
        self.incarnation.timers.time_wait.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ self.incarnation.tw_at_far = true)) := by
  cases state : self.incarnation.state <;>
    simp [isFinWait2Due, finWait2State, closingAtFar, state, and_comm]

theorem isFinWait2Due_state {self : conn.Conn B E} {now : U64}
    (due : isFinWait2Due self now = true) : self.incarnation.state = .FinWait2 :=
  (isFinWait2Due_iff.mp due).2.1

theorem not_fin_wait_2_due_of_state {self : conn.Conn B E} {now : U64}
    (other : self.incarnation.state ≠ .FinWait2) : isFinWait2Due self now ≠ true :=
  fun due => other (isFinWait2Due_state due)

/-- Whether a connection state is a SYN handshake state (`SynSent` or `SynReceived`). -/
def tickSynState : conn.State → Bool
  | .SynSent | .SynReceived => true
  | _ => false

/-- Updated `timers.persist` after checking the persist timer and whether text
or the FIN waits. -/
def tickPersistTimer (self2 : conn.Conn B E) (persistDue : Bool) (unsent : U64) : U64 :=
  if persistDue &&
      (((!waitsWith self2 unsent) || (self2.incarnation.send.max != self2.incarnation.send.una)) ||
        tickSynState self2.incarnation.state) then
    seq.FAR
  else self2.incarnation.timers.persist

/-- Final row returned after settling timers in the active tail of `Conn::tick`. -/
abbrev tickTailRow (self2 : conn.Conn B E) (ackDue : Bool) (settled : conn.Timers) :
    conn.Conn B E :=
  { self2 with incarnation := { self2.incarnation with
      ack_owed := tickAckOwed self2 ackDue,
      timers := settled } }

end Helpers

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the retransmission step of `Conn::tick` produces from `self1` at `now`. -/
inductive TickRetransRun (self1 : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | not_due
      (retrans_not_due : seq.reached self1.incarnation.timers.retransmit now = ok false) :
      TickRetransRun self1 now self1
  | timeout {self2 : conn.Conn B E}
      (retrans_due : seq.reached self1.incarnation.timers.retransmit now = ok true)
      (not_ecn_hold :
        ((self1.incarnation.send.max = self1.incarnation.send.una) &&
          self1.incarnation.ecn.timer_hold) = false)
      (timeout_ok : output.Conn.retransmit_timeout iR iM eR eM self1 now = ok self2) :
      TickRetransRun self1 now self2
  | ecn_hold_none {dataEnd : U64} {self2 : conn.Conn B E}
      (retrans_due : seq.reached self1.incarnation.timers.retransmit now = ok true)
      (ecn_hold :
        ((self1.incarnation.send.max = self1.incarnation.send.una) &&
          self1.incarnation.ecn.timer_hold) = true)
      (first_none : self1.incarnation.retrans.first_handoff = .None)
      (data_end_ok : conn.Sending.data_end self1.incarnation.send = ok dataEnd)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (tickEcnReleased self1 seq.FAR dataEnd) = ok self2) :
      TickRetransRun self1 now self2
  | ecn_hold_deferred_wait {rto : U64} {self2 : conn.Conn B E}
      (retrans_due : seq.reached self1.incarnation.timers.retransmit now = ok true)
      (ecn_hold :
        ((self1.incarnation.send.max = self1.incarnation.send.una) &&
          self1.incarnation.ecn.timer_hold) = true)
      (first_deferred : self1.incarnation.retrans.first_handoff = .Deferred)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (tickEcnUnhold self1) = ok rto)
      (retry_not_due :
        seq.reached (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto) now =
          ok false)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (tickEcnReleased self1
          (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
          self1.incarnation.ecn.reduced_until) = ok self2) :
      TickRetransRun self1 now self2
  | ecn_hold_deferred_due {rto dataEnd : U64} {self3 self2 : conn.Conn B E}
      (retrans_due : seq.reached self1.incarnation.timers.retransmit now = ok true)
      (ecn_hold :
        ((self1.incarnation.send.max = self1.incarnation.send.una) &&
          self1.incarnation.ecn.timer_hold) = true)
      (first_deferred : self1.incarnation.retrans.first_handoff = .Deferred)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (tickEcnUnhold self1) = ok rto)
      (retry_due :
        seq.reached (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto) now =
          ok true)
      (data_end_ok : conn.Sending.data_end self1.incarnation.send = ok dataEnd)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (tickEcnReleased self1
          (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto) dataEnd) =
          ok self3)
      (timeout_ok : output.Conn.retransmit_timeout iR iM eR eM self3 now = ok self2) :
      TickRetransRun self1 now self2

/-- What the delayed-ACK, persist and settle tail of `Conn::tick` produces. -/
inductive TickTailRun (self2 : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- The persist timer has not run out. -/
  | not_due {ackDue : Bool} {settled : conn.Timers}
      (ack_due_ok : seq.reached self2.incarnation.timers.ack now = ok ackDue)
      (persist_not_due : seq.reached self2.incarnation.timers.persist now = ok false)
      (settle_ok : conn.Timers.settle
        { self2.incarnation.timers with ack := tickAckTimer self2 ackDue } = ok settled) :
      TickTailRun self2 now (tickTailRow self2 ackDue settled)
  /-- The persist timer ran out while probing. -/
  | probing {ackDue : Bool} {out : conn.Conn B E}
      (ack_due_ok : seq.reached self2.incarnation.timers.ack now = ok ackDue)
      (persist_due : seq.reached self2.incarnation.timers.persist now = ok true)
      (probes : probing (tickAcked self2 ackDue) = true)
      (tail : ProbingTail iR iM eR eM (tickAcked self2 ackDue) now out) :
      TickTailRun self2 now out
  /-- The persist timer ran out while not probing: it stops when nothing waits for it. -/
  | persist_due {ackDue : Bool} {unsent : U64} {settled : conn.Timers}
      (ack_due_ok : seq.reached self2.incarnation.timers.ack now = ok ackDue)
      (persist_due : seq.reached self2.incarnation.timers.persist now = ok true)
      (no_probe : probing (tickAcked self2 ackDue) = false)
      (unsent_ok : conn.Conn.unsent iR iM eR eM (tickAcked self2 ackDue) = ok unsent)
      (settle_ok : conn.Timers.settle
        { self2.incarnation.timers with
          persist := tickPersistTimer self2 true unsent,
          ack := tickAckTimer self2 ackDue } = ok settled) :
      TickTailRun self2 now (tickTailRow self2 ackDue settled)

/-- What a run of `Conn::tick` on `self` at `now` answers. -/
inductive TickRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  | quiet
      (tw_due_ok : conn.Conn.time_wait_due iR iM eR eM (tickClocked self now) now = ok false)
      (wake_not_due : tickWakeDue self now = false) :
      TickRun self now (tickClocked self now)
  | time_wait_close {wake : Bool} {out : conn.Conn B E}
      (tw_due_ok : conn.Conn.time_wait_due iR iM eR eM (tickClocked self now) now = ok true)
      (wake_ok : seq.reached self.incarnation.timers.wake now = ok wake)
      (close_ok : arrive.Conn.close_row iR iM eR eM (tickTwCloseRow self now) = ok out) :
      TickRun self now out
  | fin_wait_2_deleted {out : conn.Conn B E}
      (tw_due_ok : conn.Conn.time_wait_due iR iM eR eM (tickClocked self now) now = ok false)
      (wake_due : tickWakeDue self now = true)
      (fw2_due : isFinWait2Due self now = true)
      (delete_ok : alive.Conn.flush_and_close iR iM eR eM (tickOwedRow self now) = ok out) :
      TickRun self now out
  | idle_closed {self1 : conn.Conn B E}
      (tw_due_ok : conn.Conn.time_wait_due iR iM eR eM (tickClocked self now) now = ok false)
      (wake_due : tickWakeDue self now = true)
      (not_fw2 : isFinWait2Due self now = false)
      (idle_due_ok : alive.Conn.idle_due iR iM eR eM (tickOwedRow self now) now = ok (true, self1)) :
      TickRun self now self1
  | timers {self1 self2 out : conn.Conn B E}
      (tw_due_ok : conn.Conn.time_wait_due iR iM eR eM (tickClocked self now) now = ok false)
      (wake_due : tickWakeDue self now = true)
      (not_fw2 : isFinWait2Due self now = false)
      (idle_due_ok : alive.Conn.idle_due iR iM eR eM (tickOwedRow self now) now = ok (false, self1))
      (retrans_run : TickRetransRun iR iM eR eM self1 now self2)
      (tail_run : TickTailRun iR iM eR eM self2 now out) :
      TickRun self now out

private theorem tickClock_step (self : conn.Conn B E) (now : U64) :
    (if now > self.now then ok now else ok self.now) = ok (tickClock self now) := by
  unfold tickClock
  split <;> rfl

private theorem with_fh_unhold_eq (c : conn.Conn B E) (fh : conn.FirstHandoff)
    (hfh : c.incarnation.retrans.first_handoff = fh) :
    { c with incarnation := { c.incarnation with
        retrans := { c.incarnation.retrans with first_handoff := fh },
        ecn := { c.incarnation.ecn with timer_hold := false } } } =
      tickEcnUnhold c := by
  rw [← hfh]

private theorem with_fh_released_eq (c : conn.Conn B E) (fh : conn.FirstHandoff)
    (hfh : c.incarnation.retrans.first_handoff = fh) (retransmit reducedUntil : U64) :
    { c with incarnation := { c.incarnation with
        timers := { c.incarnation.timers with retransmit := retransmit },
        retrans := { c.incarnation.retrans with first_handoff := fh },
        ecn := { c.incarnation.ecn with reduced_until := reducedUntil, timer_hold := false } } } =
      tickEcnReleased c retransmit reducedUntil := by
  rw [← hfh]

private theorem ack_step_eq (self2 : conn.Conn B E) (ackDue : Bool) :
    (if ackDue then ok (true, seq.FAR)
     else ok (self2.incarnation.ack_owed, self2.incarnation.timers.ack)) =
    ok (tickAckOwed self2 ackDue, tickAckTimer self2 ackDue) := by
  unfold tickAckOwed tickAckTimer
  cases ackDue <;> rfl

private theorem state_step_eq (self2 : conn.Conn B E) :
    (match self2.incarnation.state with
      | .Closed => ok (conn.State.Closed, false)
      | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, true)
      | .SynReceived => ok (conn.State.SynReceived, true)
      | .Established => ok (conn.State.Established, false)
      | .FinWait1 => ok (conn.State.FinWait1, false)
      | .FinWait2 => ok (conn.State.FinWait2, false)
      | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false)
      | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) =
    ok (self2.incarnation.state, tickSynState self2.incarnation.state) := by
  unfold tickSynState
  cases self2.incarnation.state <;> rfl

private theorem persist_step_eq (self2 : conn.Conn B E) (persistDue : Bool) (unsent : U64) :
    (if persistDue &&
        (((¬ waitsWith self2 unsent) || (self2.incarnation.send.max != self2.incarnation.send.una)) ||
          tickSynState self2.incarnation.state)
     then ok seq.FAR
     else ok self2.incarnation.timers.persist) =
    ok (tickPersistTimer self2 persistDue unsent) := by
  unfold tickPersistTimer
  cases waitsWith self2 unsent <;> cases persistDue <;>
    cases self2.incarnation.send.max != self2.incarnation.send.una <;>
    cases tickSynState self2.incarnation.state <;> rfl

private theorem not_or_bool (a b : Bool) : ((¬ a) || b) = (!a || b) := by
  cases a <;> cases b <;> rfl

/-- `TickRetransRun` is deterministic. -/
theorem TickRetransRun.det {self1 : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : TickRetransRun iR iM eR eM self1 now r1)
    (h2 : TickRetransRun iR iM eR eM self1 now r2) : r1 = r2 := by
  cases h1 <;> cases h2 <;> simp_all

/-- `ProbingTail` is deterministic. -/
theorem ProbingTail.det {row r1 r2 : conn.Conn B E} {now : U64} (h1 : ProbingTail iR iM eR eM row now r1)
    (h2 : ProbingTail iR iM eR eM row now r2) : r1 = r2 := by
  cases h1 <;> cases h2 <;> simp_all

/-- `TickTailRun` is deterministic. -/
theorem TickTailRun.det {self2 : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : TickTailRun iR iM eR eM self2 now r1)
    (h2 : TickTailRun iR iM eR eM self2 now r2) : r1 = r2 := by
  cases h1 <;> cases h2 <;> simp_all
  case probing.probing first _ _ second => exact first.det iR iM eR eM second

theorem tick_to_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (h : output.Conn.tick iR iM eR eM self now = ok out) :
    TickRun iR iM eR eM self now out := by
  unfold output.Conn.tick at h
  rw [tickClock_step self now, bind_ok] at h
  obtain ⟨twDue, htw, h⟩ := Library.bind_ok_inv h
  cases twDue with
  | true =>
    obtain ⟨wake, hwake, h⟩ := Library.bind_ok_inv h
    simp only [Bool.or_true, Bool.true_or, ↓reduceIte] at h
    exact .time_wait_close htw hwake h
  | false =>
    rw [TcpLayerTier1.reached_eq_set_first, bind_ok] at h
    simp only [Bool.or_false] at h
    by_cases wake : tickWakeDue self now = true
    · have gate := wake
      dsimp only [tickWakeDue, closingAtFar] at gate
      simp only [gate, ↓reduceIte, Bool.false_eq_true] at h
      obtain ⟨⟨state, due⟩, stateRun, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have result : (state, due) = (self.incarnation.state, finWait2State self.incarnation.state) :=
        Result.ok_injective (stateRun.symm.trans (fin_wait_2_state_step_eq self.incarnation.state))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
      rw [TcpLayerTier1.reached_eq_set_first, bind_ok] at h
      change (if isFinWait2Due self now then alive.Conn.flush_and_close iR iM eR eM (tickOwedRow self now)
        else _) = ok out at h
      cases hfw : isFinWait2Due self now with
      | true =>
        simp only [hfw, ↓reduceIte] at h
        exact .fin_wait_2_deleted htw wake hfw h
      | false =>
        simp only [hfw, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨b1, self1⟩, hidle, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        cases b1 with
        | true =>
          simp only [↓reduceIte, Result.ok.injEq] at h
          subst h
          exact .idle_closed htw wake hfw hidle
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, hb2, h⟩ := Library.bind_ok_inv h
          obtain ⟨self2, hret, htail⟩ := Library.bind_ok_inv h
          have retransRun : TickRetransRun iR iM eR eM self1 now self2 := by
            have h := hret
            cases b2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
              subst h
              exact .not_due hb2
            | true =>
              simp only [↓reduceIte] at h
              cases hecn :
                  ((self1.incarnation.send.max = self1.incarnation.send.una) &&
                    self1.incarnation.ecn.timer_hold) with
              | false =>
                simp only [hecn, Bool.false_eq_true, ↓reduceIte] at h
                exact .timeout hb2 hecn h
              | true =>
                simp only [hecn, ↓reduceIte, not_or_bool] at h
                cases hfh : self1.incarnation.retrans.first_handoff with
                | None =>
                  rw [hfh] at h
                  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                    Bool.true_or] at h
                  rw [TcpLayerTier1.reached_far now, bind_ok] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨dataEnd, hde, h⟩ := Library.bind_ok_inv h
                  obtain ⟨self3, hrefresh, hok⟩ := Library.bind_ok_inv h
                  have hself3 := Library.ok_inj hok
                  subst hself3
                  rw [with_fh_released_eq self1 .None hfh seq.FAR dataEnd] at hrefresh
                  exact .ecn_hold_none hb2 hecn hfh hde hrefresh
                | Deferred =>
                  rw [hfh] at h
                  simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.not_true, Bool.false_or] at h
                  obtain ⟨deadline, hdl, h⟩ := Library.bind_ok_inv h
                  obtain ⟨rto, hrto, hdl_eq⟩ := Library.bind_ok_inv hdl
                  have hdeq : deadline = core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto :=
                    (Library.ok_inj hdl_eq).symm
                  subst hdeq
                  rw [with_fh_unhold_eq self1 .Deferred hfh] at hrto
                  obtain ⟨retryDue, hretry, h⟩ := Library.bind_ok_inv h
                  cases retryDue with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
                    obtain ⟨self3, hrefresh, hok⟩ := Library.bind_ok_inv h
                    have hself3 := Library.ok_inj hok
                    subst hself3
                    rw [with_fh_released_eq self1 .Deferred hfh
                      (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
                      self1.incarnation.ecn.reduced_until] at hrefresh
                    exact .ecn_hold_deferred_wait hb2 hecn hfh hrto hretry hrefresh
                  | true =>
                    simp only [↓reduceIte] at h
                    obtain ⟨dataEnd, hde, h⟩ := Library.bind_ok_inv h
                    obtain ⟨self3, hrefresh, htimeout⟩ := Library.bind_ok_inv h
                    rw [with_fh_released_eq self1 .Deferred hfh
                      (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
                      dataEnd] at hrefresh
                    exact .ecn_hold_deferred_due hb2 hecn hfh hrto hretry hde hrefresh htimeout
          have tailRun : TickTailRun iR iM eR eM self2 now out := by
            have h := htail
            obtain ⟨ackDue, hack, h⟩ := Library.bind_ok_inv h
            rw [ack_step_eq self2 ackDue, bind_ok] at h
            simp only [uncurry_apply_pair] at h
            obtain ⟨persistDue, hpersist, h⟩ := Library.bind_ok_inv h
            cases persistDue with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨settled, hsettle, hret⟩ := Library.bind_ok_inv h
              have hout := Library.ok_inj hret
              subst hout
              exact .not_due hack hpersist hsettle
            | true =>
              simp only [↓reduceIte] at h
              rw [probing_eq, bind_ok] at h
              cases probes : probing (tickAcked self2 ackDue) with
              | true =>
                simp only [probes, ↓reduceIte] at h
                refine .probing hack hpersist probes ?_
                rw [probe_at_eq, bind_ok, TcpLayerTier1.seq_reached_eq, bind_ok, ← probeDue_of_probing probes] at h
                cases probe : probeDue (tickAcked self2 ackDue) now with
                | false =>
                  simp only [probe, Bool.false_eq_true, ↓reduceIte, settle_eq, bind_ok] at h
                  obtain rfl := Library.ok_inj h
                  exact .early (unprobed_of_early probes hpersist probe) probe
                | true =>
                  simp only [probe, ↓reduceIte] at h
                  obtain ⟨⟨ended, self3⟩, hto, h⟩ := Library.bind_ok_inv h
                  have hto := (probe_timeout_timed iR iM eR eM probes now _ _).mp hto
                  cases ended with
                  | true =>
                    simp only [uncurry_apply_pair, ↓reduceIte] at h
                    obtain rfl := Library.ok_inj h
                    exact .ended probe hto
                  | false =>
                    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, settle_eq, bind_ok] at h
                    obtain rfl := Library.ok_inj h
                    exact .owed probe hto
              | false =>
                simp only [probes, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨waits, hwaits, h⟩ := Library.bind_ok_inv h
                obtain ⟨hunsent⟩ := (waits_effect iR iM eR eM _ _).mp hwaits
                rename_i unsent
                obtain ⟨⟨st, syn⟩, hstStep, h⟩ := Library.bind_ok_inv h
                have hstEq := Result.ok_injective (hstStep.symm.trans (state_step_eq self2))
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstEq
                simp only [uncurry_apply_pair] at h
                obtain ⟨persistAt, hpStep, h⟩ := Library.bind_ok_inv h
                have hpEq := Result.ok_injective
                  (hpStep.symm.trans (persist_step_eq self2 true unsent))
                subst hpEq
                obtain ⟨settled, hsettle, hret⟩ := Library.bind_ok_inv h
                have hout := Library.ok_inj hret
                subst hout
                exact .persist_due hack hpersist probes hunsent hsettle
          exact .timers htw wake hfw hidle retransRun tailRun
    · have noWake := Bool.eq_false_of_not_eq_true wake
      have gate := noWake
      dsimp only [tickWakeDue, closingAtFar] at gate
      simp only [gate, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .quiet htw noWake

theorem tick_of_run {self : conn.Conn B E} {now : U64} {out : conn.Conn B E}
    (run : TickRun iR iM eR eM self now out) :
    output.Conn.tick iR iM eR eM self now = ok out := by
  unfold output.Conn.tick
  rw [tickClock_step self now, bind_ok]
  match run with
  | .quiet (tw_due_ok := htw) (wake_not_due := hwake) =>
    dsimp only [tickWakeDue, closingAtFar] at hwake
    rw [htw, bind_ok, TcpLayerTier1.reached_eq_set_first, bind_ok]
    simp only [Bool.or_false, hwake, Bool.false_eq_true, ↓reduceIte]
  | .time_wait_close (wake := wake) (tw_due_ok := htw) (wake_ok := hwake) (close_ok := hclose) =>
    rw [htw, bind_ok, hwake, bind_ok]
    simp only [Bool.or_true, Bool.true_or, ↓reduceIte]
    rw [end_time_wait_eq]
    exact hclose
  | .fin_wait_2_deleted (tw_due_ok := htw) (wake_due := hwake) (fw2_due := hfw)
      (delete_ok := hdel) =>
    dsimp only [tickWakeDue, closingAtFar] at hwake
    rw [htw, bind_ok, TcpLayerTier1.reached_eq_set_first, bind_ok]
    simp only [Bool.or_false, hwake, ↓reduceIte, Bool.false_eq_true]
    apply Library.bind_eq_ok.mpr
    refine ⟨(_, _), fin_wait_2_state_step_eq self.incarnation.state, ?_⟩
    simp only [uncurry_apply_pair]
    rw [TcpLayerTier1.reached_eq_set_first, bind_ok]
    change (if isFinWait2Due self now then _ else _) = ok out
    simp only [hfw, ↓reduceIte]
    exact hdel
  | .idle_closed (tw_due_ok := htw) (wake_due := hwake) (not_fw2 := hfw)
      (idle_due_ok := hidle) =>
    dsimp only [tickWakeDue, closingAtFar] at hwake
    rw [htw, bind_ok, TcpLayerTier1.reached_eq_set_first, bind_ok]
    simp only [Bool.or_false, hwake, ↓reduceIte, Bool.false_eq_true]
    apply Library.bind_eq_ok.mpr
    refine ⟨(_, _), fin_wait_2_state_step_eq self.incarnation.state, ?_⟩
    simp only [uncurry_apply_pair]
    rw [TcpLayerTier1.reached_eq_set_first, bind_ok]
    change (if isFinWait2Due self now then _ else _) = ok out
    simp only [hfw, Bool.false_eq_true, ↓reduceIte, hidle, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte]
  | .timers (tw_due_ok := htw) (wake_due := hwake) (not_fw2 := hfw)
      (idle_due_ok := hidle) (retrans_run := hret_run) (tail_run := htail_run) =>
    dsimp only [tickWakeDue, closingAtFar] at hwake
    rw [htw, bind_ok, TcpLayerTier1.reached_eq_set_first, bind_ok]
    simp only [Bool.or_false, hwake, ↓reduceIte, Bool.false_eq_true]
    apply Library.bind_eq_ok.mpr
    refine ⟨(_, _), fin_wait_2_state_step_eq self.incarnation.state, ?_⟩
    simp only [uncurry_apply_pair]
    rw [TcpLayerTier1.reached_eq_set_first, bind_ok]
    change (if isFinWait2Due self now then _ else _) = ok out
    simp only [hfw, Bool.false_eq_true, ↓reduceIte, hidle, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    cases hret_run
    case' not_due hb2 =>
      rw [hb2, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    case' timeout hb2 hecn hto =>
      rw [hb2, bind_ok]
      simp only [↓reduceIte, hecn, Bool.false_eq_true, hto, bind_ok]
    case' ecn_hold_none dataEnd hb2 hecn hfh hde hrefresh =>
      rw [hb2, bind_ok]
      simp only [↓reduceIte, hecn, not_or_bool]
      rw [hfh]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_or]
      rw [TcpLayerTier1.reached_far now, bind_ok]
      simp only [hde, bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [with_fh_released_eq _ .None hfh seq.FAR dataEnd]
      rw [hrefresh, bind_ok, bind_ok]
    case' ecn_hold_deferred_wait rto hb2 hecn hfh hrto hretry hrefresh =>
      rw [hb2, bind_ok]
      simp only [↓reduceIte, hecn, not_or_bool]
      rw [hfh]
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.not_true, Bool.false_or]
      rw [with_fh_unhold_eq _ .Deferred hfh, hrto, bind_ok, bind_ok]
      rw [hretry, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [with_fh_released_eq _ .Deferred hfh
        (core.num.U64.saturating_add _ rto) _]
      rw [hrefresh, bind_ok, bind_ok]
    case' ecn_hold_deferred_due rto dataEnd self3 hb2 hecn hfh hrto hretry hde hrefresh hto =>
      rw [hb2, bind_ok]
      simp only [↓reduceIte, hecn, not_or_bool]
      rw [hfh]
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.not_true, Bool.false_or]
      rw [with_fh_unhold_eq _ .Deferred hfh, hrto, bind_ok, bind_ok]
      rw [hretry, bind_ok]
      simp only [↓reduceIte]
      rw [hde, bind_ok]
      rw [with_fh_released_eq _ .Deferred hfh
        (core.num.U64.saturating_add _ rto) dataEnd]
      rw [hrefresh, bind_ok, hto, bind_ok]
    all_goals
      match htail_run with
      | .not_due (ack_due_ok := hack) (persist_not_due := hpersist) (settle_ok := hsettle) =>
        rw [hack, bind_ok]
        rw [ack_step_eq, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hpersist, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsettle, bind_ok]
      | .probing (ack_due_ok := hack) (persist_due := hpersist) (probes := probes) (tail := tail) =>
        rw [hack, bind_ok]
        rw [ack_step_eq, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hpersist, bind_ok]
        simp only [↓reduceIte]
        rw [probing_eq, bind_ok]
        simp only [probes, ↓reduceIte]
        rw [probe_at_eq, bind_ok, TcpLayerTier1.seq_reached_eq, bind_ok, ← probeDue_of_probing probes]
        cases tail with
        | early _ early =>
          simp only [early, Bool.false_eq_true, ↓reduceIte, settle_eq, bind_ok]
          rfl
        | ended probe timeout =>
          have timeout := (probe_timeout_timed iR iM eR eM probes now _ _).mpr timeout
          simp only [probe, ↓reduceIte]
          rw [timeout, bind_ok]
          simp only [uncurry_apply_pair, ↓reduceIte]
        | owed probe timeout =>
          have timeout := (probe_timeout_timed iR iM eR eM probes now _ _).mpr timeout
          simp only [probe, ↓reduceIte]
          rw [timeout, bind_ok]
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, settle_eq, bind_ok]
          rfl
      | .persist_due (unsent := unsent) (ack_due_ok := hack) (persist_due := hpersist)
          (no_probe := probes) (unsent_ok := hunsent) (settle_ok := hsettle) =>
        rw [hack, bind_ok]
        rw [ack_step_eq, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hpersist, bind_ok]
        simp only [↓reduceIte]
        rw [probing_eq, bind_ok]
        simp only [probes, Bool.false_eq_true, ↓reduceIte]
        rw [waits_of_unsent iR iM eR eM hunsent, bind_ok]
        apply Library.bind_eq_ok.mpr
        refine ⟨(_, _), state_step_eq _, ?_⟩
        simp only [uncurry_apply_pair]
        apply Library.bind_eq_ok.mpr
        refine ⟨_, persist_step_eq _ true unsent, ?_⟩
        apply Library.bind_eq_ok.mpr
        exact ⟨_, hsettle, rfl⟩

/-- `Conn::tick` moves the row clock first: pre-bumping `now` is idempotent. -/
theorem tick_now_bumped (self : conn.Conn B E) (now : U64) :
    output.Conn.tick iR iM eR eM { self with now := if now > self.now then now else self.now } now =
      output.Conn.tick iR iM eR eM self now := by
  unfold output.Conn.tick
  by_cases h : now > self.now
  · have hn : ¬ (now > now) := fun h0 => Nat.lt_irrefl now.val h0
    simp only [h, hn, ↓reduceIte, bind_ok]
  · simp only [h, ↓reduceIte, bind_ok]

/-- The effect lemma of `Conn::tick`, the only proof that unfolds it. -/
theorem tick_effect (self : conn.Conn B E) (now : U64) (out : conn.Conn B E) :
    output.Conn.tick iR iM eR eM self now = ok out ↔ TickRun iR iM eR eM self now out :=
  ⟨tick_to_run iR iM eR eM, tick_of_run iR iM eR eM⟩

/-- `TickRun` is deterministic. -/
theorem TickRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : conn.Conn B E}
    (h1 : TickRun iR iM eR eM self now r1)
    (h2 : TickRun iR iM eR eM self now r2) : r1 = r2 := by
  have e1 := tick_of_run iR iM eR eM h1
  have e2 := tick_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

end TcpEffect
