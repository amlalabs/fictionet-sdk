import QuicConnTimedWitness

/-!
# Closing and draining end at their deadline (RFC 9000 section 10.2)

Review 1834 item 2. `retirement_by` needs a state whose clock is past the
deadline `d`. On a trace that stops at the deadline (`Punctual`: `WakeAt.closed`)
the clock step that reaches `d` is `Step.expire`, and a closed connection has
no step, so no state of such a trace is past `d`: `retirement_by` is vacuous
there. The two theorems here cover that case.

* `retirement_on_deadline`: the clock step to `d` itself closes.
* `retirement_by_reached`: once the clock has moved since `n` and reached
  `d`, the connection is closed. With `retirement_by` this covers
  `d < now` and `d ≤ now` after a clock step.
-/

namespace QuicConnSpec

open QuicSpec

/-- RFC 9000 section 10.2: the clock step to the close deadline closes. -/
theorem retirement_on_deadline (tr : Trace) {j d : Nat} (hj : j < tr.steps)
    (ret : Retiring (tr.state j).phase) (dl : (tr.state j).closeDeadline = some d)
    (tick : tr.event j = .clock d) : (tr.state (j + 1)).phase = .closed := by
  have h := tr.step hj
  rw [tick] at h
  exact expired_clock h ret dl (Nat.le_refl _)

/-- From a retiring state, every later state of the trace is closed or retiring
with the same deadline (`retiring_step`; a closed state has no step). -/
theorem retiring_kept (tr : Trace) {n d : Nat} (ret : Retiring (tr.state n).phase)
    (dl : (tr.state n).closeDeadline = some d) :
    ∀ j, n ≤ j → j ≤ tr.steps → (tr.state j).phase = .closed ∨
      (Retiring (tr.state j).phase ∧ (tr.state j).closeDeadline = some d) := by
  intro j nj
  induction nj with
  | refl => intro _; exact .inr ⟨ret, dl⟩
  | @step j nj ih =>
    intro j_le
    have h := tr.step (show j < tr.steps by omega)
    rcases ih (by omega) with closed | ⟨ret', dl'⟩
    · exact (closed_no_step h closed).elim
    · exact retiring_step h ret' dl'

/-- RFC 9000 section 10.2: once the clock has moved since `n` and reached the
deadline, the connection is closed. The step that reaches it is the last clock
step (`last_clock_step`), which is `Step.expire`; nothing follows a close. -/
theorem retirement_by_reached (tr : Trace) {n d : Nat} (ret : Retiring (tr.state n).phase)
    (dl : (tr.state n).closeDeadline = some d) :
    ∀ m, n ≤ m → m ≤ tr.steps → d ≤ (tr.state m).now → (tr.state n).now < (tr.state m).now →
      (tr.state m).phase = .closed := by
  intro m nm m_le reached moved
  obtain ⟨j, c, nj, jm, ev, fwd, mx, -⟩ := last_clock_step tr nm m_le moved
  have h := tr.step (show j < tr.steps by omega)
  rw [ev] at h
  rcases retiring_kept tr ret dl j nj (by omega) with closed | ⟨ret', dl'⟩
  · exact (closed_no_step (tr.step (show j < tr.steps by omega)) closed).elim
  have closed : (tr.state (j + 1)).phase = .closed :=
    expired_clock h ret' dl' (by rw [Nat.max_eq_right (Nat.le_of_lt fwd)] at mx; omega)
  rcases Nat.lt_or_ge (j + 1) m with lt | ge
  · exact (closed_no_step (tr.step (show j + 1 < tr.steps by omega)) closed).elim
  · rwa [show m = j + 1 by omega]

/-- `retirement_by` and `retirement_by_reached` together: a retiring
connection is closed at every later state whose clock is past the deadline,
or has reached it by a clock step. -/
theorem retirement_by_interval (tr : Trace) {n d : Nat} (ret : Retiring (tr.state n).phase)
    (dl : (tr.state n).closeDeadline = some d) :
    ∀ m, n ≤ m → m ≤ tr.steps →
      (d < (tr.state m).now ∨ (d ≤ (tr.state m).now ∧ (tr.state n).now < (tr.state m).now)) →
      (tr.state m).phase = .closed := by
  intro m nm m_le cases_
  rcases cases_ with past | ⟨reached, moved⟩
  · exact retirement_by tr ret dl m nm m_le past
  · exact retirement_by_reached tr ret dl m nm m_le reached moved

#print axioms retirement_on_deadline
#print axioms retirement_by_reached
#print axioms retirement_by_interval

/-! ## `closeRun`: a close whose deadline the clock reaches exactly

The client of `QuicConnTrackedWitness` sends its ClientHello and the PTO probe
(`ptoRun` to `c7`, 1001 ms), closes with NO_ERROR and a closing period of three
PTOs (deadline 1001 + 3003 = 4004), sends and flushes the CONNECTION_CLOSE
packet, and the clock steps to 4004. -/

namespace RetirementWitness

open TrackedWitness

set_option linter.unusedSimpArgs false

/-- The state after `Step.expire` at 4004. -/
def k9 : Machine := { silence k8 with now := 4004 }

/-- RFC 9002 section 6.2.2: the current PTO before any RTT sample. -/
theorem current_pto : PtoPeriod initialRtt .application false 25 0 = 1001 := by decide

/-- The close at 1001 sets the deadline three PTOs later. -/
theorem c7_current_pto : c7.pto = 1001 := by
  have r : c7.rtt = initialRtt := by wsimp
  have p : c7.phase = .handshaking := by wsimp
  have q : peerMaxAckDelay c7 = 25 := by wsimp
  simp only [Machine.pto, r, p, q]
  exact current_pto

theorem k6_deadline : k6.closeDeadline = some 4004 ∧ Retiring k6.phase := by
  refine ⟨?_, by wsimp⟩
  show some (c7.now + 3 * c7.pto) = some 4004
  rw [c7_current_pto, show c7.now = 1001 by wsimp]

/-- The CONNECTION_CLOSE send and its flush keep the deadline. -/
theorem k8_k6 : k8.closeDeadline = k6.closeDeadline := by
  show (flushed k7 1200 addr).closeDeadline = _
  exact record_send_stable.2

theorem k8_deadline : k8.closeDeadline = some 4004 ∧ Retiring k8.phase ∧ k8.now = 1001 :=
  ⟨k8_k6.trans k6_deadline.1, by wsimp, by wsimp⟩

theorem expire8 : Step k8 (.clock 4004) [] k9 := by
  have h := Step.expire (s := k8) (now := 4004) (d := 4004) k8_deadline.2.1 k8_deadline.1
    (by rw [k8_deadline.2.2]; decide)
  have e : max k8.now 4004 = 4004 := by rw [k8_deadline.2.2]; decide
  rw [e] at h
  exact h

def closeState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7
  | 8 => k6 | 9 => k7 | 10 => k8 | _ => k9

def closeEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1001 | 4 => .probe .initial
  | 5 => .send .initial 1 1200 (hdr 1) pingFrames | 6 => .flush 1200
  | 7 => .close .noError [] | 8 => .send .initial 2 1200 (hdr 2) closeFrames
  | 9 => .flush 1200 | _ => .clock 4004

def closeOutput : Nat → List Effect
  | 1 => sendOut c1 .initial 0 1200 (hdr 0) chFrames
  | 2 | 6 | 9 => [.datagram 1200 addr]
  | 5 => sendOut c5 .initial 1 1200 (hdr 1) pingFrames
  | 7 => [.closed .noError, .streamClosed]
  | 8 => sendOut k6 .initial 2 1200 (hdr 2) closeFrames
  | _ => []

def closeRun : Trace where
  steps := 11
  state := closeState
  event := closeEvent
  output := closeOutput
  start := QuicConnSpec.TimedWitness.client_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0
    | 1, _ => exact send0
    | 2, _ => exact flush0
    | 3, _ => exact clock3
    | 4, _ => exact probe4
    | 5, _ => exact send5
    | 6, _ => exact flush6
    | 7, _ => exact close7
    | 8, _ => exact send6
    | 9, _ => exact flush7
    | 10, _ => exact expire8

/-- The clock step to the deadline is the one that closes (`retirement_on_deadline`). -/
theorem close_run_on_deadline : (closeRun.state 11).phase = .closed :=
  retirement_on_deadline closeRun (j := 10) (d := 4004) (by decide) k8_deadline.2.1
    k8_deadline.1 rfl

/-- No state of `closeRun` is past the deadline, so `retirement_by` says
nothing here; `retirement_by_reached` applies from the close at step 8. -/
theorem close_run_never_past (k : Nat) (le : k ≤ 11) : (closeRun.state k).now ≤ 4004 := by
  match k, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [closeRun, closeState]; wsimp
  | 11, _ => show k9.now ≤ 4004; simp [k9]

theorem close_run_reached : (closeRun.state 11).phase = .closed :=
  retirement_by_reached closeRun (n := 8) (d := 4004) k6_deadline.2
    k6_deadline.1 11 (by decide) (le_refl _)
    (by show 4004 ≤ k9.now; simp [k9]) (by show k6.now < k9.now; simp [k9]; wsimp)

#print axioms closeRun
#print axioms close_run_on_deadline
#print axioms close_run_never_past
#print axioms close_run_reached

end RetirementWitness

end QuicConnSpec
