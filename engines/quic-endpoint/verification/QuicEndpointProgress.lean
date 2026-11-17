import QuicEndpointMemory

/-!
An open endpoint always handles a clock tick. This is an actual consumed
transition, rather than the ignored-input alternative of `total`. Clock
processing expires admission, Retry, buffered 0-RTT and closing/draining
state. A closed socket is terminal (RFC 9000 section 10).
-/

namespace QuicEndpointSpec

/-- Every clock value is processed, even when every handoff queue is full. -/
theorem clock_consumed {crypto : Crypto} {port : ConnectionPort} {s : State}
    (open_ : s.socketOpen = true) (now : Nat) :
    ∃ after, Step crypto port s (.tick now) .consumed after ∧ now ≤ after.now := by
  refine ⟨_, .perform open_ (by intro d impossible; cases impossible)
    (Operation.tick s now), Nat.le_max_right _ _⟩

/-- No reachable open state deadlocks: every clock tick has a consumed step. -/
theorem reachable_clock {crypto : Crypto} {port : ConnectionPort} {s : State}
    (_reachable : Reachable crypto port s) (open_ : s.socketOpen = true) (now : Nat) :
    ∃ after, Step crypto port s (.tick now) .consumed after ∧ now ≤ after.now :=
  clock_consumed open_ now

/-- A queued application/connection notice can always be removed. A stale
notice is consumed; a valid notice is emitted to its consumer. -/
theorem notice_progress {crypto : Crypto} {port : ConnectionPort} {s : State}
    (open_ : s.socketOpen = true) (nonempty : s.notices ≠ []) :
    ∃ output after, Step crypto port s .noticePull output after ∧
      after.notices.length + 1 = s.notices.length ∧ after.socketOpen = true := by
  classical
  obtain ⟨notice, rest, held⟩ := List.exists_cons_of_ne_nil nonempty
  by_cases valid : NoticeValid s notice
  · exact ⟨_, _, .perform open_ (by intro d impossible; cases impossible)
      (.notice s notice rest held valid), by simp [held], open_⟩
  · exact ⟨_, _, .perform open_ (by intro d impossible; cases impossible)
      (.cancelNotice s notice rest held valid), by simp [held], open_⟩

/-- A finite sequence of actual notice-pull steps, retaining observations. -/
inductive NoticeRun (crypto : Crypto) (port : ConnectionPort) :
    State → List Output → State → Prop where
  | nil (s) : NoticeRun crypto port s [] s
  | cons {s mid after output outputs} :
      Step crypto port s .noticePull output mid → NoticeRun crypto port mid outputs after →
      NoticeRun crypto port s (output :: outputs) after

theorem drain_notices {crypto : Crypto} {port : ConnectionPort} (s : State)
    (open_ : s.socketOpen = true) :
    ∃ outputs after, NoticeRun crypto port s outputs after ∧ after.notices = [] ∧
      outputs.length = s.notices.length ∧ after.socketOpen = true := by
  generalize count : s.notices.length = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : s.notices = []
    · exact ⟨[], s, .nil s, empty, by simpa only [empty, List.length_nil] using count, open_⟩
    · obtain ⟨output, mid, edge, smaller, midOpen⟩ := notice_progress open_ empty
      obtain ⟨outputs, after, run, cleared, length, afterOpen⟩ :=
        ih mid.notices.length (by omega) mid midOpen rfl
      exact ⟨output :: outputs, after, .cons edge run, cleared,
        by simp only [List.length_cons, length]; omega, afterOpen⟩

/-- All queued notices can be pulled in finitely many actual steps, after
which any clock tick is processed. This holds from every reachable open
state and does not need a scheduling or buffer-space hypothesis. -/
theorem reachable_drain_then_tick {crypto : Crypto} {port : ConnectionPort} {s : State}
    (_reachable : Reachable crypto port s) (open_ : s.socketOpen = true) (now : Nat) :
    ∃ outputs drained after, NoticeRun crypto port s outputs drained ∧
      drained.notices = [] ∧ outputs.length = s.notices.length ∧
      Step crypto port drained (.tick now) .consumed after ∧ now ≤ after.now := by
  obtain ⟨outputs, drained, run, empty, length, drainedOpen⟩ := drain_notices s open_
  obtain ⟨after, step, clock⟩ := clock_consumed (crypto := crypto) (port := port) drainedOpen now
  exact ⟨outputs, drained, after, run, empty, length, step, clock⟩

#print axioms reachable_clock
#print axioms notice_progress
#print axioms reachable_drain_then_tick

end QuicEndpointSpec
