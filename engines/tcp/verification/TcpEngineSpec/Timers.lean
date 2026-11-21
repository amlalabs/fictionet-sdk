import TcpEngineSpec.Progress

/-!
Timer service uses the time of the step, with at most one poll. Remaining
due work is exposed by timerWake. This proves local timer-step termination
and scheduling observations, not the complete machine Free theorem or
wall-clock fairness of an external scheduler.
-/

namespace TcpSpec

set_option pp.structureInstances false

theorem sendFin_now (t : Tcb) : (sendFin t).1.now = t.now := by
  unfold sendFin
  split <;> rfl

theorem dispatch_now (t : Tcb) (c : Choice) (count : Nat) :
    (dispatch t c count).1.now = t.now := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_now _

theorem retransmitHead_now (t : Tcb) : (retransmitHead t).1.now = t.now := by
  unfold retransmitHead
  split
  · rfl
  · dsimp only
    repeat' first | rfl | split

theorem sendFin_effects (t : Tcb) : (sendFin t).2.length ≤ 1 := by
  unfold sendFin
  split <;> simp

theorem dispatch_effects (t : Tcb) (choice : Choice) (count : Nat) :
    (dispatch t choice count).2.length ≤ 2 := by
  unfold dispatch
  dsimp only
  split
  · exact Nat.add_le_add_right (sendFin_effects _) 1
  · exact (sendFin_effects _).trans (by decide)

theorem retransmitHead_effects (t : Tcb) : (retransmitHead t).2.length ≤ 1 := by
  unfold retransmitHead
  split
  · simp
  · dsimp only
    repeat' first | (exact Nat.le_refl _) | (exact Nat.zero_le _) | split

theorem poll_properties (t : Tcb) (c : Choice) :
    (poll t c).1.now = t.now ∧ (poll t c).2.length ≤ 2 := by
  delta poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil
  · rw [ite_eq_left h0]
    exact ⟨rfl, by simp⟩
  rw [ite_eq_right h0]
  by_cases h1 : due t.now t.applicationDeadline
  · rw [ite_eq_left h1]
    exact ⟨rfl, by simp⟩
  rw [ite_eq_right h1]
  by_cases h2 : failureReady t ∧ due t.now t.userDeadline
  · rw [ite_eq_left h2]
    exact ⟨rfl, by simp⟩
  rw [ite_eq_right h2]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · rw [ite_eq_left h3]
    exact ⟨rfl, by simp⟩
  rw [ite_eq_right h3]
  by_cases h4 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left h4]
    exact ⟨retransmitHead_now _, (retransmitHead_effects _).trans (by decide)⟩
  rw [ite_eq_right h4]
  by_cases h5 : due t.now t.ackDue
  · rw [ite_eq_left h5]
    exact ⟨rfl, by simp⟩
  rw [ite_eq_right h5]
  by_cases h6 : persisting t ∧ due t.now t.probeAt
  · rw [ite_eq_left h6]
    unfold zeroWindowProbe
    split <;> exact ⟨rfl, by simp⟩
  rw [ite_eq_right h6]
  by_cases h7 : due t.now t.overrideAt
  · rw [ite_eq_left h7]
    exact ⟨dispatch_now _ _ _, dispatch_effects _ _ _⟩
  rw [ite_eq_right h7]
  by_cases h8 : keepAliveEligible t ∧ due t.now t.keepAt
  · rw [ite_eq_left h8]
    unfold sendKeepAlive
    split <;> exact ⟨rfl, by simp⟩
  rw [ite_eq_right h8]
  exact ⟨rfl, by simp⟩

theorem poll_now (t : Tcb) (c : Choice) : (poll t c).1.now = t.now :=
  (poll_properties t c).1

theorem poll_effects (t : Tcb) (c : Choice) : (poll t c).2.length ≤ 2 :=
  (poll_properties t c).2

theorem finishEffects_now (before t : Tcb) (effects : List Effect) :
    (finishEffects before t effects).1.now = t.now := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.now = t.now)
  · intro acc effect kept
    cases effect <;> exact kept
  · rfl

theorem finalize_now (before after : Tcb) (choice : Choice) (refresh : Bool)
    (effects : List Effect) :
    (finalize before choice refresh after effects).1.now = after.now := by
  unfold finalize
  exact finishEffects_now _ _ _

theorem poll_at_time (t : Tcb) (choice : Choice) (time : Tick) :
    (step t choice time .poll).1.now = max t.now time := by
  simp only [step, quietBlocked, Bool.false_eq_true, ite_false, stepCore, quiet]
  rw [finalize_now, poll_now]
  rfl

theorem enqueue_now (before : Engine) (result : Tcb × List Effect) :
    (enqueue before result).tcb.now = result.1.now := by
  unfold enqueue
  dsimp only
  repeat' split
  all_goals
    apply foldl_keeps (fun acc : Engine => acc.tcb.now = result.1.now)
    · intro acc effect kept
      cases effect <;> exact kept
    · rfl

theorem finalize_effects (before after : Tcb) (choice : Choice) (refresh : Bool)
    (effects : List Effect) :
    (finalize before choice refresh after effects).2.length ≤ effects.length + 2 := by
  unfold finalize
  refine (finishEffects_length _ _ _).trans ?_
  simp only [List.length_append]
  split <;> split <;> simp

/-- A timer step produces at most four fixed output descriptors, regardless
of the elapsed interval. Payload and retained-state traversal costs are
separate from this output bound. -/
theorem poll_at_time_effects (t : Tcb) (choice : Choice) (time : Tick) :
    (step t choice time .poll).2.length ≤ 4 := by
  simp only [step, quietBlocked, Bool.false_eq_true, ite_false, stepCore, quiet]
  exact (finalize_effects _ _ _ _ _).trans (Nat.add_le_add_right (poll_effects _ _) 2)

/-- Every completed timer step reaches the supplied time, including when
the timer itself is blocked on output. No transmission is backdated. -/
theorem timerAdvance_now {s next : Engine} {target : Tick}
    (run : TimerAdvance s target next) : next.tcb.now = target := by
  cases run with
  | done _ forward _ => exact max_eq_right forward
  | service s next deadline choice _ elapsed _ result _ =>
    rw [result, enqueue_now, poll_at_time, max_eq_right (le_trans (le_max_left _ _) elapsed)]
  | blocked s deadline _ elapsed _ =>
    exact max_eq_right (le_trans (le_max_left _ _) elapsed)

theorem effect_counts (effects : List Effect) :
    ipCount effects + userCount effects = effects.length := by
  induction effects with
  | nil => rfl
  | cons effect rest ih =>
    cases kind : effect.toIp <;>
      simp_all [ipCount, userCount] <;> omega

/-- Queue growth per timer step is independent of the elapsed interval. -/
theorem timerAdvance_outputs {s next : Engine} {target : Tick}
    (run : TimerAdvance s target next) :
    next.ipQueue.length + next.userQueue.length ≤
      s.ipQueue.length + s.userQueue.length + 4 := by
  cases run with
  | done => exact Nat.le_add_right _ _
  | blocked => exact Nat.le_add_right _ _
  | service s next deadline choice _ _ _ result _ =>
    rw [result]
    have lengths := enqueue_lengths s (step s.tcb choice target .poll)
    have ipLe := enqueue_ip_le s (step s.tcb choice target .poll)
    rw [lengths.2]
    have count := effect_counts (step s.tcb choice target .poll).2
    have bound := poll_at_time_effects s.tcb choice target
    omega

/-- A tick is a complete transition, not merely an enabled recursive rule. -/
theorem tick_total (src : IssSource) (s : Engine) (elapsed : Nat)
    (batch : s.tcb.batchPending = false) :
    ∃ next, EngineStep src s (.tick elapsed) .none next ∧
      next.tcb.now = s.tcb.now + elapsed := by
  obtain ⟨next, run⟩ := timer_enabled s (s.tcb.now + elapsed) (Nat.le_add_right _ _)
  exact ⟨next, .tick s next elapsed batch run, timerAdvance_now run⟩

/-- Every capacity-valid state has a real next transition. Pending output
is returned first; otherwise a reception batch finishes, or a positive
tick advances the clock. This is absence of a stuck public relation, not
fair scheduling, eventual byte delivery, or the stack's Free property. -/
theorem engine_progress (src : IssSource) (s : Engine) (fits : s.Fits) :
    ∃ input observation next, EngineStep src s input observation next ∧ next ≠ s ∧
      ((∃ output, observation = .ip (some output)) ∨
        (∃ output, observation = .user (some output)) ∨
        (input = .event .finishBatch ∧ s.tcb.batchPending = true ∧
          next.tcb.batchPending = false) ∨
        (input = .tick 1 ∧ next.tcb.now = s.tcb.now + 1)) := by
  cases ip : s.ipQueue with
  | cons output rest =>
    obtain ⟨taken, shorter⟩ := nonempty_ip_progress src s output rest ip
    refine ⟨.drainIp, .ip (some output), _, taken, ?_, .inl ⟨output, rfl⟩⟩
    intro same
    rw [same] at shorter
    exact Nat.lt_irrefl _ shorter
  | nil =>
    cases user : s.userQueue with
    | cons output rest =>
      obtain ⟨taken, shorter⟩ := nonempty_user_progress src s output rest user
      refine ⟨.drainUser, .user (some output), _, taken, ?_, .inr (.inl ⟨output, rfl⟩)⟩
      intro same
      rw [same] at shorter
      exact Nat.lt_irrefl _ shorter
    | nil =>
      cases batch : s.tcb.batchPending with
      | true =>
        obtain ⟨next, taken, clear, _, changed⟩ := pendingBatch_progress src s fits batch
        exact ⟨.event .finishBatch, .none, next, taken, changed,
          .inr (.inr (.inl ⟨rfl, rfl, clear⟩))⟩
      | false =>
        obtain ⟨next, taken, time⟩ := tick_total src s 1 batch
        refine ⟨.tick 1, .none, next, taken, ?_, .inr (.inr (.inr ⟨rfl, time⟩))⟩
        intro same
        rw [same] at time
        exact Nat.ne_of_lt (Nat.lt_succ_self _) time

/-- The public run invariant supplies the capacity premise at every point.
The resulting transition changes state; an empty drain cannot witness it. -/
theorem run_progress {src : IssSource} (r : Run src) (n : Nat) :
    ∃ input observation next,
      EngineStep src (r.state n) input observation next ∧ next ≠ r.state n := by
  obtain ⟨input, observation, next, taken, changed, _⟩ :=
    engine_progress src (r.state n) (run_fits r n)
  exact ⟨input, observation, next, taken, changed⟩

theorem timerWake_spec {s : Engine} {moment : Tick} (wake : timerWake s = some moment) :
    s.tcb.batchPending = false ∧
    ∃ deadline choice, nextDeadline s.tcb = some deadline ∧
      moment = max s.tcb.now deadline ∧ Allowed s.tcb choice ∧
      (enqueue s (step s.tcb choice moment .poll)).Fits := by
  classical
  unfold timerWake at wake
  split at wake
  · contradiction
  · rename_i batch
    split at wake
    · contradiction
    · rename_i deadline earliest
      dsimp only at wake
      split at wake
      · rename_i fits
        cases wake
        exact ⟨Bool.eq_false_iff.mpr batch, deadline, fits.choose, earliest, rfl,
          fits.choose_spec.1, fits.choose_spec.2⟩
      · contradiction

/-- The advertised timer wake has a concrete public service transition. -/
theorem timerWake_service (src : IssSource) {s : Engine} {moment : Tick}
    (wake : timerWake s = some moment) :
    ∃ next, EngineStep src s (.tick (moment - s.tcb.now)) .none next ∧
      next.tcb.now = moment ∧
      ∃ choice, Allowed s.tcb choice ∧ next = enqueue s (step s.tcb choice moment .poll) := by
  obtain ⟨batch, deadline, choice, earliest, time, allowed, fits⟩ := timerWake_spec wake
  have forward : s.tcb.now ≤ moment := by rw [time]; exact le_max_left _ _
  have elapsed : max s.tcb.now deadline ≤ moment := time.symm.le
  have run := TimerAdvance.service s _ moment deadline choice earliest elapsed allowed rfl fits
  have taken := EngineStep.tick (src := src) s _ (moment - s.tcb.now) batch
    (by simpa [Nat.add_sub_of_le forward] using run)
  exact ⟨_, taken, timerAdvance_now run, choice, allowed, rfl⟩

theorem timerWake_blocked (s : Engine) (deadline : Tick)
    (earliest : nextDeadline s.tcb = some deadline)
    (full : ∀ choice, Allowed s.tcb choice →
      ¬(enqueue s (step s.tcb choice (max s.tcb.now deadline) .poll)).Fits) :
    timerWake s = none := by
  classical
  have noChoice : ¬∃ choice, Allowed s.tcb choice ∧
      (enqueue s (step s.tcb choice (max s.tcb.now deadline) .poll)).Fits := by
    rintro ⟨choice, allowed, fits⟩
    exact full choice allowed fits
  simp [timerWake, earliest, noChoice]

theorem timerWake_due {s : Engine} {moment deadline : Tick}
    (wake : timerWake s = some moment) (earliest : nextDeadline s.tcb = some deadline)
    (due : deadline ≤ s.tcb.now) : moment = s.tcb.now := by
  obtain ⟨_, d, _, hd, time, _, _⟩ := timerWake_spec wake
  rw [earliest] at hd
  cases hd
  rw [time, max_eq_left due]

/-- A real open starts the retransmission timer at one second. If first
serviced at ten seconds, there is one retry at ten seconds and the doubled
timer is due at twelve. A second poll at ten cannot send another retry. -/
private def lateOpen : Tcb :=
  (step (initial {}) {} 0 (.activeOpen 10 false)).1

example : lateOpen.retransmitAt = some 1000 := by decide +kernel

example :
    let retry := step lateOpen {} 10000 .poll
    retry.1.now = 10000 ∧ retry.1.retransmitAt = some 12000 ∧
      retry.1.outstanding.head?.map (·.sentAt) = some 10000 ∧
      retry.2.length = 1 ∧ (step retry.1 {} 10000 .poll).2 = [] := by
  decide +kernel

private def lateEngine : Engine := {
  pair := ⟨⟨.v4 1, 10000⟩, ⟨.v4 2, 80⟩⟩
  tcb := lateOpen }

/-- The public tick also performs this retry at the supplied time. -/
theorem late_tick (src : IssSource) :
    let next := enqueue lateEngine (step lateEngine.tcb {} 10000 .poll)
    EngineStep src lateEngine (.tick 10000) .none next ∧
      next.tcb.now = 10000 ∧ next.ipQueue.length = 1 ∧
      next.tcb.retransmitAt = some 12000 := by
  dsimp only
  refine ⟨.tick lateEngine _ 10000 (by decide +kernel) ?_, ?_⟩
  · apply TimerAdvance.service lateEngine _ _ 1000 {}
    · decide +kernel
    · decide +kernel
    · simp [Allowed]
    · rfl
    · decide +kernel
  · decide +kernel

#print axioms timerAdvance_now
#print axioms poll_at_time_effects
#print axioms timerAdvance_outputs
#print axioms tick_total
#print axioms engine_progress
#print axioms run_progress
#print axioms timerWake_service
#print axioms timerWake_blocked
#print axioms timerWake_due
#print axioms late_tick

end TcpSpec
