import SshSatisfiable.Session
import SshCapacity

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem chosen_transition {s t : State} {i : Input} {o : Observation}
    (step : Transition config s i o t)
    (unique : ∀ o' t', Transition config s i o' t' → o' = o ∧ t' = t) :
    impl.step (config, s) i = some (o, (config, t)) := by
  show stepOf (config, s) i = _
  unfold stepOf
  have existsStep : ∃ o t, Transition config s i o t := ⟨o, t, step⟩
  rw [dite_eq_left existsStep]
  obtain ⟨ho, ht⟩ := unique _ _ (Classical.choose_spec (Classical.choose_spec existsStep))
  exact congrArg some (Prod.ext ho (Prod.ext rfl ht))

theorem drain_transport (s : State) :
    impl.step (config, s) .drainTransport =
      some (.transport s.output.head?, (config, { s with output := s.output.tail })) := by
  have existsStep : Transition config s .drainTransport (.transport s.output.head?)
      { s with output := s.output.tail } := by
    cases head : s.output with
    | nil =>
      have self : { s with output := [] } = s := by rw [← head]
      change Transition config s .drainTransport (.transport none) { s with output := [] }
      rw [self]
      exact Transition.emptyTransport s config_valid head
    | cons out tail =>
      simpa only [observe, head, List.head?_cons, List.tail_cons] using
        Transition.step _ _ _ config_valid (EngineStep.drainTransport s out tail head)
  apply chosen_transition existsStep
  intro o t ht
  cases ht with
  | step _ _ _ hs =>
    cases hs with
    | drainTransport out tail head => simp [observe, head]
  | emptyTransport _ empty =>
    constructor
    · simp [empty]
    · simp only [empty, List.tail_nil]
      rw [← empty]
  | refused _ _ application => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ _ input => simp at input

theorem drain_notice (s : State) :
    impl.step (config, s) .drainNotice =
      some (.notice s.notices.head?, (config, { s with notices := s.notices.tail })) := by
  have existsStep : Transition config s .drainNotice (.notice s.notices.head?)
      { s with notices := s.notices.tail } := by
    cases head : s.notices with
    | nil =>
      have self : { s with notices := [] } = s := by rw [← head]
      change Transition config s .drainNotice (.notice none) { s with notices := [] }
      rw [self]
      exact Transition.emptyNotice s config_valid head
    | cons out tail =>
      simpa only [observe, head, List.head?_cons, List.tail_cons] using
        Transition.step _ _ _ config_valid (EngineStep.drainNotice s out tail head)
  apply chosen_transition existsStep
  intro o t ht
  cases ht with
  | step _ _ _ hs =>
    cases hs with
    | drainNotice out tail head => simp [observe, head]
  | emptyNotice _ empty =>
    constructor
    · simp [empty]
    · simp only [empty, List.tail_nil]
      rw [← empty]
  | refused _ _ application => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ _ input => simp at input

noncomputable def delivered : State := { s50 with notices := [] }
noncomputable def closed : State := disconnect delivered 11

noncomputable def scheduleStates (n : Nat) : State :=
  if n ≤ 50 then states.getD n Runs.st0
  else if n ≤ 50 + s50.notices.length then
    { s50 with notices := s50.notices.drop (n - 50) }
  else
    { closed with output := closed.output.drop (n - (51 + s50.notices.length)) }

noncomputable def scheduleInputs (n : Nat) : Input :=
  if n < 50 then inputs.getD n .drainTransport
  else if n < 50 + s50.notices.length then .drainNotice
  else if n = 50 + s50.notices.length then .disconnect 11
  else .drainTransport

noncomputable def scheduleObservations (n : Nat) : Observation :=
  observe (scheduleStates n) (scheduleInputs n)

theorem no_closed_work (s : State) (closed : s.closed = true) (channels : s.channels = [])
    (w : Work) : ¬ workEnabled config s w := by
  rintro ⟨_, i, t, work, step⟩
  cases step <;> simp_all [channel, workOf]

theorem disconnect_step (s : State) (reason : UInt32) (live : s.closed = false) :
    Ssh.disconnectReasonSendable reason = true →
    impl.step (config, s) (.disconnect reason) = some (.none, (config, disconnect s reason)) := by
  intro valid
  have hs := EngineStep.disconnect (c := config) s reason live (fun _ => valid)
  apply chosen_transition (Transition.step _ _ _ config_valid hs)
  intro o t ht
  cases ht with
  | step _ _ _ step => cases step; exact ⟨rfl, rfl⟩
  | refused _ _ _ disabled => exact False.elim (disabled ⟨_, hs⟩)
  | silentFailure _ _ _ _ _ _ _ _ input => simp at input

theorem notice_count : s50.notices.length = 8 := by decide +kernel

attribute [local irreducible] s50

theorem notices_self (s : State) : { s with notices := s.notices } = s := by cases s; rfl
theorem output_self (s : State) : { s with output := s.output } = s := by cases s; rfl

theorem notice_state (k : Nat) (within : k ≤ 8) :
    scheduleStates (50 + k) = { s50 with notices := s50.notices.drop k } := by
  cases k with
  | zero =>
    change s50 = { s50 with notices := s50.notices }
    exact (notices_self s50).symm
  | succ k =>
    simp only [scheduleStates, notice_count, ite_eq_right (show ¬50 + (k + 1) ≤ 50 by omega),
      ite_eq_left (show 50 + (k + 1) ≤ 50 + 8 by omega), Nat.add_sub_cancel_left]

theorem closed_state (k : Nat) :
    scheduleStates (59 + k) = { closed with output := closed.output.drop k } := by
  simp only [scheduleStates, notice_count, ite_eq_right (show ¬59 + k ≤ 50 by omega),
    ite_eq_right (show ¬59 + k ≤ 50 + 8 by omega)]
  congr 2
  omega

theorem observe_prefix (n : Nat) (within : n < 50) :
    observe (states.getD n Runs.st0) (inputs.getD n .drainTransport) = .none := by
  rcases n with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

theorem schedule_engine_steps (n : Nat) :
    impl.step (config, scheduleStates n) (scheduleInputs n) =
      some (scheduleObservations n, (config, scheduleStates (n + 1))) := by
  unfold scheduleObservations
  by_cases early : n < 50
  · simp only [scheduleStates, scheduleInputs, ite_eq_left early,
      ite_eq_left (show n ≤ 50 by omega), ite_eq_left (show n + 1 ≤ 50 by omega)]
    rw [observe_prefix n early]
    exact engine_steps n early
  by_cases notices : n < 58
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 50 ≤ n by omega)
    have small : k < 8 := by omega
    have input : scheduleInputs (50 + k) = .drainNotice := by
      simp [scheduleInputs, notice_count, show ¬50 + k < 50 by omega,
        show 50 + k < 50 + 8 by omega]
    rw [notice_state k (by omega), input, show 50 + k + 1 = 50 + (k + 1) by omega,
      notice_state (k + 1) (by omega)]
    simpa only [observe, List.tail_drop] using drain_notice { s50 with notices := s50.notices.drop k }
  by_cases endNotices : n = 58
  · subst n
    have state : scheduleStates 58 = delivered := by
      rw [show 58 = 50 + 8 from rfl, notice_state 8 (by decide)]
      change { s50 with notices := s50.notices.drop 8 } = { s50 with notices := [] }
      rw [← notice_count, List.drop_length]
    have next : scheduleStates 59 = closed := (closed_state 0).trans (output_self closed)
    have input : scheduleInputs 58 = .disconnect 11 := by simp [scheduleInputs, notice_count]
    rw [state, input, next]
    exact disconnect_step delivered 11 (by decide +kernel) rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 59 ≤ n by omega)
    have input : scheduleInputs (59 + k) = .drainTransport := by
      simp [scheduleInputs, notice_count, show ¬59 + k < 50 by omega,
        show ¬59 + k < 50 + 8 by omega, show ¬59 + k = 50 + 8 by omega]
    rw [closed_state k, input, show 59 + k + 1 = 59 + (k + 1) by omega, closed_state (k + 1)]
    simpa only [observe, List.tail_drop] using drain_transport { closed with output := closed.output.drop k }

theorem conforming_session :
    ConformingRun config scheduleStates scheduleInputs scheduleObservations := by
  refine ⟨⟨rfl, fun n => (stepOf_spec (schedule_engine_steps n)).1⟩, ?_⟩
  intro w start recurring
  obtain ⟨n, _, later, enabled⟩ := recurring 59
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le later
  apply False.elim
  apply no_closed_work (scheduleStates (59 + k)) ?_ ?_ w enabled
  · rw [closed_state]
    rfl
  · rw [closed_state]
    change closed.channels = []
    unfold closed disconnect
    split <;> exact channel_retired.1

attribute [local semireducible] s50

theorem notices_delivered :
    scheduleObservations 55 = .notice (some (.data 0 none data)) ∧
    scheduleObservations 56 = .notice (some (.eof 0)) ∧
    scheduleObservations 57 = .notice (some (.closed 0)) := ⟨rfl, rfl, rfl⟩

/-- Work of class `w` runs at some step where it is enabled, and that step is
taken, not refused (as `ConformingRun` requires). -/
def Executed (w : Work) : Prop :=
  ∃ n, workEnabled config (scheduleStates n) w ∧ workOf (scheduleInputs n) = some w ∧
    scheduleObservations n ≠ .refused

theorem transition_work {s t : State} {i : Input} {o : Observation} {w : Work}
    (step : Transition config s i o t) (work : workOf i = some w) (accepted : o ≠ .refused) :
    ∃ t', EngineStep config s i t' := by
  cases step with
  | step _ _ _ hs => exact ⟨_, hs⟩
  | silentFailure _ _ _ _ _ _ _ hs => exact ⟨_, hs⟩
  | refused => exact False.elim (accepted rfl)
  | emptyTransport => simp [workOf] at work
  | emptyNotice => simp [workOf] at work

theorem executed_at (n : Nat) (within : n < 50) (w : Work)
    (work : workOf (inputs.getD n .drainTransport) = some w)
    (initial : w = .initialExchange → (states.getD n Runs.st0).sessionId = none) : Executed w := by
  have step := (stepOf_spec (engine_steps n within)).1
  have enabled := transition_work step work (by intro h; cases h)
  refine ⟨n, ?_, ?_, ?_⟩
  · simp only [scheduleStates, ite_eq_left (show n ≤ 50 by omega)]
    obtain ⟨t, ht⟩ := enabled
    exact ⟨initial, _, t, work, ht⟩
  · simpa only [scheduleInputs, ite_eq_left within] using work
  · simp only [scheduleObservations, scheduleStates, scheduleInputs,
      ite_eq_left (show n ≤ 50 by omega), ite_eq_left within]
    rw [observe_prefix n within]
    intro h; cases h

/-- Every mandatory class runs while enabled, including successful session
work, the application's read of the buffered data and the channel's
retirement after both CLOSE messages. -/
theorem mandatory_work_executed :
    Executed .identify ∧ Executed .initialExchange ∧ Executed .process ∧
    Executed .transport ∧ Executed .service ∧ Executed .global ∧
    Executed (.openReply 0) ∧ Executed (.requestReply 0) ∧ Executed (.read 0) ∧
    Executed (.eof 0) ∧ Executed (.exitClose 0) ∧ Executed (.retire 0) := by
  refine ⟨executed_at 0 (by decide) _ rfl (by intro h; cases h),
    executed_at 2 (by decide) _ rfl (by intro; rfl),
    executed_at 13 (by decide) _ rfl (by intro h; cases h),
    executed_at 3 (by decide) _ rfl (by intro h; cases h),
    executed_at 14 (by decide) _ rfl (by intro h; cases h),
    executed_at 22 (by decide) _ rfl (by intro h; cases h),
    executed_at 27 (by decide) _ rfl (by intro h; cases h),
    executed_at 32 (by decide) _ rfl (by intro h; cases h),
    executed_at 37 (by decide) _ rfl (by intro h; cases h),
    executed_at 40 (by decide) _ rfl (by intro h; cases h),
    executed_at 44 (by decide) _ rfl (by intro h; cases h),
    executed_at 49 (by decide) _ rfl (by intro h; cases h)⟩

theorem retained_globals (st : Config × State) (reachable : Engine.Reachable impl config st) :
    st.2.globalIn.length ≤ config.globalLimit := by
  induction reachable with
  | start => exact Nat.zero_le _
  | step hr hs ih =>
    exact Capacity.transition_global_bound config _ _ _ _
      (obligations.step config_valid _ _ _ _ hr hs) ih

/-- The interface and codec contracts, retained global capacity and successful
fair session belong to one engine. Connection trace contracts are separate. -/
theorem session_contracts :
    config.Valid ∧ Obligations toyPrims identMode ownLimits defaultPeerLimits config impl ∧
    Ssh.Interface.CodecObligations toyPrims codecImpl ∧
    (∀ st, Engine.Reachable impl config st → st.2.globalIn.length ≤ config.globalLimit) ∧
    ConformingRun config scheduleStates scheduleInputs scheduleObservations ∧
    (∀ n, impl.step (config, scheduleStates n) (scheduleInputs n) =
      some (scheduleObservations n, (config, scheduleStates (n + 1)))) ∧
    (Executed .identify ∧ Executed .initialExchange ∧ Executed .process ∧
      Executed .transport ∧ Executed .service ∧ Executed .global ∧
      Executed (.openReply 0) ∧ Executed (.requestReply 0) ∧ Executed (.read 0) ∧
      Executed (.eof 0) ∧ Executed (.exitClose 0) ∧ Executed (.retire 0)) :=
  ⟨config_valid, obligations, codecObligations, retained_globals,
    conforming_session, schedule_engine_steps, mandatory_work_executed⟩

#print axioms retained_globals
#print axioms session_contracts

#print axioms mandatory_work_executed

#print axioms schedule_engine_steps
#print axioms conforming_session
#print axioms notices_delivered

#print axioms drain_transport
#print axioms drain_notice
#print axioms no_closed_work

end SshSpec.Satisfiable.Session
