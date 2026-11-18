import SshSatisfiable.Limits
import SshSatisfiable.Schedule
import SshReadRelease

/-! # A conforming run that waits on a full buffer and is released by a read

`SshReadRelease.full_wait_ends` assumes a `ConformingRun`, notice room that
recurs (`NoticesDrain`) and a state with `bufferFull` true. This run meets
all three, so the theorem is not about an empty set of runs.

The run is the session of `Session` through `s37` (channel 0 holds "hello",
its one segment, `bufferLimit = 1`), then:

* index 37: the peer's "world" arrives (`u1`); `process` waits on the full
  buffer (`full_waits`);
* index 38: the application reads "hello" (`u2`); the buffer is no longer
  full and the connection is open;
* index 39: `process` buffers "world" (`u3`);
* index 40: the application reads "world" (`u4`);
* indices 41 to 47: the application drains its seven notices;
* index 48: a local disconnect with reason 11;
* from index 49: the transport output drains, forever.

So the wait ends by the read, not by the connection closing. In the closed
tail channel 0 is still present, but its buffer is empty and it has seen
neither EOF nor CLOSE, so no mandatory work is enabled there. -/

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def u4 : State := readData u3 (ch u3) more.length
noncomputable def readDelivered : State := { u4 with notices := [] }
noncomputable def readClosed : State := disconnect readDelivered 11

theorem u4_step : EngineStep config u3 (.read 0 more.length) u4 :=
  .read _ (ch u3) more.length none more [] (by unfold noticeRoom; decide +kernel)
    rfl (by decide +kernel) ⟨by decide +kernel, le_refl _⟩

theorem u4_notice_count : u4.notices.length = 7 := by decide +kernel

noncomputable def readStates (n : Nat) : State :=
  if n ≤ 37 then states.getD n st0
  else if n = 38 then u1
  else if n = 39 then u2
  else if n = 40 then u3
  else if n ≤ 48 then { u4 with notices := u4.notices.drop (n - 41) }
  else { readClosed with output := readClosed.output.drop (n - 49) }

noncomputable def readInputs (n : Nat) : Input :=
  if n < 37 then inputs.getD n .drainTransport
  else if n = 37 then .receive (incoming (.channelData 0 more))
  else if n = 38 then .read 0 data.length
  else if n = 39 then .process
  else if n = 40 then .read 0 more.length
  else if n < 48 then .drainNotice
  else if n = 48 then .disconnect 11
  else .drainTransport

noncomputable def readObservations (n : Nat) : Observation :=
  observe (readStates n) (readInputs n)

theorem read_notice_state (k : Nat) (within : k ≤ 7) :
    readStates (41 + k) = { u4 with notices := u4.notices.drop k } := by
  simp only [readStates, ite_eq_right (show ¬41 + k ≤ 37 by omega),
    ite_eq_right (show ¬41 + k = 38 by omega), ite_eq_right (show ¬41 + k = 39 by omega),
    ite_eq_right (show ¬41 + k = 40 by omega), ite_eq_left (show 41 + k ≤ 48 by omega),
    Nat.add_sub_cancel_left]

theorem read_closed_state (k : Nat) :
    readStates (49 + k) = { readClosed with output := readClosed.output.drop k } := by
  simp only [readStates, ite_eq_right (show ¬49 + k ≤ 37 by omega),
    ite_eq_right (show ¬49 + k = 38 by omega), ite_eq_right (show ¬49 + k = 39 by omega),
    ite_eq_right (show ¬49 + k = 40 by omega), ite_eq_right (show ¬49 + k ≤ 48 by omega),
    Nat.add_sub_cancel_left]

theorem read_transition (n : Nat) :
    Transition config (readStates n) (readInputs n) (readObservations n) (readStates (n + 1)) := by
  unfold readObservations
  by_cases early : n < 37
  · simp only [readStates, readInputs, ite_eq_left early, ite_eq_left (show n ≤ 37 by omega),
      ite_eq_left (show n + 1 ≤ 37 by omega)]
    have step := (stepOf_spec (engine_steps n (by omega))).1
    rw [observe_prefix n (by omega)]
    exact step
  by_cases at37 : n = 37
  · subst n
    exact .step _ _ _ config_valid u1_step
  by_cases at38 : n = 38
  · subst n
    exact .step _ _ _ config_valid u2_step
  by_cases at39 : n = 39
  · subst n
    exact .step _ _ _ config_valid u3_step
  by_cases at40 : n = 40
  · subst n
    have next : readStates 41 = u4 := (read_notice_state 0 (by omega)).trans (notices_self u4)
    rw [next]
    exact .step _ _ _ config_valid u4_step
  by_cases drains : n < 48
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 41 ≤ n by omega)
    have input : readInputs (41 + k) = .drainNotice := by
      simp [readInputs, show ¬41 + k < 37 by omega, show ¬41 + k = 37 by omega,
        show ¬41 + k = 38 by omega, show ¬41 + k = 39 by omega, show ¬41 + k = 40 by omega,
        show 41 + k < 48 by omega]
    rw [read_notice_state k (by omega), input, show 41 + k + 1 = 41 + (k + 1) by omega,
      read_notice_state (k + 1) (by omega)]
    have := (stepOf_spec (drain_notice { u4 with notices := u4.notices.drop k })).1
    simpa only [observe, List.tail_drop] using this
  by_cases at48 : n = 48
  · subst n
    have state : readStates 48 = readDelivered := by
      rw [show 48 = 41 + 7 from rfl, read_notice_state 7 (by omega)]
      change { u4 with notices := u4.notices.drop 7 } = { u4 with notices := [] }
      rw [← u4_notice_count, List.drop_length]
    have next : readStates 49 = readClosed :=
      (read_closed_state 0).trans (output_self readClosed)
    have input : readInputs 48 = .disconnect 11 := by simp [readInputs]
    rw [state, input, next]
    exact .step _ _ _ config_valid
      (.disconnect readDelivered 11 (by decide +kernel) (fun _ => by decide))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 49 ≤ n by omega)
    have input : readInputs (49 + k) = .drainTransport := by
      simp [readInputs, show ¬49 + k < 37 by omega, show ¬49 + k = 37 by omega,
        show ¬49 + k = 38 by omega, show ¬49 + k = 39 by omega, show ¬49 + k = 40 by omega,
        show ¬49 + k < 48 by omega, show ¬49 + k = 48 by omega]
    rw [read_closed_state k, input, show 49 + k + 1 = 49 + (k + 1) by omega,
      read_closed_state (k + 1)]
    have := (stepOf_spec (drain_transport { readClosed with output := readClosed.output.drop k })).1
    simpa only [observe, List.tail_drop] using this

/-- A closed state whose channels hold no data and have seen neither EOF nor
CLOSE has no mandatory work enabled. -/
theorem no_quiet_closed_work (s : State) (closed : s.closed = true)
    (quiet : ∀ ch ∈ s.channels,
      ch.buffered = [] ∧ ch.receivedEof = false ∧ ch.receivedClose = false)
    (w : Work) : ¬ workEnabled config s w := by
  rintro ⟨_, i, t, work, step⟩
  cases step
  case read ch n kind bytes tail _ known head _ =>
    have empty := (quiet ch (List.mem_of_find?_eq_some known)).1
    rw [empty] at head
    cases head
  case deliverEof ch _ known eof _ _ =>
    have none := (quiet ch (List.mem_of_find?_eq_some known)).2.1
    rw [none] at eof
    cases eof
  case retire ch _ known both _ _ =>
    have none := (quiet ch (List.mem_of_find?_eq_some known)).2.2
    rw [none] at both
    cases both.2
  all_goals simp_all [workOf]

theorem readClosed_channels : readClosed.channels = u4.channels := by
  unfold readClosed disconnect
  split <;> rfl

theorem readClosed_closed : readClosed.closed = true := by
  unfold readClosed disconnect
  split <;> rfl

theorem u4_quiet : ∀ ch ∈ u4.channels,
    ch.buffered = [] ∧ ch.receivedEof = false ∧ ch.receivedClose = false := by
  decide +kernel

theorem conforming_read :
    ConformingRun config readStates readInputs readObservations := by
  refine ⟨⟨rfl, read_transition⟩, ?_⟩
  intro w start recurring
  obtain ⟨n, _, later, enabled⟩ := recurring 49
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le later
  apply False.elim
  apply no_quiet_closed_work (readStates (49 + k)) ?_ ?_ w enabled
  · rw [read_closed_state]
    exact readClosed_closed
  · rw [read_closed_state]
    change ∀ ch ∈ readClosed.channels, _
    rw [readClosed_channels]
    exact u4_quiet

theorem notices_drain_read : ReadRelease.NoticesDrain config readStates := by
  intro after
  refine ⟨49 + after, by omega, ?_⟩
  rw [read_closed_state]
  unfold noticeRoom
  change readClosed.notices.length < config.noticeLimit
  decide +kernel

/-- RFC 4254 sections 5.2 and 6.6: the hypotheses of `full_wait_ends` hold
together. At index 38 the buffer is full and `process` has no step; the
application's read there is taken, not refused; and at index 39 the buffer
is no longer full while the connection is still open, so the wait ended by
the read. -/
theorem read_wait_witness :
    ConformingRun config readStates readInputs readObservations ∧
    ReadRelease.NoticesDrain config readStates ∧
    bufferFull config (readStates 38) = true ∧
    (¬ ∃ t, EngineStep config (readStates 38) .process t) ∧
    readInputs 38 = .read 0 data.length ∧ readObservations 38 ≠ .refused ∧
    bufferFull config (readStates 39) = false ∧ (readStates 39).closed = false := by
  refine ⟨conforming_read, notices_drain_read, full_waits.2.1, full_waits.2.2, rfl, ?_,
    read_releases.2.1, by decide +kernel⟩
  simp [readObservations, readInputs, observe]

/-- `full_wait_ends` applied to this run at the full state. -/
theorem read_wait_ends :
    ∃ n, 38 ≤ n ∧ (bufferFull config (readStates n) = false ∨ (readStates n).closed = true) :=
  ReadRelease.full_wait_ends config_valid conforming_read notices_drain_read 38
    full_waits.2.1

/-! ## The fairness clause rejects a run that never reads

`conforming_read` meets the fairness half of `ConformingRun` only because its
run closes at index 48, after which no work is enabled. The read at index 38
is there because the schedule put it there. This run shows that fairness
forces it: the same run up to `u1` (index 38: channel 0's buffer is full and
the read of channel 0 is enabled, with room for its notice), then transport
drains forever. It is a `Run`, but not a `ConformingRun`. -/

noncomputable def idleStates (n : Nat) : State :=
  if n ≤ 37 then states.getD n st0
  else { u1 with output := u1.output.drop (n - 38) }

noncomputable def idleInputs (n : Nat) : Input :=
  if n < 37 then inputs.getD n .drainTransport
  else if n = 37 then .receive (incoming (.channelData 0 more))
  else .drainTransport

noncomputable def idleObservations (n : Nat) : Observation :=
  observe (idleStates n) (idleInputs n)

theorem idle_state (k : Nat) : idleStates (38 + k) = { u1 with output := u1.output.drop k } := by
  simp only [idleStates, ite_eq_right (show ¬38 + k ≤ 37 by omega), Nat.add_sub_cancel_left]

theorem idle_transition (n : Nat) :
    Transition config (idleStates n) (idleInputs n) (idleObservations n) (idleStates (n + 1)) := by
  unfold idleObservations
  by_cases early : n < 37
  · simp only [idleStates, idleInputs, ite_eq_left early, ite_eq_left (show n ≤ 37 by omega),
      ite_eq_left (show n + 1 ≤ 37 by omega)]
    have step := (stepOf_spec (engine_steps n (by omega))).1
    rw [observe_prefix n (by omega)]
    exact step
  by_cases at37 : n = 37
  · subst n
    have next : idleStates 38 = u1 := (idle_state 0).trans (output_self u1)
    rw [next]
    exact .step _ _ _ config_valid u1_step
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 38 ≤ n by omega)
    have input : idleInputs (38 + k) = .drainTransport := by
      simp [idleInputs, show ¬38 + k < 37 by omega, show ¬38 + k = 37 by omega]
    rw [idle_state k, input, show 38 + k + 1 = 38 + (k + 1) by omega, idle_state (k + 1)]
    have := (stepOf_spec (drain_transport { u1 with output := u1.output.drop k })).1
    simpa only [observe, List.tail_drop] using this

/-- RFC 4254 section 5.2: at every index from 38 on, the read of channel 0 is
enabled: the channel holds "hello", and there is room for the read's notice
(checked at `u1`; draining output does not change the notices). -/
theorem idle_read_enabled (k : Nat) : workEnabled config (idleStates (38 + k)) (.read 0) := by
  rw [idle_state]
  unfold workEnabled
  refine ⟨(fun h => by cases h), .read 0 data.length,
    readData { u1 with output := u1.output.drop k } (ch u1) data.length, rfl, ?_⟩
  exact .read _ (ch u1) data.length none data []
    (by unfold noticeRoom; change u1.notices.length < config.noticeLimit; decide +kernel)
    rfl rfl ⟨by decide +kernel, le_refl _⟩

/-- RFC 4254 section 5.2: the run that never reads channel 0 is a run of the
spec but not a conforming one. `Work.read 0` is enabled at every index from
38 on and no read is ever taken, so the fairness half of `ConformingRun`
fails. -/
theorem idle_not_conforming :
    Run config idleStates idleInputs idleObservations ∧
    bufferFull config (idleStates 38) = true ∧
    ¬ ConformingRun config idleStates idleInputs idleObservations := by
  refine ⟨⟨rfl, idle_transition⟩, ?_, ?_⟩
  · rw [show (38 : Nat) = 38 + 0 from rfl, idle_state 0, List.drop_zero, output_self u1]
    exact full_waits.2.1
  · rintro ⟨_, fair⟩
    obtain ⟨n, start, work, _⟩ :=
      fair (.read 0) 38 fun after => ⟨38 + after, by omega, by omega, idle_read_enabled after⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le start
    have input : idleInputs (38 + k) = .drainTransport := by
      simp [idleInputs, show ¬38 + k < 37 by omega, show ¬38 + k = 37 by omega]
    rw [input] at work
    cases work

#print axioms read_transition
#print axioms conforming_read
#print axioms notices_drain_read
#print axioms read_wait_witness
#print axioms read_wait_ends
#print axioms idle_not_conforming

end SshSpec.Satisfiable.Session
