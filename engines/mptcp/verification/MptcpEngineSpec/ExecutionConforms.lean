import MptcpEngineSpec.Execution

/-!
The interface witness's own step runs a concrete connection from opening
through data delivery, retransmission, DATA_FIN, EOF and TIME-WAIT expiry.
Every finite prefix satisfies the existing binding, retention and timer
predicates; a closed continuation supplies an unbounded clock and progress.
No driver premise is left to the caller. Separate finite runs exercise key
collision service, MP_FAIL fallback and the changed-port JOIN duty.

This is a model execution. The host's TCP request queue still needs the
separate lower-layer transmit contract recorded in the lane report.
-/

namespace MptcpEngine.Interface.Satisfiable.Execution

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open MptcpSpec MptcpEngine MptcpEngine.Interface

def commands (i : Nat) : Nat × Input :=
  if i < 15 then inputs[i]?.getD (0, .drain) else (240001 + i, .tick)

noncomputable def states (n : Nat) : State :=
  if n ≤ 15 then stateAfter n else { closedState with now := 240000 + n }

noncomputable def events : Nat → Event := MptcpEngine.Execution.eventOf states commands

theorem same_time_step (s : State) (time : Nat) (input : Input)
    (clock : s.now = time) (allowed : Allowed random s input) :
    Step random s time input (finish (act random s input)) := by
  refine ⟨by omega, (fun _ => clock.symm), allowed, ?_⟩
  have same : { s with now := time } = s := by rw [← clock]
  rw [same]

theorem handshake_now : (stateAfter 3).now = 0 := by decide +kernel

theorem handshake_phase : (stateAfter 3).phase ≠ .closed := by decide +kernel

theorem driver_seed_valid :
    (fun _ : Fin 1 => ((7 : UInt64), (13 : UInt32))) ∈ (impl 1).seeds ∧
    (impl 1).entropy (fun _ => ((7 : UInt64), (13 : UInt32))) = random := by
  constructor
  · simp [impl, specImpl, specParts, seeds]
  · rfl

theorem closed_now : closedState.now = 240001 := by decide +kernel

theorem states_closed (n : Nat) (bound : 15 ≤ n) :
    (states n).phase = .closed := by
  by_cases heq : n = 15
  · subst n
    simpa only [states, ite_eq_left (Nat.le_refl 15), closed_step] using closed_quiet.phase
  · simpa only [states, ite_eq_right (show ¬ n ≤ 15 by omega)] using closed_quiet.phase

theorem steps (i : Nat) :
    Step random (states i) (commands i).1 (commands i).2 (states (i + 1)) := by
  by_cases early : i < 15
  · have admission := prefix_admitted i early
    simp only [commands, ite_eq_left early, states, ite_eq_left (show i ≤ 15 by omega),
      ite_eq_left (show i + 1 ≤ 15 by omega)]
    exact ⟨admission.1, admission.2.1, admission.2.2, rfl⟩
  · have next : ¬ i + 1 ≤ 15 := by omega
    by_cases boundary : i = 15
    · subst i
      simp only [commands, ite_eq_right early, states, ite_eq_left (Nat.le_refl 15),
        ite_eq_right next, closed_step]
      refine ⟨?_, ?_, True.intro, ?_⟩
      · rw [closed_now]
        omega
      · intro impossible
        exact False.elim (impossible rfl)
      · exact (closed_tick_stable _).symm
    · have before : ¬ i ≤ 15 := by omega
      simp only [commands, ite_eq_right early, states, ite_eq_right before, ite_eq_right next]
      have clock : 240000 + (i + 1) = 240001 + i := by omega
      rw [clock]
      exact MptcpEngine.Execution.quiet_tick_step random closedState closed_quiet
        (240000 + i) (240001 + i) (by omega)

theorem runs (n : Nat) : Run random (Initial config []) ((List.range n).map events) := by
  exact MptcpEngine.Execution.run_of_steps random states commands steps n

theorem finite_index (n : Nat) (bound : n ≤ 15) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega

theorem prefix_integrity (n : Nat) (bound : n ≤ 15) (afterData : 4 ≤ n) :
    MptcpEngine.Execution.ByteIntegrityReady (stateAfter n) := by
  unfold MptcpEngine.Execution.ByteIntegrityReady
  rcases finite_index n bound with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals try simp only [closed_step, eof_step, path_closed_step, fin_step,
    sent_fin_step, close_step, read_step, byte_step]
  all_goals decide +kernel

theorem prefix_window (n : Nat) (bound : n ≤ 15) :
    (stateAfter n).rcvNxt ≤ (stateAfter n).receiveEdge := by
  rcases finite_index n bound with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp only [closed_step, eof_step, path_closed_step, fin_step,
    sent_fin_step, close_step, read_step, byte_step]
  all_goals decide +kernel

theorem prefix_original (n : Nat) (positive : 0 < n) (bound : n ≤ 15) :
    (stateAfter n).original = some tuple := by
  rcases finite_index n bound with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  all_goals try simp only [closed_step, eof_step, path_closed_step, fin_step,
    sent_fin_step, close_step, read_step, byte_step]
  all_goals decide +kernel

theorem all_integrity (n : Nat) :
    ∀ t ∈ (states n).sent, ∀ p, getPath (states n) t.path = some p →
      p.phase ≠ .failed → p.phase ≠ .closed → ∀ i, i < t.data.length →
      p.sndUna ≤ t.ssn + i → (states n).sendBase ≤ t.dsn + i ∧
        (states n).sendQueue[t.dsn + i - (states n).sendBase]? = t.data[i]? := by
  by_cases beforeData : n < 4
  · have empty : (states n).sent = [] := by
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      all_goals decide +kernel
    simp only [empty, List.not_mem_nil, false_implies, implies_true]
  · apply MptcpEngine.Execution.byte_integrity
    by_cases bound : n ≤ 15
    · simpa only [states, ite_eq_left bound] using prefix_integrity n bound (by omega)
    · have ready := prefix_integrity 15 (by omega) (by omega)
      simpa only [states, ite_eq_right bound, closed_step,
        MptcpEngine.Execution.ByteIntegrityReady] using ready

theorem all_window (n : Nat) : (states n).rcvNxt ≤ (states n).receiveEdge := by
  by_cases bound : n ≤ 15
  · simpa only [states, ite_eq_left bound] using prefix_window n bound
  · simpa only [states, ite_eq_right bound, closed_step] using prefix_window 15 (by omega)

theorem all_original (n : Nat) (positive : 0 < n) : (states n).original = some tuple := by
  by_cases bound : n ≤ 15
  · simpa only [states, ite_eq_left bound] using prefix_original n positive bound
  · simpa only [states, ite_eq_right bound, closed_step] using prefix_original 15 (by omega) (by omega)

theorem non_dss_command (n : Nat) (r : Segment) (keep : Bool)
    (packet : (commands n).2 = .packet r keep) (eligible : congestionEligible r = false) :
    n = 1 ∧ r = synAck := by
  by_cases early : n < 15
  · rcases finite_index n (by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [commands, inputs] at packet
    all_goals rcases packet with ⟨rfl, rfl⟩
    all_goals first
      | exact ⟨rfl, rfl⟩
      | cases eligible
  · simp [commands, early] at packet

theorem syn_ack_intercepted : .congestionAck synAck.path synAck.subAck ∉
    (stateAfter 2).output.drop (stateAfter 1).output.length := by decide +kernel

theorem prefix_timer_safe (i : Nat) (bound : i < 13) :
    expired (commands (i + 1)).1 (stateAfter (i + 1)).due = false ∧
    expired (commands (i + 1)).1 (stateAfter (i + 1)).dataFinDue = false ∧
    (stateAfter (i + 1)).paths.any (fun p =>
      expired (commands (i + 1)).1 p.due || expired (commands (i + 1)).1 p.removeDue) = false := by
  rcases finite_index i (by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals simp only [Nat.reduceAdd]
  all_goals try simp only [path_closed_step, fin_step,
    sent_fin_step, close_step, read_step, byte_step]
  all_goals decide +kernel

theorem late_commands_tick (i : Nat) (bound : 14 ≤ i) : (commands i).2 = .tick := by
  by_cases edge : i = 14
  · subst i
    rfl
  · simp only [commands, ite_eq_right (by omega : ¬ i < 15)]

theorem conforms_prefixes (n : Nat) : Conforms random config [] ((List.range n).map events) := by
  refine MptcpEngine.Execution.conforms_of_indexed random config [] events
    (by unfold ValidConfig; decide +kernel) runs ?_ ?_ ?_ ?_ ?_ n
  · intro i r keep packet eligible
    obtain ⟨index, rfl⟩ := non_dss_command (i + 1) r keep packet eligible
    have zero : i = 0 := by omega
    subst i
    exact syn_ack_intercepted
  · intro i
    exact all_window (i + 1)
  · intro i _ _ _
    change (states (i + 1 + 1)).original = (states (i + 1)).original
    rw [all_original (i + 1 + 1) (by omega), all_original (i + 1) (by omega)]
  · intro j
    exact all_integrity (j + 1)
  · intro i due
    by_cases early : i < 13
    · have safe := prefix_timer_safe i early
      change expired (commands (i + 1)).1 (states (i + 1)).due = true ∨
        expired (commands (i + 1)).1 (states (i + 1)).dataFinDue = true ∨
        (states (i + 1)).paths.any (fun p => expired (commands (i + 1)).1 p.due ||
          expired (commands (i + 1)).1 p.removeDue) = true at due
      simp only [states, ite_eq_left (by omega : i + 1 ≤ 15)] at due
      rcases safe with ⟨hd, hf, hp⟩
      simp only [hd, hf, hp, Bool.false_eq_true, or_self] at due
    · exact late_commands_tick (i + 1) (by omega)

theorem execution_progress : Progress random events := by
  apply progress_of_closed_tail events 15
  · intro i hi
    exact states_closed (i + 1) (by omega)
  · intro i hi
    simp only [events, MptcpEngine.Execution.eventOf, commands, ite_eq_right (by omega : ¬ i < 15)]
  · intro i hi
    change i ≤ (commands i).1
    simp only [commands, ite_eq_right (by omega : ¬ i < 15)]
    omega

/-- The protocol and local engine interface obligations hold together with
the safety and progress predicates on an actual data and closing execution.
The driver is the model's own step, with one protected entropy draw. -/
theorem all_obligations : MptcpSpec.Interface.Obligations decode encChoice crypto ∧
    Obligations config 1 (impl 1) ∧ ConformsExecution random config [] events :=
  ⟨protocol_satisfiable, satisfiable config 1, conforms_prefixes, execution_progress⟩

theorem original_path_retransmitted :
    (stateAfter 5).sent = [originalTransmission] ∧
    (stateAfter 7).sent = [originalTransmission, { originalTransmission with sentAt := 1 }] := by
  decide +kernel

theorem established_from_initial :
    Run random (Initial config []) ((List.range 2).map events) ∧
    (states 2).phase = .established ∧
    .opened tuple true ∈ newOutputs (states 1) (states 2) := by
  refine ⟨runs 2, ?_, ?_⟩
  all_goals decide +kernel

theorem delivered_from_initial :
    Run random (Initial config []) ((List.range 9).map events) ∧
    newOutputs (states 8) (states 9) = [.received [43]] := by
  refine ⟨runs 9, ?_⟩
  simpa only [states, ite_eq_left (show 8 ≤ 15 by omega), ite_eq_left (show 9 ≤ 15 by omega),
    byte_step, read_step] using application_received

noncomputable def collisionState : State :=
  finish (act random (Initial config [7]) (.open tuple))

noncomputable def exhaustedState : State :=
  finish (tick random { collisionState with now := 1 })

/-- A real collision leaves a pending open; the next admitted tick services
it and reports entropy exhaustion. It never uses the source's placeholder. -/
theorem pending_open_serviced :
    Run random (Initial config [7])
      [⟨0, .open tuple, collisionState⟩, ⟨1, .tick, exhaustedState⟩] ∧
    collisionState.pendingOpen = some tuple ∧
    exhaustedState.phase = .closed ∧
    newOutputs collisionState exhaustedState = [.failed] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, True.intro⟩
    · exact ⟨by decide +kernel, (fun _ => rfl), ⟨rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨by decide +kernel, (fun impossible => False.elim (impossible rfl)), True.intro, rfl⟩
  all_goals decide +kernel

def recoveryPacket : Segment :=
  { path := 0, tuple, window := 100, options := [.fail (wire 7 1)] }

noncomputable def recoveryState : State :=
  finish (receive random (stateAfter 3) recoveryPacket true)

/-- RFC 8684 section 3.7: an established single path with contiguous data
responds to MP_FAIL with the reverse failure signal and an infinite mapping. -/
theorem failure_recovers :
    Run random (Initial config [])
      [events 0, events 1, events 2, ⟨0, .packet recoveryPacket true, recoveryState⟩] ∧
    recoveryState.phase = .infinite ∧ recoveryState.sentInfinite = true ∧
    (newOutputs (stateAfter 3) recoveryState).length = 2 := by
  refine ⟨⟨steps 0, steps 1, steps 2, ?_, True.intro⟩, ?_, ?_, ?_⟩
  · exact same_time_step (stateAfter 3) 0 (.packet recoveryPacket true)
      handshake_now handshake_phase
  all_goals decide +kernel

def advertisedEndpoint : Endpoint := ⟨tuple.remoteEnd.address, 8443⟩

def advertisement : AddAddr :=
  let a : AddAddr := { addrId := 0, addr := advertisedEndpoint.address, port := some 8443 }
  { a with truncHmac := some (addressMac 11 7 a) }

def advertisementPacket : Segment :=
  { path := 0, tuple, window := 100, options := [.addAddr advertisement] }

noncomputable def advertisedState : State :=
  finish (receive random (stateAfter 3) advertisementPacket true)

def chosenJoin : Join :=
  { path := 1, tuple := ⟨⟨tuple.localEnd.address, 1235⟩, advertisedEndpoint⟩,
    localId := 0, remoteId := 0 }

theorem advertised_join_allowed : JoinAllowed random advertisedState chosenJoin := by
  refine ⟨?_, by decide +kernel⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_⟩
  · intro noJoin
    have permits : advertisedState.peerNoJoin = false := by decide +kernel
    rw [permits] at noJoin
    cases noJoin
  all_goals decide +kernel

noncomputable def joinedState : State := finish (startJoin random advertisedState chosenJoin)

theorem advertised_now : advertisedState.now = 0 := by decide +kernel

/-- RFC 8684 sections 3.4.1 and 3.9.3: a changed advertised port creates a
JOIN duty, and an admitted local JOIN starts a subflow to that endpoint. -/
theorem advertised_port_joined :
    Run random (Initial config [])
      [events 0, events 1, events 2,
       ⟨0, .packet advertisementPacket true, advertisedState⟩,
       ⟨0, .join chosenJoin, joinedState⟩] ∧
    (advertisedEndpoint, 0) ∈ advertisedState.joinRequired ∧
    (joinedState.paths.any (fun p => p.tuple.remoteEnd == advertisedEndpoint &&
      p.phase == .joinSent)) = true := by
  refine ⟨⟨steps 0, steps 1, steps 2, ?_, ?_, True.intro⟩, ?_, ?_⟩
  · exact same_time_step (stateAfter 3) 0 (.packet advertisementPacket true)
      handshake_now handshake_phase
  · exact same_time_step advertisedState 0 (.join chosenJoin)
      advertised_now advertised_join_allowed
  all_goals decide +kernel

def capacityConfig : Config := { config with maxSubflows := 1 }

theorem capacity_interfaces : MptcpSpec.Interface.Obligations decode encChoice crypto ∧
    Obligations capacityConfig 1 (impl 1) ∧ ValidConfig capacityConfig :=
  ⟨protocol_satisfiable, satisfiable capacityConfig 1, by unfold ValidConfig; decide +kernel⟩

noncomputable def capacityOpened : State :=
  finish (act random (Initial capacityConfig []) (.open tuple))

noncomputable def capacitySynAck : State := finish (receive random capacityOpened synAck true)

noncomputable def capacityEstablished : State :=
  finish (receive random capacitySynAck dataAck true)

theorem capacity_run : Run random (Initial capacityConfig [])
    [⟨0, .open tuple, capacityOpened⟩, ⟨0, .packet synAck true, capacitySynAck⟩,
     ⟨0, .packet dataAck true, capacityEstablished⟩] := by
  refine ⟨same_time_step _ 0 (.open tuple) rfl ⟨rfl, rfl, rfl⟩, ?_, ?_, True.intro⟩
  · exact same_time_step capacityOpened 0 (.packet synAck true) (by decide +kernel)
      (by change capacityOpened.phase ≠ .closed; decide +kernel)
  · exact same_time_step capacitySynAck 0 (.packet dataAck true) (by decide +kernel)
      (by change capacitySynAck.phase ≠ .closed; decide +kernel)

theorem capacity_boundary : liveCount capacityEstablished = 1 ∧
    capacityEstablished.config.maxSubflows = 1 ∧ capacityEstablished.now = 0 := by
  decide +kernel

theorem capacity_join_permitted : JoinPermitted random capacityEstablished chosenJoin := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_⟩
  · intro noJoin
    have permits : capacityEstablished.peerNoJoin = false := by decide +kernel
    rw [permits] at noJoin
    cases noJoin
  all_goals decide +kernel

theorem full_local_join_rejected : JoinPermitted random capacityEstablished chosenJoin ∧
    ¬ Allowed random capacityEstablished (.join chosenJoin) := by
  refine ⟨capacity_join_permitted, ?_⟩
  rintro ⟨_, room⟩
  rw [capacity_boundary.1, capacity_boundary.2.1] at room
  omega

noncomputable def capacityHost : Host State TcpSpec.Tcb (Seed 1) :=
  { conns := [(fun _ => (7, 13), capacityEstablished)] }

theorem full_table_busy :
    let next := (impl 1).feed capacityHost 0 0 (.join chosenJoin)
    next.conns = capacityHost.conns ∧ next.toTcp = [] ∧
      next.toApp = [(0, .refused .busy)] := by
  exact (impl 1).toParts.join_busy capacityHost 0 0 chosenJoin
    (fun _ => (7, 13), capacityEstablished) rfl capacity_boundary.2.2.symm
    capacity_join_permitted (by
      change capacityEstablished.config.maxSubflows ≤ liveCount capacityEstablished
      rw [capacity_boundary.1, capacity_boundary.2.1])

theorem deferred_join_waits :
    let pending := { capacityEstablished with pendingLocalJoin := some chosenJoin }
    (startJoin random pending chosenJoin).paths = pending.paths ∧
    (startJoin random pending chosenJoin).nonceDraw = pending.nonceDraw ∧
    (startJoin random pending chosenJoin).output = pending.output := by
  dsimp only
  have full : capacityEstablished.config.maxSubflows ≤ liveCount capacityEstablished := by
    rw [capacity_boundary.1, capacity_boundary.2.1]
  rw [startJoin_at_capacity random
    { capacityEstablished with pendingLocalJoin := some chosenJoin } chosenJoin full]
  exact ⟨rfl, rfl, rfl⟩

#print axioms capacity_run
#print axioms capacity_interfaces
#print axioms capacity_boundary
#print axioms capacity_join_permitted
#print axioms full_local_join_rejected
#print axioms full_table_busy
#print axioms deferred_join_waits
#print axioms steps
#print axioms closed_now
#print axioms states_closed
#print axioms finite_index
#print axioms same_time_step
#print axioms handshake_now
#print axioms handshake_phase
#print axioms advertised_now
#print axioms driver_seed_valid
#print axioms runs
#print axioms execution_progress
#print axioms prefix_integrity
#print axioms prefix_window
#print axioms prefix_original
#print axioms all_integrity
#print axioms all_window
#print axioms all_original
#print axioms non_dss_command
#print axioms syn_ack_intercepted
#print axioms prefix_timer_safe
#print axioms late_commands_tick
#print axioms conforms_prefixes
#print axioms all_obligations
#print axioms original_path_retransmitted
#print axioms established_from_initial
#print axioms delivered_from_initial
#print axioms pending_open_serviced
#print axioms failure_recovers
#print axioms advertised_join_allowed
#print axioms advertised_port_joined

end MptcpEngine.Interface.Satisfiable.Execution
