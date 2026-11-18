import MptcpEngineSpec.ExecutionConforms

namespace MptcpRustProofs.Capacity

open MptcpEngine MptcpEngine.Interface MptcpSpec
open MptcpEngine.Interface.Satisfiable.Execution

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def endState (s : State) (trace : List Event) : State :=
  trace.foldl (fun _ e => e.state) s

private theorem run_append (r : RandomSource) (s : State) (left right : List Event) :
    Run r s (left ++ right) ↔ Run r s left ∧ Run r (endState s left) right := by
  induction left generalizing s with
  | nil => simp [Run, endState]
  | cons e left ih =>
    change (Step r s e.time e.input e.state ∧ Run r e.state (left ++ right)) ↔
      (Step r s e.time e.input e.state ∧ Run r e.state left) ∧ Run r (endState e.state left) right
    rw [ih, and_assoc]

private noncomputable def drained (s : State) : State := { s with output := [] }

private theorem drains (s : State) (done : finish s = s) :
    Step random s s.now .drain (drained s) := by
  have same : finish (drained s) = drained s := by
    have cleared := finish_clear_output s
    rw [done] at cleared
    exact cleared
  exact ⟨Nat.le_refl _, fun _ => rfl, True.intro, same.symm⟩

private noncomputable def advertisementToSend : AddAddr :=
  let a : AddAddr := { addrId := 1, addr := .v4 [192, 0, 2, 9], port := some 8443 }
  { a with truncHmac := some (addressMac 7 11 a) }

private def CanRefresh (s : State) : Prop :=
  s.phase = .established ∧ s.localKey = 7 ∧ s.peerKey = 11 ∧
  (∃ p, getPath s 0 = some p ∧ p.phase = .established) ∧
  (∀ old ∈ s.localAddresses, old.id = advertisementToSend.addrId →
    old.address = advertisementToSend.addr) ∧ s.finAcknowledged = false ∧
  (∀ p ∈ s.paths, p.ended = false)

private noncomputable def refreshed (s : State) : State :=
  finish (act random s (.advertise 0 advertisementToSend))

private theorem refresh_allowed (s : State) (h : CanRefresh s) :
    Allowed random s (.advertise 0 advertisementToSend) := by
  rcases h with ⟨phase, localKey, peerKey, path, address, _, _⟩
  refine ⟨rfl, Or.inl phase, rfl, ?_, path, address⟩
  rw [localKey, peerKey]
  rfl

private theorem refresh_fields (s : State) (h : CanRefresh s) :
    CanRefresh (drained (refreshed s)) ∧
      (drained (refreshed s)).addressPending.length = s.addressPending.length + 1 := by
  rcases h with ⟨phase, localKey, peerKey, ⟨p, path, pathPhase⟩, _, fin, live⟩
  let updated : State := { s with
    addressPending := s.addressPending ++
      [(advertisementToSend, s.now + s.config.addressRetryMs)],
    localAddresses := s.localAddresses.filter (·.id != advertisementToSend.addrId) ++
      [{ id := advertisementToSend.addrId, address := advertisementToSend.addr,
         port := advertisementToSend.port.getD p.tuple.localEnd.port }] }
  let packet : MptcpEngine.Segment := {
    path := 0, tuple := p.tuple, seq := p.sndNxt,
    options := [.addAddr advertisementToSend] }
  have actEq : act random s (.advertise 0 advertisementToSend) = emit updated packet := by
    simp only [act, path, updated, packet]
  have live' : ∀ q ∈ (emit updated packet).paths, q.ended = false := by
    simpa only [emit_paths] using live
  have fin' : (emit updated packet).finAcknowledged = false := by
    unfold emit
    dsimp only
    split_ifs <;> exact fin
  have finishEq : finish (emit updated packet) = emit updated packet := by
    rw [finish, retire_of_live live']
    simp only [closeConnection, fin', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [refreshed, actEq, finishEq]
  have addresses : ∀ a ∈ updated.localAddresses, a.id = advertisementToSend.addrId →
      a.address = advertisementToSend.addr := by
    intro a mem id
    simp only [updated, List.mem_append, List.mem_filter, List.mem_singleton] at mem
    rcases mem with ⟨_, different⟩ | same
    · simp [id] at different
    · rw [same]
  have info : CanRefresh (drained updated) ∧
      (drained updated).addressPending.length = s.addressPending.length + 1 := by
    refine ⟨⟨phase, localKey, peerKey, ⟨p, path, pathPhase⟩, addresses, fin, live⟩, ?_⟩
    simp [drained, updated]
  unfold emit
  dsimp only
  split_ifs <;> exact info

private theorem can_refresh_initial : CanRefresh (stateAfter 3) := by
  have found : getPath (stateAfter 3) 0 = some (bytePath false) := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_,
    by decide +kernel, ?_⟩
  · exact ⟨bytePath false, found, rfl⟩
  · have addresses : (stateAfter 3).localAddresses =
        [{ id := 0, address := tuple.localEnd.address, port := tuple.localEnd.port }] := by
      decide +kernel
    rw [addresses]
    simp only [List.mem_singleton]
    rintro _ rfl impossible
    have neq : (0 : UInt8) ≠ advertisementToSend.addrId := by decide +kernel
    exact (neq impossible).elim
  · exact finish_live (act random { stateAfter 2 with now := 0 } (.packet dataAck true))

private theorem refresh_run (s : State) (ready : CanRefresh s) (n : Nat) :
    ∃ trace : List Event, Run random s trace ∧
      let last := endState s trace
      last.addressPending.length = s.addressPending.length + n ∧
        last.output = (if n = 0 then s.output else []) := by
  induction n generalizing s with
  | zero => exact ⟨[], trivial, by simp [endState]⟩
  | succ n ih =>
    let after := refreshed s
    let next := drained after
    have fields := refresh_fields s ready
    obtain ⟨tail, run, count, empty⟩ := ih next fields.1
    have taken : Step random s s.now (.advertise 0 advertisementToSend) after :=
      same_time_step s s.now _ rfl (refresh_allowed s ready)
    have takenDrain : Step random after after.now .drain next :=
      drains _ (finish_idempotent _)
    refine ⟨⟨s.now, .advertise 0 advertisementToSend, after⟩ ::
      ⟨after.now, .drain, next⟩ :: tail, ⟨taken, takenDrain, run⟩, ?_, ?_⟩
    · change (endState next tail).addressPending.length = _
      have each : next.addressPending.length = s.addressPending.length + 1 := fields.2
      omega
    · change (endState next tail).output = _
      rw [empty, ite_eq_right (Nat.succ_ne_zero _)]
      split <;> rfl

/-- The same valid ADD_ADDR refresh adds a retry row each time, including
when the driver drains after every refresh. The trace starts at Initial. -/
theorem address_retries_unbounded (bound : Nat) :
    ∃ trace : List Event, Run random (Initial config []) trace ∧
      let last := endState (Initial config []) trace
      bound < last.addressPending.length ∧ last.output = [] := by
  let handshake := (List.range 3).map events
  have endHandshake : endState (Initial config []) handshake = stateAfter 3 := rfl
  obtain ⟨tail, run, count, empty⟩ := refresh_run (stateAfter 3) can_refresh_initial (bound + 1)
  have full := (run_append random (Initial config []) handshake tail).2
    ⟨runs 3, by rwa [endHandshake]⟩
  have ending : endState (Initial config []) (handshake ++ tail) = endState (stateAfter 3) tail := by
    unfold endState at endHandshake ⊢
    rw [List.foldl_append, endHandshake]
  refine ⟨handshake ++ tail, full, ?_⟩
  rw [ending]
  exact ⟨by omega, by simpa only [Nat.succ_ne_zero, ↓reduceIte] using empty⟩

section SendHistory

set_option maxHeartbeats 200000

private noncomputable def history (sent : List Sent) (maps : List MptcpEngine.Declared)
    (out : List Output) : State :=
  { stateAfter 5 with sent := sent, sentMappings := maps, output := out }

private def prependHistory (s : State) (sent : List Sent) (maps : List MptcpEngine.Declared)
    (out : List Output) : State :=
  { s with
    sent := sent ++ s.sent
    sentMappings := maps ++ s.sentMappings
    output := out ++ s.output }

private theorem emit_prepend (s : State) (p : Segment) (sent : List Sent)
    (maps : List MptcpEngine.Declared) (out : List Output) :
    emit (prependHistory s sent maps out) p = prependHistory (emit s p) sent maps out := by
  simp only [emit, prependHistory, getPath]
  split_ifs <;> simp_all only [List.append_assoc]

private theorem dispatch_prepend (s : State) (d : Dispatch) (sent : List Sent)
    (maps : List MptcpEngine.Declared) (out : List Output) :
    dispatch (prependHistory s sent maps out) d = prependHistory (dispatch s d) sent maps out := by
  have unchangedPath : getPath (prependHistory s sent maps out) d.path = getPath s d.path := rfl
  unfold dispatch
  rw [unchangedPath]
  split
  · rfl
  · rw [← emit_prepend]
    apply congrArg₂ emit
    · by_cases including : d.includeMapping = true
      all_goals simp [prependHistory, putPath, sendingDeclaration, dispatchData, including, List.append_assoc]
      rfl
    · rfl

private noncomputable def byteOutput : List Output := (dispatch (history [] [] []) sendByte).output

private theorem first_repeat : dispatch (history [] [] []) sendByte =
    history [originalTransmission] [byteDeclaration] byteOutput := by
  decide +kernel

private theorem sends_again (sent : List Sent) (maps : List MptcpEngine.Declared) (out : List Output) :
    finish (act random (history sent maps out) (.dispatch sendByte)) =
      history (sent ++ [originalTransmission]) (maps ++ [byteDeclaration]) (out ++ byteOutput) := by
  have replace : history sent maps out = prependHistory (history [] [] []) sent maps out := by
    simp only [history, prependHistory, List.append_nil]
  have advanced : dispatch (history sent maps out) sendByte =
      history (sent ++ [originalTransmission]) (maps ++ [byteDeclaration]) (out ++ byteOutput) := by
    rw [replace, dispatch_prepend, first_repeat]
    rfl
  have live : ∀ p ∈ (stateAfter 5).paths, p.ended = false := finish_live _
  have noFin : (stateAfter 5).finAcknowledged = false := rfl
  simp only [act, advanced, finish]
  rw [retire_of_live (by exact live)]
  simp only [closeConnection, show (history (sent ++ [originalTransmission]) (maps ++ [byteDeclaration])
    (out ++ byteOutput)).finAcknowledged = false from noFin,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem dispatch_allowed (sent : List Sent) (maps : List MptcpEngine.Declared)
    (copies : originalTransmission ∈ sent) (mapping : ∀ m ∈ maps, m = byteDeclaration) :
    Allowed random (history sent maps []) (.dispatch sendByte) := by
  have sentSame (i : Nat) (index : i < 1) : i = 0 := by omega
  have covered : ∀ i < sendByte.count, ∃ old ∈ sent,
      old.path = oldPath.id ∧ old.ssn ≤ sendByte.ssn + i ∧
      sendByte.ssn + i < old.ssn + old.data.length ∧
      old.dsn + (sendByte.ssn + i - old.ssn) = sendByte.dsn + i ∧
      old.data[sendByte.ssn + i - old.ssn]? = (dispatchData (history sent maps []) sendByte)[i]? := by
    intro i hi
    rw [sentSame i hi]
    exact ⟨originalTransmission, copies, rfl, by decide, by decide, rfl, rfl⟩
  have immutable : ∀ m ∈ maps, Compatible m byteDeclaration := by
    intro m hm
    rw [mapping m hm]
    intro _ _ _ _
    rfl
  have path : getPath (history sent maps []) sendByte.path = some oldPath := rfl
  refine ⟨oldPath, path, rfl, rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · exact Nat.le_refl 1
  · exact (show 1 ≤ 2 by decide)
  · exact Nat.le_refl 2
  · decide
  · decide
  · intro _ _; exact (show 2 ≤ 101 by decide)
  · intro _; exact covered
  · rintro (h | h) <;> cases h
  · intros; rfl
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · exact Or.inl (by decide)
  · intro _ _
    refine ⟨fun _ => rfl, ?_, fun h => by cases h⟩
    intro _
    refine ⟨Nat.zero_lt_succ 0, (show 1 < 65536 by decide),
      Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, immutable⟩
    · intro h; cases h
    · intro h; cases h

private theorem endState_cons (s : State) (e : Event) (tail : List Event) :
    endState s (e :: tail) = endState e.state tail := rfl

private theorem dispatch_run (sent : List Sent) (maps : List MptcpEngine.Declared)
    (copies : originalTransmission ∈ sent) (mapping : ∀ m ∈ maps, m = byteDeclaration) (n : Nat) :
    ∃ trace : List Event, Run random (history sent maps []) trace ∧
      let last := endState (history sent maps []) trace
      last.sent.length = sent.length + n ∧ last.sentMappings.length = maps.length + n ∧
        last.output = [] := by
  induction n generalizing sent maps with
  | zero => exact ⟨[], trivial, by simp [endState, history]⟩
  | succ n ih =>
    let after := finish (act random (history sent maps []) (.dispatch sendByte))
    let next := history (sent ++ [originalTransmission]) (maps ++ [byteDeclaration]) []
    have nextEq : drained after = next := by
      simp only [after, sends_again]
      rfl
    have taken : Step random (history sent maps []) 0 (.dispatch sendByte) after :=
      same_time_step _ _ _ rfl (dispatch_allowed sent maps copies mapping)
    have takenDrain := drains after (finish_idempotent _)
    rw [nextEq] at takenDrain
    have onlyMapping : ∀ m ∈ maps ++ [byteDeclaration], m = byteDeclaration := by
      intro m hm
      rcases List.mem_append.mp hm with old | added
      · exact mapping m old
      · exact List.mem_singleton.mp added
    obtain ⟨tail, run, sentCount, mapCount, drainedOut⟩ := ih (sent ++ [originalTransmission])
      (maps ++ [byteDeclaration]) (by simp) onlyMapping
    let first : Event := ⟨0, .dispatch sendByte, after⟩
    let second : Event := ⟨after.now, .drain, next⟩
    have pairRun : Run random (history sent maps []) (first :: second :: tail) :=
      ⟨taken, takenDrain, run⟩
    refine ⟨first :: second :: tail, pairRun, ?_, ?_, ?_⟩
    · simpa only [endState_cons, second, List.length_append, List.length_singleton, Nat.add_assoc,
        Nat.add_comm 1 n] using sentCount
    · simpa only [endState_cons, second, List.length_append, List.length_singleton, Nat.add_assoc,
        Nat.add_comm 1 n] using mapCount
    · simpa only [endState_cons, second] using drainedOut

/-- One byte can be redispatched on one live path arbitrarily often, at
the same time and with output drained, while both sent histories grow. -/
theorem sent_history_unbounded (bound : Nat) :
    ∃ trace : List Event, Run random (Initial config []) trace ∧
      let last := endState (Initial config []) trace
      bound < last.sent.length ∧ bound < last.sentMappings.length ∧ last.output = [] := by
  let opening := (List.range 5).map events
  have endOpening : endState (Initial config []) opening = stateAfter 5 := rfl
  let start := history [originalTransmission] [byteDeclaration] []
  have startEq : drained (stateAfter 5) = start := by rfl
  have takenDrain := drains (stateAfter 5) (finish_idempotent _)
  rw [startEq] at takenDrain
  obtain ⟨tail, run, sentCount, mapCount, out⟩ :=
    dispatch_run [originalTransmission] [byteDeclaration] (by simp) (by simp) bound
  let drainedFirst : Event := ⟨(stateAfter 5).now, .drain, start⟩
  have ending : endState (Initial config []) (opening ++ drainedFirst :: tail) =
      endState start tail := by
    unfold endState at endOpening ⊢
    rw [List.foldl_append, endOpening]
    rfl
  refine ⟨opening ++ drainedFirst :: tail, ?_, ?_⟩
  · apply (run_append _ _ _ _).2
    rw [endOpening]
    exact ⟨runs 5, takenDrain, run⟩
  · rw [ending]
    dsimp only [start]
    rw [sentCount, mapCount]
    simp only [List.length_singleton]
    exact ⟨by omega, by omega, out⟩

end SendHistory

private theorem realize_run {σ τ ε η Seed : Type} {impl : Impl σ τ ε η Seed}
    {c : Config} {draws : Nat} (laws : Obligations c draws impl) (valid : ValidConfig c)
    (r : RandomSource) (keys : List UInt64) (trace : List Event) (st : σ)
    (reached : impl.Reachable c keys r st) (run : Run r (impl.view st) trace) :
    ∃ last, impl.Reachable c keys r last ∧ impl.view last = endState (impl.view st) trace := by
  induction trace generalizing st with
  | nil => exact ⟨st, reached, rfl⟩
  | cons e tail ih =>
    obtain ⟨⟨clock, sameTime, enabled, result⟩, rest⟩ := run
    let next := impl.step r st e.time e.input
    have realized : impl.view next = e.state :=
      (laws.step valid keys r st e.time e.input reached clock sameTime enabled).trans result.symm
    obtain ⟨last, lastReached, view⟩ := ih next (.step reached clock sameTime enabled)
      (by rwa [realized])
    exact ⟨last, lastReached, by simpa only [endState, List.foldl_cons, realized] using view⟩

/-- Every implementation satisfying the incarnation obligations can reach
an empty output queue with more ADD_ADDR retry rows than any proposed bound. -/
theorem no_address_retry_bound {σ τ ε η Seed : Type} {impl : Impl σ τ ε η Seed}
    {draws : Nat} (laws : Obligations config draws impl) (bound : Nat) :
    ∃ st, impl.Reachable config [] random st ∧
      bound < (impl.view st).addressPending.length ∧ (impl.view st).output = [] := by
  obtain ⟨trace, run, fields⟩ := address_retries_unbounded bound
  have started := laws.start []
  have valid : ValidConfig config := by unfold ValidConfig; decide +kernel
  obtain ⟨st, reached, view⟩ := realize_run laws valid random [] trace
    (impl.start config []) .start (by rwa [started])
  exact ⟨st, reached, by rwa [view, started]⟩

/-- The retransmission count needs a bound in the specification, since every
implementation satisfying the present obligations exposes the full history. -/
theorem no_transmission_history_bound {σ τ ε η Seed : Type} {impl : Impl σ τ ε η Seed}
    {draws : Nat} (laws : Obligations config draws impl) (bound : Nat) :
    ∃ st, impl.Reachable config [] random st ∧ bound < (impl.view st).sent.length ∧
      bound < (impl.view st).sentMappings.length ∧ (impl.view st).output = [] := by
  obtain ⟨trace, run, fields⟩ := sent_history_unbounded bound
  have started := laws.start []
  have valid : ValidConfig config := by unfold ValidConfig; decide +kernel
  obtain ⟨st, reached, view⟩ := realize_run laws valid random [] trace
    (impl.start config []) .start (by rwa [started])
  exact ⟨st, reached, by rwa [view, started]⟩

#print axioms address_retries_unbounded
#print axioms sent_history_unbounded
#print axioms no_address_retry_bound
#print axioms no_transmission_history_bound

end MptcpRustProofs.Capacity
