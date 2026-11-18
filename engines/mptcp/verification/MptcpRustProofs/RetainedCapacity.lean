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

#print axioms address_retries_unbounded
#print axioms no_address_retry_bound

end MptcpRustProofs.Capacity
