import MptcpEngineSpec.ExecutionData
import MptcpEngineSpec.ExecutionDriver

namespace MptcpEngine.Interface.Satisfiable.Execution

set_option maxRecDepth 16384
set_option maxHeartbeats 200000

open MptcpSpec MptcpEngine MptcpEngine.Interface

noncomputable def afterByte : State :=
  let mapped := commitMapping { receiveState with mappings := [byteDeclaration] } byteDeclaration
  acknowledge { mapped with output := mapped.output ++ [.congestionAck 0 2] } receivePath

theorem byte_mapping_result : receiveMapping receiveState peerByte peerMapping false =
    commitMapping { receiveState with mappings := [byteDeclaration] } byteDeclaration := by
  classical
  change (if mappingValid receiveState peerByte (declaration receiveState peerByte peerMapping false)
    then commitMapping { receiveState with mappings := receiveState.mappings ++
      [declaration receiveState peerByte peerMapping false] }
      (declaration receiveState peerByte peerMapping false)
    else receiveState) = _
  rw [ite_eq_left byte_mapping_valid, byte_declaration, receive_state_fields.1]
  rfl

theorem complete_byte (s : State) (ready : ByteReady s) :
    let mapped := commitMapping { s with mappings := [byteDeclaration] } byteDeclaration
    finish (completeReceive mapped oldPath peerByte 1) =
      acknowledge { mapped with output := mapped.output ++ [.congestionAck 0 2] } receivePath := by
  rcases ready with ⟨hp, hb, hh, hf, hd, hr, he, hfa, hi, hq, hc⟩
  simp [finish, closeConnection, retire, Path.ended, completeReceive, completeReceive.resetPath,
    completeReceive.fallback, completeReceive.reportUrgent, completeReceive.respond,
    commitMapping, byteDeclaration, peerByte,
    oldPath, receivePath, getPath, mapBytes, Declared.covers, Declared.dataLength,
    retain, advance, ByteStream.Held.retain, ByteStream.Held.advance,
    ByteStream.Held.Has, congestionEligible, congestionOptionsEligible,
    missingDataAck, release, acknowledge, emit, hp, hb, hh, hf, hd, hr, he,
    hfa, hi, hq, Nat.not_le.mpr hc]

theorem read_byte (s : State) (ready : ByteReady s) :
    let mapped := commitMapping { s with mappings := [byteDeclaration] } byteDeclaration
    let acked := acknowledge { mapped with output := mapped.output ++ [.congestionAck 0 2] } receivePath
    newOutputs acked (finish (deliver { acked with now := 1 } 1)) = [.received [43]] := by
  rcases ready with ⟨hp, hb, hh, hf, hd, hr, he, hfa, hi, hq, hc⟩
  simp [newOutputs, deliver, finish, closeConnection, retire, Path.ended, commitMapping, byteDeclaration,
    receivePath, getPath, mapBytes, Declared.covers, Declared.dataLength,
    retain, advance, ByteStream.Held.retain, ByteStream.Held.advance,
    ByteStream.Held.Has, acknowledge, emit, hp, hb, hh, hf, hd, hr, he, hfa, hi, hq]

set_option maxHeartbeats 2000000 in
theorem byte_step : stateAfter 8 = afterByte := by
  change finish (act random { stateAfter 7 with now := 1 } (.packet peerByte true)) = afterByte
  have sameTime : { beforePeer with now := 1 } = beforePeer := by rw [← before_peer_now]
  change finish (act random { beforePeer with now := 1 } (.packet peerByte true)) = afterByte
  rw [sameTime]
  unfold act receive
  dsimp only
  rw [ite_eq_right (show ¬ (beforePeer.phase == .closed) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (beforePeer.phase == .listen) = true from by decide +kernel)]
  rw [show peerByte.path = 0 from rfl, before_peer_path]
  change finish (MptcpEngine.receivePath beforePeer oldPath peerByte true) = afterByte
  unfold MptcpEngine.receivePath
  dsimp only
  rw [ite_eq_right (show ¬ (!tcpAcceptable beforePeer oldPath peerByte) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (beforePeer.phase == .timeWait) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (beforePeer.phase != .tcp && !beforePeer.sentInfinite &&
    !beforePeer.receivedInfinite && (fastCloseKey? peerByte) == some beforePeer.localKey) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (beforePeer.phase == .fastCloseWait) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (oldPath.phase == .joinSent || oldPath.phase == .joinReceived ||
    oldPath.phase == .preEstablished) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (peerByte.rst && oldPath.phase == .initial) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ ((bufferSubflow beforePeer oldPath peerByte).phase == .synSent ||
    (bufferSubflow beforePeer oldPath peerByte).phase == .synReceived) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ ((bufferSubflow beforePeer oldPath peerByte).phase == .tcp) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (joinOption? peerByte).isSome = true from by decide +kernel)]
  rw [show receiveCapable (bufferSubflow beforePeer oldPath peerByte) oldPath peerByte =
    bufferSubflow beforePeer oldPath peerByte from rfl]
  change finish (completeReceive (receiveMapping receiveState peerByte peerMapping false)
    oldPath peerByte 1) = afterByte
  rw [byte_mapping_result]
  exact complete_byte receiveState receive_state_ready

noncomputable def readState : State := finish (deliver { afterByte with now := 1 } 1)

theorem read_step : stateAfter 9 = readState := by
  change finish (deliver { stateAfter 8 with now := 1 } 1) = readState
  simp only [byte_step]
  rfl

theorem application_received : newOutputs afterByte readState = [.received [43]] :=
  read_byte receiveState receive_state_ready

noncomputable def closeState : State := finish (act random { readState with now := 1 } .close)

theorem close_step : stateAfter 10 = closeState := by
  change finish (act random { stateAfter 9 with now := 1 } .close) = closeState
  simp only [read_step]
  rfl

noncomputable def sentFinState : State :=
  finish (dispatch { closeState with now := 1 } sendFin)

theorem sent_fin_step : stateAfter 11 = sentFinState := by
  change finish (dispatch { stateAfter 10 with now := 1 } sendFin) = sentFinState
  simp only [close_step]
  rfl

def finPath : Path := { receivePath with connectionEdge := 103 }

noncomputable def finReceiveState : State :=
  receiveAck { bufferSubflow sentFinState receivePath peerFin with dssSeen := true }
    peerFin (.long (wire 7 3))

def finMapping : Mapping :=
  { dsn := .long (wire 11 2), ssn := 0, dataLevelLength := 1, checksum := none }

def finDeclaration : Declared :=
  { path := 0, dsn := 2, ssn := 0, dataLevelLength := 1,
    dataFin := true, checksum := none, wide := true }

theorem fin_declaration : declaration finReceiveState peerFin finMapping true = finDeclaration := by
  decide +kernel

theorem fin_receive_fields : finReceiveState.mappings = [byteDeclaration] ∧
    finReceiveState.delivered = 2 ∧ finReceiveState.peerFin = none ∧
    finReceiveState.rcvNxt = 2 ∧ getPath finReceiveState 0 = some finPath := by
  decide +kernel

theorem fin_mapping_valid : mappingValid finReceiveState peerFin
    (declaration finReceiveState peerFin finMapping true) := by
  rw [fin_declaration]
  obtain ⟨hm, hd, hf, hr, hp⟩ := fin_receive_fields
  simp [mappingValid, hm, hd, hf, hr, finDeclaration, peerFin, mappingFits,
    Declared.dataLength, hp, finPath, receivePath, Compatible,
    byteDeclaration, Declared.covers]

theorem fin_mapping_result : receiveMapping finReceiveState peerFin finMapping true =
    commitMapping { finReceiveState with mappings := [byteDeclaration, finDeclaration] }
      finDeclaration := by
  classical
  change (if mappingValid finReceiveState peerFin (declaration finReceiveState peerFin finMapping true)
    then commitMapping { finReceiveState with mappings := finReceiveState.mappings ++
      [declaration finReceiveState peerFin finMapping true] }
      (declaration finReceiveState peerFin finMapping true)
    else finReceiveState) = _
  rw [ite_eq_left fin_mapping_valid, fin_declaration, fin_receive_fields.1]
  rfl

structure FinReady (s : State) : Prop where
  paths : s.paths = [finPath]
  held : s.held = []
  buffered : s.subHeld = []
  peerFin : s.peerFin = none
  delivered : s.delivered = 2
  receiveNext : s.rcvNxt = 2
  receiveEdge : 2 < s.receiveEdge
  finAcknowledged : s.finAcknowledged = true
  peerFinAcknowledged : s.peerFinAcknowledged = false
  infinite : s.receivedInfinite = false
  sentInfinite : s.sentInfinite = false
  phase : s.phase = .closing
  sendQueue : s.sendQueue = []
  receiveBuffer : 0 < s.config.receiveBuffer

set_option maxHeartbeats 2000000 in
theorem fin_receive_ready : FinReady finReceiveState := by
  constructor <;> decide +kernel

def closingPath : Path := { finPath with phase := .finSent, sndNxt := 3 }

noncomputable def afterFin : State :=
  let mapped := commitMapping { finReceiveState with mappings := [byteDeclaration, finDeclaration] }
    finDeclaration
  let closing := closePaths { mapped with output := mapped.output ++ [.congestionAck 0 2] }
  finish (acknowledge closing closingPath)

theorem complete_fin (s : State) (ready : FinReady s) :
    let mapped := commitMapping { s with mappings := [byteDeclaration, finDeclaration] } finDeclaration
    let closing := closePaths { mapped with output := mapped.output ++ [.congestionAck 0 2] }
    finish (completeReceive mapped receivePath peerFin 2) =
      finish (acknowledge closing closingPath) := by
  rcases ready with ⟨hp, hh, hb, hf, hd, hr, he, hfa, hpa, hi, hsi, hphase, hq, hc⟩
  apply congrArg finish
  simp [completeReceive, completeReceive.resetPath, completeReceive.fallback,
    completeReceive.reportUrgent, completeReceive.respond, commitMapping, finDeclaration, byteDeclaration,
    peerFin, finPath, receivePath, closingPath, getPath, mapBytes,
    Declared.covers, Declared.dataLength, retain, advance, ByteStream.Held.retain, ByteStream.Held.advance,
    ByteStream.Held.Has, congestionEligible,
    congestionOptionsEligible, missingDataAck, release, closePaths, putPath,
    acknowledge, emit, hp, hh, hb, hf, hd, hr, he, hfa, hpa, hi, hsi,
    hphase, hq, Nat.not_le.mpr hc]

theorem sent_fin_now : sentFinState.now = 1 := by decide +kernel
theorem sent_fin_path : getPath sentFinState 0 = some receivePath := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem fin_step : stateAfter 12 = afterFin := by
  change finish (act random { stateAfter 11 with now := 1 } (.packet peerFin true)) = afterFin
  simp only [sent_fin_step]
  have sameTime : { sentFinState with now := 1 } = sentFinState := by rw [← sent_fin_now]
  rw [sameTime]
  unfold act receive
  dsimp only
  rw [ite_eq_right (show ¬ (sentFinState.phase == .closed) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (sentFinState.phase == .listen) = true from by decide +kernel)]
  rw [show peerFin.path = 0 from rfl, sent_fin_path]
  change finish (MptcpEngine.receivePath sentFinState receivePath peerFin true) = afterFin
  unfold MptcpEngine.receivePath
  dsimp only
  rw [ite_eq_right (show ¬ (!tcpAcceptable sentFinState receivePath peerFin) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (sentFinState.phase == .timeWait) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (sentFinState.phase != .tcp && !sentFinState.sentInfinite &&
    !sentFinState.receivedInfinite && (fastCloseKey? peerFin) == some sentFinState.localKey) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (sentFinState.phase == .fastCloseWait) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (receivePath.phase == .joinSent || receivePath.phase == .joinReceived ||
    receivePath.phase == .preEstablished) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (peerFin.rst && receivePath.phase == .initial) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ ((bufferSubflow sentFinState receivePath peerFin).phase == .synSent ||
    (bufferSubflow sentFinState receivePath peerFin).phase == .synReceived) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ ((bufferSubflow sentFinState receivePath peerFin).phase == .tcp) = true from by decide +kernel)]
  rw [ite_eq_right (show ¬ (joinOption? peerFin).isSome = true from by decide +kernel)]
  rw [show receiveCapable (bufferSubflow sentFinState receivePath peerFin) receivePath peerFin =
    bufferSubflow sentFinState receivePath peerFin from rfl]
  change finish (completeReceive (receiveMapping finReceiveState peerFin finMapping true)
    receivePath peerFin 2) = afterFin
  rw [fin_mapping_result]
  exact complete_fin finReceiveState fin_receive_ready

noncomputable def pathClosedState : State :=
  finish (act random { afterFin with now := 1 } (.pathClosed 0))

theorem path_closed_step : stateAfter 13 = pathClosedState := by
  change finish (act random { stateAfter 12 with now := 1 } (.pathClosed 0)) = pathClosedState
  simp only [fin_step]
  rfl

noncomputable def eofState : State := finish (deliver { pathClosedState with now := 1 } 1)

theorem eof_step : stateAfter 14 = eofState := by
  change finish (deliver { stateAfter 13 with now := 1 } 1) = eofState
  simp only [path_closed_step]
  rfl

noncomputable def closedState : State := finish (tick random { eofState with now := 240001 })

theorem closed_step : stateAfter 15 = closedState := by
  change finish (tick random { stateAfter 14 with now := 240001 }) = closedState
  simp only [eof_step]
  rfl

theorem graceful_close : afterFin.phase = .timeWait ∧ afterFin.due = some 240001 ∧
    (newOutputs sentFinState afterFin).count .closed = 1 ∧
    newOutputs pathClosedState eofState = [.eof] ∧ closedState.phase = .closed ∧
    newOutputs eofState closedState = [] := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem regular_inputs_admitted (i : Nat) (bound : i < 15)
    (ordinary : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 10) :
    let command := inputs[i]?.getD (0, .drain)
    Admitted random (stateAfter i) command.1 command.2 := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, (fun _ => by decide +kernel), rfl, rfl, rfl⟩
  · exact ⟨by decide +kernel, (fun _ => by decide +kernel),
      (by change (stateAfter 1).phase ≠ .closed; decide +kernel)⟩
  · exact ⟨by decide +kernel, (fun _ => by decide +kernel),
      (by change (stateAfter 2).phase ≠ .closed; decide +kernel)⟩
  · exact ⟨by decide +kernel, (fun _ => by decide +kernel), rfl,
      Or.inl rfl, by decide +kernel⟩
  · exact ⟨by decide +kernel, (fun impossible => False.elim (impossible rfl)), True.intro⟩
  · exact ⟨by decide +kernel, (fun _ => by decide +kernel),
      (by change (stateAfter 7).phase ≠ .closed; decide +kernel)⟩
  · simp only [byte_step]
    exact ⟨by decide +kernel, (fun _ => by decide +kernel), True.intro⟩
  · simp only [read_step]
    exact ⟨by decide +kernel, (fun _ => by decide +kernel), by decide +kernel,
      Or.inl (by decide +kernel)⟩
  · simp only [sent_fin_step]
    exact ⟨by decide +kernel, (fun _ => by decide +kernel),
      (by change sentFinState.phase ≠ .closed; decide +kernel)⟩
  · simp only [fin_step]
    exact ⟨by decide +kernel, (fun _ => by decide +kernel),
      closingPath, by decide +kernel, rfl⟩
  · simp only [path_closed_step]
    exact ⟨by decide +kernel, (fun _ => by decide +kernel), True.intro⟩
  · simp only [eof_step]
    exact ⟨by decide +kernel, (fun impossible => False.elim (impossible rfl)), True.intro⟩

def originalTransmission : Sent :=
  { path := 0, ssn := 1, dsn := 1, data := [42], fin := false, sentAt := 0 }

def bytePath (retry : Bool) : Path := if retry then oldPath else { oldPath with sndNxt := 1 }

structure DispatchReady (s : State) (retry : Bool) : Prop where
  path : getPath s 0 = some (bytePath retry)
  phase : s.phase = .established
  infinite : s.sentInfinite = false
  recovery : s.recoverFrom = none
  base : s.sendBase = 1
  next : s.sndNxt = if retry then 2 else 1
  data : s.sendQueue = [42]
  window : s.peerEdge = 101
  fin : s.fin = none
  sent : s.sent = if retry then [originalTransmission] else []
  mappings : s.sentMappings = if retry then [byteDeclaration] else []

theorem byte_dispatch_allowed (s : State) (retry : Bool) (ready : DispatchReady s retry) :
    DispatchAllowed s sendByte := by
  rcases ready with ⟨hp, hphase, hi, hr, hb, hn, hd, hw, hf, hs, hm⟩
  cases retry <;>
    simp [DispatchAllowed, sendByte, bytePath, oldPath, receivePath, hp,
      hphase, hi, hr, hb, hn, hd, hw, hf, hs, hm, sendingDeclaration,
      dispatchData, Declared.dataLength, Compatible, Declared.covers,
      byteDeclaration, originalTransmission]

theorem first_dispatch_ready : DispatchReady (stateAfter 4) false := by
  constructor <;> decide +kernel

theorem retry_dispatch_ready : DispatchReady (stateAfter 6) true := by
  constructor <;> decide +kernel

structure FinDispatchReady (s : State) : Prop where
  path : getPath s 0 = some receivePath
  phase : s.phase = .closing
  infinite : s.sentInfinite = false
  recovery : s.recoverFrom = none
  base : s.sendBase = 2
  next : s.sndNxt = 2
  data : s.sendQueue = []
  window : s.peerEdge = 102
  fin : s.fin = some 2

theorem fin_dispatch_allowed (s : State) (ready : FinDispatchReady s) :
    DispatchAllowed s sendFin := by
  rcases ready with ⟨hp, hphase, hi, hr, hb, hn, hd, hw, hf⟩
  simp [DispatchAllowed, sendFin, receivePath, hp, hphase, hi, hr, hb,
    hn, hd, hw, hf, sendingDeclaration, dispatchData, Declared.dataLength,
    Compatible, Declared.covers]

theorem fin_dispatch_ready : FinDispatchReady closeState := by
  constructor <;> decide +kernel

theorem prefix_admitted (i : Nat) (bound : i < 15) :
    let command := inputs[i]?.getD (0, .drain)
    Admitted random (stateAfter i) command.1 command.2 := by
  by_cases hfirst : i = 4
  · subst i
    exact ⟨by decide +kernel, by decide +kernel,
      byte_dispatch_allowed (stateAfter 4) false first_dispatch_ready⟩
  by_cases hretry : i = 6
  · subst i
    exact ⟨by decide +kernel, by decide +kernel,
      byte_dispatch_allowed (stateAfter 6) true retry_dispatch_ready⟩
  by_cases hfin : i = 10
  · subst i
    simp only [close_step]
    exact ⟨by decide +kernel, by decide +kernel,
      fin_dispatch_allowed closeState fin_dispatch_ready⟩
  exact regular_inputs_admitted i bound ⟨hfirst, hretry, hfin⟩

theorem closed_quiet : MptcpEngine.Execution.Quiet closedState := by
  constructor
  · exact graceful_close.2.2.2.2.1
  all_goals decide +kernel

theorem closed_tick_stable (time : Nat) :
    finish (tick random { closedState with now := time }) =
      { closedState with now := time } :=
  MptcpEngine.Execution.quiet_tick random closedState closed_quiet time

/-- A finite exchange followed by closed-state clock ticks discharges every
eventual duty. Earlier dispatches and retransmissions are checked separately
in the finite exchange; closure is the RFC-permitted terminal outcome. -/
theorem progress_of_closed_tail (events : Nat → Event) (bound : Nat)
    (closed : ∀ i, bound ≤ i → (events i).state.phase = .closed)
    (ticks : ∀ i, bound ≤ i → (events i).input = .tick)
    (clock : ∀ i, bound ≤ i → i ≤ (events i).time) : Progress random events := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro time
    exact ⟨bound + time, le_trans (by omega) (clock _ (by omega))⟩
  · intro i _
    exact ⟨bound + i + 1, by omega, Or.inr (closed _ (by omega))⟩
  · intro i t _ _
    exact ⟨bound + i + 1, by omega, Or.inl (closed _ (by omega))⟩
  · intro i _
    exact ⟨bound + i + 1, by omega, ticks _ (by omega), True.intro⟩
  · intro i endpoint id _
    exact ⟨bound + i, by omega, Or.inr (Or.inr (Or.inr (Or.inl (closed _ (by omega)))))⟩
  · intro i path cut _ _
    exact ⟨bound + i + 1, by omega, Or.inr (closed _ (by omega))⟩

#print axioms byte_step
#print axioms byte_mapping_result
#print axioms complete_byte
#print axioms read_byte
#print axioms read_step
#print axioms application_received
#print axioms close_step
#print axioms sent_fin_step
#print axioms fin_declaration
#print axioms fin_receive_fields
#print axioms fin_mapping_valid
#print axioms fin_mapping_result
#print axioms fin_receive_ready
#print axioms complete_fin
#print axioms sent_fin_now
#print axioms sent_fin_path
#print axioms fin_step
#print axioms path_closed_step
#print axioms eof_step
#print axioms closed_step
#print axioms graceful_close
#print axioms regular_inputs_admitted
#print axioms closed_tick_stable
#print axioms byte_dispatch_allowed
#print axioms first_dispatch_ready
#print axioms retry_dispatch_ready
#print axioms fin_dispatch_allowed
#print axioms fin_dispatch_ready
#print axioms prefix_admitted
#print axioms closed_quiet
#print axioms progress_of_closed_tail

end MptcpEngine.Interface.Satisfiable.Execution
