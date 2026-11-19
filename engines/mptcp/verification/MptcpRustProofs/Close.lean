import MptcpEngineSpec.ExecutionConforms

namespace MptcpRustProofs.Close

open MptcpEngine MptcpSpec
open MptcpEngine.Interface.Satisfiable.Execution

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

noncomputable def emptyClosed : State :=
  finish (act random (stateAfter 2) .close)

private def firstPath : Path :=
  { id := 0, tuple, phase := .established, window := 100, opened := true }

private theorem empty_closed_fields :
    emptyClosed.phase = .closing ∧ emptyClosed.fin = some 1 ∧
    emptyClosed.sendBase = 1 ∧ emptyClosed.sendQueue = [] ∧ emptyClosed.sndNxt = 1 ∧
    emptyClosed.dataAckSeen = false ∧ emptyClosed.initiator = true ∧
    emptyClosed.initialPath = some 0 ∧
    (∃ p, emptyClosed.paths = [p] ∧ p.id = 0 ∧ p.phase = .established ∧
      p.functioning = true ∧ 0 < p.window) ∧ 1 < emptyClosed.peerEdge ∧
    emptyClosed.dataFinDue = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, by decide +kernel, by decide +kernel⟩
  let p := (emptyClosed.paths.head?).getD firstPath
  exact ⟨p, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem empty_dispatch_blocked (d : Dispatch) : ¬ DispatchAllowed emptyClosed d := by
  obtain ⟨phase, _, sendBase, queue, _, dataAck, initiator, first, ⟨p, path, id, _, _, _⟩, _, _⟩ :=
    empty_closed_fields
  rintro ⟨q, lookup, _, _, _, _, _, _, _, _, lower, _, upper, _, _, _, _,
    _, initialSsn, mapping, _, _, _, _, dss⟩
  have samePath : q = p := by
    unfold getPath at lookup
    rw [path] at lookup
    exact List.mem_singleton.mp (List.mem_of_find?_eq_some lookup)
  have dsnCount : d.dsn = 1 ∧ d.count = 0 := by
    rw [sendBase, queue, List.length_nil] at upper
    rw [sendBase] at lower
    omega
  obtain ⟨dsn, count⟩ := dsnCount
  have fin : d.dataFin = true := by
    rcases ‹0 < d.count ∨ d.dataFin = true› with positive | fin
    · omega
    · exact fin
  have one := initialSsn (by rw [first, samePath, id]) initiator dataAck dsn
  have included := (dss (by rw [phase]; decide) (by rw [phase]; decide)).2.1 (mapping fin)
  have zero := (included.2.2.2.2.2.1 count).2.1
  omega

/-- A valid active open, SYN/ACK and application close leave one functioning
path with positive windows. No dispatch is enabled for the pending DATA_FIN. -/
theorem active_empty_close_blocks_dispatch :
    ValidConfig config ∧
    Run random (Initial config []) [events 0, events 1, ⟨0, .close, emptyClosed⟩] ∧
    emptyClosed.phase = .closing ∧ emptyClosed.fin = some 1 ∧
    emptyClosed.sendQueue = [] ∧ emptyClosed.dataFinDue = none ∧
    (∀ d, ¬ DispatchAllowed emptyClosed d) := by
  have close : Step random (stateAfter 2) 0 .close emptyClosed :=
    same_time_step _ _ _ (by decide +kernel) (.intro rfl (.inl (by decide +kernel)))
  obtain ⟨phase, fin, _, queue, _, _, _, _, _, _, due⟩ := empty_closed_fields
  exact ⟨by unfold ValidConfig; decide +kernel, ⟨steps 0, steps 1, close, trivial⟩,
    phase, fin, queue, due, empty_dispatch_blocked⟩

-- The transition body already has the required encoding. Its admission
-- rule rejects the candidate because the same mapping SSN must be 1 and 0.
def standaloneFin : Dispatch :=
  { path := 0, dsn := 1, ssn := 0, count := 0, dataFin := true, mappingLength := 1 }

theorem standalone_data_fin_body :
    (dispatch emptyClosed standaloneFin).dataFinDue.isSome = true ∧
    ∃ packet, (dispatch emptyClosed standaloneFin).output.getLast? = some (.transmit packet) ∧
      packet.data = [] ∧ packet.seq = 1 ∧
      packet.options.any (fun option => match option with
        | .dss dss => dss.dataFin && dss.mapping.any
            (fun m => m.ssn == 0 && m.dataLevelLength == 1 && m.dsn == .long (wire 7 1))
        | _ => false) = true := by
  let packet := ((dispatch emptyClosed standaloneFin).output.getLast?).elim
    { path := 0, tuple } (fun out => match out with
      | .transmit p => p
      | _ => { path := 0, tuple })
  exact ⟨by decide +kernel, packet, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private def finMappingWithNonzeroSsn : Mapping :=
  { dsn := .long (wire 11 1), ssn := 7, dataLevelLength := 1, checksum := none }

def standaloneFinWithNonzeroSsn : Segment :=
  { path := 0, tuple, window := 100,
    options := [.dss { dataFin := true, mapping := some finMappingWithNonzeroSsn }] }

noncomputable def afterInvalidFin : State :=
  finish (act random (stateAfter 3) (.packet standaloneFinWithNonzeroSsn true))

private noncomputable def invalidFinPrepared : State :=
  { bufferSubflow (stateAfter 3) (bytePath false) standaloneFinWithNonzeroSsn with dssSeen := true }

private def normalizedFin : MptcpEngine.Declared :=
  { path := 0, dsn := 1, ssn := 0, dataLevelLength := 1, dataFin := true,
    checksum := none, wide := true }

private theorem invalid_fin_normalized :
    declaration invalidFinPrepared standaloneFinWithNonzeroSsn finMappingWithNonzeroSsn true =
      normalizedFin := by decide +kernel

private theorem invalid_fin_mapping_valid :
    mappingValid invalidFinPrepared standaloneFinWithNonzeroSsn normalizedFin := by
  have facts : invalidFinPrepared.delivered = 1 ∧ invalidFinPrepared.mappings = [] ∧
      invalidFinPrepared.peerFin = none ∧ invalidFinPrepared.rcvNxt = 1 ∧
      getPath invalidFinPrepared 0 = some (bytePath false) := by decide +kernel
  obtain ⟨delivered, maps, fin, next, path⟩ := facts
  simp [mappingValid, delivered, maps, fin, next, normalizedFin, standaloneFinWithNonzeroSsn,
    mappingFits, MptcpEngine.Declared.dataLength, path, bytePath, oldPath,
    MptcpEngine.Interface.Satisfiable.Execution.receivePath]

private theorem after_invalid_fin_eq :
    afterInvalidFin = finish (completeReceive
      (commitMapping (recordMapping invalidFinPrepared normalizedFin) normalizedFin)
      (bytePath false) standaloneFinWithNonzeroSsn 1) := by
  change finish (completeReceive (receiveMapping invalidFinPrepared standaloneFinWithNonzeroSsn
    finMappingWithNonzeroSsn true) (bytePath false) standaloneFinWithNonzeroSsn 1) = _
  classical
  have mapped : receiveMapping invalidFinPrepared standaloneFinWithNonzeroSsn
      finMappingWithNonzeroSsn true =
      commitMapping (recordMapping invalidFinPrepared normalizedFin) normalizedFin := by
    change (if mappingValid invalidFinPrepared standaloneFinWithNonzeroSsn
      (declaration invalidFinPrepared standaloneFinWithNonzeroSsn finMappingWithNonzeroSsn true) then _
      else invalidFinPrepared) = _
    rw [invalid_fin_normalized, ite_eq_left invalid_fin_mapping_valid]
  rw [mapped]

/-- The model accepts an empty DATA_FIN with wire SSN 7 and consumes its
sequence position. RFC 8684 section 3.3.3 requires a wire SSN of zero. -/
theorem nonzero_standalone_fin_ssn_accepted :
    Run random (Initial config [])
      [events 0, events 1, events 2, ⟨0, .packet standaloneFinWithNonzeroSsn true, afterInvalidFin⟩] ∧
    (stateAfter 3).peerFin = none ∧ (stateAfter 3).rcvNxt = 1 ∧
    afterInvalidFin.peerFin = some 1 ∧ afterInvalidFin.rcvNxt = 2 := by
  have accepted := same_time_step (stateAfter 3) 0 (.packet standaloneFinWithNonzeroSsn true)
    handshake_now handshake_phase
  refine ⟨⟨steps 0, steps 1, steps 2, accepted, trivial⟩, by decide +kernel, by decide +kernel, ?_⟩
  rw [after_invalid_fin_eq]
  decide +kernel

private def infiniteFinMapping : Mapping :=
  { dsn := .long (wire 11 1), ssn := 1, dataLevelLength := 0, checksum := none }

def infiniteFinPacket : Segment :=
  { path := 0, tuple, window := 100,
    options := [.dss { dataFin := true, mapping := some infiniteFinMapping }] }

noncomputable def afterInfiniteFin : State :=
  finish (act random (stateAfter 3) (.packet infiniteFinPacket true))

private theorem invalid_infinite_transition (s : State) (p : Path)
    (established : s.phase = .established) (path : getPath s 0 = some p)
    (pathPhase : p.phase = .established) (accepted : tcpAcceptable s p infiniteFinPacket = true) :
    act random s (.packet infiniteFinPacket true) =
      completeReceive (receiveInfinite
        { bufferSubflow s p infiniteFinPacket with dssSeen := true }
        infiniteFinPacket infiniteFinMapping) p infiniteFinPacket s.rcvNxt := by
  have bufferPhase : (bufferSubflow s p infiniteFinPacket).phase = s.phase := rfl
  simp only [infiniteFinPacket] at bufferPhase accepted
  have noCapable : receiveCapable (bufferSubflow s p infiniteFinPacket) p infiniteFinPacket =
      bufferSubflow s p infiniteFinPacket := by
    simp [receiveCapable, bufferPhase, established, capable?, infiniteFinPacket]
  simp only [infiniteFinPacket] at noCapable
  have lengthZero : infiniteFinMapping.dataLevelLength = 0 := rfl
  simp [act, receive, MptcpEngine.receivePath, established, pathPhase, path, accepted,
    fastCloseKey?, joinOption?, bufferPhase, noCapable, receiveOption, receiveMapping,
    lengthZero, infiniteFinPacket]

private theorem after_infinite_fin_eq :
    afterInfiniteFin = finish (completeReceive
      (receiveInfinite invalidFinPrepared infiniteFinPacket infiniteFinMapping)
      (bytePath false) infiniteFinPacket 1) := by
  unfold afterInfiniteFin
  rw [invalid_infinite_transition (stateAfter 3) (bytePath false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show (stateAfter 3).rcvNxt = 1 from by decide +kernel]
  rfl

/-- A zero-length mapping with the FIN flag set triggers permanent fallback.
The FIN flag requires one data-level sequence octet (RFC 8684 §§3.3.1 and 3.3.3). -/
theorem zero_length_fin_enters_fallback :
    Run random (Initial config [])
      [events 0, events 1, events 2, ⟨0, .packet infiniteFinPacket true, afterInfiniteFin⟩] ∧
    (stateAfter 3).receivedInfinite = false ∧ afterInfiniteFin.receivedInfinite = true ∧
    afterInfiniteFin.phase = .infinite := by
  have accepted := same_time_step (stateAfter 3) 0 (.packet infiniteFinPacket true)
    handshake_now handshake_phase
  refine ⟨⟨steps 0, steps 1, steps 2, accepted, trivial⟩, by decide +kernel, ?_⟩
  rw [after_infinite_fin_eq]
  decide +kernel

/-- On a nonzero pseudo-header that sums to all ones, the engine and
protocol checksum definitions emit different wire words. -/
theorem standalone_fin_zero_checksum_words :
    MptcpEngine.checksum 65534 0 1 [] = 65535 ∧
    MptcpSpec.dssChecksum 65534 0 1 [] = 0 := by
  decide +kernel

#print axioms active_empty_close_blocks_dispatch
#print axioms standalone_data_fin_body
#print axioms nonzero_standalone_fin_ssn_accepted
#print axioms zero_length_fin_enters_fallback
#print axioms standalone_fin_zero_checksum_words

end MptcpRustProofs.Close
