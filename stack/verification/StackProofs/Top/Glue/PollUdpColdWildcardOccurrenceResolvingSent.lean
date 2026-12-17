import StackProofs.Top.Glue.PollUdpColdWildcardOccurrencePrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingSent

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

private theorem record_prepared_emit {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry} {id : Nat} {occ : ColdWildcardOccurrence}
    {settledPhase : ColdWildcardPhase} {s4 : U32} {s6 : U128} {wire : Slice U8}
    (past : ColdWildcardOccurrenceRun history ledger)
    (read : ledger[id]? = some ⟨occ, .queued 0 settledPhase⟩)
    (validPhase : settledPhase = .unchecked ∨ settledPhase.queuedCheck = some .Held)
    (legal : coldWildcardFallbackOk occ.family s4 s6 = true)
    (payload : wire.val.drop 8 = occ.payload) :
    let source := coldWildcardResolvedAddr occ.family s4 s6
    ColdWildcardOccurrenceRun
      (history ++ [.move id (some (.prepareSelectSource occ source)) false] ++
        [.move id (some (.emitReachedSource occ source wire.val)) true])
      (ledger.set id ⟨occ, .sent source wire.val⟩) := by
  intro source
  let phase := settledPhase.afterPrepare source
  let prep := ledger.set id ⟨occ, .queued 0 phase⟩
  have started : ColdWildcardOccurrenceMove occ (.queued 0 settledPhase)
      (some (.prepareSelectSource occ source)) (.queued 0 phase) := by
    rcases validPhase with rfl | held
    · exact .selectUnchecked source
    · have eq : phase = .prepared source := by
        cases settledPhase <;> simp_all [phase, ColdWildcardPhase.afterPrepare, ColdWildcardPhase.queuedCheck]
      rw [eq]
      exact .selectHeld settledPhase source held
  have prepared := ColdWildcardOccurrenceRun.step past (.move read started)
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have atHead : prep[id]? = some ⟨occ, .queued 0 phase⟩ := List.getElem?_set_self bound
  have emitted := ColdWildcardOccurrenceRun.step prepared
    (.move atHead (.emit phase s4 s6 wire.val legal payload))
  simpa only [prep, source, ColdWildcardDisposition.terminal, List.set_set] using emitted

/-- The actual resolving `.Sent` step consumes one accepted wildcard at
its native chosen head. The exact native result keeps all other lookups and
aligns every survivor with its occurrence in the ledger. -/
theorem coldWildcardOccurrence_resolving_sent
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool} {now : time.Instant}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set'))
    (initial : history.At udp cfg facts n set)
    (wild : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = true)
    (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ before after occ phase header ready body wire,
      ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready s.stack.last_now
        history.base before after occ phase header ∧
      ColdWildcardResolvingSentMedia driver udp s s' now dev dev' set set' isIp header ready body wire ∧
      ColdWildcardResolvingEmitted udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp occ wire ∧
      Udp.own udp.fictionet_layer_udpmemoryMemoryInst ready (coldWildcardSource occ set.udp.udp) = ok true ∧
      ∃ (id : Nat) (settlements shifts : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
        (settlements.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
        (shifts.filterMap ColdWildcardOccurrenceAction.erase = []) ∧
        (let source := coldWildcardSource occ set.udp.udp
         let ext := ⟨[], [], [.prepareSelectSource occ source, .emitReachedSource occ source wire.val]⟩
         let tracked := (before ++ after).map fun t => t.settled.behindHead occ.slot
         let out := history.next ext tracked none (history.lookups.set occ.slot .none) []
         let trace := past ++ settlements ++ [.move id (some (.prepareSelectSource occ source)) false] ++
           [.move id (some (.emitReachedSource occ source wire.val)) true] ++ shifts
         ColdWildcardOccurrenceRun trace next ∧ ColdWildcardLedgerAlignment next tracked none ∧
         out.base.events.wildcards = trace.filterMap ColdWildcardOccurrenceAction.erase ∧
         out.At udp cfg facts n set') := by
  obtain ⟨before, after, occ, phase, header, ready, body, wire, head, nativeEmit, media, emitted, reached⟩ :=
    coldWildcardResolving_udp_step_sent_of_run storage step initial wild
  obtain ⟨_, _, q, tagged, installed⟩ := initial
  obtain ⟨picked, prepared⟩ := head.prepared
  have selection := prepared.select.frame
  unfold UdpPullFrame at selection
  have legalEmpty : set.udp.udp.send_error = none := prepared.noError
  let rows := udpRowsOkOfLawful storage.rows
  obtain ⟨p, stripped, ordinaryState⟩ := installed.ready rows
  obtain ⟨pReady, there, afterStrip⟩ := udp_prepare_cleared rows installed.body.count stripped head.prepare
  have free : p.send_error = none := by rw [stripped.frame]; exact legalEmpty
  have noOwed := head.noRefusal
  have split := head.tracked
  have start : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n p
      history.base.events.ordinary history.base.events.pulls (before ++ ⟨occ, 0, phase⟩ :: after) none
      (past.filterMap ColdWildcardOccurrenceAction.erase) := by
    rw [← eventEq, ← split, ← noOwed]
    exact ⟨q, tagged, ordinaryState.run, ordinaryState.kept, ordinaryState.notUnfit,
      ordinaryState.body, ordinaryState.slotSound free⟩
  have atChosen : pReady.chosen = occ.slot := by rw [afterStrip.frame]; exact head.selected
  have phaseFound := installed.body.queuedPhase ⟨occ, 0, phase⟩ (by rw [split]; simp)
  have originalLegal : coldWildcardFallbackOk occ.family set.udp.udp.source4 set.udp.udp.source6 = true := by
    cases phase with
    | unchecked =>
        obtain ⟨_, _, fallback, _, _, _, _⟩ := coldWildcardMany_prepare_unchecked_of_run storage start there atChosen
        rw [stripped.frame] at fallback
        exact fallback
    | pendingUnsentRefusal _ => exact phaseFound.elim
    | syncedHeld =>
        rw [installed.body.config.source4, installed.body.config.source6]
        exact phaseFound
    | prepared source =>
        rw [installed.body.config.source4, installed.body.config.source6]
        exact phaseFound.2.2.2.1
  have s4 : ready.source4 = set.udp.udp.source4 := by rw [prepared.state, selection]
  have s6 : ready.source6 = set.udp.udp.source6 := by rw [prepared.state, selection]
  have addrs : ready.addresses = set.udp.udp.addresses := by rw [prepared.state, selection]
  have owned : Udp.own udp.fictionet_layer_udpmemoryMemoryInst ready (coldWildcardSource occ set.udp.udp) = ok true := by
    have own := coldWildcardOccurrence_source_owned installed.body.config occ originalLegal
    have addresses := installed.body.config.addresses
    rw [← addrs] at addresses
    rwa [UdpEffect.own_eq _ _ addresses, s4, s6, ← UdpEffect.own_eq _ _ installed.body.config.addresses]
  refine ⟨before, after, occ, phase, header, ready, body, wire, head, media, emitted, owned, ?_⟩
  rw [split, noOwed] at aligned
  obtain ⟨settlements, settled, quiet, _, mid, alignedMid⟩ := replay.settle_aligned aligned start
  let settledPhase := (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled.phase
  have alignedSelected : ColdWildcardLedgerAlignment settled
      (before.map (·.settled) ++ ⟨occ, 0, settledPhase⟩ :: after.map (·.settled)) none := by
    simpa only [List.map_append, List.map_cons, ColdWildcardTracked.settled, settledPhase] using alignedMid
  have legalPhase : settledPhase = .unchecked ∨ settledPhase.queuedCheck = some .Held := by
    cases phase with
    | pendingUnsentRefusal _ => exact phaseFound.elim
    | _ => simp [settledPhase, ColdWildcardTracked.settled, ColdWildcardPhase.queuedCheck]
  obtain ⟨id, atId, removed⟩ := alignedSelected.remove_selected
    (next := .sent (coldWildcardSource occ set.udp.udp) wire.val) (newOwed := none) rfl rfl
  have done := record_prepared_emit mid atId legalPhase originalLegal emitted.payload
  let gone : Usize → Nat := fun slot => if slot = occ.slot then 1 else 0
  obtain ⟨shifts, silent, full⟩ := done.reindex gone
  refine ⟨id, settlements, shifts, _, quiet, silent, full, ?_, ?_, reached⟩
  · simpa only [← List.map_append, List.map_map, Function.comp_def] using removed.behind_head occ.slot
  · simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
      List.filterMap_append, quiet, silent, List.filterMap_cons, List.nil_append, List.append_nil,
      ColdWildcardOccurrenceAction.erase, List.cons_append, List.append_assoc, eventEq]

#print axioms coldWildcardOccurrence_resolving_sent

end StackGlue.Poll
