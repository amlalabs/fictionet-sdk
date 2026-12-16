import StackProofs.Top.Glue.PollUdpColdWildcardOccurrencePrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingStep

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls StackEffect.StorageSliceVec
open fictionet_interface_datagrams (SendRefusal)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

private def settlePhase (phase : ColdWildcardPhase) : ColdWildcardPhase :=
  match phase with
  | .prepared _ => .syncedHeld
  | p => p

private theorem record_selection {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    (source : addresses.Address) (valid : ∃ check, phase.queuedCheck = some check) :
    ColdWildcardOccurrenceMove occ (.queued 0 (settlePhase phase)) (some (.prepareSelectSource occ source))
      (.queued 0 (phase.afterPrepare source)) := by
  cases phase with
  | unchecked => exact .selectUnchecked source
  | syncedHeld | prepared _ => exact .selectHeld .syncedHeld source rfl
  | pendingUnsentRefusal why => obtain ⟨check, impossible⟩ := valid; cases impossible

private theorem restore_settled_selection {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {id : Nat} (source : addresses.Address) (valid : ∃ check, phase.queuedCheck = some check)
    (past : ColdWildcardOccurrenceRun history ledger)
    (identity : ledger[id]? = some ⟨occ, .queued 0 (settlePhase phase)⟩) :
    ∃ moves, moves.filterMap ColdWildcardOccurrenceAction.erase = [.prepareSelectSource occ source] ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧ ColdWildcardOccurrenceRun (history ++ moves) ledger := by
  let prep := ColdWildcardOccurrenceAction.move id (some (.prepareSelectSource occ source)) false
  have next := ColdWildcardOccurrenceRun.step past (.move identity (record_selection source valid))
  have bound := (List.getElem?_eq_some_iff.mp identity).1
  have same : ledger.set id ⟨occ, .queued 0 (settlePhase phase)⟩ = ledger := by
    have eq := (List.getElem?_eq_some_iff.mp identity).2
    exact eq ▸ List.set_getElem_self bound
  cases phase with
  | unchecked =>
      have restored : ledger.set id ⟨occ, .queued 0 .unchecked⟩ = ledger := same
      exact ⟨[prep], rfl, rfl, by simpa only [restored, prep, settlePhase, ColdWildcardPhase.afterPrepare,
        ColdWildcardDisposition.terminal] using next⟩
  | pendingUnsentRefusal why => obtain ⟨check, impossible⟩ := valid; cases impossible
  | syncedHeld | prepared _ =>
      have selected : (ledger.set id ⟨occ, .queued 0 (.prepared source)⟩)[id]? =
        some ⟨occ, .queued 0 (.prepared source)⟩ := List.getElem?_set_self bound
      have settled := ColdWildcardOccurrenceRun.step next (.move selected (.settle source))
      have restored : ledger.set id ⟨occ, .queued 0 .syncedHeld⟩ = ledger := same
      exact ⟨[prep, .move id none false], rfl, rfl, by
        simpa only [prep, List.append_assoc, List.singleton_append, List.set_set, restored, settlePhase,
          ColdWildcardDisposition.terminal] using settled⟩

private theorem selection_owes {history : List ColdWildcardOccurrenceAction}
    {ledger : List ColdWildcardLedgerEntry} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {id : Nat} (source : addresses.Address) (valid : ∃ check, phase.queuedCheck = some check)
    (reason : SendRefusal) (past : ColdWildcardOccurrenceRun history ledger)
    (identity : ledger[id]? = some ⟨occ, .queued 0 (settlePhase phase)⟩) :
    ColdWildcardOccurrenceRun
      (history ++ [.move id (some (.prepareSelectSource occ source)) false,
        .move id (some (.unsentRefusal occ reason)) false]) (ledger.set id ⟨occ, .owes reason⟩) := by
  have next := ColdWildcardOccurrenceRun.step past (.move identity (record_selection source valid))
  have bound := (List.getElem?_eq_some_iff.mp identity).1
  have selected : (ledger.set id ⟨occ, .queued 0 (phase.afterPrepare source)⟩)[id]? =
      some ⟨occ, .queued 0 (phase.afterPrepare source)⟩ := List.getElem?_set_self bound
  have moved := ColdWildcardOccurrenceRun.step next (.move selected (.owed 0 (phase.afterPrepare source) reason))
  simpa only [List.append_assoc, List.singleton_append, List.set_set, ColdWildcardDisposition.terminal] using moved

/-- A native resolving egress step that sent nothing extends the wildcard
ledger through the actual branch. A selected ordinary head is handled by
its separate ordinary transition. -/
theorem ColdWildcardResolvingNoSend.follow_occurrences
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {isIp : Bool} {tick : U64} {history : ColdWildcardResolvingHistory} {set set' : Sockets} {went : iface.Went}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (native : ColdWildcardResolvingNoSend udp cfg facts n isIp tick history set set' went)
    (initial : history.At udp cfg facts n set)
    (wild : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp tick =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = true)
    (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (out : ColdWildcardResolvingHistory) (moves : List ColdWildcardOccurrenceAction)
        (next : List ColdWildcardLedgerEntry),
      out.At udp cfg facts n set' ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧
      ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
      out.base.events.wildcards = (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase := by
  obtain ⟨_, _, _, _, state⟩ := initial
  have heads : ∀ t ∈ history.base.tracked, ∀ source, t.phase = .prepared source → t.pos = 0 := by
    intro t member source phase
    have old := state.body.queuedPhase t member
    unfold ColdWildcardTracked.QueuedPhase at old
    rw [phase] at old
    exact old.1
  obtain ⟨settlements, stable, quiet, noTerminal, preparedRun, stableAligned⟩ :=
    replay.settle_at_native_heads aligned heads
  have chosenHead {before after occ phase header ready}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready tick
        history.base before after occ phase header) :
      (∃ check, phase.queuedCheck = some check) ∧
      ColdWildcardLedgerAlignment stable
        (before.map (·.settled) ++ ⟨occ, 0, settlePhase phase⟩ :: after.map (·.settled)) none := by
    have phaseOk := state.body.queuedPhase ⟨occ, 0, phase⟩ (by rw [head.tracked]; simp)
    refine ⟨?_, ?_⟩
    · cases phase with
      | pendingUnsentRefusal _ => exact phaseOk.elim
      | _ => exact ⟨_, rfl⟩
    · have same : (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled = ⟨occ, 0, settlePhase phase⟩ := by
        cases phase <;> rfl
      rw [head.tracked, head.noRefusal, List.map_append, List.map_cons, same] at stableAligned
      exact stableAligned
  have notOrdinary {i header ready}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready tick
        history.base.tracked i header) : False := by
    have seen := wild _ _ head.prepare
    rw [head.chosen, head.ordinary] at seen
    cases seen
  cases native with
  | quiet _ returned =>
      exact ⟨_, settlements, stable, returned, noTerminal, preparedRun, stableAligned, by
        simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append_empty,
          List.filterMap_append, quiet, List.append_nil, eventEq]⟩
  | ordinaryFull head _ | ordinaryDeferred head _ _ _ | ordinaryRefused head _ _ | ordinaryWaits _ _ head _ _ _ _ _ =>
      exact (notOrdinary head).elim
  | @wildcardFull before after occ phase header head returned =>
      obtain ⟨valid, current⟩ := chosenHead head
      let source := coldWildcardSource occ set.udp.udp
      obtain ⟨id, read, next⟩ := current.replace_queued_phase (phase.afterPrepare source)
      let act := ColdWildcardOccurrenceAction.move id (some (.prepareSelectSource occ source)) false
      have recorded := ColdWildcardOccurrenceRun.step preparedRun (.move read (record_selection source valid))
      refine ⟨_, settlements ++ [act], _, returned, by simp [act, noTerminal, ColdWildcardOccurrenceAction.terminalId],
        ?_, next, ?_⟩
      · simpa only [List.append_assoc, act, ColdWildcardDisposition.terminal] using recorded
      · simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
          eventEq, List.filterMap_append, quiet, act, List.filterMap_cons, List.filterMap_nil,
          ColdWildcardOccurrenceAction.erase, List.nil_append, List.append_nil, source]
  | @wildcardDeferred before after occ phase ready header head _ _ returned | @wildcardWaits before after occ phase ready _ _ header _ _ _ head _ _ _ _ returned =>
      obtain ⟨valid, current⟩ := chosenHead head
      let source := coldWildcardSource occ set.udp.udp
      obtain ⟨id, read, _⟩ := current.replace_queued_phase (settlePhase phase)
      obtain ⟨moves, effects, noneClosed, recorded⟩ := restore_settled_selection source valid preparedRun read
      have stillAligned := stableAligned
      rw [head.noRefusal] at stillAligned
      refine ⟨_, settlements ++ moves, stable, returned, by simp [noTerminal, noneClosed], ?_, stillAligned, ?_⟩
      · simpa only [List.append_assoc] using recorded
      · simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
          eventEq, List.filterMap_append, quiet, effects, List.nil_append, source]
  | @wildcardRefused before after occ phase ready header reason head _ _ returned =>
      obtain ⟨valid, current⟩ := chosenHead head
      let source := coldWildcardSource occ set.udp.udp
      obtain ⟨id, read, removed⟩ := current.remove_selected (next := .owes reason) (newOwed := some (occ, reason)) rfl rfl
      have recorded := selection_owes source valid reason preparedRun read
      let gone : Usize → Nat := fun x => if x = occ.slot then 1 else 0
      obtain ⟨shifts, silent, noneClosed, final⟩ := recorded.reindex_nonterminal gone
      let moves : List ColdWildcardOccurrenceAction := [.move id (some (.prepareSelectSource occ source)) false,
        .move id (some (.unsentRefusal occ reason)) false]
      let updated := stable.set id ⟨occ, .owes reason⟩
      refine ⟨_, settlements ++ moves ++ shifts, updated.map (·.reindex gone), returned,
        by simp only [List.filterMap_append, noTerminal, noneClosed, moves, List.filterMap_cons, List.filterMap_nil,
          ColdWildcardOccurrenceAction.terminalId, List.append_nil], ?_, ?_, ?_⟩
      · simpa only [List.append_assoc, moves] using final
      · change ColdWildcardLedgerAlignment (updated.map (·.reindex gone))
          ((before ++ after).map fun t => t.settled.behindHead occ.slot) (some (occ, reason))
        simpa only [updated, gone, ← List.map_append, List.map_map, Function.comp_def] using removed.behind_head occ.slot
      · simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
          eventEq, List.filterMap_append, quiet, silent, moves, source,
          List.filterMap_cons, List.filterMap_nil, ColdWildcardOccurrenceAction.erase, List.nil_append, List.append_nil]

/-- Attach the ledger to the actual public UDP no-send turn and preserve its
native lower path, including denied grants and deferred devices. -/
theorem coldWildcardOccurrence_resolving_no_send
    {R MB : Usize} {D : Type} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {isIp : Bool} {now : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {history : ColdWildcardResolvingHistory} {set set' : Sockets} {went : iface.Went}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp cfg facts n set)
    (wild : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = true)
    (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ColdWildcardResolvingNoSend udp cfg facts n isIp s.stack.last_now history set set' went ∧
    UdpNoSendLower driver tcp udp isIp s s' now dev dev' set set' went ∧
    ∃ (out : ColdWildcardResolvingHistory) (moves : List ColdWildcardOccurrenceAction)
        (next : List ColdWildcardLedgerEntry),
      out.At udp cfg facts n set' ∧ moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧
      ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
      out.base.events.wildcards = (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase := by
  obtain ⟨classified, lower⟩ := coldWildcardResolving_udp_step_no_send_of_run storage noSend step initial
  exact ⟨classified, lower, classified.follow_occurrences initial wild replay aligned eventEq⟩

#print axioms ColdWildcardResolvingNoSend.follow_occurrences
#print axioms coldWildcardOccurrence_resolving_no_send

end StackGlue.Poll
