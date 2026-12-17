import StackProofs.Top.Glue.PollUdpColdWildcardOccurrencePrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinarySent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryRetry

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines Machines.Calls StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- An ordinary turn changes no wildcard observations, but may settle an old
selection and shift the queued wildcard occurrences behind the native head. -/
def ColdWildcardOccurrenceOrdinaryTurn (past : List ColdWildcardOccurrenceAction)
    (out : ColdWildcardResolvingHistory) : Prop :=
  ∃ (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
    moves.filterMap ColdWildcardOccurrenceAction.erase = [] ∧
    moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] ∧
    ColdWildcardOccurrenceRun (past ++ moves) next ∧
    ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
    out.base.events.wildcards = (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase

private def ordinaryTracked (history : ColdWildcardResolvingHistory) (removed : Option Usize) :
    List ColdWildcardTracked :=
  match removed with
  | none => history.base.tracked.map (·.settled)
  | some slot => history.base.tracked.map fun t => t.settled.behindHead slot

private theorem record_ordinary_turn
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {set : Sockets} {cfg : Cfg}
    {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {ext : ColdWildcardEgressEvents} {removed : Option Usize}
    (initial : history.At udp cfg facts n set)
    (noError : set.udp.udp.send_error = none) (noWild : ext.wildcards = [])
    (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ColdWildcardOccurrenceOrdinaryTurn past
      (history.next ext (ordinaryTracked history removed) none history.lookups []) := by
  obtain ⟨_, _, _, _, state⟩ := initial
  have clear : history.base.refusal = none := by
    cases ro : history.base.refusal with
    | none => rfl
    | some owed =>
        have err := state.body.report
        rw [ro] at err
        have reason := err.1
        rw [noError] at reason
        cases reason
  rw [clear] at aligned
  obtain ⟨settlements, stable, quiet, noTerminal, settled, curr⟩ := replay.settle_at_native_heads aligned
    (fun t ht source phase => by
      have old := state.body.queuedPhase t ht
      unfold ColdWildcardTracked.QueuedPhase at old
      rw [phase] at old
      exact old.1)
  cases removed with
  | none =>
      exact ⟨settlements, stable, quiet, noTerminal, settled, curr, by
        simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
          eventEq, noWild, List.filterMap_append, quiet, List.append_nil]⟩
  | some slot =>
      let gone : Usize → Nat := fun x => if x = slot then 1 else 0
      obtain ⟨shifts, silent, noMore, reached⟩ := settled.reindex_nonterminal gone
      refine ⟨settlements ++ shifts, stable.map (·.reindex gone), by simp [quiet, silent], by simp [noTerminal, noMore], ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using reached
      · change ColdWildcardLedgerAlignment (stable.map (·.reindex gone))
          (history.base.tracked.map fun t => t.settled.behindHead slot) none
        simpa only [gone, List.map_map, Function.comp_def] using curr.behind_head slot
      · simp only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
          eventEq, noWild, List.filterMap_append, quiet, silent, List.append_nil]

/-- The exact ordinary native sent result and the occurrence ledger at the
same returned socket set, with the wildcard lookups kept. -/
theorem coldWildcardOccurrence_resolving_ordinary_sent
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool} {now : time.Instant}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (sendFacts : facts.sendFacts = sendFactsOf cfg)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set'))
    (initial : history.At udp cfg facts n set)
    (ordinary : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = false)
    (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ unit prepared wire w,
      OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp prepared s.stack.last_now
        history.base.tracked prepared.chosen unit ∧
      ColdWildcardResolvingOrdinaryMedia driver udp s s' now dev dev' set set' isIp unit prepared wire ∧
      ColdWildcardResolvingOrdinarySent udp.fictionet_layer_udpmemoryMemoryInst cfg facts n set.udp.udp prepared
        set'.udp.udp history.base.events.ordinary history.base.events.pulls history.base.tracked
        history.lookups unit wire w ∧
      (let out := history.next ⟨[w.event cfg], [.down (.unit unit.requested wire.val)], []⟩
          (history.base.tracked.map fun t => t.settled.behindHead prepared.chosen) none history.lookups []
       out.At udp cfg facts n set' ∧ ColdWildcardOccurrenceOrdinaryTurn past out) := by
  obtain ⟨unit, ready, wire, w, head, _, media, emitted, _, reached⟩ :=
    coldWildcardResolving_udp_step_ordinary_sent_of_run storage sendFacts step initial ordinary
  exact ⟨unit, ready, wire, w, head, media, emitted, reached,
    record_ordinary_turn (removed := some ready.chosen) initial head.noError.1 rfl replay aligned eventEq⟩

/-- The ordinary native Retry can defer, wait, or owe a refusal after
removing its own head. Its exact native branch explains the queue shift. No
branch accepts or resolves a wildcard occurrence. -/
theorem coldWildcardOccurrence_resolving_ordinary_retry
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool} {now : time.Instant}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (sendFacts : facts.sendFacts = sendFactsOf cfg)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (initial : history.At udp cfg facts n set)
    (ordinary : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = false)
    (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ColdWildcardResolvingOrdinaryRetry udp cfg facts n isIp s.stack.last_now history set set' ∧
    UdpRetryOps driver tcp udp isIp s s' now dev dev' set set' ∧
    ∃ (out : ColdWildcardResolvingHistory) (ext : ColdWildcardEgressEvents),
      out.lookups = history.lookups ∧ out.base.events = history.base.events.append ext ∧
      out.At udp cfg facts n set' ∧ ColdWildcardOccurrenceOrdinaryTurn past out := by
  obtain ⟨result, operations⟩ := coldWildcardResolving_udp_step_ordinary_retry_of_run
    storage sendFacts step initial ordinary
  refine ⟨result, operations, ?_⟩
  cases result with
  | @refused slot ready header why q tagged earlier later packet src addrs sent head _ _ _ _ _ _ _ _ at_ _ =>
      let ext : ColdWildcardEgressEvents :=
        ⟨udpRefusedEvents cfg q packet src sent why, [.down (.request header.requested), .unsent why], []⟩
      let out := history.next ext (ordinaryTracked history (some slot)) none history.lookups []
      exact ⟨out, ext, rfl, rfl, at_, record_ordinary_turn (ext := ext) (removed := some slot)
        initial head.noError.1 rfl replay aligned eventEq⟩
  | @waits slot ready marked plain header hop q tagged earlier later packet src addrs sent
      _ _ head _ _ _ _ _ _ _ _ _ _ _ at_ =>
      let ext : ColdWildcardEgressEvents := ⟨[udpWaitingEvent hop], [.waiting hop.val, .deferred (callTime s.stack.last_now)], []⟩
      let out := history.next ext (ordinaryTracked history none) none history.lookups []
      exact ⟨out, ext, rfl, rfl, at_, record_ordinary_turn (ext := ext) (removed := none)
        initial head.noError.1 rfl replay aligned eventEq⟩
  | deferred head _ _ at_ =>
      let ext : ColdWildcardEgressEvents := ⟨[], [.deferred (callTime s.stack.last_now)], []⟩
      let out := history.next ext (ordinaryTracked history none) none history.lookups []
      exact ⟨out, ext, rfl, rfl, at_, record_ordinary_turn (ext := ext) (removed := none)
        initial head.noError.1 rfl replay aligned eventEq⟩

#print axioms coldWildcardOccurrence_resolving_ordinary_sent
#print axioms coldWildcardOccurrence_resolving_ordinary_retry

end StackGlue.Poll
