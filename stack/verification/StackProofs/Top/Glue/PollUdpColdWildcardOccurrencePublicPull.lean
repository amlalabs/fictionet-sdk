import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingPullAll
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Receipt" => ColdWildcardOccurrenceReadReceipt UM U P Rows Addr

/-- The real `SocketSet.pull_transports` call keeps the TCP read order and
identifies each wildcard report in the actual UDP drain. A native quiet skip
has no UDP reads and keeps the existing occurrence ledger. -/
theorem coldWildcardOccurrence_pull_transports
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} (sendFacts : facts.sendFacts = sendFactsOf cfg)
    {before after : Sockets} {tick : U64} {history : ColdWildcardResolvingHistory}
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (native : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after)
    (initial : history.At udp cfg facts n before) (replay : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    ∃ (tcpReads : List (TcpNotice × TcpSocks)) (middle : TcpSocks) (final : ColdWildcardResolvingHistory)
        (reports : List TransportReport) (receipts : List Receipt) (next : List ColdWildcardLedgerEntry),
      TcpPullReportReads tcp tick before.tcp tcpReads middle ∧ middle.host.reports_owed = false ∧
      TransportPullCalls tcp udp tick before tcpReads middle after.udp_quiet after ∧
      final.At udp cfg facts n after ∧ after.udp.udp.send_error = none ∧
      (∀ receipt ∈ receipts, receipt.Checked) ∧
      (let trace := past ++ receipts.flatMap ColdWildcardOccurrenceReadReceipt.moves
       ColdWildcardOccurrenceRun trace next ∧
       ColdWildcardLedgerAlignment next final.base.tracked final.base.refusal ∧
       final.base.events.wildcards = trace.filterMap ColdWildcardOccurrenceAction.erase) ∧
      ((after.udp_quiet = true ∧ after.udp = before.udp ∧ final = history ∧ history.base.refusal = none ∧
          receipts = [] ∧ next = ledger ∧ reports = transportReports (tcpReads.map (·.1)) []) ∨
        (after.udp_quiet = false ∧ ∃ reads last,
          ColdWildcardPullAllDone udp.fictionet_layer_udpmemoryMemoryInst cfg facts n tick history final
            before.udp.udp after.udp.udp reads last ∧
          receipts.map ColdWildcardOccurrenceReadReceipt.read = reads ++ [last] ∧
          reports = transportReports (tcpReads.map (·.1)) (udpPullReports (reads.map (·.answer))))) := by
  obtain ⟨tcpReads, middle, final, reports, actualTcp, noTcpError, calls, returned, finalError, quiet | drained⟩ :=
    coldWildcardResolving_pull_transports_of_run storage sendFacts native initial
  · obtain ⟨flag, same, rfl, active, reportEq⟩ := quiet
    exact ⟨tcpReads, middle, final, reports, [], ledger, actualTcp, noTcpError, calls, returned, finalError,
      by simp, ⟨by simpa using replay, aligned, by simpa using eventEq⟩,
      .inl ⟨flag, same, rfl, active, rfl, rfl, reportEq⟩⟩
  · obtain ⟨flag, reads, last, done, reportEq⟩ := drained
    obtain ⟨_, _, _, _, trace, _⟩ := done.trace
    obtain ⟨_, _, _, _, state⟩ := initial
    have heads : ∀ t ∈ history.base.tracked, ∀ source, t.phase = .prepared source → t.pos = 0 := by
      intro t member source phase
      have old := state.body.queuedPhase t member
      unfold ColdWildcardTracked.QueuedPhase at old
      rw [phase] at old
      exact old.1
    obtain ⟨receipts, next, readsEq, audited, reached, nextAligned, nextEvents⟩ :=
      trace.follow_occurrences_at_heads heads replay aligned eventEq
    exact ⟨tcpReads, middle, final, reports, receipts, next, actualTcp, noTcpError, calls, returned, finalError,
      audited, ⟨reached, nextAligned, nextEvents⟩, .inr ⟨flag, reads, last, done, readsEq, reportEq⟩⟩

#print axioms coldWildcardOccurrence_pull_transports

end StackGlue.Poll
