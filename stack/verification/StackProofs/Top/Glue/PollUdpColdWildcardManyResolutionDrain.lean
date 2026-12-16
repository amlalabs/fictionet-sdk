import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollEntryFailedV6

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams
open UdpLayerRfc UdpLayerSim UdpLayerTop Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem coldWildcardMany_resolution_report_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u next : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {refusal : Option (ColdWildcardOccurrence × SendRefusal)}
    {now : U64} {why : Nr} {p : layer.Pulled Ab} (wcLog : List ColdWildcardEvent)
    (storage : UdpStorageLaws mem)
    (state : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (owed : u.send_error = some why)
    (run : (udpLayerTakes mem).pull u now = ok (p, next)) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
    u.send_error_at ≠ UNFIT ∧
    ∃ added : ColdWildcardEgressEvents, ∃ q' tagged' tracked',
      ColdWildcardManyTableState mem c₀ facts₀ n next (l ++ added.ordinary) (h ++ added.pulls)
        q' tagged' tracked' none (wcLog ++ added.wildcards) := by
  have atRow := state.notUnfit.resolve_left (by rw [owed]; simp)
  obtain ⟨pEq, _, l₁, h₁, q₁, log₁, taken, refill⟩ :=
    state.body.pull_send_error (udpRowsOkOfLawful storage.rows)
      wcLog state.run state.kept atRow owed run
  refine ⟨pEq, atRow, ?_⟩
  cases taken with
  | wildcard occ _ _ _ =>
    cases refill with
    | empty _ _ st =>
      exact ⟨⟨[], [], [.drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why))]⟩,
        _, _, _, by simpa using st⟩
    | lookupFailed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st =>
      exact ⟨⟨[coldWildcardRefillEvent], [], [.drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why))]⟩,
        _, _, _, by simpa using st⟩
  | ordinary _ _ =>
    cases refill with
    | empty _ _ st =>
      exact ⟨⟨[coldWildcardDeliverEvent (ipSendRefusalOf why)], pulled p, []⟩, _, _, _, by simpa using st⟩
    | lookupFailed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st =>
      exact ⟨⟨[coldWildcardDeliverEvent (ipSendRefusalOf why), coldWildcardRefillEvent], pulled p, []⟩,
        _, _, _, by simpa only [ColdWildcardEgressEvents.ordinary, ColdWildcardEgressEvents.pulls,
          ColdWildcardEgressEvents.wildcards, List.append_nil, List.append_assoc, List.singleton_append] using st⟩

/-- Drain the exact pending reports after native resolution failure. Keep
the ordered lower report list along with the ordinary, wildcard and call
histories on the returned indexed table. -/
theorem coldWildcardMany_resolution_report_drain
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u out : UdpState} {now : U64}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {refusal : Option (ColdWildcardOccurrence × SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws mem)
    (state : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (run : UdpSendErrorDrain mem now u out) :
    ∃ (reports : List Ab) (added : ColdWildcardEgressEvents) (tracked' : List ColdWildcardTracked),
      UdpSendErrorDrainReports mem now u out reports ∧ out.send_error = none ∧
      ColdWildcardManyRel mem c₀ facts₀ n out (l ++ added.ordinary) (h ++ added.pulls)
        tracked' none (wcLog ++ added.wildcards) := by
  induction run generalizing l h q tagged tracked refusal wcLog with
  | @done u empty =>
    have noRefusal := state.refusal_none empty
    subst refusal
    exact ⟨[], .empty, tracked, .done empty, empty, by
      simpa [ColdWildcardEgressEvents.empty] using
        (show ColdWildcardManyRel mem c₀ facts₀ n u l h tracked none wcLog from ⟨q, tagged, state.toTable wcLog⟩)⟩
  | @step u mid out why _ owed once _ ih =>
    obtain ⟨_, actual⟩ := pull_once_to_pull mem once
    obtain ⟨rfl, atRow, first, q', tagged', tracked', step⟩ :=
      coldWildcardMany_resolution_report_step wcLog storage state owed actual
    obtain ⟨reports, later, last, native, empty, ready⟩ := ih (wcLog := wcLog ++ first.wildcards) step.toOwing
    exact ⟨_ :: reports, first.append later, last, .ipRefusal owed atRow once actual native, empty,
      by simpa only [ColdWildcardEgressEvents.append, List.append_assoc] using ready⟩

section SocketFailure

variable {TM UE TE B G C O : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual resolution callback reports the failed lookup, drains the
literal socket SEND reports, and returns the same indexed table after all
their ordinary and wildcard observations. -/
theorem coldWildcardMany_socket_failed_v6_of_run
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : Socks} {now token : U64}
    {history : ColdWildcardEgressHistory}
    (run : (socketUpper tcp udp).failed_v6 before now token = ok after)
    (initial : history.At udp c₀ facts₀ n before) :
    history.Reaches udp c₀ facts₀ n after ∧ after.udp.udp.send_error = none ∧
    ∃ failed reports,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now token = ok failed ∧
      UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now failed after.udp.udp reports := by
  obtain ⟨failed, _, step, drain, count⟩ := socket_failed_v6_fields tcp udp entries run
  obtain ⟨named, relation⟩ := initial
  have count' := count.trans named
  obtain ⟨q, tagged, st⟩ : ∃ q tagged,
      ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n before.udp.udp
        history.events.ordinary history.events.pulls q tagged history.tracked history.refusal := by
    rcases relation with ⟨q, tagged, table⟩ | owing
    · exact ⟨q, tagged, table.toOwing⟩
    · exact owing
  have failedState := st.failed_v6 (now := now) (token := token) storage.rows step
  cases failedState with
  | marked _ _ _ marked =>
    obtain ⟨reports, added, tracked', native, empty, ready⟩ :=
      coldWildcardMany_resolution_report_drain (wcLog := history.events.wildcards) storage marked drain
    refine ⟨⟨⟨history.events.append ((⟨[retainedFailedV6 token], [.failed token.val], []⟩ : ColdWildcardEgressEvents).append added),
      tracked', none⟩, _, ⟨count', Or.inl ?_⟩, rfl⟩, empty, failed, reports, step, native⟩
    simpa only [ColdWildcardEgressEvents.append, coldWildcardRefillEvent, List.nil_append, List.append_assoc] using ready
  | dropped =>
    rename_i dropped
    obtain ⟨reports, added, tracked', native, empty, ready⟩ :=
      coldWildcardMany_resolution_report_drain (wcLog := history.events.wildcards) storage dropped drain
    refine ⟨⟨⟨history.events.append ((⟨[retainedFailedV6 token, coldWildcardRefillEvent],
      [.failed token.val], []⟩ : ColdWildcardEgressEvents).append added), tracked', none⟩,
      _, ⟨count', Or.inl ?_⟩, rfl⟩, empty, failed, reports, step, native⟩
    simpa only [ColdWildcardEgressEvents.append, coldWildcardRefillEvent, List.nil_append, List.append_assoc] using ready

end SocketFailure

#print axioms coldWildcardMany_resolution_report_drain
#print axioms coldWildcardMany_socket_failed_v6_of_run

end StackGlue.Poll
