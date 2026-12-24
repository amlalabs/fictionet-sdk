import StackProofs.Top.Glue.PollPublicSocketSyncApplicationState
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The fast branch of the public sync has no wildcard move. The slow one checks every
queued wildcard again at its identifier. `needs_config_sync` picks the branch. Neither
ends an occurrence. -/
theorem PublicSyncResolving.follow_occurrences
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : State} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history out : ColdWildcardResolvingHistory}
    (initial : history.At udp c₀ facts₀ n before.sockets)
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after out)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger)
    (aligned : ColdWildcardLedgerAlignment ledger history.base.tracked history.base.refusal)
    (eventEq : history.base.events.wildcards = past.filterMap ColdWildcardOccurrenceAction.erase) :
    out.At udp c₀ facts₀ n after.sockets ∧
    ∃ (moves : List ColdWildcardOccurrenceAction) (next : List ColdWildcardLedgerEntry),
      (facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok false ∧
          next = ledger ∨
        facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok true ∧
          next = ledger.map (·.rechecked (udpSyncLive before.ifaceState.stack))) ∧
      ColdWildcardOccurrenceRun (past ++ moves) next ∧
      ColdWildcardLedgerAlignment next out.base.tracked out.base.refusal ∧
      out.base.events.wildcards = (past ++ moves).filterMap ColdWildcardOccurrenceAction.erase ∧
      moves.filterMap ColdWildcardOccurrenceAction.terminalId = [] := by
  cases done with
  | fast branch =>
    cases branch with
    | fast tested _ unchanged =>
      subst after
      exact ⟨initial, [], ledger, .inl ⟨tested, rfl⟩, by simpa using prior, aligned, by simpa using eventEq, rfl⟩
  | slow branch _ synced =>
    have tested : facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok true := by
      cases branch; assumption
    obtain ⟨moves, run, last, _, events, open_, _⟩ := synced.follow_occurrences initial prior aligned eventEq
    exact ⟨synced.at_, moves, _, .inr ⟨tested, rfl⟩, run, last, events, open_⟩

#print axioms PublicSyncResolving.follow_occurrences

end StackGlue.Poll
