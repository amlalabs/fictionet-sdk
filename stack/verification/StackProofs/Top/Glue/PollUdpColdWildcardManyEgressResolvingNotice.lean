import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingMaintenance

/-! # The native lower-link notice loop while cold wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem ColdWildcardResolvingHistory.reaches_self {history : ColdWildcardResolvingHistory}
    {set : Sockets} (initial : history.At udp c₀ facts₀ n set) : history.Reaches udp c₀ facts₀ n set :=
  ⟨history, .empty, [], initial, (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩

theorem ColdWildcardResolvingHistory.reaches_trans {history middle : ColdWildcardResolvingHistory}
    {set : Sockets} {first : ColdWildcardEgressEvents} {lookupFirst : List ColdWildcardLookupEvent}
    (events : middle.base.events = history.base.events.append first) (log : middle.log = history.log ++ lookupFirst)
    (rest : middle.Reaches udp c₀ facts₀ n set) : history.Reaches udp c₀ facts₀ n set := by
  obtain ⟨last, added, lookupAdded, live, events', log'⟩ := rest
  exact ⟨last, first.append added, lookupFirst ++ lookupAdded, live,
    by rw [events', events, ColdWildcardEgressEvents.append_assoc], by rw [log', log, List.append_assoc]⟩

/-- The native lower-link notice loop, from any lookups. -/
theorem coldWildcardResolving_drain_link_up_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Sockets} {start final : Stack R MB} {history : ColdWildcardResolvingHistory}
    (run : Stack.drain_link_up (socketUpper tcp udp) start before = ok (final, after))
    (initial : history.At udp c₀ facts₀ n before) :
    history.Reaches udp c₀ facts₀ n after := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, sockets⟩, actual, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  have native := (drain_link_up_loop_iff (socketUpper tcp udp) start.link start.ip before
    start.last_now (link, ip, after)).mp actual
  have fold : ∀ {link : DrainLink} {ip : DrainIp R MB} {sockets : Sockets}
      {result : DrainLink × DrainIp R MB × Sockets},
      DrainRun (socketUpper tcp udp) start.last_now link ip sockets result →
      ∀ {history : ColdWildcardResolvingHistory}, history.At udp c₀ facts₀ n sockets →
      history.Reaches udp c₀ facts₀ n result.2.2 := by
    intro _ _ _ _ native
    induction native with
    | stop _ =>
      intro _ state
      exact ColdWildcardResolvingHistory.reaches_self state
    | taken _ unblocked _ ih =>
      intro _ state
      exact ih (coldWildcardResolving_unblocked_of_run storage unblocked state).2
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed unblocked _ ih =>
      intro _ state
      cases failure with
      | none =>
        obtain rfl := Library.ok_inj handed
        exact ih (coldWildcardResolving_unblocked_of_run storage unblocked state).2
      | some token =>
        obtain ⟨_, _, _, _, _, _, _, _, live, _⟩ :=
          coldWildcardResolving_socket_failed_v6_of_run storage entries (token := token) handed state
        exact ColdWildcardResolvingHistory.reaches_trans rfl rfl
          (ih (coldWildcardResolving_unblocked_of_run storage unblocked live).2)
  exact fold native initial

#print axioms coldWildcardResolving_drain_link_up_of_run

end StackGlue.Poll
