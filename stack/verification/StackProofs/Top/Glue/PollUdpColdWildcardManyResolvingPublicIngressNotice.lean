import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressSocket
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressRefused

/-! # The native link notice loop while cold wildcards wait, step by step -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
variable {tagged : List (Usize × Udp.Host.PendingSend)}
variable {R MB : Usize}

/-- The literal `Stack.drain_link_up`. -/
theorem coldWildcardResolving_drain_link_up_steps
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {start final : Stack R MB}
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : Stack.drain_link_up (socketUpper tcp udp) start before = ok (final, after)) :
    ∃ link ip history' tagged' reports,
      ColdWildcardResolvingNotices tcp udp c₀ facts₀ n start.last_now start.link start.ip history tagged before
        link ip history' tagged' after reports ∧
      Stack.sync_link_due { start with link := link, ip := ip } = ok final := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, last⟩, actual, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, settled, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have native := (drain_link_up_loop_iff (socketUpper tcp udp) start.link start.ip before
    start.last_now (link, ip, last)).mp actual
  have fold : ∀ {link : DrainLink} {ip : DrainIp R MB} {set : Socks} {result : DrainLink × DrainIp R MB × Socks},
      DrainRun (socketUpper tcp udp) start.last_now link ip set result →
      ∀ {history : ColdWildcardResolvingHistory} {tagged}, history.AtQueued udp c₀ facts₀ n set tagged →
      ∃ history' tagged' reports, ColdWildcardResolvingNotices tcp udp c₀ facts₀ n start.last_now link ip history
        tagged set result.1 result.2.1 history' tagged' result.2.2 reports := by
    intro _ _ _ _ native
    induction native with
    | stop pull => exact fun at_ => ⟨_, _, _, .stop pull at_⟩
    | taken pull unblocked _ ih =>
      intro _ _ at_
      have step := (coldWildcardResolving_socket_unblocked tcp udp storage entries at_ unblocked).2
      obtain ⟨_, _, _, rest⟩ := ih step.still
      exact ⟨_, _, _, .taken pull unblocked step rest⟩
    | @up _ _ _ _ _ _ _ _ _ failure _ pull done read handed unblocked _ ih =>
      intro _ _ at_
      cases failure with
      | none =>
        obtain rfl := Library.ok_inj handed
        have step := (coldWildcardResolving_socket_unblocked tcp udp storage entries at_ unblocked).2
        obtain ⟨_, _, _, rest⟩ := ih step.still
        exact ⟨_, _, _, .notice pull done read unblocked step rest⟩
      | some token =>
        obtain ⟨failed, reports, refusals⟩ :=
          coldWildcardResolving_socket_failed_v6_refuses tcp udp storage entries (token := token) at_ handed
        have step := (coldWildcardResolving_socket_unblocked tcp udp storage entries refusals.at_ unblocked).2
        obtain ⟨_, _, _, rest⟩ := ih step.still
        exact ⟨_, _, _, .failed pull done read handed refusals unblocked step rest⟩
  obtain ⟨history', tagged', reports, steps⟩ := fold native initial
  exact ⟨link, ip, history', tagged', reports, steps, settled⟩

variable {tcp udp} {now : U64} {link link' : DrainLink} {ip ip' : DrainIp R MB}
variable {history' : ColdWildcardResolvingHistory} {tagged' : List (Usize × Udp.Host.PendingSend)}
variable {reports : List Ab}

/-- The history and the ordinary packets at the sockets the loop returned. -/
theorem ColdWildcardResolvingNotices.at_ {before after : Socks}
    (steps : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
      link' ip' history' tagged' after reports) : history'.AtQueued udp c₀ facts₀ n after tagged' := by
  induction steps with
  | stop _ at_ => exact at_
  | taken _ _ _ _ ih | notice _ _ _ _ _ _ ih | failed _ _ _ _ _ _ _ _ ih => exact ih

/-- The loop only appends to the histories. -/
theorem ColdWildcardResolvingNotices.appended {before after : Socks}
    (steps : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
      link' ip' history' tagged' after reports) :
    ∃ added lookupAdded, history'.base.events = history.base.events.append added ∧
      history'.log = history.log ++ lookupAdded := by
  induction steps with
  | stop _ _ => exact ⟨.empty, [], (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩
  | taken _ _ _ _ ih | notice _ _ _ _ _ _ ih => exact ih
  | failed _ _ _ _ _ _ _ _ ih =>
    obtain ⟨added, lookupAdded, events, log⟩ := ih
    exact ⟨_, _, events.trans (ColdWildcardEgressEvents.append_assoc ..), log.trans (List.append_assoc ..)⟩

/-- The entries take one note for each refusal of a socket's datagram the loop pulled. -/
theorem ColdWildcardResolvingNotices.entries {before after : Socks}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (steps : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
      link' ip' history' tagged' after reports) (sizes : Usize × Usize) :
    UdpEntriesNoted udp before.udp after.udp (udpReportNotes sizes reports) := by
  induction steps with
  | stop _ _ => exact .of_udp entries rfl
  | taken _ _ step _ ih | notice _ _ _ _ step _ ih => exact step.entries.trans ih
  | failed _ _ _ _ refusals _ step _ ih =>
    rw [udpReportNotes_append]
    exact (refusals.entries sizes).trans (step.entries.trans ih)

#print axioms coldWildcardResolving_drain_link_up_steps
#print axioms ColdWildcardResolvingNotices.at_
#print axioms ColdWildcardResolvingNotices.appended
#print axioms ColdWildcardResolvingNotices.entries

end StackGlue.Poll
