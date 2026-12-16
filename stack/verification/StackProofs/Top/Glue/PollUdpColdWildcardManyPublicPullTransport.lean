import StackProofs.Top.Glue.PollUdpColdWildcardManyResolutionDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyOwingIngress
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpSync
import StackProofs.Effect.Stack.DrainLinkUpLoop

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

private theorem coldWildcardMany_native_unblock
    (storage : UdpStorageLaws Memory) {before after : Socks} {history : ColdWildcardEgressHistory}
    (run : (socketUpper tcp udp).unblocked before = ok after)
    (initial : history.At udp c₀ facts₀ n before) :
    history.At udp c₀ facts₀ n after := by
  obtain ⟨count, rel⟩ := initial
  refine ⟨(socket_unblocked_keeps_udp_count run).trans count, ?_⟩
  have native := socket_unblock_udp_run tcp udp run
  rcases rel with rel | ⟨q, tagged, st⟩
  · exact Or.inl (coldWildcardMany_unblocked_of_run storage.rows rel native).2.2.2.2
  · obtain ⟨_, _, _, error, body⟩ := st.body.unblocked storage.rows native
    exact Or.inr ⟨q, tagged, st.run, st.kept, by rw [error.1, error.2]; exact st.notUnfit,
      body, fun empty => st.slotSound (error.1.symm.trans empty)⟩

/-- Follow the actual lower-link notice loop, including the resolution
reports that are drained by a native socket callback before unblocking. -/
theorem coldWildcardMany_drain_link_up_of_run
    (storage : UdpStorageLaws Memory)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {start final : Stack R MB} {history : ColdWildcardEgressHistory}
    (run : Stack.drain_link_up (socketUpper tcp udp) start before = ok (final, after))
    (initial : history.At udp c₀ facts₀ n before) :
    history.Reaches udp c₀ facts₀ n after := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, sockets⟩, actual, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  have native := (drain_link_up_loop_iff (socketUpper tcp udp) start.link start.ip before
    start.last_now (link, ip, after)).mp actual
  have fold : ∀ {link : DrainLink} {ip : DrainIp R MB} {sockets : Socks}
      {result : DrainLink × DrainIp R MB × Socks},
      DrainRun (socketUpper tcp udp) start.last_now link ip sockets result →
      ∀ {history : ColdWildcardEgressHistory}, history.At udp c₀ facts₀ n sockets →
      history.Reaches udp c₀ facts₀ n result.2.2 := by
    intro _ _ _ _ native
    induction native with
    | stop _ =>
      intro _ state
      exact ColdWildcardEgressHistory.reaches_self state
    | taken _ unblocked _ ih =>
      intro _ state
      exact ih (coldWildcardMany_native_unblock storage unblocked state)
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed unblocked _ ih =>
      intro _ state
      cases failure with
      | none =>
        obtain rfl := Library.ok_inj handed
        exact ih (coldWildcardMany_native_unblock storage unblocked state)
      | some token =>
        obtain ⟨⟨middle, first, live, firstEq⟩, _, _, _, _, _⟩ :=
          coldWildcardMany_socket_failed_v6_of_run tcp udp storage entries (token := token) handed state
        obtain ⟨reached, added, live', lastEq⟩ := ih (coldWildcardMany_native_unblock storage unblocked live)
        exact ⟨reached, first.append added, live', by rw [lastEq, firstEq, ColdWildcardEgressEvents.append_assoc]⟩
  exact fold native initial

private theorem transport_pull_count
    {before after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    after.udp.count = before.udp.count := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
    rfl
  · obtain ⟨_, pull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact udp_pull_all_preserves_count pull

private theorem coldWildcardMany_pull_reached
    {before after : Socks} {history : ColdWildcardEgressHistory}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {b : ColdWildcardManyAt UM U P Rows Addr}
    {obs : List (layer.Pulled Ab × ColdWildcardPullSource)}
    (native : b.u = after.udp.udp) (clean : b.refusal = none) (table : b.Table Memory c₀ facts₀ n)
    (totals : ColdWildcardManyPullTotals ⟨before.udp.udp, history.events.ordinary,
      history.events.pulls, q, tagged, history.tracked, history.refusal, history.events.wildcards⟩ b obs) :
    (∃ added, (⟨b.l, b.h, b.wcLog⟩ : ColdWildcardEgressEvents) = history.events.append added) ∧
    ColdWildcardManyRel Memory c₀ facts₀ n after.udp.udp b.l b.h b.tracked none b.wcLog := by
  have ready : ColdWildcardManyRel Memory c₀ facts₀ n after.udp.udp b.l b.h b.tracked none b.wcLog := by
    unfold ColdWildcardManyAt.Table at table
    rw [native, clean] at table
    exact ⟨_, _, table⟩
  obtain ⟨events, added⟩ := totals.events
  refine ⟨⟨⟨events, obs.flatMap fun o => o.2.ordinaryItems o.1, obs.flatMap (·.2.logItems)⟩, ?_⟩, ready⟩
  simp only [ColdWildcardEgressEvents.append]
  rw [added, totals.history, totals.log]

/-- Exact UDP correspondence for a native pull of both transports, with the
actual quiet flag still on the returned socket set. -/
theorem coldWildcardMany_public_pull_transports_of_run
    (storage : UdpStorageLaws Memory) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before after : Socks} {tick : U64} {history : ColdWildcardEgressHistory}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after)
    (initial : history.At udp c₀ facts₀ n before) :
    (∃ (reached : ColdWildcardEgressHistory) (added : ColdWildcardEgressEvents), reached.events = history.events.append added ∧
      after.udp.count = n ∧ reached.refusal = none ∧
      ColdWildcardManyRel Memory c₀ facts₀ n after.udp.udp reached.events.ordinary reached.events.pulls
        reached.tracked none reached.events.wildcards) ∧
    after.udp.udp.send_error = none ∧ (after.udp_quiet = true → after.udp = before.udp) := by
  obtain ⟨count, rel⟩ := initial
  obtain ⟨q, tagged, st⟩ := rel.elim
    (fun ⟨q, tagged, st⟩ => ⟨q, tagged, st.toOwing⟩) id
  obtain ⟨free, b, obs, native, clean, table, _, totals, quiet⟩ :=
    st.pull_transports tcp udp storage hSendFacts history.events.wildcards run
  have count' := (transport_pull_count run).trans count
  obtain ⟨⟨added, eq⟩, ready⟩ := coldWildcardMany_pull_reached native clean table totals
  exact ⟨⟨⟨⟨b.l, b.h, b.wcLog⟩, b.tracked, none⟩, added, eq, count', rfl, ready⟩,
    free, fun h => (quiet h).2.2.1⟩

#print axioms coldWildcardMany_drain_link_up_of_run
#print axioms coldWildcardMany_public_pull_transports_of_run

end StackGlue.Poll
