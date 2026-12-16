import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressBody
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressIp

/-! # The socket callbacks of a received frame while cold wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
variable {tagged : List (Usize × Udp.Host.PendingSend)}
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The history with nothing added. -/
theorem ColdWildcardResolvingHistory.next_nothing (history : ColdWildcardResolvingHistory) :
    history.next ⟨[], [], []⟩ history.base.tracked history.base.refusal history.lookups [] = history := by
  simp [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append]

theorem ColdWildcardResolvingIngress.still {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Socks}
    (done : ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] []) :
    history.AtQueued udp c₀ facts₀ n after tagged := by
  simpa only [history.next_nothing] using done.at_

/-- No change to the UDP part. -/
theorem ColdWildcardResolvingIngress.refl {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (same_ : after.udp = before.udp) :
    ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] [] where
  queues := by rw [same_]; exact .refl (udpRowsOkOfLawful storage.rows) _
  owed := by rw [same_]; exact ⟨rfl, rfl⟩
  entries := .of_udp entries (by rw [same_])
  at_ := by rw [history.next_nothing]; unfold ColdWildcardResolvingHistory.AtQueued at *; rw [same_]; exact initial

private theorem sameSendQueues_trans {mem : memory.Memory UM U P Rows Addr} {r₁ r₂ r₃ : Rows}
    (first : SameSendQueues mem r₁ r₂) (second : SameSendQueues mem r₂ r₃) : SameSendQueues mem r₁ r₃ := by
  intro i
  rcases first i with ⟨a, b⟩ | ⟨old, mid, a, b, tx, wait⟩ <;> rcases second i with ⟨c, d⟩ | ⟨mid', new, c, d, tx', wait'⟩
  · exact .inl ⟨a, d⟩
  · rw [b] at c; cases Library.ok_inj c
  · rw [b] at c; cases Library.ok_inj c
  · obtain rfl := Option.some.inj (Library.ok_inj (b.symm.trans c))
    exact .inr ⟨old, new, a, d, tx'.trans tx, wait'.trans wait⟩

theorem ColdWildcardResolvingIngress.trans {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {first second third : Socks} {events more : List RetainedUdpEvent} {pulls later : List UdpPullHistoryItem}
    (left : ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged first second events pulls)
    (right : ColdWildcardResolvingIngress udp c₀ facts₀ n
      (history.next ⟨events, pulls, []⟩ history.base.tracked history.base.refusal history.lookups []) tagged
      second third more later) :
    ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged first third (events ++ more) (pulls ++ later) where
  queues := sameSendQueues_trans left.queues right.queues
  owed := ⟨right.owed.1.trans left.owed.1, right.owed.2.trans left.owed.2⟩
  entries := by rw [udpHistoryNotes_append]; exact left.entries.trans right.entries
  at_ := by
    simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append,
      List.append_nil, List.append_assoc] using right.at_

/-- The native `unblocked` of the socket layer. -/
theorem coldWildcardResolving_socket_unblocked
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : (socketUpper tcp udp).unblocked before = ok after) :
    UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp after.udp.udp ∧
    ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] [] := by
  obtain ⟨count, logged, q, st⟩ := initial
  have noted := socket_unblocked_entries tcp udp entries run
  obtain ⟨read, queues, error, st'⟩ := st.unblocked storage (socket_unblock_udp_run tcp udp run)
  exact ⟨read, queues, error, noted, by
    rw [history.next_nothing]; exact ⟨by rw [noted.fields]; exact count, logged, q, st'⟩⟩

/-- The native path lesson. TCP is asked first. UDP gives its own only when TCP
has none, and then forgets it. -/
theorem coldWildcardResolving_socket_learn
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {lesson : Option fictionet_interface_datagrams.TooBig}
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    (after.udp.udp = before.udp.udp ∨ after.udp.udp = { before.udp.udp with too_big := none }) ∧
    ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] [] := by
  obtain ⟨count, logged, q, st⟩ := initial
  have noted := socket_learn_entries tcp udp entries run
  have native := socket_learn_udp_frame tcp udp run
  have sameRows : after.udp.udp.rows = before.udp.udp.rows := by rcases native with eq | eq <;> rw [eq]
  have error : after.udp.udp.send_error = before.udp.udp.send_error ∧
      after.udp.udp.send_error_at = before.udp.udp.send_error_at := by
    rcases native with eq | eq <;> rw [eq] <;> exact ⟨rfl, rfl⟩
  refine ⟨native, by rw [sameRows]; exact .refl (udpRowsOkOfLawful storage.rows) _, error, noted, ?_⟩
  rw [history.next_nothing]
  refine ⟨by rw [noted.fields]; exact count, logged, q, ?_⟩
  rcases native with eq | eq
  · rwa [eq]
  · rw [eq]; exact { st with body := { st.body with } }

/-- A native socket arrival. A UDP record is one ordinary event `ev` with UDP's
actual answer. Any other record leaves the whole UDP part as it was. -/
theorem coldWildcardResolving_socket_arrive
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀)
    {before after : Socks} {now : U64} {record : Bl} {refusal}
    (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (evidence : fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok fictionet_layer_udp.PROTOCOL → Udp.Host.udpArrivalEvidence record)
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    (∃ (ev : Udp.Host.Ev Msg) (result : UdpEffect.TakeArrival),
      ev.below = [belowOf (.record record)] ∧ ev.above = [] ∧
      result ≠ .Held ∧ Hands Udp.Host.udpBack record result ∧
      (UdpTakes udp.fictionet_layer_udpmemoryMemoryInst).arrive before.udp.udp now record =
        ok (result, after.udp.udp) ∧
      UdpArriveRxOnly udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp after.udp.udp ∧
      ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after
        [.configured (.pull (.base (.ordinary ev)))] (.below record :: answer result)) ∨
    (after.udp = before.udp ∧
      ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged before after [] []) := by
  obtain ⟨count, logged, q, st⟩ := initial
  rcases socket_arrive_udp_entries tcp udp entries run with ⟨routed, result, native, noted⟩ | ⟨_, _, _, same_⟩
  · obtain ⟨ev, q', below, above, notHeld, hands, rxOnly, st'⟩ :=
      st.arrive storage layerFacts (evidence routed) native
    refine .inl ⟨ev, result, below, above, notHeld, hands, native, rxOnly,
      rxOnly.sameSendQueues (udpRowsOkOfLawful storage.rows), rxOnly.sendError,
      by rw [udpHistoryNotes_arrival]; exact noted, by rw [noted.fields]; exact count, ?_, q', st'⟩
    simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, List.append_nil] using logged
  · exact .inr ⟨same_, .refl storage entries ⟨count, logged, q, st⟩ same_⟩

/-- Every callback of a received frame, in the form the frame fold takes. The
relation remembers where the frame started. -/
theorem coldWildcardResolving_socketUdpIngress
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀) (start : Socks) :
    SocketUdpIngress tcp udp (fun set l h => ∃ events pulls,
      l = history.base.events.ordinary ++ events ∧ h = history.base.events.pulls ++ pulls ∧
      ColdWildcardResolvingIngress udp c₀ facts₀ n history tagged start set events pulls) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s s' _ _ ⟨events, pulls, rfl, rfl, done⟩ run
    exact ⟨events, pulls, rfl, rfl, by
      simpa using done.trans (coldWildcardResolving_socket_unblocked tcp udp storage entries done.at_ run).2⟩
  · rintro s s' _ _ _ ⟨events, pulls, rfl, rfl, done⟩ run
    exact ⟨events, pulls, rfl, rfl, by
      simpa using done.trans (coldWildcardResolving_socket_learn tcp udp storage entries done.at_ run).2⟩
  · rintro s s' _ _ _ _ _ ⟨events, pulls, rfl, rfl, done⟩ evidence run
    rcases coldWildcardResolving_socket_arrive tcp udp storage entries layerFacts done.at_ evidence run with
      ⟨ev, result, _, _, _, _, _, _, step⟩ | ⟨_, step⟩
    · exact ⟨_, _, events ++ _, pulls ++ _, List.append_assoc .., List.append_assoc .., done.trans step⟩
    · exact ⟨[], [], events, pulls, List.append_nil _, List.append_nil _, by simpa using done.trans step⟩

#print axioms coldWildcardResolving_socket_unblocked
#print axioms coldWildcardResolving_socket_learn
#print axioms coldWildcardResolving_socket_arrive
#print axioms coldWildcardResolving_socketUdpIngress

end StackGlue.Poll
