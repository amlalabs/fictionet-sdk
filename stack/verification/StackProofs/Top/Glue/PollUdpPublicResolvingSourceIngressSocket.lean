import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrive
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftCalls
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressIp

/-! # The socket callbacks of a received frame on the public history

`unblocked`, the path lesson and `arrive` of the socket layer, each from any
state the history describes, with the native call and the receive queue it wrote. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory}

/-- No change to the UDP part. -/
theorem PublicSourceIngress.refl {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} (initial : history.OnRows udp c₀ facts₀ n before)
    (same_ : after.udp = before.udp) : PublicSourceIngress udp c₀ facts₀ n history before after [] [] [] := by
  have rows := udpRowsOkOfLawful storage.rows
  have same_ : after.udp = before.udp := same_
  obtain ⟨_, _, _, st⟩ := id initial
  have queues : SameSendQueues udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows after.udp.udp.rows := by
    rw [same_]; exact .refl rows _
  exact {
    start := initial
    trace := by rw [same_]; exact .stop _
    rows := by rw [same_]; exact .refl rows _
    entries := .of_udp entries (by rw [same_])
    queues
    queued := st.body.still_queued queues
    at_ := by rw [history.ingress_nothing]; unfold PublicSourceHistory.OnRows at *; rw [same_]; exact initial }

private theorem same_queues_trans {mem : memory.Memory UM U P Rows Addr} {r₁ r₂ r₃ : Rows}
    (first : SameSendQueues mem r₁ r₂) (second : SameSendQueues mem r₂ r₃) : SameSendQueues mem r₁ r₃ := by
  intro i
  rcases first i with ⟨a, b⟩ | ⟨old, mid, a, b, tx, wait⟩ <;> rcases second i with ⟨c, d⟩ | ⟨mid', new, c, d, tx', wait'⟩
  · exact .inl ⟨a, d⟩
  · rw [b] at c; cases Library.ok_inj c
  · rw [b] at c; cases Library.ok_inj c
  · obtain rfl := Option.some.inj (Library.ok_inj (b.symm.trans c))
    exact .inr ⟨old, new, a, d, tx'.trans tx, wait'.trans wait⟩

theorem PublicSourceIngress.trans {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {first second third : Socks} {events more : List RetainedUdpEvent} {pulls later : List UdpPullHistoryItem}
    {gained added : List UdpRxGain}
    (left : PublicSourceIngress udp c₀ facts₀ n history first second events pulls gained)
    (right : PublicSourceIngress udp c₀ facts₀ n (history.ingress events pulls) second third more later added) :
    PublicSourceIngress udp c₀ facts₀ n history first third (events ++ more) (pulls ++ later)
      (gained ++ added) := by
  exact {
    start := left.start
    trace := left.trace.append right.trace
    rows := left.rows.trans right.rows
    entries := by rw [udpHistoryNotes_append]; exact left.entries.trans right.entries
    queues := same_queues_trans left.queues right.queues
    queued := fun e he => by
      obtain ⟨old, mid, _, _, _, _, read, middle, tx, wait, _⟩ := left.queued e he
      obtain ⟨mid', new, es, met, m, pay, middle', read', tx', wait', rest⟩ := right.queued e he
      obtain rfl := Option.some.inj (Library.ok_inj (middle.symm.trans middle'))
      exact ⟨old, new, es, met, m, pay, read, read', tx'.trans tx, wait'.trans wait, rest⟩
    at_ := by rw [← history.ingress_ingress]; exact right.at_ }

/-- A step that keeps the history: its native UDP call, and the rows it left. -/
private theorem PublicSourceIngress.of_quiet {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {before after : Socks}
    (initial : history.OnRows udp c₀ facts₀ n before) (final : history.OnRows udp c₀ facts₀ n after)
    (trace : UdpRxTrace udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp [] [] after.udp.udp)
    (entries : UdpEntriesNoted udp before.udp after.udp [])
    (queues : SameSendQueues udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows after.udp.udp.rows) :
    PublicSourceIngress udp c₀ facts₀ n history before after [] [] [] := by
  obtain ⟨_, _, _, st⟩ := id initial
  exact {
    start := initial
    trace, entries, queues
    rows := trace.gained (udpRowsOkOfLawful storage.rows) st.body.count
    queued := st.body.still_queued queues
    at_ := by rw [history.ingress_nothing]; exact final }

theorem publicSource_socket_unblocked
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} (initial : history.OnRows udp c₀ facts₀ n before)
    (run : (socketUpper tcp udp).unblocked before = ok after) :
    PublicSourceIngress udp c₀ facts₀ n history before after [] [] [] := by
  have rows := udpRowsOkOfLawful storage.rows
  have call := socket_unblock_udp_run tcp udp run
  obtain ⟨read, final⟩ := publicSource_unblocked_on_rows (set' := after) rows initial call
  obtain ⟨_, _, _, st⟩ := id initial
  exact .of_quiet storage initial final (.unblocked call (.stop _)) (socket_unblocked_entries tcp udp entries run)
    ((udp_unblocked_of_run rows st.body.count call).2.sameSendQueues rows fun _ => ⟨rfl, rfl⟩)

/-- The native path lesson. TCP is asked first. UDP gives its own only when TCP
has none, and then forgets it. -/
theorem publicSource_socket_learn
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {lesson : Option fictionet_interface_datagrams.TooBig}
    (initial : history.OnRows udp c₀ facts₀ n before)
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    PublicSourceIngress udp c₀ facts₀ n history before after [] [] [] := by
  have rows := udpRowsOkOfLawful storage.rows
  have noted := socket_learn_entries tcp udp entries run
  rcases socket_learn_udp_frame tcp udp run with same_ | forgot
  · have final : history.OnRows udp c₀ facts₀ n after := by
      unfold PublicSourceHistory.OnRows at *; rw [same_]; exact initial
    exact .of_quiet storage initial final (by rw [same_]; exact .stop _) noted (by rw [same_]; exact .refl rows _)
  · have final := (publicSource_learned_on_rows (set' := after) (lesson := before.udp.udp.too_big) rows initial
      (by rw [forgot]; rfl)).2.2
    exact .of_quiet storage initial final (.learned (by rw [forgot]; exact .stop _)) noted
      (by rw [forgot]; exact .refl rows _)

/-- A native socket arrival. A UDP record is one ordinary event `ev` with UDP's
actual answer, and its datagram is queued, refused by a full queue, or not
queued. Any other record leaves the whole UDP part as it was. -/
theorem publicSource_socket_arrive
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀)
    {before after : Socks} {now : U64} {record : Bl} {refusal}
    (initial : history.OnRows udp c₀ facts₀ n before)
    (evidence : fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok fictionet_layer_udp.PROTOCOL → Udp.Host.udpArrivalEvidence record)
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    (∃ (ev : Udp.Host.Ev Msg) (result : UdpEffect.TakeArrival) (gain : Option UdpRxGain),
      ev.below = [belowOf (.record record)] ∧ ev.above = [] ∧
      result ≠ .Held ∧ Hands Udp.Host.udpBack record result ∧
      (UdpTakes udp.fictionet_layer_udpmemoryMemoryInst).arrive before.udp.udp now record =
        ok (result, after.udp.udp) ∧
      UdpArrivalFate udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp record result after.udp.udp gain ∧
      PublicSourceIngress udp c₀ facts₀ n history before after
        [.configured (.pull (.base (.ordinary ev)))] (.below record :: answer result) gain.toList) ∨
    (after.udp = before.udp ∧ PublicSourceIngress udp c₀ facts₀ n history before after [] [] []) := by
  have rows := udpRowsOkOfLawful storage.rows
  rcases socket_arrive_udp_entries tcp udp entries run with ⟨routed, result, native, noted⟩ | ⟨_, _, _, same_⟩
  · obtain ⟨logged, q, tagged, st⟩ := id initial
    obtain ⟨ev, q', gain, below, above, notHeld, hands, fate, st'⟩ :=
      st.arrive storage layerFacts (evidence routed) native
    have queues := (udp_arrive_rxOnly_of_run rows native).sameSendQueues rows
    have log := history.ingress_log [.configured (.pull (.base (.ordinary ev)))] (.below record :: answer result)
    refine .inl ⟨ev, result, gain, below, above, notHeld, hands, native, fate, {
      start := initial
      trace := by simpa using UdpRxTrace.arrive native fate (.stop _)
      rows := fate.gained rows
      entries := by rw [udpHistoryNotes_arrival]; exact noted
      queues
      queued := st.body.still_queued queues
      at_ := ⟨?_, q', tagged, ?_⟩ }⟩
    · rw [log.2.2.2]; exact logged
    · rw [log.1]; exact st'
  · exact .inr ⟨same_, .refl storage entries initial same_⟩

/-- Every callback of a received frame, in the form the frame fold takes. The
relation remembers where the frame started. -/
theorem publicSource_socketUdpIngress
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀) (start : Socks) :
    SocketUdpIngress tcp udp (fun set l pulls => ∃ events gained, l = history.ordinary ++ events ∧
      PublicSourceIngress udp c₀ facts₀ n history start set events pulls gained) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s s' _ _ ⟨events, gained, rfl, done⟩ run
    exact ⟨events, gained, rfl, by
      simpa using done.trans (publicSource_socket_unblocked tcp udp storage entries done.at_ run)⟩
  · rintro s s' _ _ _ ⟨events, gained, rfl, done⟩ run
    exact ⟨events, gained, rfl, by
      simpa using done.trans (publicSource_socket_learn tcp udp storage entries done.at_ run)⟩
  · rintro s s' _ pulls _ _ _ ⟨events, gained, rfl, done⟩ evidence run
    rcases publicSource_socket_arrive tcp udp storage entries layerFacts done.at_ evidence run with
      ⟨ev, result, gain, _, _, _, _, _, _, step⟩ | ⟨_, step⟩
    · exact ⟨_, _, events ++ _, _, List.append_assoc .., done.trans step⟩
    · exact ⟨[], [], events, gained, List.append_nil _, by simpa using done.trans step⟩

#print axioms publicSource_socket_unblocked
#print axioms publicSource_socket_learn
#print axioms publicSource_socket_arrive
#print axioms publicSource_socketUdpIngress

end StackGlue.Poll
