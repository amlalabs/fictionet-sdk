import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Spec.SlotEnds

/-! # `RowEnd` of the row the ACK of our FIN closes

In LAST-ACK the peer's FIN was received, so the ACK of our FIN brings no new octet
(`queued_after_fin`), and the connection ends without an error. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickCloseEnd
open TcpLayerTopCloseArriveLastAckLog (IsAckReact)
open TcpLayerTopCloseArriveLastAckBurst (LastAckCloseRel)

set_option autoImplicit false

namespace TcpLayerTopCloseRowEnd

/-- A segment after the peer's FIN queues no octet. -/
theorem queued_after_fin {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {a : Agreed} {p : List Event} {x : Rx} {rs : ReceiveState}
    (events : ∀ pe ∈ withPrefix (p ++ [.received x]), EventOk net (cfgOf secret) a pe)
    (state : receiveState a p = some rs) (over : rs.finDone = true) :
    x.d.queued = rs.queued := by
  have before : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe := fun pe listed =>
    events pe (by rw [withPrefix_snoc_inv]; exact List.mem_append_left _ listed)
  have last := events (p, .received x) (by rw [withPrefix_snoc_inv]; simp)
  have empty := TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone before state over
  have recv : RecvOk net (cfgOf secret) a p x := last.2.2.2.2.2.2
  have queue : ReceiveQueueOk a p x := recv.2.2.2.2.2.1
  have arrival : receiveArrival a p (some rs) x = some rs := by
    unfold receiveArrival
    by_cases taken : (!x.taken) = true
    · simp [taken]
    · simp [taken, over]
  unfold ReceiveQueueOk at queue
  rw [state, arrival] at queue
  dsimp only at queue
  rw [empty] at queue
  rw [empty]
  exact List.eq_nil_iff_forall_not_mem.mpr fun y listed => by cases queue y listed

/-- The same from the trace with the segment. -/
theorem queued_of_trace {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {rs : ReceiveState} {reopened : Bool} {stale : Nat → List (Option Bool)}
    {handed cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed
      (entries inc.log ++ [.received x m]) reopened stale handed cookie)
    (state : receiveState inc.agreed inc.proto = some rs) (over : rs.finDone = true) :
    x.d.queued = rs.queued := by
  have events := trace.events_ok
  rw [show proj (entries inc.log ++ [.received x m]) = inc.proto ++ [.received x] by
    unfold proj; rw [List.filterMap_append]; rfl] at events
  exact queued_after_fin events state over

theorem rowEnd_of_last_ack {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} {now1 : U64} {t : Nat} {rs : ReceiveState} {react : List (Entry Msg)}
    {net : Network} {reopened : Bool} {stale : Nat → List (Option Bool)} {handed cookie : Bool}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (open_ : row.state ≠ .Closed)
    (record : cs (slotRecordId slot row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (trace : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log ++ [.received x m]) reopened stale handed cookie)
    (state : receiveState inc.agreed inc.proto = some rs) (over : rs.finDone = true)
    (live : ended (inc.proto ++ [.received x]) = false) (agreed : inc'.agreed = inc.agreed)
    (acks : ∀ e ∈ react, IsAckReact e)
    (log : entries inc'.log = entries inc.log ++ .received x m ::
      (react ++ [.wire (.closed t .finished), .report t .closedNormally]))
    (proto : inc'.proto = (inc.proto ++ [.received x]) ++ [.closed t .finished])
    (close : LastAckCloseRel laws (config.places (slotRecordId slot row)) deviceMtu slot row row' now1)
    (start : inc'.start = inc.start := by rfl) :
    RowEnd (bufLaw laws) row' (init ++ [inc']) := by
  have member : inc ∈ cs (slotRecordId slot row) := by rw [record]; simp
  have events := trace.events_ok
  rw [show proj (entries inc.log ++ [.received x m]) = inc.proto ++ [.received x] by
    unfold proj; rw [List.filterMap_append]; rfl] at events
  have before : ∀ pe ∈ withPrefix inc.proto,
      EventOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId slot row)) deviceMtu key) inc.agreed pe :=
    fun pe listed => events pe (by rw [withPrefix_snoc_inv]; exact List.mem_append_left _ listed)
  have noEvent : proj react = [] := by
    unfold proj
    rw [List.filterMap_eq_nil_iff]
    intro e listed
    rcases acks e listed with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have ungiven : receivedStream react = [] := by
    unfold receivedStream
    rw [List.filterMap_eq_nil_iff.mpr]
    · rfl
    · intro e listed
      rcases acks e listed with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have local_ : proj (react ++ [Entry.wire (.closed t .finished), .report t .closedNormally]) =
      [.closed t .finished] := by
    unfold proj at noEvent ⊢
    rw [List.filterMap_append, noEvent]
    simp [Entry.event?]
  refine rowEnd_of_deleted hm open_ (unread_of_slot reads rows present open_ member hm) close.recv_buffer
    close.recv_fin close.orphaned
    (TcpLayerTopDataRecv.SameReceived.of_after_fin agreed log state over
      (by rw [TcpLayerTopCloseArriveTwSpec.peerFinSeq_eq_next_sub_one before state over]; rfl)
      (queued_of_trace trace state over) (by rw [local_]; simp) ?_)
    agreed log live proto ⟨.received x m :: react, .wire (.closed t .finished), [.report t .closedNormally],
      by simp, rfl, rfl⟩
    ?_ ?_ (by decide) (by decide)
    (by rw [close.ended hm.release_orphaned.2]; exact ⟨nofun, nofun, nofun⟩)
    (numbered_of_slot rows present open_ close.generation) start
  · rw [TcpLayerTopDataRecv.receivedStream_append_none (by rfl), ungiven]
  · rw [List.any_eq_false]
    intro e listed
    rcases List.mem_cons.mp listed with rfl | later
    · simp [Entry.discards]
    · rcases List.mem_append.mp later with ack | last
      · rcases acks e ack with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.discards]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
        rcases last with rfl | rfl <;> simp [Entry.discards]
  · refine untold_of_slot reads member hm log fun t' d e listed => ?_
    rcases List.mem_cons.mp listed with same | later
    · cases same
    · rcases List.mem_append.mp later with ack | last
      · rcases acks _ ack with ⟨_, _, same⟩ | ⟨_, _, same⟩ <;> cases same
      · simp at last

#print axioms rowEnd_of_last_ack

end TcpLayerTopCloseRowEnd
