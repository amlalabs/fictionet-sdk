import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrive
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressKept
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReceiveBody

/-! # One datagram taken by the application, on the public history

The state `recv` leaves is the one the layer's `Receive` leaves with a buffer of
the datagram's own length, so the history records that receive. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Table

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev rowsTk (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The table after the datagram left. Every send queue and an owed refusal stay. -/
theorem PublicSourceState.datagram_taken {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTk mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P} {rx' : Queue U P} {m : Meta} {pay run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups refusal)
    (w : UdpRowWritten mem s s' slot row { row with rx := rx' }) (bound : row.port ≠ 0#u16)
    (record : UdpReceiveRecord mem slot row rx' m pay run run' copied) :
    ∃ q', PublicSourceState mem c₀ facts₀ n s'
      (l ++ (udpReceivedEvents slot row m pay run run' copied).ordinary)
      (h ++ (udpReceivedEvents slot row m pay run run' copied).pulls.map PublicUdpHistoryItem.layerEvent) q' tagged
      entries lookups refusal := by
  have body := st.body
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (w.read.symm.trans (rows.past _ _ slot body.count (Nat.le_of_not_lt past)))
  obtain ⟨before, reads⟩ := body.toNonTx
  have sameRows := publicSourceOrdinaryState_rows refusal s
  have sameRows' := publicSourceOrdinaryState_rows refusal s'
  rw [← sameRows] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  have read : (rowsTk mem).row (publicSourceOrdinaryState refusal s).rows slot = ok (some row) := by
    rw [sameRows]; exact w.read
  obtain ⟨shadow, readShadow, agree⟩ := agree0.row_some_of_left rows inside read
  have named : handlePort (publicUdpPortHistory h) slot = portOfSock row := by
    rw [(before.row slot row inside read).handle, ite_eq_right bound]
  obtain ⟨x, next0, out0, native⟩ := receive_sim mem rows sim0 0#u64 slot run
  obtain ⟨reply, host, effect, _⟩ := native.after
  obtain ⟨_, back0, access⟩ := rows.law.agree r0 slot
  obtain rfl := Library.ok_inj (access.row.symm.trans readShadow)
  have receive := socket_receive_congr agree.port.symm agree.address.symm agree.remote.symm agree.rx.symm
      record.receive
  have called : Udp.call mem { publicSourceOrdinaryState refusal s with rows := r0 } 0#u64 (.Receive slot) run =
      ok (some (.Received slot (some copied)), { publicSourceOrdinaryState refusal s with
        rows := back0 (some { shadow with rx := rx' }) }, run') := by
    simp only [Udp.call, access.row_mut, Std.bind_ok, uncurry_apply_pair, receive]
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans called))
  obtain rfl : reply = .received (some (heldOfEntry row pay.val m)) := by
    rw [← record.held]
    exact Udp.Host.Up.result.inj effect.answer
  let event : Udp.Host.Ev Msg := .step (.receive (portOfSock row) (some run.length))
    (.received (some (heldOfEntry row pay.val m)))
  let udp' : Udp.Host.Run := { q.res.udp with host := host }
  have hostStep := effect.step
  rw [named] at hostStep
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp event udp' :=
    Udp.Host.runStep_step_iff.mpr
      { send_error_room := fun _ eq => by cases eq
        unreachable := fun _ _ _ eq => by cases eq
        step := hostStep
        sending := (Udp.Host.sending_after_eq_self (fun _ eq _ => by cases eq) _).symm
        errors := rfl
        ephemeral_binds := rfl }
  have resStep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary event) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, trivial, ordinary,
      (Udp.Host.pending_after_eq_self (fun _ eq _ => by cases eq) _).symm⟩
  have runs' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary event))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have portsEq := publicUdpPortHistory_eq h
  have kept' := publicUdp_append_base_events (events := [.ordinary event])
    (step := (udpReceivedEvents slot row m pay run run' copied).pulls) st.kept ⟨_, runs'⟩ rfl
    (by
      change [Sum.inl (Udp.Host.Call.receive (portOfSock row) (some run.length))] =
        [udpPullReading.above (ups (publicUdpLayerItems h)) (.call (.inl (.Receive slot, run)))]
      rw [udpPullReading_above_call_inl, ← named, portsEq]; rfl)
    (by
      change List.Forall₂ udpPullReading.up [.answer (.inl (some (.Received slot (some copied)), run'))]
        [Sum.inl (.result (.received (some (heldOfEntry row pay.val m))))]
      exact .cons ((udpReading_up_iff (.answer (some (.Received slot (some copied)), run'))
        (.result (.received (some (heldOfEntry row pay.val m))))).2 effect.answer) .nil)
    .nil
  have write0 := rows.law.write r0 slot shadow back0 access.row_mut { shadow with rx := rx' }
  have agree' : SameNonTxRows mem n (back0 (some { shadow with rx := rx' }))
      (publicSourceOrdinaryState refusal s').rows := by
    rw [sameRows']
    rw [sameRows] at agree0
    refine ⟨write0.count.trans agree0.count2, w.count.trans body.count, fun i hi => ?_, fun i a b hi ha hb => ?_⟩
    · rw [write0.rows i]
      by_cases here : i = slot
      · subst here; rw [w.written]; simp
      · rw [ite_eq_right here, w.other i here]; exact (agree0.none_iff i hi).symm
    · rw [write0.rows i] at ha
      by_cases here : i = slot
      · subst here
        rw [ite_eq_left rfl] at ha
        obtain rfl := Option.some.inj (Library.ok_inj ha)
        obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans hb))
        exact ⟨agree.port.symm, agree.address.symm, agree.remote.symm, rfl, agree.deferred.symm,
          agree.bootstrap.symm, agree.wait_v6.symm, agree.checked4.symm, agree.checked6.symm⟩
      · rw [ite_eq_right here] at ha
        rw [w.other i here] at hb
        exact (agree0.some_eq i b a hi hb ha).symm
  have fields := w.fields
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (publicSourceOrdinaryState refusal s') udp'
      (publicUdpPortHistory (h ++ (udpReceivedEvents slot row m pay run run' copied).pulls.map
        PublicUdpHistoryItem.layerEvent)) n := by
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    refine (UdpNonTxBody.of_sim effect.sim).with_state (sending := q.res.udp.sending) rows agree' ?_
    rw [fields]
    cases refusal <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have error : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at := by
    rw [fields]; exact ⟨rfl, rfl⟩
  refine ⟨_, runs', kept', by rw [error.1, error.2]; exact st.notUnfit,
    body.with_nonTx table (w.sameTx rows rfl rfl) rfl (by rw [fields]) error,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary resStep fun _ eq => by simp [event] at eq,
    fun empty => st.lookupSound (error.1.symm.trans empty), fun i sock now => ?_⟩
  by_cases here : i = slot
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans now))
    exact st.checks i row w.read
  · exact st.checks i sock ((w.other i here).symm.trans now)

end Table

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The oldest datagram `m` of row `slot` went to the application. The returned
sockets are the ones before with that row's receive queue popped. Every queued
send, its check and its wait stay, and the history records the model's receive. -/
structure PublicSourceReceived (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (history : PublicSourceHistory) (set : Socks) (us' : UdpSocks) (handle : sockets.UdpHandle)
    (slot : Usize) (row : Socket U P) (back : Option (Socket U P) → Rows) (rx' : Queue U P) (m : Meta)
    (rest : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  head : UdpHeadFound udp set.udp handle slot row back m rest met pay
  popped : UdpHeadPopped udp row rx' rest met pay
  returned : us' = udpRowPut set.udp back { row with rx := rx' }
  write : UdpRowWritten udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp us'.udp slot row { row with rx := rx' }
  queued : ∀ e ∈ history.entries,
    e.StillQueued udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows us'.udp.rows
  recorded : ∃ run run' copied,
    UdpReceiveRecord udp.fictionet_layer_udpmemoryMemoryInst slot row rx' m pay run run' copied ∧
    (history.ingress (udpReceivedEvents slot row m pay run run' copied).ordinary
      (udpReceivedEvents slot row m pay run run' copied).pulls).OnRows udp c₀ facts₀ n { set with udp := us' }

theorem PublicSourceHistory.OnRows.received {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {history : PublicSourceHistory} {set : Socks} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket U P} {back : Option (Socket U P) → Rows} {rx' : Queue U P} {m : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} (initial : history.OnRows udp c₀ facts₀ n set)
    (head : UdpHeadFound udp set.udp handle slot row back m rest met pay)
    (popped : UdpHeadPopped udp row rx' rest met pay) :
    PublicSourceReceived udp c₀ facts₀ n history set (udpRowPut set.udp back { row with rx := rx' }) handle slot
      row back rx' m rest met pay := by
  have rows := udpRowsOkOfLawful storage.rows
  have write := UdpRowWritten.of_native storage.rows head.read head.access { row with rx := rx' }
  obtain ⟨logged, q, tagged, st⟩ := initial
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (head.read.symm.trans (rows.past _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met₀, pay₀, rx⟩ := (st.body.fifo slot row inside head.read).rx
  have bound : row.port ≠ 0#u16 := fun free => by
    have none_ := rx.unbound free
    subst none_
    cases (view_det head.view rx.view).1
  obtain ⟨run, _, octets⟩ := front_run_view _
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst _
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst head.view
  have room : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds head.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have size : m.len.val ≤ run.length := by
    change _ ≤ run.val.length
    rw [octets, octetsOf, List.length_take, List.length_drop]
    simp only [Slice.length] at room
    omega
  obtain ⟨copied, rx₁, run', received⟩ := receive_spec _
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst _
    udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst row slot run head.view
    head.datagram size
  obtain ⟨left, pop, same_⟩ := socket_receive_pop received.receive
  obtain rfl := Library.ok_inj (pop.symm.trans popped.pop)
  obtain rfl : rx₁ = left := congrArg Socket.rx same_
  have record : UdpReceiveRecord udp.fictionet_layer_udpmemoryMemoryInst slot row rx₁ m pay run run' copied :=
    ⟨octets, received.receive, received.held, received.tells⟩
  obtain ⟨q', st'⟩ := st.datagram_taken rows write bound record
  have log := history.ingress_log (udpReceivedEvents slot row m pay run run' copied).ordinary
    (udpReceivedEvents slot row m pay run run' copied).pulls
  refine ⟨head, popped, rfl, write, st.body.still_queued (write.sameTx rows rfl rfl), run, run', copied, record,
    ?_, q', tagged, ?_⟩
  · rw [log.2.2.2]; exact logged
  · rw [log.1]; exact st'

#print axioms PublicSourceHistory.OnRows.received

end StackGlue.Poll
