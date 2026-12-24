import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationAppend
import StackProofs.Top.Glue.PollUdpColdWildcardManyAppendReady

/-! # An accepted public ordinary send while IPv6 lookups are active

`body` is the native table step alone: it reads the history only through the port
of each handle, so it fits any record of the upper boundary.
`coldWildcardResolving_send_ready_of_run` is the history step. As in
`coldWildcardMany_append_ready_from_send_slice`, the caller says what the packet
is and what its SEND is at the UDP boundary. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `ColdWildcardManyResolvingBody` reads the history only through the port of each
handle. -/
theorem ColdWildcardManyResolvingBody.with_ups {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (same_ : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    ColdWildcardManyResolvingBody mem c s q ups' n tagged tracked lookups refusal :=
  { b with
    far := fun i past => (same_ i).trans (b.far i past)
    emptyRow := fun i inside read => ⟨(b.emptyRow i inside read).1, (same_ i).trans (b.emptyRow i inside read).2⟩
    fifo := fun i sock inside read =>
      { b.fifo i sock inside read with handle := (same_ i).trans (b.fifo i sock inside read).handle } }

theorem ColdWildcardManyResolvingBody.send_slice_ready_queued {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {n : Usize} {us us' : UdpSocks} {up : List Up'} {q : Udp.Host.RunWithResolution}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo} {slot : Usize}
    {row : Socket U P} {entry : sockets.UdpEntry} {loc : addresses.Address} {sc : SourceCheck}
    {packet : Udp.Host.PendingSend}
    (body : ColdWildcardManyResolvingBody (udpMemOf udp) cfg us.udp q up n tagged tracked lookups refusal)
    (table : UdpSocketTableInv udp us) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (input : UdpReadySendInput udp us st handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend cfg q.udp.host.ports q.udp.host.bootstrap row to_ entry loc sc data packet)
    (ran : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ tx' es waited met met' pay pay' at',
      UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardManyReadyAppend (udpMemOf udp) cfg q.udp.host.ports q.udp.host.bootstrap
        tracked slot row.tx tx' (pendingAtRow slot tagged) packet data.val
        es waited met met' pay pay' (udpReadySendMeta row to_ entry loc sc data at') ∧
      (∀ t ∈ tracked, t.KeptAhead (udpMemOf udp) us.udp.rows us'.udp.rows) ∧
      ColdWildcardManyResolvingBody (udpMemOf udp) cfg us'.udp
        { q with udp := { q.udp with sending := q.udp.sending ++ [packet.taken] }, pending := q.pending ++ [packet] }
        up n (tagged ++ [(slot, packet)]) tracked lookups refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨tx', wrote⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw table tag input ran
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (input.rowAt.symm.trans (rows.past _ _ slot body.count (Nat.le_of_not_lt past)))
  have w : UdpRowWritten (udpMemOf udp) us.udp us'.udp slot row { row with tx := tx' } :=
    ⟨wrote.udpFrame, wrote.rowCount, input.rowAt, wrote.rowAt, wrote.rowOther⟩
  obtain ⟨es, met, pay, queue⟩ := (body.fifo slot row inside input.rowAt).tx
  obtain ⟨at', waited, met', pay', length, view, keeps, reads, sent⟩ := wrote.appended storage ready queue.view
  have appended := queue.append_ready view length keeps reads sent
  refine ⟨tx', es, waited, met, met', pay, pay', at', wrote, appended, body.kept_ahead w queue.view view keeps, ?_⟩
  -- The same step on the table without the lookups, which are then put back.
  obtain ⟨p, cleared⟩ := UdpLookupsCleared.exists_ rows body.count (lookups := lookups)
    fun i sock => body.waiting
  obtain ⟨p', cleared', write⟩ := cleared.row_written rows w rfl
  have write : UdpRowWritten (udpMemOf udp) p p' slot ((lookups slot).clear row)
      { (lookups slot).clear row with tx := tx' } := by
    cases l : lookups slot <;> (rw [l] at write; exact write)
  have next := (body.ready rows cleared).append_ready inside write.read write.count write.written write.other
    ready.resolution (by rw [ColdWildcardLookup.clear_tx]; exact appended)
  rw [← write.fields] at next
  exact next.of_ready rows cleared' body.lookupHead

theorem coldWildcardResolving_send_ready_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    {hs : List UdpPullHistoryItem}
    (initial : history.At udp c₀ facts₀ n set)
    (table : UdpSocketTableInv udp set.udp) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (input : UdpReadySendInput udp set.udp st handle data to_ slot row entry loc sc)
    (accepted : ∀ q tagged, ColdWildcardManyResolvingState (udpMemOf udp) c₀ facts₀ n set.udp.udp
        history.base.events.ordinary history.base.events.pulls q tagged history.base.tracked history.lookups
        history.base.refusal →
      OrdinaryReadyAccepted facts₀ c₀ q row to_ entry loc sc data packet history.base.events.pulls hs)
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Ok (), us')) :
    ∃ q tagged tx' es waited met met' pay pay' at',
      ColdWildcardManyResolvingState (udpMemOf udp) c₀ facts₀ n set.udp.udp history.base.events.ordinary
        history.base.events.pulls q tagged history.base.tracked history.lookups history.base.refusal ∧
      UdpReadySendWriteback udp set.udp us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardManyReadyAppend (udpMemOf udp) (cfgWithLive c₀ q.live) q.res.udp.host.ports
        q.res.udp.host.bootstrap history.base.tracked slot row.tx tx' (pendingAtRow slot tagged) packet data.val
        es waited met met' pay pay' (udpReadySendMeta row to_ entry loc sc data at') ∧
      (∀ t ∈ history.base.tracked, t.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      ColdWildcardManyResolvingState (udpMemOf udp) c₀ facts₀ n us'.udp
        (history.base.events.ordinary ++ [nativeReadyTake facts₀ c₀ q packet]) (history.base.events.pulls ++ hs)
        (readyEnqueued q packet) (tagged ++ [(slot, packet)]) history.base.tracked history.lookups
        history.base.refusal ∧
      (history.next ⟨[nativeReadyTake facts₀ c₀ q packet], hs, []⟩ history.base.tracked history.base.refusal
        history.lookups []).At udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨named, logged, q, tagged, st⟩ := initial
  have given := accepted q tagged st
  obtain ⟨tx', es, waited, met, met', pay, pay', at', wrote, appended, ahead, body⟩ :=
    st.body.send_slice_ready_queued storage entriesLaw table tag input given.ready ran
  have runs := Rfc.Runs.snoc st.run
    (nativeReadyTake_step st.body.agrees given.ready.resolution given.fresh given.allowed)
  have error : us'.udp.send_error = set.udp.udp.send_error := by rw [wrote.udpFrame]
  have next : ColdWildcardManyResolvingState (udpMemOf udp) c₀ facts₀ n us'.udp
      (history.base.events.ordinary ++ [nativeReadyTake facts₀ c₀ q packet]) (history.base.events.pulls ++ hs)
      (readyEnqueued q packet) (tagged ++ [(slot, packet)]) history.base.tracked history.lookups
      history.base.refusal := by
    refine ⟨runs, given.history.kept st.kept runs, body.with_ups given.history.handles, fun free none_ p hp => ?_, fun free => st.lookupSound
        (error.symm.trans free)⟩
    rcases List.mem_append.mp hp with old | new
    · exact st.slotSound (error.symm.trans free) none_ p old
    · obtain rfl := List.mem_singleton.mp new
      rw [given.ready.resolution]; rfl
  refine ⟨q, tagged, tx', es, waited, met, met', pay, pay', at', st, wrote, appended, ahead, next,
    wrote.socketCount.trans named, ?_, _, _, next⟩
  change ColdWildcardLookupsLogged history.base.tracked history.lookups (history.log ++ [])
  rw [List.append_nil]; exact logged

#print axioms ColdWildcardManyResolvingBody.send_slice_ready_queued
#print axioms coldWildcardResolving_send_ready_of_run

end StackGlue.Poll
