import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmed
import StackProofs.Top.Glue.PollPublicTcpLoopbackCloseSpec
import StackProofs.Lemmas.StandardMessages

/-! # Native sweep and reuse with a wildcard rearmed listener -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "LoopbackState" => (AppVecState 7172#usize standardMessages BareIpLoopbackState)
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem cast_slot (row : U32) (index : Usize) (same : row.val = index.val) :
    UScalar.cast .Usize row = index := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq, same]

/-- The exact pre-sweep sockets after the final ACK delivered to the released row,
with the original native wildcard listener still in row 2. -/
structure LoopbackAnyListenerPreSweep (serverPort : U16) (fresh : sockets.TcpHandle)
    (listening : LoopbackTcpRow) (old client : sockets.TcpHandle) (ss : AppVecSockets) where
  closed : LoopbackTcpRow
  clientRow : LoopbackTcpRow
  leaving : sockets.TcpEntry
  clientEntry : sockets.TcpEntry
  rows : ss.tcp.host.rows = loopbackTcpRowsOf closed clientRow (some listening)
  entries : ss.tcp.entries.val =
    [leaving, clientEntry, loopbackRearmedListenerEntry fresh.tag serverPort]
  closedState : closed.incarnation.state = .Closed
  closedReports : closed.reports.pending = false
  closedReset : closed.reset = .None
  prepared : ss.tcp.host.prepared = .Nothing
  reports : ss.tcp.host.reports_owed = false
  now : ss.tcp.now = 0#u64
  touched : ss.tcp.touched = true
  room : ss.tcp.room_given = false
  pending : ss.tcp.pending = true
  count : ss.tcp.count = 2#usize
  leavingState : leaving.state = .Leaving
  leavingTag : leaving.tag = 0#u64
  oldTagNonzero : old.tag ≠ 0#u64
  generationFits : leaving.generation < core.num.U32.MAX
  oldSlot : old.row = 0#u32
  oldTag : sockets.tag_of ss.tcp.set leaving.generation = ok old.tag
  clientNamed : clientEntry.state = .Named
  clientSlot : client.row = 1#u32
  clientTag : client.tag = clientEntry.tag

/-- Exact terminal calls and storage readbacks for the three-slot case. -/
structure LoopbackAnyListenerSweepReuse (serverPort : U16) (fresh : sockets.TcpHandle)
    (listening : LoopbackTcpRow) (old client : sockets.TcpHandle) (ss : AppVecSockets)
    (start : LoopbackAnyListenerPreSweep serverPort fresh listening old client ss)
    (after : LoopbackState) where
  swept : AppVecSockets
  reused : AppVecSockets
  newHandle : sockets.TcpHandle
  sweepCall : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
    ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported), swept)
  pendingCleared : swept.tcp.pending = false
  sweptEntries : swept.tcp.entries.val =
    [{ start.leaving with state := .Free }, start.clientEntry,
      loopbackRearmedListenerEntry fresh.tag serverPort]
  oldAfterRelease : LoopbackStaleHandleRefusals ss old
  addCall : sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem swept =
    ok (.Ok newHandle, reused)
  reusedSlot : newHandle.row = old.row
  freshTag : newHandle.tag ≠ old.tag
  distinct : newHandle ≠ old
  newLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory reused.tcp newHandle =
    ok (.Ok 0#usize)
  oldAfterReuse : LoopbackStaleHandleRefusals reused old
  clientLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory reused.tcp client =
    ok (.Ok 1#usize)
  listenerLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory reused.tcp fresh =
    ok (.Ok 2#usize)
  listenerBound : listening.bound = .Any
  listenerRow : tcpRows.row reused.tcp.host.rows 2#usize = ok (some listening)
  listenerEntry : reused.tcp.entries.val[2]? = some (loopbackRearmedListenerEntry fresh.tag serverPort)
  rearmedRowUnchanged : tcpRows.row reused.tcp.host.rows 2#usize =
    tcpRows.row after.sockets.tcp.host.rows 2#usize
  rearmedEntryUnchanged : reused.tcp.entries.val[2]? = after.sockets.tcp.entries.val[2]?
  clientRow : tcpRows.row reused.tcp.host.rows 1#usize = ok (some start.clientRow)
  clientEntry : reused.tcp.entries.val[1]? = some start.clientEntry
  capacity : tcpRows.count reused.tcp.host.rows = ok 3#usize
  liveCount : reused.tcp.count = 3#usize
  generation : ∃ e, reused.tcp.entries.val[0]? = some e ∧
    e.generation.val = start.leaving.generation.val + 1

/-- Consume the exact third listener from the actual rearm and the reached
pre-sweep TCP state. Run native settling and add on slot zero, preserving
the unchanged native wildcard listener and both other occupants. -/
theorem bare_ip_loopback_any_listener_sweep_reuse
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (after : LoopbackState) (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow)
    (_rearm : sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem
      handshake.state.sockets handshake.listener =
        ok (.Ok (some handshake.fixture.server), after.sockets,
          { handshake.listener with row := some fresh }))
    (_same : after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev)
    (continuity : LoopbackReachedListenerContinuity handshake after listening)
    (freshSlot : fresh.row = 2#u32)
    (rearmedRow : tcpRows.row after.sockets.tcp.host.rows 2#usize = ok (some listening))
    (rearmedEntry : after.sockets.tcp.entries.val[2]? =
      some (loopbackRearmedListenerEntry fresh.tag serverPort))
    (ss : AppVecSockets)
    (start : LoopbackAnyListenerPreSweep serverPort fresh listening
      handshake.fixture.server handshake.fixture.client ss) :
    Nonempty (LoopbackAnyListenerSweepReuse serverPort fresh listening
      handshake.fixture.server handshake.fixture.client ss start after) := by
  let e2 := loopbackRearmedListenerEntry fresh.tag serverPort
  have entriesLaw : Machines.Storage.SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    fun v => ⟨v.slice, fun s => alloc.vec.Vec.mk s, rfl, rfl, fun _ _ => rfl⟩
  have oldCast : UScalar.cast .Usize handshake.fixture.server.row = 0#usize := by
    rw [start.oldSlot]
    exact cast_slot _ _ rfl
  have oldErr : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handshake.fixture.server =
      ok (.Err ()) := by
    apply tcpSockets_row_of_err_of_ne
      (show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries =
        ok ss.tcp.entries.slice from rfl)
    intro e h
    rw [oldCast] at h
    change ss.tcp.entries.val[0]? = _ at h
    rw [start.entries] at h
    have eq : start.leaving = e := Option.some.inj h
    subst e
    rw [start.leavingTag]
    exact Ne.symm start.oldTagNonzero
  have firstRow : tcpRows.row ss.tcp.host.rows 0#usize = ok (some start.closed) := by
    rw [start.rows]
    exact loopbackTcpRowsOf_row0 _ _ _
  have threeRows : tcpRows.count ss.tcp.host.rows = ok 3#usize := by
    rw [start.rows]
    exact loopbackTcpRowsOf_count _ _ _
  obtain ⟨resetHost, _, settle, _, _, countEq, other, _, _, _⟩ :=
    tcp_settle_closed_row_spec (tcp := vecTcpSocketsMemory) vecTcpStorageLaws
      firstRow start.closedState start.closedReports start.closedReset start.prepared
  have resetCount : tcpRows.count resetHost.rows = ok 3#usize := countEq.trans threeRows
  have otherRows : ∀ i, i ≠ 0#usize →
      tcpRows.row resetHost.rows i = tcpRows.row ss.tcp.host.rows i := other
  have nonzero : ss.tcp.count ≠ 0#usize := by rw [start.count]; decide
  have clientKept : start.clientEntry.state ≠ .Leaving := by
    rw [start.clientNamed]
    intro h
    cases h
  have listenerKept : ∀ e, some e2 = some e → e.state ≠ .Leaving := by
    intro e h
    cases Option.some.inj h
    intro impossible
    cases impossible
  obtain ⟨sweepCall, entries⟩ := finish_egress_poll_leaving_slot0_settles ss resetHost
    start.leaving start.clientEntry (some e2) start.touched start.room start.pending start.reports start.now
    nonzero threeRows resetCount start.entries start.leavingState clientKept listenerKept settle
  let free := { start.leaving with state := sockets.Use.Free }
  let swept : AppVecSockets := { ss with
    tcp := { ss.tcp with
      host := resetHost
      entries := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 0#usize (some free))
      touched := false, called := false, reported := false, pending := false }
    arrived_changed := false }
  have fits : swept.tcp.count.val < Usize.max := by
    change ss.tcp.count.val < Usize.max
    rw [start.count]
    scalar_tac
  obtain ⟨newHandle, reused, add, newZero, _, clientEntry, listenerEntry⟩ :=
    add_tcp_reuses_free_slot0 swept free start.clientEntry (some e2)
      resetCount entries rfl start.generationFits fits
  have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows vecTcpSocketsMemory swept.tcp = ok r →
      r.val ≤ U32.max := by
    intro r h
    unfold sockets.tcp.TcpSockets.rows Tcp.memory at h
    rw [Std.bind_ok] at h
    change tcpRows.count resetHost.rows = ok r at h
    rw [resetCount] at h
    have id := Library.ok_inj h
    rw [← id]
    scalar_tac
  have genPres : ∀ e, swept.tcp.entries.slice[UScalar.cast .Usize handshake.fixture.server.row]? = some e →
      e.generation = start.leaving.generation := by
    intro e he
    rw [oldCast] at he
    change swept.tcp.entries.val[0]? = _ at he
    have at0 : swept.tcp.entries.val[0]? = some free := by
      rw [show swept.tcp.entries.val = _ from entries]
      rfl
    have eq := Option.some.inj (he.symm.trans at0)
    cases eq
    rfl
  have same := newZero.trans start.oldSlot.symm
  obtain ⟨tag, distinct, newLive, oldNo, _⟩ :=
    socketSet_add_tcp_same_slot_reuse_fresh entriesLaw (ss := swept) rfl rowsLe start.oldTag genPres add same
  obtain ⟨_, _, hostEq, _, countEq, _, _, slot, es, oldEntry, newEntry,
    _, cast, atOld, atNew, _, _, _, _, increment, _, esRead, _, _, _⟩ :=
    socketSet_add_tcp_ok_spec entriesLaw rfl rowsLe add
  have slotZero : slot = 0#usize := by rw [cast, newZero]; exact cast_slot _ _ rfl
  have oldGen := genPres oldEntry (by rw [oldCast, ← slotZero]; exact atOld)
  have esEq : reused.tcp.entries.slice = es := Library.ok_inj esRead
  have outGen : ∃ e, reused.tcp.entries.val[0]? = some e ∧
      e.generation.val = start.leaving.generation.val + 1 := by
    refine ⟨newEntry, ?_, increment.trans (by rw [oldGen])⟩
    change reused.tcp.entries.slice.val[0]? = _
    rw [esEq]
    rw [slotZero] at atNew
    exact atNew
  have clientCast : UScalar.cast .Usize handshake.fixture.client.row = 1#usize := by
    rw [start.clientSlot]; exact cast_slot _ _ rfl
  have freshCast : UScalar.cast .Usize fresh.row = 2#usize := by rw [freshSlot]; exact cast_slot _ _ rfl
  have listenerEntry' := listenerEntry e2 rfl
  have keepRow : tcpRows.row reused.tcp.host.rows 2#usize = ok (some listening) := by
    rw [hostEq]
    change tcpRows.row resetHost.rows 2#usize = _
    rw [otherRows 2#usize (by decide), start.rows]
    exact loopbackTcpRowsOf_row2 _ _ _
  refine ⟨{
    swept, reused, newHandle, sweepCall, pendingCleared := rfl, sweptEntries := entries
    oldAfterRelease := loopbackStaleHandleRefusals_of_row_of_err oldErr
    addCall := add, reusedSlot := same, freshTag := tag, distinct
    newLive := by simpa only [newZero, cast_slot _ _ (show (0#u32).val = (0#usize).val from rfl)] using newLive
    oldAfterReuse := loopbackStaleHandleRefusals_of_row_of_err oldNo
    clientLive := row_of_at_entry clientCast clientEntry start.clientTag
    listenerLive := row_of_at_entry freshCast listenerEntry' rfl
    listenerBound := continuity.native.listeningBound
    listenerRow := keepRow, listenerEntry := listenerEntry'
    rearmedRowUnchanged := keepRow.trans rearmedRow.symm
    rearmedEntryUnchanged := listenerEntry'.trans rearmedEntry.symm
    clientRow := ?_, clientEntry
    capacity := hostEq ▸ ?_
    liveCount := ?_, generation := outGen }⟩
  · rw [hostEq]
    change tcpRows.row resetHost.rows 1#usize = _
    rw [otherRows 1#usize (by decide), start.rows]
    exact loopbackTcpRowsOf_row1 _ _ _
  · exact resetCount
  · apply UScalar.eq_of_val_eq
    change reused.tcp.count.val = 3
    rw [countEq, show swept.tcp.count = ss.tcp.count from rfl, start.count]
    rfl

#print axioms bare_ip_loopback_any_listener_sweep_reuse

end StackGlue.Poll
