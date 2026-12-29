import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackCloseSpec
import StackProofs.Top.Glue.PollPublicNetListenerAdd
import StackProofs.Lemmas.StandardMessages

/-! Native terminal sweep and same-slot reuse in either reached TCP arena. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The real terminal row and original socket entries immediately before the
final egress finish. A spare row is paired with its original live entry. -/
structure LoopbackTcpTerminalPreSweep (ss : AppVecSockets) (old client : sockets.TcpHandle)
    (spare : Option (LoopbackTcpRow × sockets.TcpEntry)) where
  closed : LoopbackTcpRow
  clientRow : LoopbackTcpRow
  leaving : sockets.TcpEntry
  clientEntry : sockets.TcpEntry
  rows : ss.tcp.host.rows = loopbackTcpRowsOf closed clientRow (spare.map Prod.fst)
  entries : ss.tcp.entries.val = loopbackEntriesList leaving clientEntry (spare.map Prod.snd)
  closedState : closed.incarnation.state = .Closed
  closedReports : closed.reports.pending = false
  closedReset : closed.reset = .None
  prepared : ss.tcp.host.prepared = .Nothing
  reports : ss.tcp.host.reports_owed = false
  now : ss.tcp.now = 0#u64
  touched : ss.tcp.touched = true
  room : ss.tcp.room_given = false
  pending : ss.tcp.pending = true
  count : ss.tcp.count.val = 1 + spare.toList.length
  leavingState : leaving.state = .Leaving
  leavingTag : leaving.tag = 0#u64
  oldTagNonzero : old.tag ≠ 0#u64
  generationFits : leaving.generation < core.num.U32.MAX
  oldSlot : old.row = 0#u32
  oldTag : sockets.tag_of ss.tcp.set leaving.generation = ok old.tag
  clientNamed : clientEntry.state = .Named
  clientSlot : client.row = 1#u32
  clientTag : client.tag = clientEntry.tag
  spareKept : ∀ e, spare.map Prod.snd = some e → e.state ≠ .Leaving

/-- Exact finish and allocation calls with native continuity of the live slots. -/
structure LoopbackTcpTerminalReuse {ss : AppVecSockets} {old client : sockets.TcpHandle}
    {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    (start : LoopbackTcpTerminalPreSweep ss old client spare) where
  swept : AppVecSockets
  reused : AppVecSockets
  handle : sockets.TcpHandle
  sweep : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
    ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported), swept)
  pendingCleared : swept.tcp.pending = false
  sweptEntries : swept.tcp.entries.val =
    loopbackEntriesList { start.leaving with state := .Free } start.clientEntry (spare.map Prod.snd)
  add : sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem swept = ok (.Ok handle, reused)
  sameSlot : handle.row = old.row
  freshTag : handle.tag ≠ old.tag
  distinct : handle ≠ old
  live : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory reused.tcp handle = ok (.Ok 0#usize)
  oldBefore : LoopbackStaleHandleRefusals ss old
  oldAfter : LoopbackStaleHandleRefusals reused old
  clientLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory reused.tcp client = ok (.Ok 1#usize)
  clientRow : tcpRows.row reused.tcp.host.rows 1#usize = ok (some start.clientRow)
  clientEntry : reused.tcp.entries.val[1]? = some start.clientEntry
  spareRow : ∀ row entry, spare = some (row, entry) →
    tcpRows.row reused.tcp.host.rows 2#usize = ok (some row)
  spareEntry : ∀ row entry, spare = some (row, entry) → reused.tcp.entries.val[2]? = some entry
  capacity : tcpRows.count reused.tcp.host.rows = ok (loopbackEntriesCount (spare.map Prod.snd))
  count : reused.tcp.count.val = 2 + spare.toList.length
  generation : ∃ entry, reused.tcp.entries.val[0]? = some entry ∧
    entry.generation.val = start.leaving.generation.val + 1

private theorem cast_slot (row : U32) (index : Usize) (same : row.val = index.val) :
    UScalar.cast .Usize row = index := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq, same]

private theorem one_below_usize_max : (1#usize : Usize).val < Usize.max := by scalar_tac
private theorem two_below_usize_max : (2#usize : Usize).val < Usize.max := by scalar_tac

/-- Run the native Leaving sweep and allocate the same real free slot. The
original client and optional listener remain in their actual rows. -/
theorem bare_ip_loopback_tcp_terminal_reuse
    {ss : AppVecSockets} {old client : sockets.TcpHandle}
    {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    (start : LoopbackTcpTerminalPreSweep ss old client spare) :
    Nonempty (LoopbackTcpTerminalReuse start) := by
  let extra := spare.map Prod.snd
  have entriesLaw : Machines.Storage.SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    fun v => ⟨v.slice, fun s => alloc.vec.Vec.mk s, rfl, rfl, fun _ _ => rfl⟩
  have oldCast : UScalar.cast .Usize old.row = 0#usize := by
    rw [start.oldSlot]
    exact cast_slot _ _ rfl
  have firstEntry (e₀ : sockets.TcpEntry) :
      (loopbackEntriesList e₀ start.clientEntry extra)[0]? = some e₀ := by
    cases spare <;> rfl
  have oldErr : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp old = ok (.Err ()) := by
    apply tcpSockets_row_of_err_of_ne
      (show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries =
        ok ss.tcp.entries.slice from rfl)
    intro e found
    rw [oldCast] at found
    change ss.tcp.entries.val[0]? = _ at found
    rw [start.entries, firstEntry start.leaving] at found
    obtain rfl := Option.some.inj found
    rw [start.leavingTag]
    exact Ne.symm start.oldTagNonzero
  have atZero : tcpRows.row ss.tcp.host.rows 0#usize = ok (some start.closed) := by
    rw [start.rows]
    exact loopbackTcpRowsOf_row0 _ _ _
  have rowCount : tcpRows.count ss.tcp.host.rows = ok (loopbackEntriesCount extra) := by
    rw [start.rows, loopbackTcpRowsOf_count]
    cases spare <;> rfl
  obtain ⟨resetHost, _, settle, _, _, sameCount, keptRows, _, _, _⟩ :=
    tcp_settle_closed_row_spec (tcp := vecTcpSocketsMemory) vecTcpStorageLaws
      atZero start.closedState start.closedReports start.closedReset start.prepared
  have resetCount : tcpRows.count resetHost.rows = ok (loopbackEntriesCount extra) :=
    sameCount.trans rowCount
  have otherRows : ∀ i, i ≠ 0#usize →
      tcpRows.row resetHost.rows i = tcpRows.row ss.tcp.host.rows i := keptRows
  have nonzero : ss.tcp.count ≠ 0#usize := by
    intro zero
    have count := start.count
    rw [zero] at count
    cases spare <;> contradiction
  have clientKept : start.clientEntry.state ≠ .Leaving := by
    rw [start.clientNamed]
    intro eq
    cases eq
  obtain ⟨sweep, sweptEntries⟩ := finish_egress_poll_leaving_slot0_settles ss resetHost
    start.leaving start.clientEntry extra start.touched start.room start.pending start.reports start.now
    nonzero rowCount resetCount start.entries start.leavingState clientKept start.spareKept settle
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
    cases spare
    · exact one_below_usize_max
    · exact two_below_usize_max
  obtain ⟨handle, reused, add, newZero, _, clientEntry, spareEntry⟩ :=
    add_tcp_reuses_free_slot0 swept free start.clientEntry extra
      resetCount sweptEntries rfl start.generationFits fits
  have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows vecTcpSocketsMemory swept.tcp = ok r →
      r.val ≤ U32.max := by
    intro r h
    unfold sockets.tcp.TcpSockets.rows Tcp.memory at h
    rw [Std.bind_ok] at h
    change tcpRows.count resetHost.rows = ok r at h
    rw [resetCount] at h
    have same := Library.ok_inj h
    rw [← same]
    cases spare
    · change (2#usize : Usize).val ≤ U32.max
      scalar_tac
    · change (3#usize : Usize).val ≤ U32.max
      scalar_tac
  have genPres : ∀ e, swept.tcp.entries.slice[UScalar.cast .Usize old.row]? = some e →
      e.generation = start.leaving.generation := by
    intro e found
    rw [oldCast] at found
    change swept.tcp.entries.val[0]? = _ at found
    rw [sweptEntries, firstEntry free] at found
    cases Option.some.inj found
    rfl
  have same := newZero.trans start.oldSlot.symm
  obtain ⟨tag, distinct, live, stale, _⟩ :=
    socketSet_add_tcp_same_slot_reuse_fresh entriesLaw (ss := swept) rfl rowsLe start.oldTag genPres add same
  obtain ⟨_, _, hostEq, _, newCount, _, _, slot, es, oldEntry, newEntry,
    _, cast, atOld, atNew, _, _, _, _, increment, _, esRead, _, _, _⟩ :=
    socketSet_add_tcp_ok_spec entriesLaw rfl rowsLe add
  have slotZero : slot = 0#usize := by rw [cast, newZero]; exact cast_slot _ _ rfl
  have oldGen := genPres oldEntry (by rw [oldCast, ← slotZero]; exact atOld)
  have esEq : reused.tcp.entries.slice = es := Library.ok_inj esRead
  have generation : ∃ e, reused.tcp.entries.val[0]? = some e ∧
      e.generation.val = start.leaving.generation.val + 1 := by
    refine ⟨newEntry, ?_, increment.trans (by rw [oldGen])⟩
    change reused.tcp.entries.slice.val[0]? = _
    rw [esEq]
    rw [slotZero] at atNew
    exact atNew
  have clientCast : UScalar.cast .Usize client.row = 1#usize := by
    rw [start.clientSlot]
    exact cast_slot _ _ rfl
  refine ⟨{
    swept, reused, handle, sweep, pendingCleared := rfl, sweptEntries, add
    sameSlot := same, freshTag := tag, distinct
    live := by simpa only [newZero, cast_slot _ _ (show (0#u32).val = (0#usize).val from rfl)] using live
    oldBefore := loopbackStaleHandleRefusals_of_row_of_err oldErr
    oldAfter := loopbackStaleHandleRefusals_of_row_of_err stale
    clientLive := row_of_at_entry clientCast clientEntry start.clientTag
    clientRow := ?_, clientEntry
    spareRow := ?_, spareEntry := fun row entry eq => spareEntry entry (by simp [extra, eq])
    capacity := hostEq ▸ resetCount
    count := ?_, generation }⟩
  · rw [hostEq]
    change tcpRows.row resetHost.rows 1#usize = _
    rw [otherRows 1#usize (by decide), start.rows]
    exact loopbackTcpRowsOf_row1 _ _ _
  · intro row entry eq
    rw [hostEq]
    change tcpRows.row resetHost.rows 2#usize = _
    have rowEq : spare.map Prod.fst = some row := congrArg (Option.map Prod.fst) eq
    rw [otherRows 2#usize (by decide), start.rows, rowEq]
    exact loopbackTcpRowsOf_row2 _ _ _
  · rw [newCount, show swept.tcp.count = ss.tcp.count from rfl, start.count]
    omega

#print axioms bare_ip_loopback_tcp_terminal_reuse

/-- The final quiet TCP egress iteration advances socket bookkeeping before
the native finish call sees the already drained close report. -/
def loopbackTerminalFinishInput (postPull : AppVecSockets) : AppVecSockets :=
  { postPull with tcp := { postPull.tcp with now := 0#u64, input := false, touched := true } }

/-- The fifth actual close poll returns the swept sockets. The subsequent
native allocation consumes precisely that poll result. -/
structure LoopbackTcpFifthCloseReuse
    (ifc : ifaceOn! lm 7172#usize standardMessages) (ss postPull : AppVecSockets)
    (packet : Slice U8) (old client : sockets.TcpHandle)
    (spare : Option (LoopbackTcpRow × sockets.TcpEntry))
    (start : LoopbackTcpTerminalPreSweep (loopbackTerminalFinishInput postPull) old client spare) where
  reuse : LoopbackTcpTerminalReuse start
  poll : iface.InterfaceOf.poll lm.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[packet], none⟩ ss =
      ok (.SocketStateChanged, ifc, ⟨[], none⟩, reuse.swept)

/-- Assemble the fifth public poll from its exact native receive/pull,
quiescent scheduler, and the same native terminal finish and allocation. -/
theorem bare_ip_loopback_tcp_fifth_close_poll_and_reuse
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss received postPull : AppVecSockets}
    {packet : Slice U8} {old client : sockets.TcpHandle}
    {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    (prePull : iface.InterfaceOf.pull_phase lm.mem vecTcpSocketsMemory udpSockMem ifc
      (tableClocked ss 0#u64) = ok (true, ifc, tableClocked ss 0#u64))
    (receive : iface.ingress.InterfaceOf.receive_frames true false lm.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[packet], none⟩ (tableClocked ss 0#u64) =
        ok (true, ifc, ⟨[], none⟩, received))
    (pull : iface.InterfaceOf.pull_phase lm.mem vecTcpSocketsMemory udpSockMem ifc received =
      ok (true, ifc, postPull))
    (due : postPull.tcp.due_at = 0#u64) (input : postPull.tcp.input = true)
    (prepare : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory postPull.tcp.host 0#u64 = ok (none, postPull.tcp.host))
    (quiet : BareIpLoopbackStackQuiet ifc.stack)
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (config : ss.config_gen = ifc.stack.config_gen) (fine : ss.tcp.host.micros = 0#u64)
    (start : LoopbackTcpTerminalPreSweep (loopbackTerminalFinishInput postPull) old client spare) :
    Nonempty (LoopbackTcpFifthCloseReuse ifc ss postPull packet old client spare start) := by
  obtain ⟨reuse⟩ := bare_ip_loopback_tcp_terminal_reuse start
  have finish := bare_ip_loopback_egress_quiet_multi ifc postPull reuse.swept _
    quiet due input start.reports prepare reuse.sweep
  exact ⟨⟨reuse, bare_ip_loopback_poll_synced ifc ifc ifc ifc ⟨[packet], none⟩ ⟨[], none⟩ ⟨[], none⟩
    ss _ received postPull reuse.swept true true .SocketStateChanged quiet now changed config fine prePull receive pull finish⟩⟩

#print axioms bare_ip_loopback_tcp_fifth_close_poll_and_reuse

end StackGlue.Poll
