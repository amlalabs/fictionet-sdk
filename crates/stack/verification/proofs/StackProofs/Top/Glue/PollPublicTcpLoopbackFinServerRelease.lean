import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinCloseHandle
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerClose
import StackProofs.Top.Glue.PollPublicTcpLoopbackCloseSpec
import StackProofs.Lemmas.StandardMessages

/-! The accepted server is closed and released before the reverse FIN poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native queued FIN remains on the released, orphaned CloseWait row. -/
def loopbackServerReleasedRow (server : LoopbackTcpRow) : LoopbackTcpRow :=
  { loopbackServerCloseRow server with orphaned := true }

/-- Exact row-zero socket-table entry before the queued FIN settles. -/
def loopbackServerLeavingEntry (entry : sockets.TcpEntry) : sockets.TcpEntry :=
  { entry with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }

/-- Recover the actual incarnation named by a successful native receive-name
lookup on the still-owned accepted entry. -/
theorem loopback_server_entry_opened_of_recv_name (ss : AppVecSockets) (entry : sockets.TcpEntry)
    (generation : U64) (entryAt : ss.tcp.entries.val[0]? = some entry)
    (named : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ss.tcp 0#usize =
      ok (.Ok { row := 0#usize, generation })) :
    entry.opened = some generation := by
  have view : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries =
      ok ss.tcp.entries.slice := rfl
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 0#usize = ok (some entry) := by
    change ok ss.tcp.entries.val[0]? = _
    rw [entryAt]
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at named
  rw [view, Std.bind_ok, get, Std.bind_ok] at named
  cases h : entry.opened <;> simp [h] at named ⊢
  exact named

/-- The public close followed by native SocketSet release, with the actual
arena and socket metadata used by the third TCP close poll. -/
structure LoopbackTcpServerCloseRelease (ss : AppVecSockets)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) where
  released : AppVecSockets
  close : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory ss.tcp handle =
    ok (.Ok (), (loopbackServerCloseSockets ss server client extra entry).tcp)
  release : sockets.SocketSet.release_tcp vecTcpSocketsMemory udpSockMem
    (loopbackServerCloseSockets ss server client extra entry) handle = ok (.Ok (), released)
  host : released.tcp.host = { ss.tcp.host with rows := loopbackTcpRowsOf (loopbackServerReleasedRow server) client extra }
  leaving : released.tcp.entries.val[0]? = some (loopbackServerLeavingEntry entry)
  otherEntries : ∀ slot : Usize, slot ≠ 0#usize →
    released.tcp.entries.val[slot.val]? = ss.tcp.entries.val[slot.val]?
  entryLength : released.tcp.entries.val.length = ss.tcp.entries.val.length
  tcpSet : released.tcp.set = ss.tcp.set
  count : released.tcp.count = core.num.Usize.saturating_sub ss.tcp.count 1#usize
  pending : released.tcp.pending = true
  input : released.tcp.input = true
  touched : released.tcp.touched = true
  called : released.tcp.called = true
  dueAt : released.tcp.due_at = 0#u64
  tcpNow : released.tcp.now = 0#u64
  room : released.tcp.room_given = false
  config : released.config_gen = ss.config_gen
  udp : released.udp = ss.udp
  udpQuiet : released.udp_quiet = ss.udp_quiet
  stale : LoopbackStaleHandleRefusals released handle

/-- Release the exact native accepted handle before the third public poll.
The FIN stays queued, with only row zero orphaned and its entry marked Leaving. -/
theorem loopback_native_server_close_release_after_second
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {packet : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (second : LoopbackTcpSecondClosePoll ifc ss packet receiver client extra)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : second.socketsAfter.tcp.entries.val[0]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory second.socketsAfter.tcp handle = ok (.Ok 0#usize))
    (tagNonzero : handle.tag ≠ 0#u64) (opened : entry.opened = some receiver.generation)
    (state : receiver.incarnation.state = .CloseWait) (owned : receiver.orphaned = false)
    (window : receiver.incarnation.send.window ≠ 0#u64)
    (noFin : receiver.incarnation.send.fin = .None) (empty : receiver.send_buffer.len = 0#usize)
    (reports : receiver.reports.pending = false) (rowNow : receiver.now = 0#u64) :
    Nonempty (LoopbackTcpServerCloseRelease second.socketsAfter handle entry
      (loopbackPureAckSentRow receiver) client extra) := by
  let before := second.socketsAfter
  let server := loopbackPureAckSentRow receiver
  let queued := loopbackServerCloseRow server
  let closed := loopbackServerCloseSockets before server client extra entry
  let closedEntry : sockets.TcpEntry := { entry with room := 0#usize }
  have close := loopback_native_server_close before server client extra handle entry second.rows
    entryAt lookup state owned window noFin empty reports second.clock second.tcpNow rowNow
  have afterCloseAt : closed.tcp.entries.slice[0#usize]? = some closedEntry :=
    slice_set_opt_some_getElem?_self before.tcp.entries.slice 0#usize closedEntry
      ((List.getElem?_eq_some_iff.mp entryAt).1)
  obtain ⟨entries, namedEntry, read, index, found, tag⟩ := tcpSockets_row_of_ok_iff.mp lookup
  have inputView : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.tcp.entries =
      ok before.tcp.entries.slice := rfl
  rw [inputView] at read
  cases Library.ok_inj read
  have actual : entry = namedEntry := Option.some.inj (entryAt.symm.trans found)
  subst namedEntry
  have closedLookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory closed.tcp handle = ok (.Ok 0#usize) :=
    tcpSockets_row_of_ok_iff.mpr ⟨closed.tcp.entries.slice, closedEntry, rfl, index, afterCloseAt, tag⟩
  have law : Machines.Storage.SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    fun v => ⟨v.slice, fun s => alloc.vec.Vec.mk s, rfl, rfl, fun _ _ => rfl⟩
  have rowRead : tcpRows.row closed.tcp.host.rows 0#usize = ok (some queued) :=
    loopbackTcpRowsOf_row0 queued client extra
  have clockBound : closed.tcp.now ≤ closed.tcp.host.clock := by
    change before.tcp.now ≤ before.tcp.host.clock
    rw [second.tcpNow, second.clock]
  have rowClockBound : closed.tcp.host.clock ≤ queued.now := by
    change before.tcp.host.clock ≤ receiver.now
    rw [second.clock, rowNow]
  obtain ⟨released, releasedRow, outEntries, release, rowEq, _, _, _, udp, tcpSet, count, pending, touched,
    called, config, room, host, view, length, _, others, stale, _, input, dueAt, tcpNow, entriesEq⟩ :=
    socketSet_release_tcp_closeWait_queued_with_writeback (tcp := vecTcpSocketsMemory) (udp := udpSockMem) (row := queued)
      vecTcpStorageLaws law tagNonzero closedLookup rfl afterCloseAt opened rowRead rfl owned rfl
  rw [effNow_idle clockBound, max_eq_right rowClockBound] at rowEq
  rw [effNow_idle clockBound] at host
  have sliceEq : released.tcp.entries.slice = outEntries := Library.ok_inj view
  have write := sliceEq.trans entriesEq
  have hostExact : released.tcp.host =
      { before.tcp.host with rows := loopbackTcpRowsOf (loopbackServerReleasedRow server) client extra } := by
    have changed := host (loopbackTcpRowsOf releasedRow client extra) (by
      obtain ⟨put, selected, updated⟩ := loopbackTcpRowsOf_row_mut0 queued client extra
      exact ⟨put, selected, updated _⟩)
    rw [rowEq] at changed
    have hostReports : closed.tcp.host.reports_owed = false := second.reports
    have rowReports : ({ queued with orphaned := true } : LoopbackTcpRow).reports.pending = false := reports
    rw [hostReports, rowReports] at changed
    change released.tcp.host = { before.tcp.host with
      rows := loopbackTcpRowsOf (loopbackServerReleasedRow server) client extra
      reports_owed := before.tcp.host.reports_owed }
    rw [show before.tcp.host.reports_owed = false from second.reports]
    exact changed
  refine ⟨{
    released, close, release, host := hostExact
    leaving := ?_
    otherEntries := ?_
    entryLength := ?_
    tcpSet, count, pending, input, touched, called, dueAt
    tcpNow := tcpNow.trans second.tcpNow
    room := room.trans second.room
    config, udp, udpQuiet := by
      have hRel := release
      unfold sockets.SocketSet.release_tcp at hRel
      rw [closedLookup, Std.bind_ok] at hRel
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hRel
      obtain ⟨ts, _, hRel⟩ := Library.bind_ok_inv hRel
      cases (Prod.mk.inj (Library.ok_inj hRel)).2
      rfl
    stale := loopbackStaleHandleRefusals_of_row_of_err stale }⟩
  · change released.tcp.entries.slice[0#usize]? = _
    rw [write]
    exact slice_set_opt_some_getElem?_self closed.tcp.entries.slice 0#usize
      (loopbackServerLeavingEntry entry) ((List.getElem?_eq_some_iff.mp afterCloseAt).1)
  · intro slot other
    change released.tcp.entries.slice[slot]? = _
    rw [sliceEq, others slot other]
    exact slice_set_opt_some_getElem?_ne before.tcp.entries.slice 0#usize slot closedEntry other.symm
  · change released.tcp.entries.slice.val.length = _
    rw [sliceEq]
    exact length.trans (by
      simp [closed, loopbackServerCloseSockets, Slice.length]
      rfl)

/-- Release replaces just the first entry of the same two- or three-slot table. -/
theorem LoopbackTcpServerCloseRelease.entries_of_list
    {ss : AppVecSockets} {handle : sockets.TcpHandle} {entry clientEntry : sockets.TcpEntry}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (release : LoopbackTcpServerCloseRelease ss handle entry server client extra)
    (extraEntry : Option sockets.TcpEntry) (entries : ss.tcp.entries.val = loopbackEntriesList entry clientEntry extraEntry) :
    release.released.tcp.entries.val = loopbackEntriesList (loopbackServerLeavingEntry entry) clientEntry extraEntry := by
  have length := release.entryLength.trans (congrArg List.length entries)
  apply List.ext_getElem?
  intro slot
  cases extraEntry <;> rcases slot with _ | _ | _ | i <;>
    simp only [loopbackEntriesList] at length ⊢
  all_goals first
    | exact release.leaving
    | exact (release.otherEntries 1#usize (by decide)).trans (by rw [entries]; rfl)
    | exact (release.otherEntries 2#usize (by decide)).trans (by rw [entries]; rfl)
    | rw [List.getElem?_eq_none (by simp at length; omega), List.getElem?_eq_none (by simp)]

#print axioms loopback_server_entry_opened_of_recv_name
#print axioms loopback_native_server_close_release_after_second
#print axioms LoopbackTcpServerCloseRelease.entries_of_list

end StackGlue.Poll
