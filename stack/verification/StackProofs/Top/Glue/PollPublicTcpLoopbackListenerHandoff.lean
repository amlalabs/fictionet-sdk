import StackProofs.Top.Glue.PollPublicNetListenerAccept
import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev udpMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private abbrev LoopbackTcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec Owed)

private theorem tcp_entry_read (ts : LoopbackTcpSockets) (i : Usize)
    (entry : sockets.TcpEntry) (h : ts.entries.slice.val[i.val]? = some entry) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) ts.entries.slice i =
      ok (some entry) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get]
  change ok ts.entries.slice.val[i.val]? = _
  rw [h]

private theorem row_status_reads (ts : LoopbackTcpSockets) (i : Usize) (row : LoopbackTcpRow)
    (hRow : tcpRows.row ts.host.rows i = ok (some row))
    (fits : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer) :
    ∃ (maySend mayRecv canSend ready : Bool),
      stream.Tcp.row_may_send vecTcpMemory ts.host i = ok maySend ∧
      stream.Tcp.row_may_recv vecTcpMemory ts.host i = ok mayRecv ∧
      stream.Tcp.row_can_send vecTcpMemory ts.host i = ok canSend ∧
      stream.Tcp.row_ready vecTcpMemory ts.host i = ok ready := by
  have room : ∃ n, ring.Ring.room bRef bMut row.send_buffer = ok n := by
    rw [TcpEffect.room_lawful (bufLaw vecTcpStorageLaws)]
    obtain ⟨n, run, _⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := Slice.len ((bufLaw vecTcpStorageLaws).view row.send_buffer.storage))
        (y := row.send_buffer.len) (by rw [Slice.len_val]; exact fits.2.1))
    exact ⟨n, run⟩
  obtain ⟨n, room⟩ := room
  have sends : ∃ b, stream.Tcp.row_may_send vecTcpMemory ts.host i = ok b := by
    unfold stream.Tcp.row_may_send
    rw [hRow, Std.bind_ok]
    cases hState : row.incarnation.state <;> cases hFin : row.incarnation.send.fin <;>
      simp only [hState, hFin, Std.bind_ok] <;> exact ⟨_, rfl⟩
  have receives : ∃ b, stream.Tcp.row_may_recv vecTcpMemory ts.host i = ok b := by
    unfold stream.Tcp.row_may_recv
    rw [hRow, Std.bind_ok]
    cases hState : row.incarnation.state <;>
      simp only [hState, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn] <;> exact ⟨_, rfl⟩
  have hasRoom : ∃ b, stream.Tcp.row_can_send vecTcpMemory ts.host i = ok b := by
    unfold stream.Tcp.row_can_send
    rw [hRow, Std.bind_ok]
    cases hState : row.incarnation.state <;> cases hFin : row.incarnation.send.fin <;>
      simp only [hState, hFin, room, Std.bind_ok] <;> exact ⟨_, rfl⟩
  have readable : ∃ b, stream.Tcp.row_ready vecTcpMemory ts.host i = ok b := by
    unfold stream.Tcp.row_ready
    rw [hRow, Std.bind_ok]
    by_cases hasData : row.recv_buffer.len > 0#usize
    · cases hState : row.incarnation.state <;>
        simp only [hState, hasData, ↓reduceIte, Std.bind_ok] <;> exact ⟨_, rfl⟩
    · simp only [hasData, ↓reduceIte]
      exact ⟨false, rfl⟩
  obtain ⟨_, hs⟩ := sends
  obtain ⟨_, hr⟩ := receives
  obtain ⟨_, hc⟩ := hasRoom
  obtain ⟨_, hd⟩ := readable
  exact ⟨_, _, _, _, hs, hr, hc, hd⟩

/-- Native status on a reached public handle reads the exact selected row.
The wrapper's state is always the state reported by the layer for that slot. -/
theorem loopback_tcp_status_of_reached_row
    (ts : LoopbackTcpSockets) (handle : sockets.TcpHandle) (i : Usize)
    (row : LoopbackTcpRow) (entry : sockets.TcpEntry) (expected : sockets.tcp.State)
    (handleRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts handle = ok (.Ok i))
    (hRow : tcpRows.row ts.host.rows i = ok (some row))
    (hEntry : ts.entries.slice.val[i.val]? = some entry)
    (state : (do let native ← tcp_state_of row.incarnation.state
                 sockets.tcp.state_of native) = ok expected)
    (fits : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer) :
    ∃ status, sockets.tcp.TcpSockets.status vecTcpSocketsMemory ts handle = ok (.Ok status) ∧
      status.state = expected := by
  have nameRun : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory ts i =
      ok (entry.opened.map (fun generation => ({ row := i, generation := generation } :
        fictionet_interface_streams.tcp.TcpName))) := by
    unfold sockets.tcp.TcpSockets.name_at
    have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
        ok ts.entries.slice := rfl
    simp only [read, Std.bind_ok, tcp_entry_read ts i entry hEntry]
    cases entry.opened <;> rfl
  have hMem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
  have stateAt : sockets.tcp.TcpSockets.state_at vecTcpSocketsMemory ts i = ok expected := by
    unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
    simp only [hMem, hRow, Std.bind_ok]
    exact state
  have listen : ∃ endpoint, sockets.tcp.TcpSockets.listened_at vecTcpSocketsMemory ts i expected =
      ok endpoint := by
    have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
        ok ts.entries.slice := rfl
    unfold sockets.tcp.TcpSockets.listened_at
    cases expected <;>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, read, tcp_entry_read ts i entry hEntry] <;>
      exact ⟨_, rfl⟩
  obtain ⟨endpoint, listen⟩ := listen
  obtain ⟨maySend, mayRecv, canSend, ready, sendRead, recvRead, roomRead, readyRead⟩ :=
    row_status_reads ts i row hRow fits
  have layer : ∀ gen, ∃ opt, stream.Tcp.status vecTcpMemory ts.host ⟨i, gen⟩ = ok opt := by
    intro gen
    unfold stream.Tcp.status
    simp only [hRow, Std.bind_ok, conn.Conn.matches_name_eq]
    by_cases current : row.orphaned = false ∧ row.generation = gen
    · obtain ⟨opt, tcpStatus, _⟩ := TcpLayerTopHandshakeSpecs.tcp_status_of_spec vecTcpStorageLaws row fits
      exact ⟨opt, by simpa [Std.bind_ok, current] using tcpStatus⟩
    · exact ⟨none, by simp [Std.bind_ok, current]⟩
  unfold sockets.tcp.TcpSockets.status
  simp only [handleRow, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  unfold sockets.tcp.TcpSockets.status_at
  simp only [stateAt, Std.bind_ok, nameRun, hMem]
  cases hOpened : entry.opened with
  | none =>
      cases expected <;>
        simp only [Option.map_none, Std.bind_ok, Std.uncurry_apply_pair, sendRead, recvRead,
          roomRead, readyRead, listen, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, rfl, rfl⟩
  | some gen =>
      obtain ⟨opt, read⟩ := layer gen
      rw [Option.map_some]
      simp only [read, Std.bind_ok, Std.uncurry_apply_pair]
      cases opt <;> cases expected <;>
        simp only [Std.bind_ok, Std.uncurry_apply_pair, sendRead, recvRead, roomRead, readyRead,
          listen, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, rfl, rfl⟩

private theorem row_of_named_entry (ts : LoopbackTcpSockets) (handle : sockets.TcpHandle)
    (i : Usize) (entry : sockets.TcpEntry)
    (hCast : UScalar.cast .Usize handle.row = i)
    (hEntry : ts.entries.slice.val[i.val]? = some entry) (tag : entry.tag = handle.tag) :
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts handle = ok (.Ok i) := by
  unfold sockets.tcp.TcpSockets.row_of
  simp only [lift, Std.bind_ok, hCast]
  have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice := rfl
  rw [read, Std.bind_ok]
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice i = ok (some entry) := by
    change ok ts.entries.slice.val[i.val]? = _
    rw [hEntry]
  simp only [get, Std.bind_ok, tag, ite_eq_left rfl, ite_true]

private theorem rows_call (ts : LoopbackTcpSockets) (n : Usize)
    (count : tcpRows.count ts.host.rows = ok n) :
    sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ts = ok n := by
  unfold sockets.tcp.TcpSockets.rows Tcp.memory
  simp only [Std.bind_ok]
  exact count

private theorem add_loop_skip_named (entries : alloc.vec.Vec sockets.TcpEntry)
    (count : Usize) (set : U32) (limit i next : Usize) (entry : sockets.TcpEntry)
    (inside : i < limit) (get : entries.slice.val[i.val]? = some entry)
    (named : entry.state = .Named) (incr : i + 1#usize = ok next) :
    sockets.tcp.TcpSockets.add_loop vecTcpSocketsMemory entries count set limit i =
      sockets.tcp.TcpSockets.add_loop vecTcpSocketsMemory entries count set limit next := by
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut entries =
      ok (entries.slice, alloc.vec.Vec.mk) := rfl
  have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      entries.slice i = ok (some entry, fun x => entries.slice.set_opt i x) := by
    change ok (entries.slice.val[i.val]?, fun x => entries.slice.set_opt i x) = _
    rw [get]
  have same : entries.slice.set_opt i (some entry) = entries.slice := by
    apply Slice.ext
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp get
    subst entry
    exact List.set_getElem_self hi
  conv_lhs => rw [sockets.tcp.TcpSockets.add_loop]
  simp only [inside, ↓reduceIte, write, Std.bind_ok, Std.uncurry_apply_pair, entryMut, Prod.casesOn,
    named, Bool.false_eq_true, incr, same]

/-- A fully occupied reached two-row TCP table refuses a replacement listener.
The translated allocation call leaves the complete socket set untouched. -/
theorem loopback_add_tcp_full_of_two_named (ss : AppVecSockets)
    (server client : LoopbackTcpRow) (first second : sockets.TcpEntry)
    (hRows : ss.tcp.host.rows = loopbackTwoTcpRows server client)
    (entries : ss.tcp.entries.slice.val = [first, second])
    (firstNamed : first.state = .Named) (secondNamed : second.state = .Named) :
    sockets.SocketSet.add_tcp vecTcpSocketsMemory udpMem ss = ok (.Err (), ss) := by
  have count : tcpRows.count ss.tcp.host.rows = ok 2#usize := by
    rw [hRows]
    exact loopback_row_count server client
  have firstRead : ss.tcp.entries.slice.val[(0#usize : Usize).val]? = some first := by
    rw [entries]; rfl
  have secondRead : ss.tcp.entries.slice.val[(1#usize : Usize).val]? = some second := by
    rw [entries]; rfl
  have loop0 := add_loop_skip_named ss.tcp.entries ss.tcp.count ss.tcp.set 2#usize
    0#usize 1#usize first (by decide) firstRead firstNamed
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  have loop1 := add_loop_skip_named ss.tcp.entries ss.tcp.count ss.tcp.set 2#usize
    1#usize 2#usize second (by decide) secondRead secondNamed
      (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  have last : sockets.tcp.TcpSockets.add_loop vecTcpSocketsMemory ss.tcp.entries ss.tcp.count ss.tcp.set
      2#usize 2#usize = ok (.Err (), ss.tcp.entries, ss.tcp.count) := by
    rw [sockets.tcp.TcpSockets.add_loop, ite_eq_right (lt_irrefl _)]
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add
  simp only [rows_call ss.tcp 2#usize count, Std.bind_ok, loop0, loop1, last,
    Std.uncurry_apply_pair, Prod.casesOn]

/-- Accept the reached established server through the full listener handoff
branch, preserving the socket set and returning the original live stream.
The listener is unarmed because both slots are named. -/
theorem bare_ip_loopback_tcp_listener_handoff_full {D : Type} (driver : device.Device D)
    (before : AppVecState 7172#usize 6000#usize D) (listener : NetListenerState)
    (serverHandle : sockets.TcpHandle) (server client : LoopbackTcpRow)
    (first second : sockets.TcpEntry)
    (hListener : listener.row = some serverHandle)
    (hIndex : serverHandle.row = 0#u32) (hTag : first.tag = serverHandle.tag)
    (hRows : before.sockets.tcp.host.rows = loopbackTwoTcpRows server client)
    (entries : before.sockets.tcp.entries.slice.val = [first, second])
    (firstNamed : first.state = .Named) (secondNamed : second.state = .Named)
    (established : server.incarnation.state = .Established)
    (fits : RingWf (bufLaw vecTcpStorageLaws) server.send_buffer) :
    NetListenerAcceptBranch driver vecTcpSocketsMemory udpMem listener before
      { listener with row := none } before (.ok (some serverHandle)) := by
  have getEntry : before.sockets.tcp.entries.slice.val[(0#usize : Usize).val]? = some first := by
    rw [entries]; rfl
  have cast : UScalar.cast .Usize serverHandle.row = 0#usize := by
    rw [hIndex]
    exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  have getHandle := row_of_named_entry before.sockets.tcp serverHandle 0#usize first cast getEntry hTag
  have getRow : tcpRows.row before.sockets.tcp.host.rows 0#usize = ok (some server) := by
    rw [hRows, loopback_row_at]; rfl
  have nativeState : (do let native ← tcp_state_of server.incarnation.state
                         sockets.tcp.state_of native) = ok .Established := by
    simp only [established, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]
  obtain ⟨status, queried, openedState⟩ := loopback_tcp_status_of_reached_row before.sockets.tcp
    serverHandle 0#usize server first .Established getHandle getRow getEntry nativeState fits
  exact .handoffFullUnarmed hListener queried (by rw [openedState]; simp [isAcceptedTcpState])
    (.full (loopback_add_tcp_full_of_two_named before.sockets server client first second
      hRows entries firstNamed secondNamed) rfl rfl)

#print axioms loopback_add_tcp_full_of_two_named
#print axioms bare_ip_loopback_tcp_listener_handoff_full

#print axioms loopback_tcp_status_of_reached_row

end StackGlue.Poll
