import ClockEndProofs
import StackProofs.Effect.Sockets.SynAcknowledged
import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollPublicNetAcceptOne
import StackProofs.Top.Glue.PollPublicTcpLoopbackAdd
import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import StackProofs.Top.Glue.PollPublicUdpLifecycleConcreteSetup
import StackProofs.Top.Glue.PollTcpStateAtRow
import TcpLayer.Top.Calls.NamesLeft
import TcpLayer.Top.Calls.Status

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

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
    exact ⟨_, tcp_row_ready_eq hRow⟩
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
  have sizes := tcpSockets_buffer_sizes (tcp := vecTcpSocketsMemory) (table := ts) vecTcpStorageLaws hRow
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
    by_cases named : (row.generation = gen ∧ row.orphaned = false) ∧ row.incarnation.state ≠ .Closed
    · obtain ⟨status, run, _⟩ := TcpTop.status_live vecTcpStorageLaws (nm := ⟨i, gen⟩) hRow named.1 named.2 fits.2.1
      exact ⟨_, run⟩
    · exact ⟨_, TcpTop.status_none (nm := ⟨i, gen⟩) hRow fun held same owned =>
        by_contra fun open_ => named (by cases same; exact ⟨owned, open_⟩)⟩
  unfold sockets.tcp.TcpSockets.status
  simp only [handleRow, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  unfold sockets.tcp.TcpSockets.status_at
  simp only [stateAt, Std.bind_ok, nameRun, hMem]
  cases hOpened : entry.opened with
  | none =>
      cases expected <;>
        simp only [Option.map_none, Std.bind_ok, Std.uncurry_apply_pair, tcp_row_unread_eq hRow, sendRead, recvRead,
          roomRead, readyRead, sizes, listen, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, rfl, rfl⟩
  | some gen =>
      obtain ⟨opt, read⟩ := layer gen
      rw [Option.map_some]
      simp only [read, Std.bind_ok, Std.uncurry_apply_pair]
      cases opt <;> cases expected <;>
        simp only [Std.bind_ok, Std.uncurry_apply_pair, tcp_row_unread_eq hRow, sendRead, recvRead, roomRead, readyRead,
          sizes, listen, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, rfl, rfl⟩

theorem row_of_named_entry (ts : LoopbackTcpSockets) (handle : sockets.TcpHandle)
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

/-- A fully occupied reached two-row TCP table refuses a replacement listener.
The translated allocation call leaves the complete socket set untouched. -/
theorem loopback_add_tcp_full_of_two_named (ss : AppVecSockets)
    (server client : LoopbackTcpRow) (first second : sockets.TcpEntry)
    (hRows : ss.tcp.host.rows = loopbackTwoTcpRows server client)
    (entries : ss.tcp.entries.slice.val = [first, second])
    (firstNamed : first.state = .Named) (secondNamed : second.state = .Named) :
    sockets.SocketSet.add_tcp vecTcpSocketsMemory udpMem ss loopbackTcpBuffers = ok (.Err (), ss) := by
  have count : tcpRows.count ss.tcp.host.rows = ok 2#usize := by
    rw [hRows]
    exact loopback_row_count server client
  refine StackEffect.add_tcp_full vecTcpStorageLaws rfl (es := ss.tcp.entries.slice) rfl
    ((StackEffect.tcpSockets_rows_eq ss.tcp).trans count) fun i inside => ?_
  rw [slice_getElem?_eq_val, entries]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp inside) with is | is <;> rw [is]
  · exact ⟨first, rfl, by rw [firstNamed]; exact nofun⟩
  · exact ⟨second, rfl, by rw [secondNamed]; exact nofun⟩

/-- An entry that no other follows is in no list: taking it out changes nothing. -/
private theorem alone_unlinked {ts : LoopbackTcpSockets} {handle : sockets.TcpHandle} {i : Usize} {entry : sockets.TcpEntry}
    (found : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts handle = ok (.Ok i))
    (here : ts.entries.slice.val[i.val]? = some entry) (alone : entry.next = none) :
    sockets.tcp_calls.TcpSockets.next_of vecTcpSocketsMemory ts handle = ok none ∧
      sockets.tcp_calls.TcpSockets.set_next vecTcpSocketsMemory ts handle none = ok ts := by
  have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice := rfl
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries =
      ok (ts.entries.slice, alloc.vec.Vec.mk) := rfl
  have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) ts.entries.slice i =
      ok (some entry, fun x => ts.entries.slice.set_opt i x) := by
    change ok (ts.entries.slice.val[i.val]?, _) = _
    rw [here]
  have same_ : ts.entries.slice.set_opt i (some { entry with next := none }) = ts.entries.slice := by
    apply Slice.ext
    rw [Slice.set_opt_val_eq, list_set_opt_some, ← alone]
    obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp here
    rw [← is, List.set_getElem_self]
  constructor
  · simp only [sockets.tcp_calls.TcpSockets.next_of, found, read, tcp_entry_read ts i entry here, alone, Std.bind_ok]
  · simp only [sockets.tcp_calls.TcpSockets.set_next, found, write, entryMut, same_, Std.bind_ok, uncurry_apply_pair]

/-- The server's socket, established and in no list, is handed over, and a fresh one takes its place where there is
room. -/
private theorem accept_established {ss after : AppVecSockets} {handle : sockets.TcpHandle} {i : Usize}
    {row : LoopbackTcpRow} {entry : sockets.TcpEntry} {at_ : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {socket : Option sockets.TcpHandle}
    (found : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handle = ok (.Ok i))
    (read : tcpRows.row ss.tcp.host.rows i = ok (some row)) (here : ss.tcp.entries.slice.val[i.val]? = some entry)
    (alone : entry.next = none) (established : row.incarnation.state = .Established)
    (acknowledged : stream.Tcp.row_syn_acknowledged vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
      ss.tcp.host i = ok true)
    (fresh : sockets.listener.SocketSet.listen_fresh vecTcpSocketsMemory udpMem ss
      (listenerOfOne none at_ loopbackTcpBuffers options) = ok (socket, after)) :
    sockets.listener.SocketSet.accept vecTcpSocketsMemory udpMem ss
      (listenerOfOne (some handle) at_ loopbackTcpBuffers options) =
        ok (.Ok (some handle), after, listenerOfOne socket at_ loopbackTcpBuffers options) := by
  obtain ⟨last, left⟩ := alone_unlinked found here alone
  refine accept_one found ?_ ((StackEffect.tcpSockets_syn_acknowledged_at found).trans acknowledged) last left fresh
  rw [tcp_state_at read, established]
  rfl

/-- Accept the reached established server through the full listener handoff
branch, preserving the socket set and returning the original live stream.
The listener is unarmed because both slots are named. -/
theorem bare_ip_loopback_tcp_listener_handoff_full {D : Type}
    (before : AppVecState lm im D) (at_ : sockets.ListenEndpoint)
    (options : sockets.tcp.TcpOptions) (serverHandle : sockets.TcpHandle) (server client : LoopbackTcpRow)
    (first second : sockets.TcpEntry)
    (hIndex : serverHandle.row = 0#u32) (hTag : first.tag = serverHandle.tag)
    (hRows : before.sockets.tcp.host.rows = loopbackTwoTcpRows server client)
    (entries : before.sockets.tcp.entries.slice.val = [first, second])
    (firstNamed : first.state = .Named) (secondNamed : second.state = .Named) (alone : first.next = none)
    (left : stream.Tcp.names_left vecTcpMemory before.sockets.tcp.host = ok true)
    (established : server.incarnation.state = .Established)
    (acknowledged : stream.Tcp.row_syn_acknowledged vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host 0#usize = ok true) :
    sockets.listener.SocketSet.accept vecTcpSocketsMemory udpMem before.sockets
        (listenerOfOne (some serverHandle) at_ loopbackTcpBuffers options) =
        ok (.Ok (some serverHandle), before.sockets, listenerOfOne none at_ loopbackTcpBuffers options) ∧
      (before.ifaceState = before.ifaceState ∧ before.dev = before.dev) := by
  have getEntry : before.sockets.tcp.entries.slice.val[(0#usize : Usize).val]? = some first := by
    rw [entries]; rfl
  have cast : UScalar.cast .Usize serverHandle.row = 0#usize := by
    rw [hIndex]
    exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  have getHandle := row_of_named_entry before.sockets.tcp serverHandle 0#usize first cast getEntry hTag
  have getRow : tcpRows.row before.sockets.tcp.host.rows 0#usize = ok (some server) := by
    rw [hRows, loopback_row_at]; rfl
  refine ⟨accept_established getHandle getRow getEntry alone established acknowledged ?_, rfl, rfl⟩
  have full := loopback_add_tcp_full_of_two_named before.sockets server client first second hRows entries firstNamed
    secondNamed
  have memory : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
  simp only [sockets.listener.SocketSet.listen_fresh, listenerOfOne, memory, left, full, Std.bind_ok, uncurry_apply_pair,
    ↓reduceIte]

/-- The listener uses the same ten millisecond ACK delay as the loopback
socket constructor's default entry. -/
def loopbackListenerTcpOptions : sockets.tcp.TcpOptions where
  timeout := none
  keep_alive := none
  ack_delay := some ⟨0#u64, 10000000#u32, by decide⟩
  nagle_enabled := true
  hop_limit := none
  tos := 0#u8
  congestion_control := .Reno
  timestamps := false

private theorem ack_delay_ten :
    sockets.tcp.ack_delay_ms loopbackListenerTcpOptions.ack_delay = ok 10#u64 := by
  obtain ⟨_, counted, value⟩ := ClockEnd.micros_of_spec ⟨0#u64, 10000000#u32, by decide⟩
  obtain ⟨n, whole, least, most⟩ := Library.ok_of_spec (core.num.U64.div_ceil.spec_bounds _ 1000#u64 (by decide))
  rw [value] at least most
  have ten : n = 10#u64 := UScalar.eq_of_val_eq (by
    simp only [ClockEnd.micros, U64.max_eq] at least most
    scalar_tac)
  unfold sockets.tcp.ack_delay_ms
  simp only [loopbackListenerTcpOptions, counted, whole, ten, Std.bind_ok,
    show ¬ (10#u64 : U64) > sockets.tcp.MAX_ACK_DELAY_MS by unfold sockets.tcp.MAX_ACK_DELAY_MS; decide,
    ↓reduceIte]

private def install_listener_entry (ss : AppVecSockets) (tag : U64) : AppVecSockets :=
  let tcp := { ss.tcp with
    count := 3#usize
    entries := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 2#usize (some (loopbackNamedTcpEntry tag))) }
  { ss with tcp }

private theorem allocate_listener_third (ss : AppVecSockets) (server client spare : LoopbackTcpRow)
    (first second : sockets.TcpEntry)
    (hRows : ss.tcp.host.rows = loopbackTcpRowsOf server client (some spare))
    (entries : ss.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY])
    (firstNamed : first.state = .Named) (secondNamed : second.state = .Named)
    (busy : ss.tcp.count = 2#usize) (room : LoopbackRoom spare) :
    ∃ tag : U64,
      sockets.tag_of ss.tcp.set 1#u32 = ok tag ∧
      sockets.SocketSet.add_tcp vecTcpSocketsMemory udpMem ss loopbackTcpBuffers =
        ok (.Ok ⟨tag, 2#u32⟩, install_listener_entry ss tag) ∧
      (install_listener_entry ss tag).tcp.entries.slice.val = [first, second, loopbackNamedTcpEntry tag] := by
  have count : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok 3#usize :=
    (StackEffect.tcpSockets_rows_eq ss.tcp).trans (by rw [hRows]; exact loopbackTcpRowsOf_count _ _ _)
  obtain ⟨tag, tagOf⟩ := tag_of_exists ss.tcp.set 1#u32
  have added := loopback_add_tcp (n := 2#usize) count (by decide)
    (by rw [hRows]; exact loopbackTcpRowsOf_row2 server client spare) room (fun i before => ?_)
    (by rw [slice_getElem?_eq_val, entries]; rfl) empty_entry_free (by decide) empty_entry_grown tagOf
    (by rw [busy]; exact StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl)
  · refine ⟨tag, tagOf, ?_, ?_⟩
    · rwa [show UScalar.cast .U32 (2#usize : Usize) = 2#u32 from
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)] at added
    · change (ss.tcp.entries.slice.set_opt 2#usize (some (loopbackNamedTcpEntry tag))).val = _
      rw [Slice.set_opt_val_eq, list_set_opt_some, entries]
      rfl
  · rw [slice_getElem?_eq_val, entries]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp before) with is | is <;> rw [is]
    · exact ⟨first, rfl, by rw [firstNamed]; exact nofun⟩
    · exact ⟨second, rfl, by rw [secondNamed]; exact nofun⟩

private theorem listener_options_on_fresh (ss : AppVecSockets) (first second : sockets.TcpEntry)
    (tag : U64) (entries : ss.tcp.entries.slice.val = [first, second, loopbackNamedTcpEntry tag]) :
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory ss.tcp ⟨tag, 2#u32⟩
      loopbackListenerTcpOptions = ok (.Ok (), ss.tcp) := by
  have cast : UScalar.cast .Usize (2#u32 : U32) = 2#usize :=
    UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq]; rfl)
  have get : ss.tcp.entries.slice.val[(2#usize : Usize).val]? = some (loopbackNamedTcpEntry tag) := by
    rw [entries]; rfl
  have rowOf := row_of_named_entry ss.tcp ⟨tag, 2#u32⟩ 2#usize (loopbackNamedTcpEntry tag) cast get rfl
  have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries =
      ok ss.tcp.entries.slice := rfl
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
      ok (ss.tcp.entries.slice, alloc.vec.Vec.mk) := rfl
  have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 2#usize =
        ok (some (loopbackNamedTcpEntry tag), fun x => ss.tcp.entries.slice.set_opt 2#usize x) := by
    change ok (ss.tcp.entries.slice.val[(2#usize : Usize).val]?, _) = _
    rw [get]
  have same : alloc.vec.Vec.mk
      (ss.tcp.entries.slice.set_opt 2#usize (some (loopbackNamedTcpEntry tag))) = ss.tcp.entries := by
    have hs : ss.tcp.entries.slice.set_opt 2#usize (some (loopbackNamedTcpEntry tag)) =
        ss.tcp.entries.slice := by
      apply Slice.ext
      rw [Slice.set_opt_val_eq, list_set_opt_some, entries]
      rfl
    rw [hs]
  have currentSettings : sockets.tcp.TcpSockets.settings_at vecTcpSocketsMemory ss.tcp 2#usize =
      ok sockets.tcp.Settings.NEW := by
    unfold sockets.tcp.TcpSockets.settings_at
    simp only [read, Std.bind_ok, tcp_entry_read ss.tcp 2#usize (loopbackNamedTcpEntry tag) get]
    unfold loopbackNamedTcpEntry sockets.TcpEntry.EMPTY
    rfl
  have nameRun : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory ss.tcp 2#usize = ok none := by
    unfold sockets.tcp.TcpSockets.name_at
    simp only [read, Std.bind_ok, tcp_entry_read ss.tcp 2#usize (loopbackNamedTcpEntry tag) get]
    unfold loopbackNamedTcpEntry sockets.TcpEntry.EMPTY
    rfl
  unfold sockets.tcp.TcpSockets.set_options
  simp only [rowOf, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn, currentSettings, ack_delay_ten]
  have settings : ({
      ack_delay_ms := 10#u64
      timestamps := false
      nagle := true
      hop_limit := none
      tos := 0#u8
      algorithm := .Reno
      user_timeout_us := sockets.tcp.FAR
      keep_alive_ms := sockets.tcp.FAR } : sockets.tcp.Settings) = sockets.tcp.Settings.NEW := by
    unfold sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    rfl
  have sameEntry : ({ loopbackNamedTcpEntry tag with settings := sockets.tcp.Settings.NEW } :
      sockets.TcpEntry) = loopbackNamedTcpEntry tag := by
    unfold loopbackNamedTcpEntry sockets.TcpEntry.EMPTY
    rfl
  have ackRun : sockets.tcp.ack_delay_ms (some ⟨0#u64, 10000000#u32, by decide⟩) = ok 10#u64 := ack_delay_ten
  simp only [loopbackListenerTcpOptions, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn,
    Bool.false_eq_true, ↓reduceIte, currentSettings, ackRun, sockets.tcp.user_timeout_us,
    sockets.tcp.millis_or_far, write, entryMut, settings, sameEntry, same, nameRun]

private theorem third_row_mut {host : AppVecTcpHost} (server client spare : LoopbackTcpRow)
    (rows : host.rows = loopbackTcpRowsOf server client (some spare)) :
    tcpRows.row_mut host.rows 2#usize = ok (some spare, fun next =>
      alloc.vec.Vec.mk ((loopbackTcpRowsOf server client (some spare)).slice.set_opt 2#usize next)) := by
  rw [rows]
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow)
    (loopbackTcpRowsOf server client (some spare)) 2#usize = _
  unfold layer.Rows.Blanket.row_mut
  let table := loopbackTcpRowsOf server client (some spare)
  have view : (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow).as_mut table =
      ok (table.slice, alloc.vec.Vec.mk) := rfl
  have slot : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice LoopbackTcpRow)
      table.slice 2#usize = ok (some spare, fun next => table.slice.set_opt 2#usize next) := rfl
  dsimp only [table] at view slot
  simp only [view, slot, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn]

private theorem third_open_passive (host : AppVecTcpHost) (server client spare : LoopbackTcpRow)
    (port : U16) (rows : host.rows = loopbackTcpRowsOf server client (some spare))
    (clock : host.clock = 0#u64) (generation : host.generation = 2#u64)
    (closed : spare.incarnation.state = .Closed) (pending : spare.reports.pending = false)
    (reset : spare.reset = .None) (now : spare.now = 0#u64)
    (fits : RingWf (bufLaw vecTcpStorageLaws) spare.send_buffer) (send : spare.send_buffer.storage.val.length = 8192) :
    ∃ listening : LoopbackTcpRow,
      Tcp.host_call vecTcpMemory host 0#u64 (.OpenPassive 2#usize port .Any) =
        ok (.Named ⟨2#usize, 3#u64⟩, { host with
          rows := loopbackTcpRowsOf server client (some listening)
          generation := 3#u64 }) ∧
      listening.incarnation.state = .Listen ∧ listening.listener_port = some port ∧
      listening.generation = 3#u64 ∧ listening.orphaned = false ∧ listening.now = 0#u64 ∧
      RingWf (bufLaw vecTcpStorageLaws) listening.send_buffer ∧
      listening.incarnation.timers.wake = seq.FAR ∧ listening.owes = spare.owes ∧ listening.bound = .Any ∧
      listening.reports = spare.reports := by
  obtain ⟨listening, passive, state, listenPort, gen, orph, listenNow, listenFit, wake, owes, nativeBound, reports⟩ :
      ∃ listening : LoopbackTcpRow,
        user.Conn.open_passive bRef bMut eRef eMut spare port .Any 3#u64 = ok (.Ok (), listening) ∧
        listening.incarnation.state = .Listen ∧ listening.listener_port = some port ∧
        listening.generation = 3#u64 ∧ listening.orphaned = false ∧ listening.now = 0#u64 ∧
        RingWf (bufLaw vecTcpStorageLaws) listening.send_buffer ∧
        listening.incarnation.timers.wake = seq.FAR ∧ listening.owes = spare.owes ∧ listening.bound = .Any ∧
        listening.reports = spare.reports := by
    rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal, closed]
    dsimp only
    rw [Std.bind_ok, TcpEffect.reset_settings_eq, Std.bind_ok]
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut
      (TcpEffect.passiveInitialState (TcpEffect.settingsReset { spare with orphaned := false }))
    rw [mask, Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, now, ?_, ?_, rfl, rfl, rfl⟩
    · change RingWf (bufLaw vecTcpStorageLaws) { spare.send_buffer with start := 0#usize, len := 0#usize }
      exact ⟨fits.1, Nat.zero_le _, fun positive => positive, fun _ => ⟨rfl, rfl⟩⟩
    · change conn.Timers.NONE.wake = seq.FAR
      simp [conn.Timers.NONE_eq]
  let put := fun next : Option LoopbackTcpRow =>
    alloc.vec.Vec.mk ((loopbackTcpRowsOf server client (some spare)).slice.set_opt 2#usize next)
  have hRow : tcpRows.row host.rows 2#usize = ok (some spare) := by
    rw [rows, loopbackTcpRowsOf_row2]
  have hMut : tcpRows.row_mut host.rows 2#usize = ok (some spare, put) :=
    third_row_mut server client spare rows
  have flush : Tcp.flush_row_reset vecTcpMemory host 2#usize = ok host := by
    unfold Tcp.flush_row_reset
    simp only [hMut, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn, reset]
    have back : put (some spare) = host.rows := by rw [rows]; rfl
    rw [back]
  have reusable : Tcp.row_reusable vecTcpMemory host 2#usize = ok true := by
    unfold Tcp.row_reusable
    simp only [hRow, Std.bind_ok, Prod.casesOn, generation, pending, Bool.or_false, reset,
      show ¬ (2#u64 : U64) = core.num.U64.MAX by decide, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    have readOwed : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref host.owed =
        ok host.owed.slice := rfl
    simp only [readOwed, Std.bind_ok, Bool.true_or]
  have next : host.generation + 1#u64 = ok 3#u64 := by
    rw [generation]
    obtain ⟨g, run, val⟩ := Library.ok_of_spec (U64.add_spec (x := 2#u64) (y := 1#u64) (by scalar_tac))
    rwa [show g = 3#u64 from UScalar.eq_of_val_eq (by rw [val]; decide)] at run
  have refusal : user.Conn.open_passive_refusal spare = ok none := by
    rw [TcpLayerHostOpenPassive.open_passive_refusal_eq, closed]
  have opened : Tcp.host_open_passive vecTcpMemory host 2#usize port .Any =
      ok (.Named ⟨2#usize, 3#u64⟩, { host with
        rows := loopbackTcpRowsOf server client (some listening)
        generation := 3#u64 }) :=
    (TcpLayerHostOpenPassive.host_open_passive_effect vecTcpMemory host 2#usize port .Any _ _).mpr
      (.opened (back := put) (loopback_has_memory hRow send) hRow refusal reusable flush next hMut rfl passive)
  refine ⟨listening, ?_, state, listenPort, gen, orph, listenNow, listenFit, wake, owes, nativeBound, reports⟩
  simp only [TcpEffect.Tcp.host_call_eq, loopback_step_clock_zero host clock, Std.bind_ok,
    Std.uncurry_apply_pair, Prod.casesOn, opened]

private theorem third_give_listener_options (ts : LoopbackTcpSockets)
    (server client listening : LoopbackTcpRow)
    (rows : ts.host.rows = loopbackTcpRowsOf server client (some listening))
    (clock : ts.host.clock = 0#u64) (now : ts.now = 0#u64)
    (state : listening.incarnation.state = .Listen) (gen : listening.generation = 3#u64)
    (owned : listening.orphaned = false) (rowNow : listening.now = 0#u64) :
    sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory ts ⟨2#usize, 3#u64⟩
      sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW = ok { ts with
        host := { ts.host with
          rows := loopbackTcpRowsOf server client
            (some { listening with settings.ack_delay_ms := 10#u64 }) }
        due_at := 0#u64
        input := true
        touched := true } := by
  let configured := { listening with settings.ack_delay_ms := 10#u64 }
  let put := fun next : Option LoopbackTcpRow =>
    alloc.vec.Vec.mk ((loopbackTcpRowsOf server client (some listening)).slice.set_opt 2#usize next)
  let nativeName : fictionet_interface_streams.tcp.TcpName := ⟨2#usize, 3#u64⟩
  have slot : tcpRows.row_mut ts.host.rows nativeName.row = ok (some listening, put) :=
    third_row_mut server client listening rows
  have applied : conn.Conn.apply_setting bRef bMut eRef eMut
      { listening with now := TcpLayerHostSet.stepNow listening 0#u64 } (.AckDelayMs 10#u64) =
        ok configured := by
    have stepped : ({ listening with now := TcpLayerHostSet.stepNow listening 0#u64 } :
        LoopbackTcpRow) = listening := by
      unfold TcpLayerHostSet.stepNow
      have noStep : ¬ (0#u64 : U64) > listening.now := by rw [rowNow]; decide
      rw [ite_eq_right noStep]
    rw [stepped]
    have effect := (conn.Conn.apply_setting_effect bRef bMut eRef eMut listening (.AckDelayMs 10#u64) _).mpr
      (.ackDelay 10#u64)
    simpa only [show ¬ (10#u64 : U64) > 200#u64 by decide, ↓reduceIte] using effect
  have stamp : TcpLayerHostSet.setStamp ts.host.key configured (.AckDelayMs 10#u64) = ok configured :=
    TcpLayerHostSet.setStamp_of_not_takes ts.host.key rfl
  have native : Tcp.host_set vecTcpMemory ts.host 0#u64 nativeName (.AckDelayMs 10#u64) =
      ok (.Taken, { ts.host with rows := put (some configured) }) :=
    TcpLayerHostSet.host_set_taken vecTcpMemory ts.host 0#u64 nativeName (.AckDelayMs 10#u64) slot
      (by rw [state]; intro impossible; cases impossible) gen owned applied stamp
  have give : sockets.tcp.TcpSockets.give vecTcpSocketsMemory ts nativeName (.AckDelayMs 10#u64) = ok
      { ts with
        host := { ts.host with rows := loopbackTcpRowsOf server client (some configured) }
        due_at := 0#u64
        input := true
        touched := true } := by
    unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input
    have hMem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
    simp only [Std.bind_ok, now, hMem, TcpEffect.Tcp.host_call_eq, loopback_step_clock_zero ts.host clock,
      Std.uncurry_apply_pair, Prod.casesOn, native]
    rfl
  have changed : sockets.tcp.same_settings sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW =
      ok false := by
    unfold sockets.tcp.same_settings sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    unfold sockets.tcp.same_hop_limit sockets.tcp.same_algorithm sockets.tcp.is_cubic
    simp only [Std.bind_ok]
    rfl
  have sameHop : sockets.tcp.same_hop_limit sockets.tcp.Settings.NEW.hop_limit
      sockets.tcp.Settings.OPENED.hop_limit = ok true := by
    unfold sockets.tcp.same_hop_limit sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    rfl
  have sameAlgorithm : sockets.tcp.same_algorithm sockets.tcp.Settings.NEW.algorithm
      sockets.tcp.Settings.OPENED.algorithm = ok true := by
    unfold sockets.tcp.same_algorithm sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
      sockets.tcp.is_cubic
    simp only [Std.bind_ok]
    rfl
  unfold sockets.tcp.TcpSockets.give_changed
  rw [changed, Std.bind_ok, ite_eq_right (by decide)]
  unfold sockets.tcp.TcpSockets.give_each
  simp only [sameHop, sameAlgorithm]
  have delayed : sockets.tcp.Settings.NEW.ack_delay_ms = 10#u64 := by
    unfold sockets.tcp.Settings.NEW
    rfl
  have changedDelay : (sockets.tcp.Settings.NEW.ack_delay_ms != sockets.tcp.Settings.OPENED.ack_delay_ms) = true := by
    unfold sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
    decide
  rw [changedDelay, ite_eq_left rfl, delayed]
  dsimp only [nativeName] at give
  simp only [give, Std.bind_ok, sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The allocated public entry after native LISTEN in the third slot. -/
def loopbackRearmedListenerEntry (tag : U64) (port : U16) : sockets.TcpEntry :=
  { loopbackNamedTcpEntry tag with
    opened := some 3#u64
    listen := ⟨none, port⟩
    icmp := none
    abandoned := 0#u64
    room := 0#usize
    shown := 0#usize }

private theorem listen_on_allocated_third (ts : LoopbackTcpSockets)
    (server client spare : LoopbackTcpRow) (first second : sockets.TcpEntry) (tag : U64)
    (port : U16) (usablePort : port ≠ 0#u16)
    (rows : ts.host.rows = loopbackTcpRowsOf server client (some spare))
    (entries : ts.entries.slice.val = [first, second, loopbackNamedTcpEntry tag])
    (clock : ts.host.clock = 0#u64) (time : ts.now = 0#u64) (generation : ts.host.generation = 2#u64)
    (closed : spare.incarnation.state = .Closed) (pending : spare.reports.pending = false)
    (reset : spare.reset = .None) (now : spare.now = 0#u64)
    (fits : RingWf (bufLaw vecTcpStorageLaws) spare.send_buffer) (send : spare.send_buffer.storage.val.length = 8192) :
    ∃ (out : LoopbackTcpSockets) (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus),
      sockets.tcp_calls.TcpSockets.listen vecTcpSocketsMemory ts ⟨tag, 2#u32⟩ ⟨none, port⟩ =
        ok (.Ok (), out) ∧
      out.host.rows = loopbackTcpRowsOf server client (some listening) ∧
      out.entries.slice.val = [first, second, loopbackRearmedListenerEntry tag port] ∧
      out.host.generation = 3#u64 ∧
      out.count = ts.count ∧
      listening.incarnation.state = .Listen ∧ listening.listener_port = some port ∧
      listening.generation = 3#u64 ∧ listening.settings.ack_delay_ms = 10#u64 ∧
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory out ⟨tag, 2#u32⟩ = ok (.Ok status) ∧
      status.state = .Listen ∧
      out.host = { ts.host with rows := loopbackTcpRowsOf server client (some listening), generation := 3#u64 } ∧
      out.set = ts.set ∧ out.now = ts.now ∧ out.pending = ts.pending ∧ out.room_given = ts.room_given ∧
      listening.incarnation.timers.wake = seq.FAR ∧ listening.owes = spare.owes ∧ listening.bound = .Any ∧
      listening.reports = spare.reports ∧ RingWf (bufLaw vecTcpStorageLaws) listening.send_buffer := by
  obtain ⟨initial, passive, state, listenPort, gen, orph, listenNow, listenFit, wake, owes, nativeBound, reports⟩ :=
    third_open_passive ts.host server client spare port rows clock generation closed pending reset now fits send
  let listening := { initial with settings.ack_delay_ms := 10#u64 }
  let openedHost : AppVecTcpHost := { ts.host with
    rows := loopbackTcpRowsOf server client (some initial)
    generation := 3#u64 }
  let entry := loopbackRearmedListenerEntry tag port
  let outEntries := alloc.vec.Vec.mk (ts.entries.slice.set_opt 2#usize (some entry))
  let marked : LoopbackTcpSockets := { ts with
    host := openedHost
    entries := outEntries
    called := true
    due_at := 0#u64
    input := true
    touched := true }
  let out : LoopbackTcpSockets := { marked with host := { openedHost with
    rows := loopbackTcpRowsOf server client (some listening) } }
  have values : out.entries.slice.val = [first, second, entry] := by
    change (ts.entries.slice.set_opt 2#usize (some entry)).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, entries]
    rfl
  have slot2 : (UScalar.cast .Usize (2#u32 : U32)) = 2#usize :=
    UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq]; rfl)
  have beforeEntry : ts.entries.slice.val[(2#usize : Usize).val]? =
      some (loopbackNamedTcpEntry tag) := by rw [entries]; rfl
  have afterEntry : out.entries.slice.val[(2#usize : Usize).val]? = some entry := by rw [values]; rfl
  have rowOld := row_of_named_entry ts ⟨tag, 2#u32⟩ 2#usize (loopbackNamedTcpEntry tag)
    slot2 beforeEntry rfl
  have rowNew := row_of_named_entry out ⟨tag, 2#u32⟩ 2#usize entry slot2 afterEntry (by
    unfold entry loopbackRearmedListenerEntry; rfl)
  have readListening : tcpRows.row out.host.rows 2#usize = ok (some listening) :=
    loopbackTcpRowsOf_row2 server client listening
  have nativeState : (do let st ← tcp_state_of listening.incarnation.state
                         sockets.tcp.state_of st) = ok .Listen := by
    have listeningState : listening.incarnation.state = .Listen := state
    simp only [listeningState, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]
  obtain ⟨status, readStatus, statusListen⟩ :=
    loopback_tcp_status_of_reached_row out ⟨tag, 2#u32⟩ 2#usize listening entry .Listen
      rowNew readListening afterEntry nativeState listenFit
  refine ⟨out, listening, status, ?_, rfl, values, rfl, rfl, state, listenPort, gen, rfl,
    readStatus, statusListen, rfl, rfl, rfl, rfl, rfl, wake, owes, nativeBound, reports, listenFit⟩
  have bound : sockets.tcp.bound_of none = ok .Any := rfl
  have hMem : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
  have nativeOpen : sockets.tcp_calls.TcpSockets.open_passive vecTcpSocketsMemory ts 2#usize port .Any =
      ok (.Ok ⟨2#usize, 3#u64⟩, { ts with host := openedHost }) := by
    unfold sockets.tcp_calls.TcpSockets.open_passive
    simp only [hMem, time, passive, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn, openedHost]
  have opt : sockets.tcp.TcpSockets.give_changed vecTcpSocketsMemory marked ⟨2#usize, 3#u64⟩
      sockets.tcp.Settings.OPENED sockets.tcp.Settings.NEW = ok out :=
    third_give_listener_options marked server client initial rfl clock time state gen orph listenNow
  have readSettings : sockets.tcp.TcpSockets.settings_at vecTcpSocketsMemory
      { ts with host := openedHost } 2#usize = ok sockets.tcp.Settings.NEW := by
    unfold sockets.tcp.TcpSockets.settings_at
    have read : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
        ok ts.entries.slice := rfl
    simp only [read, Std.bind_ok, tcp_entry_read ts 2#usize (loopbackNamedTcpEntry tag) beforeEntry]
    unfold loopbackNamedTcpEntry sockets.TcpEntry.EMPTY
    rfl
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries =
      ok (ts.entries.slice, alloc.vec.Vec.mk) := rfl
  have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice 2#usize =
        ok (some (loopbackNamedTcpEntry tag), fun x => ts.entries.slice.set_opt 2#usize x) := by
    change ok (ts.entries.slice.val[(2#usize : Usize).val]?, _) = _
    rw [beforeEntry]
  unfold sockets.tcp_calls.TcpSockets.listen
  simp only [rowOld, Std.bind_ok, usablePort, ↓reduceIte, bound, nativeOpen, Std.uncurry_apply_pair,
    Prod.casesOn]
  have finish : sockets.tcp.TcpSockets.finish_open vecTcpSocketsMemory
      { ts with host := openedHost } 2#usize ⟨2#usize, 3#u64⟩ ⟨none, port⟩ = ok out := by
    unfold sockets.tcp.TcpSockets.finish_open
    simp only [readSettings, write, entryMut, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn,
      sockets.tcp.TcpSockets.mark_input]
    exact opt
  rw [finish, Std.bind_ok]

/-- Readback of fields retained by the native rearm and the actual fresh
listener's wake and owed state. -/
structure LoopbackListenerRearmContinuity {D : Type}
    (before after : AppVecState lm im D) (spare listening : LoopbackTcpRow) : Prop where
  iface : after.ifaceState = before.ifaceState
  device : after.dev = before.dev
  configGen : after.sockets.config_gen = before.sockets.config_gen
  udp : after.sockets.udp = before.sockets.udp
  tcpSet : after.sockets.tcp.set = before.sockets.tcp.set
  tcpNow : after.sockets.tcp.now = 0#u64
  tcpPending : after.sockets.tcp.pending = before.sockets.tcp.pending
  tcpRoomGiven : after.sockets.tcp.room_given = before.sockets.tcp.room_given
  hostClock : after.sockets.tcp.host.clock = before.sockets.tcp.host.clock
  hostTurn : after.sockets.tcp.host.turn = before.sockets.tcp.host.turn
  hostMtu : after.sockets.tcp.host.device_mtu = before.sockets.tcp.host.device_mtu
  hostOwedLen : after.sockets.tcp.host.owed_len = before.sockets.tcp.host.owed_len
  hostDeferredMask : after.sockets.tcp.host.deferred_mask = before.sockets.tcp.host.deferred_mask
  hostReportsOwed : after.sockets.tcp.host.reports_owed = before.sockets.tcp.host.reports_owed
  hostCookieSentAt : after.sockets.tcp.host.cookie_sent_at = before.sockets.tcp.host.cookie_sent_at
  hostMicros : after.sockets.tcp.host.micros = before.sockets.tcp.host.micros
  firstEntry : after.sockets.tcp.entries.slice.val[0]? = before.sockets.tcp.entries.slice.val[0]?
  secondEntry : after.sockets.tcp.entries.slice.val[1]? = before.sockets.tcp.entries.slice.val[1]?
  listeningWake : listening.incarnation.timers.wake = seq.FAR
  listeningOwes : listening.owes = spare.owes
  listeningBound : listening.bound = .Any
  listeningReports : listening.reports = spare.reports
  listeningSendRing : RingWf (bufLaw vecTcpStorageLaws) listening.send_buffer

/-- The calls that give the listener its next socket. -/
def LoopbackRearmed (before after : AppVecSockets) (fresh : sockets.TcpHandle) (port : U16) : Prop :=
  ∃ added set, sockets.SocketSet.add_tcp vecTcpSocketsMemory udpMem before loopbackTcpBuffers = ok (.Ok fresh, added) ∧
    sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory added.tcp fresh loopbackListenerTcpOptions =
      ok (.Ok (), set) ∧
    sockets.tcp_calls.TcpSockets.listen vecTcpSocketsMemory set fresh ⟨none, port⟩ = ok (.Ok (), after.tcp) ∧
    after = { added with tcp := after.tcp }

/-- Rearm a reached three-slot listener by executing native `add_tcp`,
`set_options` and `listen` on the free third slot, while handing the
original established handle to the caller and preserving both live rows. -/
theorem bare_ip_loopback_tcp_listener_handoff_rearmed_with_continuity {D : Type}
    (before : AppVecState lm im D)
    (serverHandle clientHandle : sockets.TcpHandle) (server client spare : LoopbackTcpRow)
    (first second : sockets.TcpEntry) (port : U16)
    (usablePort : port ≠ 0#u16)
    (serverIndex : serverHandle.row = 0#u32) (clientIndex : clientHandle.row = 1#u32)
    (serverTag : first.tag = serverHandle.tag) (clientTag : second.tag = clientHandle.tag)
    (rows : before.sockets.tcp.host.rows = loopbackTcpRowsOf server client (some spare))
    (entries : before.sockets.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY])
    (firstNamed : first.state = .Named) (secondNamed : second.state = .Named) (alone : first.next = none)
    (busy : before.sockets.tcp.count = 2#usize)
    (clock : before.sockets.tcp.host.clock = 0#u64) (time : before.sockets.tcp.now = 0#u64)
    (generation : before.sockets.tcp.host.generation = 2#u64)
    (established : server.incarnation.state = .Established)
    (acknowledged : stream.Tcp.row_syn_acknowledged vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host 0#usize = ok true)
    (spareClosed : spare.incarnation.state = .Closed) (sparePending : spare.reports.pending = false)
    (spareReset : spare.reset = .None) (spareNow : spare.now = 0#u64)
    (spareFits : RingWf (bufLaw vecTcpStorageLaws) spare.send_buffer)
    (spareRoom : LoopbackRoom spare) :
    ∃ (after : AppVecState lm im D) (fresh : sockets.TcpHandle)
      (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpMem before.sockets
          (listenerOfOne (some serverHandle) ⟨none, port⟩ loopbackTcpBuffers loopbackListenerTcpOptions) =
          ok (.Ok (some serverHandle), after.sockets,
            listenerOfOne (some fresh) ⟨none, port⟩ loopbackTcpBuffers loopbackListenerTcpOptions) ∧
        (after.ifaceState = before.ifaceState ∧ after.dev = before.dev)) ∧
      LoopbackRearmed before.sockets after.sockets fresh port ∧
      fresh.row = 2#u32 ∧ fresh ≠ serverHandle ∧ fresh ≠ clientHandle ∧
      sockets.tag_of before.sockets.tcp.set 1#u32 = ok fresh.tag ∧
      after.sockets.tcp.host.rows = loopbackTcpRowsOf server client (some listening) ∧
      after.sockets.tcp.entries.slice.val = [first, second, loopbackRearmedListenerEntry fresh.tag port] ∧
      after.sockets.tcp.host.generation = 3#u64 ∧ after.sockets.tcp.count = 3#usize ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp serverHandle = ok (.Ok 0#usize) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp clientHandle = ok (.Ok 1#usize) ∧
      listening.incarnation.state = .Listen ∧ listening.listener_port = some port ∧
      listening.generation = 3#u64 ∧ listening.settings.ack_delay_ms = 10#u64 ∧
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory after.sockets.tcp fresh = ok (.Ok status) ∧
      status.state = .Listen ∧ LoopbackListenerRearmContinuity before after spare listening := by
  obtain ⟨tag, tagRun, add, allocatedEntries⟩ := allocate_listener_third before.sockets
    server client spare first second rows entries firstNamed secondNamed busy spareRoom
  let ssAdd := install_listener_entry before.sockets tag
  let fresh : sockets.TcpHandle := ⟨tag, 2#u32⟩
  let stAdd := { before with sockets := ssAdd }
  have opts := listener_options_on_fresh ssAdd first second tag allocatedEntries
  obtain ⟨ts, listening, status, listen, afterRows, afterEntries, afterGen, afterCount,
    afterState, listenPort, listenGen, listenDelay, listenStatus, statusState, hostFrame, tcpSet, tcpNow, tcpPending,
    tcpRoom, wake, owes, nativeBound, reports, sendRing⟩ :=
    listen_on_allocated_third ssAdd.tcp server client spare first second tag port usablePort rows
      allocatedEntries clock time generation spareClosed sparePending spareReset spareNow spareFits
      spareRoom.send
  let after := { stAdd with sockets := { ssAdd with tcp := ts } }
  have oldEntry : before.sockets.tcp.entries.slice.val[(0#usize : Usize).val]? = some first := by
    rw [entries]; rfl
  have afterFirst : after.sockets.tcp.entries.slice.val[(0#usize : Usize).val]? = some first := by
    change ts.entries.slice.val[(0#usize : Usize).val]? = _
    rw [afterEntries]; rfl
  have afterSecond : after.sockets.tcp.entries.slice.val[(1#usize : Usize).val]? = some second := by
    change ts.entries.slice.val[(1#usize : Usize).val]? = _
    rw [afterEntries]; rfl
  have cast0 : UScalar.cast .Usize serverHandle.row = 0#usize := by
    rw [serverIndex]
    exact UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq]; rfl)
  have cast1 : UScalar.cast .Usize clientHandle.row = 1#usize := by
    rw [clientIndex]
    exact UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq]; rfl)
  have getHandle := row_of_named_entry before.sockets.tcp serverHandle 0#usize first cast0 oldEntry serverTag
  have getRow : tcpRows.row before.sockets.tcp.host.rows 0#usize = ok (some server) := by
    rw [rows, loopbackTcpRowsOf_row0]
  have rearms : sockets.listener.SocketSet.listen_fresh vecTcpSocketsMemory udpMem before.sockets
      (listenerOfOne none ⟨none, port⟩ loopbackTcpBuffers loopbackListenerTcpOptions) = ok (some fresh, after.sockets) := by
    have left := TcpTop.names_left_of vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
      (s := before.sockets.tcp.host) (by rw [generation]; decide)
    simp only [sockets.listener.SocketSet.listen_fresh, listenerOfOne, left, add, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
    simp only [fresh, ssAdd, after, opts, listen, Std.bind_ok, uncurry_apply_pair]
  refine ⟨after, fresh, listening, status,
    ⟨accept_established getHandle getRow oldEntry alone established acknowledged rearms, rfl, rfl⟩,
    ⟨ssAdd, ssAdd.tcp, add, opts, listen, rfl⟩, rfl, ?_, ?_, tagRun, afterRows, afterEntries, afterGen, afterCount,
    row_of_named_entry after.sockets.tcp serverHandle 0#usize first cast0 afterFirst serverTag,
    row_of_named_entry after.sockets.tcp clientHandle 1#usize second cast1 afterSecond clientTag,
    afterState, listenPort, listenGen, listenDelay, listenStatus, statusState, ?_⟩
  · intro same
    have eq := congrArg sockets.TcpHandle.row same
    rw [serverIndex] at eq
    nomatch eq
  · intro same
    have eq := congrArg sockets.TcpHandle.row same
    rw [clientIndex] at eq
    nomatch eq
  · have frame : after.sockets.tcp.host = { before.sockets.tcp.host with
        rows := loopbackTcpRowsOf server client (some listening), generation := 3#u64 } := hostFrame
    have hostClock := congrArg (fun h : AppVecTcpHost => h.clock) frame
    have hostTurn := congrArg (fun h : AppVecTcpHost => h.turn) frame
    have hostMtu := congrArg (fun h : AppVecTcpHost => h.device_mtu) frame
    have hostOwed := congrArg (fun h : AppVecTcpHost => h.owed_len) frame
    have hostDef := congrArg (fun h : AppVecTcpHost => h.deferred_mask) frame
    have hostReports := congrArg (fun h : AppVecTcpHost => h.reports_owed) frame
    have hostCookie := congrArg (fun h : AppVecTcpHost => h.cookie_sent_at) frame
    have hostMicros := congrArg (fun h : AppVecTcpHost => h.micros) frame
    refine ⟨rfl, rfl, rfl, rfl, tcpSet, tcpNow.trans time, tcpPending, tcpRoom,
      hostClock, hostTurn, hostMtu, hostOwed, hostDef, hostReports, hostCookie, hostMicros,
      ?_, ?_, wake, owes, nativeBound, reports, sendRing⟩
    · change ts.entries.slice.val[0]? = before.sockets.tcp.entries.slice.val[0]?
      rw [afterEntries, entries]
      rfl
    · change ts.entries.slice.val[1]? = before.sockets.tcp.entries.slice.val[1]?
      rw [afterEntries, entries]
      rfl

#print axioms bare_ip_loopback_tcp_listener_handoff_rearmed_with_continuity

#print axioms loopback_add_tcp_full_of_two_named
#print axioms bare_ip_loopback_tcp_listener_handoff_full

#print axioms loopback_tcp_status_of_reached_row

end StackGlue.Poll
