import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleStatus
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleReuse
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinTerminalReuse

/-! # The swept row under its next socket

The sweep resets the released row. The add then names it again: the new socket is closed and empty,
the client's socket still waits out old segments, and the listener's still listens. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem first_entry (first second : sockets.TcpEntry) (third : Option sockets.TcpEntry) :
    (loopbackEntriesList first second third)[0]? = some first := by
  cases third <;> rfl

/-- An add that takes row 0 from the free entry there names a socket that was never opened. The TCP
host stays as it was. -/
theorem added_unopened {ss next : AppVecSockets} {handle : sockets.TcpHandle} {free : sockets.TcpEntry} {rows : Usize}
    (count : tcpRows.count ss.tcp.host.rows = ok rows) (some_ : 0#usize < rows)
    (entry : ss.tcp.entries.val[0]? = some free) (isFree : free.state = .Free)
    (fits : free.generation < core.num.U32.MAX)
    (add : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss = ok (.Ok handle, next)) :
    next.tcp.host = ss.tcp.host ∧ ∃ now, next.tcp.entries.val[0]? = some now ∧ now.opened = none := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at add
  obtain ⟨⟨_, _⟩, added, add⟩ := Library.bind_ok_inv add
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj add
  obtain ⟨found, counted, added⟩ := Library.bind_ok_inv added
  have same_ : found = rows := by
    unfold sockets.tcp.TcpSockets.rows Tcp.memory at counted
    rw [Std.bind_ok] at counted
    exact Library.ok_inj (counted.symm.trans count)
  subst same_
  obtain ⟨⟨_, _, _⟩, loop, added⟩ := Library.bind_ok_inv added
  simp only [Std.uncurry_apply_pair] at added
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj added
  refine ⟨rfl, ?_⟩
  have view : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
      ok (ss.tcp.entries.slice, alloc.vec.Vec.mk) := rfl
  have first : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 0#usize = ok (some free, fun now => ss.tcp.entries.slice.set_opt 0#usize now) := by
    unfold core.slice.Slice.get_mut
    change ok (ss.tcp.entries.val[0]?, _) = _
    rw [entry]
  rw [sockets.tcp.TcpSockets.add_loop, ite_eq_left some_, view, Std.bind_ok, Std.uncurry_apply_pair, first,
    Std.bind_ok, Std.uncurry_apply_pair] at loop
  dsimp only at loop
  rw [isFree] at loop
  simp only [Std.bind_ok, ↓reduceIte] at loop
  rw [ite_eq_left fits] at loop
  obtain ⟨generation, _, loop⟩ := Library.bind_ok_inv loop
  obtain ⟨tag, _, loop⟩ := Library.bind_ok_inv loop
  obtain ⟨_, _, loop⟩ := Library.bind_ok_inv loop
  obtain ⟨row, small, loop⟩ := Library.bind_ok_inv loop
  cases row with
  | none =>
    unfold sockets.row_u32 at small
    simp [lift] at small
  | some row =>
    have stored := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj loop)).2).1
    rw [← stored]
    exact ⟨_, slice_set_opt_some_getElem?_self ss.tcp.entries.slice 0#usize _ (List.getElem?_eq_some_iff.mp entry).1,
      by unfold sockets.TcpEntry.EMPTY; rfl⟩

/-- The row the sweep leaves: closed, with nothing in its buffers. The table is as large as before. -/
theorem swept_row {ss : AppVecSockets} {old client : sockets.TcpHandle} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    {start : LoopbackTcpTerminalPreSweep ss old client spare} (after : LoopbackTcpTerminalReuse start) :
    ∃ row, tcpRows.row after.swept.tcp.host.rows 0#usize = ok (some row) ∧ row.incarnation.state = .Closed ∧
      row.recv_buffer.len = 0#usize ∧ row.send_buffer.len = 0#usize ∧ after.swept.tcp.set = ss.tcp.set ∧
      tcpRows.count after.swept.tcp.host.rows = ok (loopbackEntriesCount (spare.map Prod.snd)) := by
  have atZero : tcpRows.row ss.tcp.host.rows 0#usize = ok (some start.closed) := by
    rw [start.rows]
    exact loopbackTcpRowsOf_row0 _ _ _
  have rowCount : tcpRows.count ss.tcp.host.rows = ok (loopbackEntriesCount (spare.map Prod.snd)) := by
    rw [start.rows, loopbackTcpRowsOf_count]
    cases spare <;> rfl
  obtain ⟨resetHost, row, settle, reset, rowAt, sameCount, _⟩ :=
    tcp_settle_closed_row_spec (tcp := vecTcpSocketsMemory) vecTcpStorageLaws
      atZero start.closedState start.closedReports start.closedReset start.prepared
  have nonzero : ss.tcp.count ≠ 0#usize := by
    intro zero
    have count := start.count
    rw [zero] at count
    cases spare <;> contradiction
  have clientKept : start.clientEntry.state ≠ .Leaving := by
    rw [start.clientNamed]
    intro eq
    cases eq
  obtain ⟨sweep, _⟩ := finish_egress_poll_leaving_slot0_settles ss resetHost
    start.leaving start.clientEntry (spare.map Prod.snd) start.touched start.room start.pending start.reports start.now
    nonzero rowCount (sameCount.trans rowCount) start.entries start.leavingState clientKept start.spareKept settle
  have same_ := (Library.ok_pair_inj (after.sweep.symm.trans sweep)).2
  refine ⟨row, by rw [same_]; exact rowAt, ?_⟩
  have cleared := reset
  rw [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq, TcpEffect.ring_clear_eq,
    TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq] at cleared
  obtain ⟨_, empty, cleared⟩ := Library.bind_ok_inv cleared
  obtain ⟨_, _, empty⟩ := Library.bind_ok_inv empty
  obtain ⟨_, _, empty⟩ := Library.bind_ok_inv empty
  simp only [Std.bind_ok] at cleared
  rw [← Library.ok_inj cleared, ← Library.ok_inj empty, same_]
  exact ⟨rfl, rfl, rfl, rfl, sameCount.trans rowCount⟩

section

variable {ss : AppVecSockets} {old client : sockets.TcpHandle} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
  {start : LoopbackTcpTerminalPreSweep ss old client spare}

/-- The row again, as one part of the trace. -/
theorem reuse_of_swept (after : LoopbackTcpTerminalReuse start) (data out : Slice U8) (mintedClient : client.tag ≠ 0#u64)
    (waits : start.clientRow.incarnation.state = .TimeWait)
    (ring : RingWf (bufLaw vecTcpStorageLaws) start.clientRow.send_buffer)
    (port : U16) (listener : Option sockets.TcpHandle)
    (listens : ∀ handle, listener = some handle → handle.row = 2#u32 ∧
      ∃ row, spare = some (row, loopbackRearmedListenerEntry handle.tag port) ∧ row.incarnation.state = .Listen ∧
        RingWf (bufLaw vecTcpStorageLaws) row.send_buffer) :
    ∃ r : Reuse old client data out after.swept, r.Facts ∧ r.reused = after.reused ∧ StillListens listener after.reused := by
  obtain ⟨row, rowAt, closed, unread, unsent, set_, count⟩ := swept_row after
  have some_ : 0#usize < loopbackEntriesCount (spare.map Prod.snd) := by
    cases spare
    · show 0#usize < 2#usize; decide
    · show 0#usize < 3#usize; decide
  have small : ∀ n, sockets.tcp.TcpSockets.rows Net.tcp after.swept.tcp = ok n → n.val ≤ U32.max := by
    intro n counted
    unfold sockets.tcp.TcpSockets.rows Tcp.memory at counted
    rw [Std.bind_ok] at counted
    rw [← Library.ok_inj (count.symm.trans counted)]
    cases spare
    · change (2#usize : Usize).val ≤ U32.max; scalar_tac
    · change (3#usize : Usize).val ≤ U32.max; scalar_tac
  have free : after.swept.tcp.entries.val[0]? = some { start.leaving with state := .Free } := by
    rw [after.sweptEntries]
    exact first_entry _ _ _
  obtain ⟨host, now, nowAt, unopened⟩ := added_unopened count some_ free rfl start.generationFits after.add
  obtain ⟨empty, status, facts⟩ := status_of_unopened after.live (host ▸ rowAt) nowAt unopened closed unread unsent
  obtain ⟨peer, peerStatus, waits_⟩ := loopback_tcp_status_of_reached_row after.reused.tcp client 1#usize start.clientRow
    start.clientEntry .TimeWait after.clientLive after.clientRow after.clientEntry
    (by simp only [waits, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]) ring
  have minted := (socketSet_add_tcp_ok_spec Net.storage.tcpEntries rfl small after.add).2.2.2.2.2.2.1
  let r : Reuse old client data out after.swept := {
    mintedClient, handle := after.handle, minted, reused := after.reused, empty, peer, add := after.add, status
    stale := refused_of_names start.oldTagNonzero after.oldAfter.rowOfErr data out, clientStatus := peerStatus }
  have zero : old.row.val = 0 := by rw [start.oldSlot]; rfl
  have again := r.rowAgain (before := { start.leaving with state := .Free }) small (by rw [zero]; exact free)
    (by rw [set_]; exact start.oldTag) (by rw [show _ = start.leaving.tag from rfl, start.leavingTag]; exact start.oldTagNonzero.symm)
    after.sameSlot
  refine ⟨r, ⟨again.row, again.tag, again.generation, facts, waits_⟩, rfl, fun handle isHandle => ?_⟩
  obtain ⟨slot, row, isSpare, listening, fits⟩ := listens handle isHandle
  obtain ⟨status, run, state⟩ := loopback_tcp_status_of_reached_row after.reused.tcp handle 2#usize row
    (loopbackRearmedListenerEntry handle.tag port) .Listen
    (row_of_at_entry (UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, slot]; rfl)) (after.spareEntry _ _ isSpare) rfl)
    (after.spareRow _ _ isSpare) (after.spareEntry _ _ isSpare)
    (by simp only [listening, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]) fits
  exact ⟨slot, status, run, state⟩

end

#print axioms added_unopened
#print axioms swept_row
#print axioms reuse_of_swept

end StackGlue.Poll.TcpLoopback
