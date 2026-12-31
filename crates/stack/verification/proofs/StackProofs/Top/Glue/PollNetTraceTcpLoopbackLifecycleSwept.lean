import StackProofs.Effect.Sockets.TcpAddFirst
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

/-- An add that takes row 0 names a socket that was never opened. The TCP host stays as it was. -/
theorem added_unopened {ss next : AppVecSockets} {handle : sockets.TcpHandle} {rows : Usize}
    (counted : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok rows)
    (slot : UScalar.cast .Usize handle.row = 0#usize)
    (add : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss loopbackTcpBuffers = ok (.Ok handle, next)) :
    next.tcp.host = ss.tcp.host ∧ ∃ now, next.tcp.entries.val[0]? = some now ∧ now.opened = none := by
  obtain ⟨is, _, _, _, _, taken⟩ := StackEffect.add_tcp_took vecTcpStorageLaws vecTcpEntriesLawful rfl counted add
  have now := taken.now
  rw [slot, ← Library.ok_inj ((show _ = ok next.tcp.entries.slice from rfl).symm.trans taken.left)] at now
  exact ⟨by rw [is], _, (slice_getElem?_eq_val ..).symm.trans now, StackEffect.newTcpEntry_opened _ _⟩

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
    start.noUdp.leaving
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
  have counted : sockets.tcp.TcpSockets.rows Net.tcp after.swept.tcp = ok (loopbackEntriesCount (spare.map Prod.snd)) := by
    unfold sockets.tcp.TcpSockets.rows Tcp.memory
    rw [Std.bind_ok]
    exact count
  have slot : UScalar.cast .Usize after.handle.row = 0#usize := by
    rw [after.sameSlot, start.oldSlot]
    exact UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq]; rfl)
  have free : after.swept.tcp.entries.val[0]? = some { start.leaving with state := .Free } := by
    rw [after.sweptEntries]
    exact first_entry _ _ _
  obtain ⟨host, now, nowAt, unopened⟩ := added_unopened counted slot after.add
  obtain ⟨empty, status, facts⟩ := status_of_unopened after.live (host ▸ rowAt) nowAt unopened closed unread unsent
  obtain ⟨peer, peerStatus, waits_⟩ := loopback_tcp_status_of_reached_row after.reused.tcp client 1#usize start.clientRow
    start.clientEntry .TimeWait after.clientLive after.clientRow after.clientEntry
    (by simp only [waits, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]) ring
  have minted := (StackEffect.add_tcp_named Net.storage.tcpEntries after.add).1
  let r : Reuse old client data out after.swept := {
    mintedClient, handle := after.handle, minted, reused := after.reused, empty, peer, add := after.add, status
    stale := refused_of_names start.oldTagNonzero after.oldAfter.rowOfErr data out, clientStatus := peerStatus }
  have zero : old.row.val = 0 := by rw [start.oldSlot]; rfl
  have again := r.rowAgain (before := { start.leaving with state := .Free }) counted (by rw [zero]; exact free)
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
