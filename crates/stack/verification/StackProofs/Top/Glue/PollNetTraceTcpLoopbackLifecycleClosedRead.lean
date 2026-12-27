import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleClosedReadRelease
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSwept
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSeams

/-! # The last calls of a connection whose octets are read after its end

The connection has closed with octets unread and the program still holds the handle. The status says
closed, with the octets. One read gives them all, and every later read answers that the peer
finished. The release frees the row at once, and the next add gives it out one generation on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem list_first (first second : sockets.TcpEntry) (third : Option sockets.TcpEntry) :
    (loopbackEntriesList first second third)[0]? = some first := by
  cases third <;> rfl

/-- The next socket on a row that a release has just freed. -/
theorem reuse_of_freed {ss : AppVecSockets} {old client : sockets.TcpHandle} {entry clientEntry : sockets.TcpEntry}
    {clean clientRow : LoopbackTcpRow} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)} (data out : Slice U8)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf clean clientRow (spare.map Prod.fst))
    (entries : ss.tcp.entries.val = loopbackEntriesList (freed entry) clientEntry (spare.map Prod.snd))
    (closed : clean.incarnation.state = .Closed) (unread : clean.recv_buffer.len = 0#usize)
    (unsent : clean.send_buffer.len = 0#usize) (slot : old.row = 0#u32) (mintedOld : old.tag ≠ 0#u64)
    (given : sockets.tag_of ss.tcp.set entry.generation = ok old.tag) (fits : entry.generation < core.num.U32.MAX)
    (count : ss.tcp.count.val < Usize.max) (mintedClient : client.tag ≠ 0#u64) (clientSlot : client.row = 1#u32)
    (clientTag : client.tag = clientEntry.tag) (waits : clientRow.incarnation.state = .TimeWait)
    (clientSends : RingWf (bufLaw vecTcpStorageLaws) clientRow.send_buffer)
    (port : U16) (listener : Option sockets.TcpHandle)
    (listens : SpareListens spare listener port) :
    ∃ r : Reuse old client data out ss, r.Facts ∧ StillListens listener r.reused := by
  have rowCount : tcpRows.count ss.tcp.host.rows = ok (loopbackEntriesCount (spare.map Prod.snd)) := by
    rw [rows, loopbackTcpRowsOf_count]
    cases spare <;> rfl
  have some_ : 0#usize < loopbackEntriesCount (spare.map Prod.snd) := by
    cases spare
    · show 0#usize < 2#usize; decide
    · show 0#usize < 3#usize; decide
  have small : ∀ n, sockets.tcp.TcpSockets.rows Net.tcp ss.tcp = ok n → n.val ≤ U32.max := by
    intro n counted
    unfold sockets.tcp.TcpSockets.rows Tcp.memory at counted
    rw [Std.bind_ok] at counted
    rw [← Library.ok_inj (rowCount.symm.trans counted)]
    cases spare
    · change (2#usize : Usize).val ≤ U32.max; scalar_tac
    · change (3#usize : Usize).val ≤ U32.max; scalar_tac
  have free : ss.tcp.entries.val[0]? = some (freed entry) := by rw [entries]; exact list_first _ _ _
  have zero : old.row.val = 0 := by rw [slot]; rfl
  obtain ⟨handle, reused, add, newZero, _, clientAt, spareAt⟩ :=
    add_tcp_reuses_free_slot0 ss (freed entry) clientEntry (spare.map Prod.snd) rowCount entries rfl fits count
  obtain ⟨host, now, nowAt, unopened⟩ := added_unopened rowCount some_ free rfl fits add
  have sameSlot : handle.row = old.row := newZero.trans slot.symm
  have genKept : ∀ e, ss.tcp.entries.slice[UScalar.cast .Usize old.row]? = some e → e.generation = entry.generation := by
    intro e found
    rw [show UScalar.cast .Usize old.row = 0#usize from
      UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, slot]; rfl)] at found
    obtain rfl := Option.some.inj ((show _ = _ from free).symm.trans found)
    rfl
  obtain ⟨_, _, names, stale, _⟩ :=
    socketSet_add_tcp_same_slot_reuse_fresh Net.storage.tcpEntries (ss := ss) rfl small given genKept add sameSlot
  have live : sockets.tcp.TcpSockets.row_of Net.tcp reused.tcp handle = ok (.Ok 0#usize) := by
    rw [names, show UScalar.cast .Usize handle.row = 0#usize from
      UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, newZero]; rfl)]
  have rowAt : tcpRows.row reused.tcp.host.rows 0#usize = ok (some clean) := by
    rw [host, rows]; exact loopbackTcpRowsOf_row0 _ _ _
  obtain ⟨empty, status, facts⟩ := status_of_unopened live rowAt nowAt unopened closed unread unsent
  obtain ⟨peer, peerStatus, waits_⟩ := loopback_tcp_status_of_reached_row reused.tcp client 1#usize clientRow
    clientEntry .TimeWait
    (row_of_at_entry (UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, clientSlot]; rfl)) clientAt clientTag)
    (by rw [host, rows]; exact loopbackTcpRowsOf_row1 _ _ _) clientAt
    (by simp only [waits, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]) clientSends
  have minted := (socketSet_add_tcp_ok_spec Net.storage.tcpEntries rfl small add).2.2.2.2.2.2.1
  let r : Reuse old client data out ss := {
    mintedClient, handle, minted, reused, empty, peer, add, status
    stale := refused_of_names mintedOld stale data out, clientStatus := peerStatus }
  have again := r.rowAgain (before := freed entry) small (by rw [zero]; exact free) given mintedOld.symm sameSlot
  refine ⟨r, ⟨again.row, again.tag, again.generation, facts, waits_⟩, fun handle isHandle => ?_⟩
  obtain ⟨slot, row, isSpare, listening, sends⟩ := listens handle isHandle
  have entryAt := spareAt _ (by rw [isSpare]; rfl)
  obtain ⟨status, run, state⟩ := loopback_tcp_status_of_reached_row reused.tcp handle 2#usize row
    (loopbackRearmedListenerEntry handle.tag port) .Listen
    (row_of_at_entry (UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, slot]; rfl)) entryAt rfl)
    (by rw [host, rows, isSpare]; exact loopbackTcpRowsOf_row2 _ _ _) entryAt
    (by simp only [listening, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]) sends
  exact ⟨slot, status, run, state⟩

/-- Part 4 of `UnreadEnd`, from the state in which its last poll leaves the rows. -/
theorem closed_read_runs : ClosedReadRuns := by
  intro server client spare i ss port listener out room listens start
  have table := start.table
  have at_ : ClosedRowAt ss.tcp server start.serverEntry start.serverRow start.clientRow (spare.map Prod.fst)
      hello.val := {
    named := row_of_at_entry (UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, table.serverSlot]; rfl))
      (by rw [table.entries]; exact list_first _ _ _) table.serverTag.symm
    slot := table.serverSlot, entryAt := by rw [table.entries]; exact list_first _ _ _
    tag := table.serverTag, opened := table.serverOpened, rows := table.rows, closed := start.closed
    owned := start.owned, finished := start.finished, received := start.holds.ring, sends := start.sendRing
    octets := start.holds.octets }
  have some_ : hello.val ≠ [] := fun none_ => absurd (congrArg List.length none_) (by change ¬ (6 = 0); decide)
  obtain ⟨closed, statusClosed, closedState, closedRecv, closedQueue⟩ := at_.status
  obtain ⟨count, shown, buffer, cold, mask, filled, drained, read, counted, bytes, left, wrote, kept⟩ := at_.read some_ room
  obtain ⟨empty, statusEmpty, emptyState, emptyRecv, emptyQueue⟩ := left.status
  obtain ⟨clean, released, release, cleanClosed, unread, unsent, host, entries, set_, count_⟩ :=
    ClosedRowAt.release (ss := { ss with tcp := drained }) (second := start.clientEntry)
      (third := spare.map Prod.snd) left (kept.now.trans table.tableNow)
      (wrote.trans (by rw [table.entries]; cases spare <;> rfl)) start.serverReports start.serverReset
      (by rw [kept.host]; exact table.prepared) (by rw [kept.host]; exact table.reportsOwed)
  have few : released.tcp.count.val < Usize.max := by
    have three : ss.tcp.count.val ≤ 3 := by
      rw [table.count]
      cases spare <;> simp
    have less : released.tcp.count.val ≤ ss.tcp.count.val := by
      rw [count_, show ({ ss with tcp := drained } : AppVecSockets).tcp.count = ss.tcp.count from kept.count]
      have := Library.usize_saturating_sub_val ss.tcp.count 1#usize
      omega
    scalar_tac
  obtain ⟨reuse, facts, still⟩ := reuse_of_freed (client := client) hello out (by rw [host]) entries cleanClosed unread
    unsent table.serverSlot table.serverMinted
    (by rw [set_]; exact (congrArg (sockets.tag_of · _) kept.set).trans table.serverMint) table.serverGeneration few
    table.clientMinted table.clientSlot table.clientTag.symm start.clientWaits start.clientRing port listener listens
  let r : ClosedRead server client out ss := {
    released := released, drained := drained, filled := filled, count := count, closed := closed, empty := empty
    statusClosed := statusClosed, read := read, again := left.read_finished out, statusEmpty := statusEmpty
    release := release, reuse := reuse }
  refine ⟨r, ⟨counted, ⟨closedState, closedRecv.mpr some_, closedQueue⟩, bytes,
    ⟨emptyState, ?_, UScalar.eq_of_val_eq emptyQueue⟩, facts⟩, still⟩
  change empty.can_recv = false
  cases can : empty.can_recv with
  | false => rfl
  | true => exact absurd rfl (emptyRecv.mp can)

#print axioms reuse_of_freed
#print axioms closed_read_runs

end StackGlue.Poll.TcpLoopback
