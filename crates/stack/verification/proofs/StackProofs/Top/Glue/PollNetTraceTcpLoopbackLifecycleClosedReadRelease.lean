import StackProofs.Top.Glue.PollTcpClosedRelease
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleClosedReadRow
import TcpLayer.Top.Calls.Pull

/-! # The release of a CLOSED row frees it at once

Nothing is left to send for the connection, so the row is reset and its entry is free when the call
returns, with no poll. The other rows and their entries stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev Table := sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
  (alloc.vec.Vec assemble.Run) (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec Owed)

/-- The entry of a released row, once the row is settled. -/
def freed (entry : sockets.TcpEntry) : sockets.TcpEntry :=
  { entry with tag := 0#u64, state := .Free, opened := none, room := 0#usize }

private theorem entry_mut {entries : alloc.vec.Vec sockets.TcpEntry} {entry : sockets.TcpEntry}
    (at_ : entries.val[0]? = some entry) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries.slice 0#usize =
      ok (some entry, fun now => entries.slice.set_opt 0#usize now) := by
  unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
  change ok (entries.val[0]?, _) = _
  rw [at_]

private theorem entry_set {entries : alloc.vec.Vec sockets.TcpEntry} (now : sockets.TcpEntry)
    {first second : sockets.TcpEntry} {third : Option sockets.TcpEntry}
    (list : entries.val = loopbackEntriesList first second third) :
    (alloc.vec.Vec.mk (entries.slice.set_opt 0#usize (some now))).val = loopbackEntriesList now second third := by
  show (entries.slice.set_opt 0#usize (some now)).val = _
  rw [Slice.set_opt_val_eq, list_set_opt_some]
  change entries.val.set 0 now = _
  rw [list]
  cases third <;> rfl

theorem ClosedRowAt.release {ss : AppVecSockets} {handle : sockets.TcpHandle} {entry second : sockets.TcpEntry}
    {row other : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {third : Option sockets.TcpEntry} {data : List U8}
    (at_ : ClosedRowAt ss.tcp handle entry row other extra data) (now : ss.tcp.now = 0#u64)
    (entries : ss.tcp.entries.val = loopbackEntriesList entry second third)
    (rowReports : row.reports.pending = false) (reset : row.reset = .None)
    (prepared : ss.tcp.host.prepared = .Nothing) (reports : ss.tcp.host.reports_owed = false) :
    ∃ clean released, sockets.SocketSet.release_tcp Net.tcp Net.udp ss handle = ok (.Ok (), released) ∧
      clean.incarnation.state = .Closed ∧ clean.recv_buffer.len = 0#usize ∧ clean.send_buffer.len = 0#usize ∧
      (LoopbackRoom row → LoopbackRoom clean) ∧
      released.tcp.host = { ss.tcp.host with rows := loopbackTcpRowsOf clean other extra } ∧
      released.tcp.entries.val = loopbackEntriesList (freed entry) second third ∧ released.tcp.set = ss.tcp.set ∧
      released.tcp.count = core.num.Usize.saturating_sub ss.tcp.count 1#usize := by
  obtain ⟨back, place, put⟩ := loopbackTcpRowsOf_row_mut0 row other extra
  have placed : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ss.tcp.host.rows 0#usize =
      ok (some row, back) := by rw [at_.rows]; exact place
  have same : back (some row) = ss.tcp.host.rows := (put row).trans at_.rows.symm
  obtain ⟨clean, settle, state, received, sent, receive, send⟩ :=
    tcp_settle_closed_row_host (mem := vecTcpMemory) vecTcpStorageLaws.rows placed at_.closed rowReports reset prepared
  rw [put] at settle
  let leaving : sockets.TcpEntry := { entry with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }
  let left : Table := { ss.tcp with
    entries := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 0#usize (some leaving))
    count := core.num.Usize.saturating_sub ss.tcp.count 1#usize
    pending := true, due_at := 0#u64, input := true, touched := true }
  let last : Table := { left with
    host := { ss.tcp.host with rows := loopbackTcpRowsOf clean other extra }
    entries := alloc.vec.Vec.mk (left.entries.slice.set_opt 0#usize (some (freed entry))) }
  have list : left.entries.val = loopbackEntriesList leaving second third := entry_set leaving entries
  have leave : sockets.tcp.TcpSockets.leave vecTcpSocketsMemory ss.tcp 0#usize = ok left := by
    unfold sockets.tcp.TcpSockets.leave
    rw [show vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
      ok (ss.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) from rfl, Std.bind_ok, Std.uncurry_apply_pair,
      entry_mut at_.entryAt, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [Std.bind_ok, show lift (core.num.Usize.saturating_sub ss.tcp.count 1#usize) = ok _ from rfl, Std.bind_ok]
    unfold sockets.tcp.TcpSockets.mark_input
    rfl
  have pull : sockets.tcp.TcpSockets.pull_reports vecTcpSocketsMemory left left.now = ok (false, left) := by
    unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
    rw [TcpTop.pull_nothing_same _ (show left.host.reports_owed = false from reports)
      (.inr (by rw [show left.now = 0#u64 from now]; exact Nat.zero_le _))]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
  have free : sockets.tcp.TcpSockets.free_if_settled vecTcpSocketsMemory left 0#usize = ok last := by
    unfold sockets.tcp.TcpSockets.free_if_settled
    rw [pull]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    rw [StackEffect.tcpSockets_settle_iff.mpr ⟨_, .keeps rfl settle, rfl⟩, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [↓reduceIte]
    rw [show vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut left.entries =
      ok (left.entries.slice, fun s => alloc.vec.Vec.mk s) from rfl, Std.bind_ok, Std.uncurry_apply_pair,
      entry_mut (entry := leaving) (by rw [list]; cases third <;> rfl), Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only [last, freed, leaving]
  have remove : sockets.tcp.TcpSockets.remove vecTcpSocketsMemory ss.tcp 0#usize = ok last := by
    unfold sockets.tcp.TcpSockets.remove
    rw [show stream.Tcp.abort_at vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host ss.tcp.now 0#usize =
      ok (some false, ss.tcp.host) by rw [now]; exact tcp_abort_closed (mem := vecTcpMemory) placed same at_.closed]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [show sockets.tcp.TcpSockets.leave vecTcpSocketsMemory _ 0#usize = ok left from leave, Std.bind_ok]
    exact free
  have release : sockets.tcp.TcpSockets.release vecTcpSocketsMemory ss.tcp 0#usize = ok last := by
    unfold sockets.tcp.TcpSockets.release
    rw [show sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory ss.tcp 0#usize = _ from at_.live.name_at, Std.bind_ok]
    dsimp only
    rw [show Tcp.host_call vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host ss.tcp.now
      (.Release ⟨0#usize, row.generation⟩) = ok (.Refused .ConnectionDoesNotExist, ss.tcp.host) by
        rw [now]; exact tcp_release_closed (mem := vecTcpMemory) placed same at_.closed row.generation]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact remove
  have named : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handle = ok (.Ok 0#usize) := at_.named
  have all : sockets.SocketSet.release_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss handle =
      ok (.Ok (), { ss with tcp := last }) := by
    unfold sockets.SocketSet.release_tcp
    rw [named, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    rw [release, Std.bind_ok]
  exact ⟨clean, _, all, state, received, sent,
    fun room => ⟨receive ▸ room.receive, send ▸ room.send⟩, rfl, entry_set (freed entry) list, rfl, rfl⟩

#print axioms ClosedRowAt.release

end StackGlue.Poll.TcpLoopback
