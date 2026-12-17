import StackProofs.Top.Glue.PollPublicTcpLoopbackFinHost

/-! # Native slot-1 close on the exact loopback socket table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The exact row change made by successful close on the drained client. -/
def loopbackClientCloseRow (client : LoopbackTcpRow) : LoopbackTcpRow :=
  { client with
    incarnation := { client.incarnation with
      state := .FinWait1
      cold_mask := client.incarnation.cold_mask &&& (~~~conn.COLD_IW)
      send := { client.incarnation.send with fin := .Queued } }
    owes := true
    changed := true }

/-- The close call replaces the client row and drops its socket entry's room. -/
def loopbackClientCloseSockets (ss : AppVecSockets) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (entry : sockets.TcpEntry) : AppVecSockets :=
  { ss with tcp := { ss.tcp with
    host := { ss.tcp.host with rows := loopbackTcpRowsOf server (loopbackClientCloseRow client) extra }
    entries := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 1#usize (some { entry with room := 0#usize }))
    due_at := 0#u64
    input := true
    touched := true
    called := true } }

/-- Execute close on the original client handle in either exact arena.
Only the selected row, its room field and the native close flags change. -/
theorem loopback_native_client_close
    (ss : AppVecSockets) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (entryAt : ss.tcp.entries.val[1]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handle = ok (.Ok 1#usize))
    (established : client.incarnation.state = .Established) (owned : client.orphaned = false)
    (noFin : client.incarnation.send.fin = .None) (idle : client.incarnation.idle = .Off)
    (empty : client.send_buffer.len = 0#usize) (noReports : client.reports.pending = false)
    (clock : ss.tcp.host.clock = 0#u64) (now : ss.tcp.now = 0#u64) (rowNow : client.now = 0#u64) :
    sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory ss.tcp handle =
      ok (.Ok (), (loopbackClientCloseSockets ss server client extra entry).tcp) := by
  let closed := loopbackClientCloseRow client
  let hostAfter : AppVecTcpHost := { ss.tcp.host with rows := loopbackTcpRowsOf server closed extra }
  let dropped := { ss.tcp with
    entries := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 1#usize (some { entry with room := 0#usize })) }
  have dropRoom : sockets.tcp_calls.TcpSockets.drop_room vecTcpSocketsMemory ss.tcp 1#usize =
      ok dropped := by
    unfold sockets.tcp_calls.TcpSockets.drop_room
    have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
        ok (ss.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) := rfl
    rw [write, Std.bind_ok, Std.uncurry_apply_pair]
    have entryMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
        ss.tcp.entries.slice 1#usize = ok (some entry, fun x => ss.tcp.entries.slice.set_opt 1#usize x) := by
      change ok (ss.tcp.entries.val[1]?, _) = _
      rw [entryAt]
    rw [entryMut, Std.bind_ok, Std.uncurry_apply_pair]
  have userClose : user.Conn.close bRef bMut eRef eMut client = ok (.Ok (), closed) := by
    unfold user.Conn.close user.Conn.close_refusal
    simp only [noFin, established, ↓reduceIte, Std.bind_ok]
    unfold alive.Conn.idle_on
    simp only [idle, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    have unsent {row : LoopbackTcpRow} (rowEmpty : row.send_buffer.len = 0#usize) :
        conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
      have castZero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
      rw [conn.Conn.unsent_eq, rowEmpty, castZero]
      simp only [TcpEffect.sub0_eq, lift, Std.bind_ok]
      congr 1
      apply UScalar.eq_of_val_eq
      simp [Library.u64_saturating_sub_val]
    rw [unsent]
    · simp only [Std.bind_ok, ↓reduceIte, lift, closed, loopbackClientCloseRow, idle]
    · exact empty
  obtain ⟨put, nativeRow, restore⟩ := loopbackTcpRowsOf_row_mut1 server client extra
  have mutable : tcpRows.row_mut ss.tcp.host.rows 1#usize = ok (some client, put) := by rw [rows]; exact nativeRow
  have closer : stream.Tcp.close_at vecTcpMemory ss.tcp.host ss.tcp.now 1#usize =
      ok (some (.Ok ()), hostAfter) := by
    unfold stream.Tcp.close_at
    rw [now, loopback_step_clock_zero ss.tcp.host clock, Std.bind_ok, Std.uncurry_apply_pair,
      mutable, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [established, owned, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, rowNow, show ¬ ((0#u64 : U64) > 0#u64) by decide]
    have eta : ({ client with
        incarnation.state := .Established
        orphaned := false
        now := 0#u64 } : LoopbackTcpRow) = client := by rw [← established, ← owned, ← rowNow]
    rw [eta, userClose, Std.bind_ok, Std.uncurry_apply_pair,
      show closed.reports.pending = false from noReports]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, restore, hostAfter]
  unfold sockets.tcp_calls.TcpSockets.close
  rw [lookup, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  rw [dropRoom, Std.bind_ok, show dropped.host = ss.tcp.host from rfl,
    show dropped.now = ss.tcp.now from rfl]
  have closerNative : stream.Tcp.close_at
      vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host ss.tcp.now 1#usize =
      ok (some (.Ok ()), hostAfter) := closer
  rw [closerNative, Std.bind_ok, Std.uncurry_apply_pair]
  simp [sockets.tcp.TcpSockets.mark_input, dropped, hostAfter, closed, loopbackClientCloseSockets]

#print axioms loopback_native_client_close

end StackGlue.Poll
