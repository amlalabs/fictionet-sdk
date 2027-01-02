import StackProofs.Effect.Sockets.TcpAddFirst
import StackProofs.Lemmas.VecTcpRows
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeArenas
import TcpLayer.Top.Calls.RowMemory
import TcpLayer.Top.Calls.SettleClosed
import TcpLayer.Top.Calls.Sizes

/-! # `add_tcp` of the owned tables, computed

The rows of an owned table keep the buffers they were made with, 8192 octets each way. So a new socket takes the first
free row. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackEffect.StorageSliceVec
open SameVec (vec_view vec_runs_view)
open TcpLayerTopInv (bufLaw runsLaw)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The buffers of every socket of the loopback runs. -/
def loopbackTcpBuffers : sockets.layout.TcpBuffers := ⟨8192#usize, 8192#usize, some 8#usize⟩

/-- Named entry created by a first-generation `add_tcp` call. -/
def loopbackNamedTcpEntry (tag : U64) : sockets.TcpEntry :=
  { sockets.TcpEntry.EMPTY with tag, generation := 1#u32, state := .Named }

/-- The row has the memory that a new socket asks for. -/
structure LoopbackRoom (row : LoopbackTcpRow) : Prop where
  receive : row.recv_buffer.storage.val.length = 8192
  send : row.send_buffer.storage.val.length = 8192
  early : row.early.rows.val.length = 8

/-- A row on the memory of the loopback runs has it. -/
theorem LoopbackRoom.of_storage {row : LoopbackTcpRow} (receive : row.recv_buffer.storage = loopbackTcpBuf)
    (send : row.send_buffer.storage = loopbackTcpBuf) (early : row.early.rows = loopbackTcpRuns) : LoopbackRoom row where
  receive := by rw [receive]; exact loopback_tcp_buf_len
  send := by rw [send]; exact loopback_tcp_buf_len
  early := by rw [early]; exact loopback_tcp_runs_len

/-- A row with a send buffer has memory. -/
theorem loopback_has_memory {host : AppVecTcpHost} {at_ : Usize} {row : LoopbackTcpRow}
    (read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows at_ = ok (some row))
    (send : row.send_buffer.storage.val.length = 8192) :
    fictionet_layer_tcp.Tcp.has_memory vecTcpMemory host at_ = ok true :=
  TcpTop.has_memory_of_send vecTcpStorageLaws read (by rw [vec_view]; exact Nat.lt_of_lt_of_eq (by decide) send.symm)

theorem small_row_u32_two (n : Usize) (small : n = 0#usize ∨ n = 1#usize ∨ n = 2#usize) :
    sockets.row_u32 n = ok (some (UScalar.cast .U32 n)) := by
  unfold sockets.row_u32
  simp [lift]
  rcases small with rfl | rfl | rfl <;> decide

/-- An empty entry is free. -/
theorem empty_entry_free : sockets.TcpEntry.EMPTY.state = .Free := by rw [sockets.TcpEntry.EMPTY]

/-- The first socket of an empty entry has generation 1. -/
theorem empty_entry_grown : sockets.TcpEntry.EMPTY.generation + 1#u32 = ok 1#u32 := by
  obtain ⟨n, step, value⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
  rw [sockets.TcpEntry.EMPTY]
  rwa [show n = 1#u32 from UScalar.eq_of_val_eq value] at step

/-- Such a row has just the sizes that a new socket asks for. -/
theorem LoopbackRoom.sizes {host : AppVecTcpHost} {n : Usize} {row : LoopbackTcpRow} (room : LoopbackRoom row)
    (read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows n = ok (some row)) :
    host.buffer_sizes vecTcpMemory n = ok (some (StackEffect.leastFor loopbackTcpBuffers)) := by
  have receive : ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage).len = 8192#usize := by
    rw [vec_view]; exact UScalar.eq_of_val_eq room.receive
  have send : ((bufLaw vecTcpStorageLaws).view row.send_buffer.storage).len = 8192#usize := by
    rw [vec_view]; exact UScalar.eq_of_val_eq room.send
  have early : ((runsLaw vecTcpStorageLaws).view row.early.rows).len = 8#usize := by
    rw [vec_runs_view]; exact UScalar.eq_of_val_eq room.early
  rw [TcpTop.buffer_sizes_of_read vecTcpStorageLaws read, TcpLayerTopStart.placesOf, receive, send, early]
  rfl

/-- `add_tcp` takes the first row that is free. -/
theorem loopback_add_tcp {ss : AppVecSockets} {row : LoopbackTcpRow} {rows n count : Usize} {old : sockets.TcpEntry}
    {generation : U32} {tag : U64} (counted : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok rows)
    (inside : n.val < rows.val)
    (read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ss.tcp.host.rows n = ok (some row))
    (room : LoopbackRoom row)
    (used : ∀ i : Usize, i.val < n.val → ∃ e, ss.tcp.entries.slice[i]? = some e ∧ e.state ≠ .Free)
    (was : ss.tcp.entries.slice[n]? = some old) (free : old.state = .Free)
    (small : n = 0#usize ∨ n = 1#usize ∨ n = 2#usize) (grown : old.generation + 1#u32 = ok generation)
    (tagged : sockets.tag_of ss.tcp.set generation = ok tag) (more : ss.tcp.count + 1#usize = ok count) :
    sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss loopbackTcpBuffers =
      ok (.Ok ⟨tag, UScalar.cast .U32 n⟩, { ss with tcp := { ss.tcp with
        entries := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt n (some (StackEffect.newTcpEntry generation tag)))
        count } }) := by
  refine StackEffect.add_tcp_first vecTcpStorageLaws rfl counted inside ?_ ?_ rfl rfl used was free
    (small_row_u32_two n small) grown tagged more
  · rw [sockets.tcp.TcpSockets.buffer_sizes]
    exact (congrArg (· >>= _) (room.sizes read)).trans (Std.bind_ok _ _)
  · simp only [loopbackTcpBuffers]
    scalar_tac

/-- A settled row keeps its memory. -/
theorem LoopbackRoom.settled {row clean : LoopbackTcpRow} (room : LoopbackRoom row) (cleared : TcpTop.ClearedRow row clean) :
    LoopbackRoom clean :=
  ⟨by rw [cleared.receive]; exact room.receive, by rw [cleared.send]; exact room.send,
    by rw [cleared.runs]; exact room.early⟩

end StackGlue.Poll
