import StackProofs.Effect.Sockets.MemoryMatches
import StackProofs.Effect.Sockets.UdpQueuesLeft
import StackProofs.Lemmas.VecTcpRows
import TcpLayer.Top.Calls.RowMemory

/-! # Tables on vectors whose rows come with their memory

On vectors each row keeps the memory it comes with, so a new socket set takes the rows when each has some. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackEffect.StorageSliceVec
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace SameVec

/-- A row with a send buffer has memory. -/
theorem tcp_memory_matches {table : sockets.tcp.TcpSockets Unit _ _ _ _ _}
    (sends : ∀ i row, vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table.host.rows i = ok (some row) →
      0 < row.send_buffer.storage.slice.val.length) :
    sockets.tcp.TcpSockets.memory_matches vecTcpSocketsMemory table = ok true := by
  refine tcp_memory_matches_iff.mpr ⟨_, vec_count _, fun i inside => ⟨false, rfl, ?_⟩⟩
  rw [Slice.len_val] at inside
  have read := (vec_row table.host.rows i).trans (congrArg ok (List.getElem?_eq_getElem inside))
  exact TcpTop.has_memory_of_send vecTcpStorageLaws read (vec_view _ ▸ sends i _ read)

/-- A row with places for datagrams has queues. -/
theorem udp_memory_matches {table : sockets.udp.UdpSockets Unit _ _ _ _ _}
    (places : ∀ row ∈ table.udp.rows.slice.val, 0 < row.rx.meta.slice.val.length) :
    sockets.udp.UdpSockets.memory_matches (vecUdpSocketsMemory .Off) table = ok true := by
  refine udp_memory_matches_iff.mpr ⟨_, vec_count _, fun i inside => ?_⟩
  rw [Slice.len_val] at inside
  have read := (vec_row table.udp.rows i).trans (congrArg ok (List.getElem?_eq_getElem inside))
  let queue := table.udp.rows.slice.val[i.val].rx
  refine ⟨false, ⟨queue.meta.slice.len, queue.payload.slice.len⟩, rfl,
    udpQueueSizes_iff.mpr ⟨_, read, UdpLayerSim.sizes_of_reads rfl rfl⟩, ?_⟩
  have some_ : queue.meta.slice.len ≠ 0#usize := fun none_ =>
    (places _ (List.getElem_mem inside)).ne' ((Slice.len_val _).symm.trans (congrArg UScalar.val none_))
  simp [QueueSizes.none, some_]

end SameVec
