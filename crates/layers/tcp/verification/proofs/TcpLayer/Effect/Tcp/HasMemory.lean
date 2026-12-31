import Library
import FictionetLayerTcp.Groups.Tcp_has_memory
import RfcFormTcpRowPlaces
import TcpLayer.Effect.Assemble.RunsCapacity
import TcpLayer.Effect.Ring.Capacity

/-! # `Tcp::has_memory`, the one place proofs read it

A place has memory when there is a row and either of its buffers has an octet or its table of reported runs a place:
`RowPlaces.HasMemory` of the row's sizes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}

/-- A place without a row has no memory. -/
theorem Tcp.has_memory_none (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none) :
    Tcp.has_memory mem s at_ = ok false := by
  simp only [Tcp.has_memory, slot, bind_ok]

/-- A place with memory has a row. -/
theorem Tcp.row_of_has_memory {o : Option (conn.Conn Bf Rn)} (memory : Tcp.has_memory mem s at_ = ok true)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok o) : ∃ c, o = some c := by
  cases o with
  | none => exact nomatch Library.ok_inj ((Tcp.has_memory_none slot).symm.trans memory)
  | some c => exact ⟨c, rfl⟩

/-- A row's answer, from its sizes. -/
theorem Tcp.has_memory_some {c : conn.Conn Bf Rn} {places : RowPlaces}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (sizes : MemoryHas mem c.recv_buffer.storage c.send_buffer.storage c.early.rows c.sacked.rows places) :
    ∃ b, Tcp.has_memory mem s at_ = ok b ∧ (b = true ↔ places.HasMemory) := by
  obtain ⟨⟨_, receive, receive_len⟩, ⟨_, send, send_len⟩, _, ⟨_, runs, runs_len⟩⟩ := sizes
  simp only [Tcp.has_memory, slot, bind_ok, capacity_eq receive, capacity_eq send, runs_capacity_eq, runs,
    receive_len, send_len, runs_len]
  exact ⟨_, rfl, by simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc, RowPlaces.HasMemory]⟩

end TcpEffect
