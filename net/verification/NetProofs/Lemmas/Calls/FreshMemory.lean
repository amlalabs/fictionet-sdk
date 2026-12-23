import FictionetNet
import StackProofs.Lemmas.OwnedTcpNew
import StackProofs.Lemmas.OwnedUdpNew

/-! # New memory on the heap for a socket set

What `iface::owned::set_memory` allocates for `cfg`: vectors of the sizes its
layout asks for, every place at its starting value. That function is not
translated (Aeneas has no model of `Vec::try_reserve_exact`), so nothing here
says it returns such memory. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open SameVec StackEffect

set_option autoImplicit false

namespace NetCalls

/-- Heap memory for a socket set. -/
abbrev HeapMemory : Type :=
  fictionet_net.iface.build.SetMemory Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec VecTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)
    (alloc.vec.Vec sockets.UdpEntry) (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec VecUdpRow) StorageSliceVec.UdpAddresses

/-- New memory for `cfg`: closed TCP rows and unbound UDP rows on buffers of `cfg`'s sizes, as many as `cfg` asks
for, with an empty entry for each, `cfg.tcp.resets` empty owed places, and no address. -/
structure FreshMemory (cfg : sockets.layout.SocketConfig) (memory : HeapMemory) : Prop where
  tcp_rows : ∃ row, OnFresh cfg.tcp row ∧ memory.tcp_rows = same row cfg.tcp.connections
  tcp_owed : memory.tcp_owed = same fictionet_layer_tcp.NO_RESET cfg.tcp.resets
  tcp_entries : memory.tcp_entries = same sockets.TcpEntry.EMPTY cfg.tcp.connections
  udp_rows : memory.udp_rows = same (emptySocket cfg.udp) cfg.udp.sockets
  udp_addresses : memory.udp_addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  udp_entries : memory.udp_entries = same sockets.UdpEntry.EMPTY cfg.udp.sockets

/-- There is such memory for every configuration. -/
theorem fresh_memory (cfg : sockets.layout.SocketConfig) : ∃ memory, FreshMemory cfg memory := by
  obtain ⟨row, _, on⟩ := TcpEffect.closed_with_flight_on
    StorageSliceVec.vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
    StorageSliceVec.vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
    StorageSliceVec.vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
    StorageSliceVec.vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
    (same 0#u8 cfg.tcp.receive_bytes) (same 0#u8 cfg.tcp.send_bytes)
    (same fictionet_layer_tcp.assemble.Run.EMPTY cfg.tcp.early_runs)
    (same fictionet_layer_tcp.assemble.Run.EMPTY cfg.tcp.runs)
    (same fictionet_layer_tcp.assemble.Run.EMPTY 0#usize)
  exact ⟨⟨_, _, _, _, _, _⟩, ⟨row, on, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end NetCalls
