import FictionetNet
import StackProofs.Lemmas.OwnedTcpNew
import StackProofs.Lemmas.OwnedUdpNew
import StackProofs.Top.SocketLayout

/-! # New memory on the heap for a socket set

What `iface::owned::set_memory` allocates for `cfg`: vectors of the sizes its
layout asks for, every place at its starting value. That it returns such memory
when the allocator gives it is in `NetProofs/Lemmas/Calls/HeapMemory.lean`. -/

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

/-- A closed connection on new buffers and run tables of `cfg`'s sizes, and a table of `runs` for the boundaries of
the packets sent. -/
abbrev closedRow (cfg : fictionet_layer_tcp.memory.Config) (runs : Usize) : Result VecTcpRow :=
  fictionet_layer_tcp.conn.Conn.closed_with_flight
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run)
    (same 0#u8 cfg.receive_bytes) (same 0#u8 cfg.send_bytes)
    (same fictionet_layer_tcp.assemble.Run.EMPTY cfg.early_runs)
    (same fictionet_layer_tcp.assemble.Run.EMPTY cfg.runs) (same fictionet_layer_tcp.assemble.Run.EMPTY runs)

/-- There is such a connection, and it is what `Tcp::new` asks of a row. -/
theorem closed_row_on (cfg : fictionet_layer_tcp.memory.Config) (runs : Usize) :
    ∃ row, closedRow cfg runs = ok row ∧ OnFresh cfg row :=
  TcpEffect.closed_with_flight_on _ _ _ _ _ _ _ _ _

/-- A new row: its table of boundaries has one for each 17 octets of the send buffer, and two more. -/
def NewTcpRow (cfg : fictionet_layer_tcp.memory.Config) (row : VecTcpRow) : Prop :=
  ∃ runs : Usize, runs.val = cfg.send_bytes.val / 17 + 2 ∧ closedRow cfg runs = ok row

theorem NewTcpRow.on {cfg : fictionet_layer_tcp.memory.Config} {row : VecTcpRow} (new : NewTcpRow cfg row) :
    OnFresh cfg row := by
  obtain ⟨runs, _, made⟩ := new
  obtain ⟨_, again, on⟩ := closed_row_on cfg runs
  exact Library.ok_inj (again.symm.trans made) ▸ on

/-- New memory for `cfg`: closed TCP rows and unbound UDP rows on buffers of `cfg`'s sizes, as many as `cfg` asks
for, with an empty entry for each, `cfg.tcp.resets` empty owed places, and no address. -/
structure FreshMemory (cfg : sockets.layout.SocketConfig) (memory : HeapMemory) : Prop where
  tcp_rows : ∃ row, NewTcpRow cfg.tcp row ∧ memory.tcp_rows = same row cfg.tcp.connections
  tcp_owed : memory.tcp_owed = same fictionet_layer_tcp.NO_RESET cfg.tcp.resets
  tcp_entries : memory.tcp_entries = same sockets.TcpEntry.EMPTY cfg.tcp.connections
  udp_rows : memory.udp_rows = same (emptySocket cfg.udp) cfg.udp.sockets
  udp_addresses : memory.udp_addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  udp_entries : memory.udp_entries = same sockets.UdpEntry.EMPTY cfg.udp.sockets

/-- There is such memory for every configuration. -/
theorem fresh_memory (cfg : sockets.layout.SocketConfig) : ∃ memory, FreshMemory cfg memory := by
  obtain ⟨runs, _, count⟩ := StackTop.SocketLayout.flight_runs_for_spec cfg.tcp.send_bytes
  obtain ⟨row, made, _⟩ := closed_row_on cfg.tcp runs
  exact ⟨⟨_, _, _, _, _, _⟩, ⟨row, ⟨runs, count, made⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end NetCalls
