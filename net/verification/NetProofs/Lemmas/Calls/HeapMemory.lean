import NetProofs.Lemmas.Calls.FreshMemory
import NetProofs.Lemmas.Calls.HeapTcpRows
import NetProofs.Lemmas.Calls.HeapUdpRows
import StackProofs.Top.Clone

/-! # `set_memory`: the memory of a new network on the heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open SameVec StackEffect

set_option autoImplicit false

namespace NetCalls

/-- The allocator gives everything a socket set for `cfg` holds. -/
structure MemoryGiven (cfg : sockets.layout.SocketConfig) : Prop where
  tcp_rows : TcpRowsGiven cfg.tcp
  tcp_owed : Gives fictionet_layer_tcp.Owed cfg.tcp.resets
  tcp_entries : Gives sockets.TcpEntry cfg.tcp.connections
  udp_rows : UdpRowsGiven cfg.udp
  udp_entries : Gives sockets.UdpEntry cfg.udp.sockets

/-- `set_memory`: new memory for `cfg`, when the allocator gives it. -/
theorem set_memory_gives (acquire : Bool) {cfg : sockets.layout.SocketConfig} {need : sockets.layout.SocketLayout}
    (tcp : need.tcp_entries = cfg.tcp.connections) (udp : need.udp_entries = cfg.udp.sockets) :
    ∃ memory, FreshMemory cfg memory ∧
      GivesWhen (fictionet_net.iface.owned.set_memory acquire cfg need) (MemoryGiven cfg) memory := by
  obtain ⟨row, new, tcpRows⟩ := tcp_rows_gives cfg.tcp
  refine ⟨⟨_, _, _, _, _, _⟩, ⟨⟨row, new, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold fictionet_net.iface.owned.set_memory
  rw [tcp, udp]
  exact GivesWhen.of_iff
    (tcpRows.next rfl
      ((places_gives TcpClone.owed_copies cfg.tcp.resets _).next rfl
        ((places_gives StackClone.tcp_entry_copies cfg.tcp.connections _).next rfl
          ((udp_rows_gives cfg.udp).next rfl
            ((places_gives StackClone.udp_entry_copies cfg.udp.sockets _).last rfl rfl)))))
    ⟨fun ⟨tcpRows, tcpOwed, tcpEntries, udpRows, udpEntries⟩ => ⟨tcpRows, tcpOwed, tcpEntries, udpRows, udpEntries⟩,
      fun given => ⟨given.tcp_rows, given.tcp_owed, given.tcp_entries, given.udp_rows, given.udp_entries⟩⟩

end NetCalls
