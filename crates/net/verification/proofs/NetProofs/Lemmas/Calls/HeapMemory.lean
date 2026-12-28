import NetProofs.Lemmas.Calls.HeapTcpRows
import NetProofs.Lemmas.Calls.HeapUdpRows
import StackProofs.Top.Clone

/-! # `set_memory`: the memory of a new network on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept SameVec

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- **`set_memory`**: new memory for `cfg`, which owns every block granted; or none, when one was refused and all the
others went back. -/
theorem set_memory_gives (keeps : Keeps heap log) (acquire : Bool) {cfg : sockets.layout.SocketConfig}
    {need : sockets.layout.SocketLayout} (tcp : need.tcp_entries = cfg.tcp.connections)
    (udp : need.udp_entries = cfg.udp.sockets) (start : H) :
    Gives log start (fictionet_net.iface.owned.set_memory acquire heap start cfg need) (FreshMemory cfg) := by
  obtain ⟨row, new, rows⟩ := tcp_rows_gives keeps cfg.tcp
  unfold fictionet_net.iface.owned.set_memory
  rw [tcp, udp]
  refine (rows start).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .owed TcpClone.owed_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .tcpEntry StackClone.tcp_entry_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (udp_rows_gives keeps cfg.udp h) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .udpEntry StackClone.udp_entry_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  exact .done rfl ⟨⟨row, new, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ (held.as (by
    rintro _ ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, rows, owed, rfl⟩, entries, rfl⟩, sockets, rfl⟩, others, rfl⟩
    exact .memory (memory := ⟨_, _, _, _, _, _⟩) rows owed entries sockets others))

end NetCalls
