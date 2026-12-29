import NetProofs.Lemmas.Calls.HeapTcpRows
import NetProofs.Lemmas.Calls.HeapUdpRows
import NetProofs.Lemmas.Calls.TableSlices
import StackProofs.Top.Clone

/-! # `set_memory`: the memory of a new network on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept SameVec

set_option autoImplicit false

namespace NetCalls

universe u

variable {A G : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- The octets of all the blocks. -/
noncomputable def memoryCost (A : Type) (cfg : sockets.layout.SocketConfig) (flights : Usize) : ℕ∞ :=
  tcpRowsCost A cfg.tcp flights + costOf fictionet_layer_tcp.Owed A cfg.tcp.resets +
    costOf sockets.TcpEntry A cfg.tcp.connections + udpRowsCost A cfg.udp + costOf sockets.UdpEntry A cfg.udp.sockets

/-- **`set_memory`**: new memory for `cfg`, which owns every block granted; or none, when one was refused and all the
others went back. The heap `later` is asked nothing. -/
theorem set_memory_gives (keeps : Keeps heap log) (later : fictionet_net.iface.heap.Heap G A) (g : G) (acquire : Bool)
    {cfg : sockets.layout.SocketConfig} {need : sockets.layout.SocketLayout} (tcp : need.tcp_entries = cfg.tcp.connections)
    (udp : need.udp_entries = cfg.udp.sockets) :
    ∃ flights : Usize, flights.val = 2 * (cfg.tcp.send_bytes.val / 17 + 2) ∧ ∀ start : H, Gives heap log start (memoryCost A cfg flights)
      (fictionet_net.iface.owned.set_memory acquire heap later start g cfg need) (FreshMemory cfg g) := by
  obtain ⟨row, flights, new, count, rows⟩ := tcp_rows_gives keeps cfg.tcp
  refine ⟨flights, count, fun start => ?_⟩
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
  have opened {T : Type} (value : T) (n : Usize) :
      fictionet_block.table.Table.Insts.CoreConvertFromBlock.from (A := A) (same value n) = ok ⟨same value n, n⟩ := by
    rw [table_of_block, show (same value n).len = n from same_len value n]
  exact .done (thenOk (opened _ _) (thenOk (opened _ _) rfl)) ⟨⟨row, new, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ (held.as (by
    rintro _ ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, rows, owed, rfl⟩, entries, rfl⟩, sockets, rfl⟩, others, rfl⟩
    exact .memory (memory := ⟨_, _, _, _, _, _⟩) rows owed entries sockets others
      (same_len _ _).symm (same_len _ _).symm))

end NetCalls
