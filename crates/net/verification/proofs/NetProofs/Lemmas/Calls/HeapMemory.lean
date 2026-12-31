import NetProofs.Lemmas.Calls.HeapTcpRows
import NetProofs.Lemmas.Calls.HeapUdpRows
import NetProofs.Lemmas.Calls.TableSlices
import StackProofs.Top.Clone

/-! # `set_memory`: the memory of a new network's sockets on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept SameVec
open fictionet_layer_udp.memory (QueueSizes)
open sockets.layout (TcpBuffers TcpPlaces UdpBuffers)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A G : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event} {limits : NetLimits}

/-- The octets of all the blocks, `tcp` and `udp` the numbers of sockets, when each starts with the places of `placed` and
the queues of `queued`. -/
noncomputable def memoryCost (A : Type) (limits : NetLimits) (tcp udp : Usize) (placed : TcpBuffers → TcpPlaces)
    (queued : UdpBuffers → QueueSizes) : ℕ∞ :=
  rowsCost HeapTcpRow A tcp (fun asked => tcpRowCost A (placed asked)) (eachOf limits.tcp) +
    costOf fictionet_layer_tcp.Owed A limits.resets + costOf sockets.TcpEntry A tcp +
    rowsCost HeapUdpRow A udp (fun asked => queueCost A (queued asked) + queueCost A (queued asked)) (eachOf limits.udp) +
    costOf sockets.UdpEntry A udp

/-- **`set_memory`**: new memory for the sockets of `limits`, which owns every block granted; or none, when one was refused
and all the others went back. The heap `later` is asked nothing. -/
theorem set_memory_gives (keeps : Keeps heap log) {later : fictionet_net.iface.heap.Heap G A} (grows : Grows later)
    (g : G × G) (acquire : Bool) {need : sockets.layout.SocketLayout} (tcp : need.tcp.val = (eachOf limits.tcp).length)
    (udp : need.udp.val = (eachOf limits.udp).length) :
    ∃ placed queued, (∀ asked, StartPlaces later asked (placed asked)) ∧ (∀ asked, StartQueues later asked (queued asked)) ∧
      ∀ start, Gives heap log start (memoryCost A limits need.tcp need.udp placed queued)
        (fictionet_net.iface.owned.set_memory acquire heap later start g (sizesOf limits) need) (NewMemory later limits g) := by
  obtain ⟨whether, is⟩ := grows.later
  obtain ⟨placed, places, tcpRows⟩ := tcp_rows_gives keeps is tcp
  obtain ⟨queued, queues, udpRows⟩ := udp_rows_gives keeps is udp
  refine ⟨placed, queued, places, queues, fun start => ?_⟩
  unfold fictionet_net.iface.owned.set_memory
  refine .after is ((tcpRows start).next (fun _ => rfl) ?_)
  intro tcpTable h newTcp held
  refine .join keeps held (places_gives keeps .owed TcpClone.owed_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .tcpEntry StackClone.tcp_entry_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (udpRows h) (fun _ => rfl) ?_
  intro udpTable h newUdp held
  refine .join keeps held (places_gives keeps .udpEntry StackClone.udp_entry_copies h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  exact .done (thenOk (table_of_block _) (thenOk (table_of_block _) (thenOk (table_of_block _) (thenOk (table_of_block _) rfl))))
    { tcpRows := ⟨newTcp, rfl⟩
      tcpOwed := same_val _ _
      tcpEntries := ⟨need.tcp, tcp, same_val _ _, same_len _ _⟩
      udpRows := ⟨newUdp, rfl⟩
      later := rfl
      udpAddresses := rfl
      udpEntries := ⟨need.udp, udp, same_val _ _, same_len _ _⟩ } (held.as (by
    rintro _ ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, rows, owed, rfl⟩, entries, rfl⟩, sockets, rfl⟩, others, rfl⟩
    exact .memory (memory := ⟨_, _, _, _, _, _⟩) rows owed entries sockets others rfl rfl rfl rfl))

end NetCalls
