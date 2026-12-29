import NetProofs.Lemmas.Calls.HeapRows
import StackProofs.Lemmas.OwnedUdpNew
import UdpLayer.Top.Clone
import UdpLayer.Top.QueueNew

/-! # `udp_rows`: the UDP rows of a new network on a heap

The one place the bodies of `queue`, `unbound`, `udp_row`, `udp_rows` and what
fills them are opened. -/

open Aeneas Aeneas.Std Result
open NetAccept SameVec StackEffect

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- The octets of the blocks of one queue. -/
noncomputable def queueCost (A : Type) (cfg : fictionet_layer_udp.memory.Config) : ℕ∞ :=
  costOf fictionet_layer_udp.Meta A cfg.entries + costOf U8 A cfg.payload_bytes

/-- And of all the rows, each on two queues. -/
noncomputable def udpRowsCost (A : Type) (cfg : fictionet_layer_udp.memory.Config) : ℕ∞ :=
  rowsCost HeapUdpRow A cfg.sockets cfg.sockets (queueCost A cfg + queueCost A cfg)

/-- `queue`: an empty queue on new blocks. -/
private theorem queue_gives (keeps : Keeps heap log) (cfg : fictionet_layer_udp.memory.Config) (start : H) :
    Gives heap log start (queueCost A cfg) (fictionet_net.iface.owned.queue heap start cfg) (· = emptyQueue cfg) := by
  unfold fictionet_net.iface.owned.queue
  refine (places_gives keeps .datagram UdpClone.meta_copies start _ _).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .octet (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  have made : newQueue (same _ cfg.entries) (same _ cfg.payload_bytes) = ok (emptyQueue cfg) :=
    UdpLayerTop.queue_new_eq _ _ _ _ _ _
  exact .done (thenOk made rfl) rfl (held.as (by rintro _ ⟨_, _, entries, octets, rfl⟩; exact .queue entries octets made))

/-- `udp_row`: an unbound row on two such queues. -/
private theorem udp_row_gives (keeps : Keeps heap log) (cfg : fictionet_layer_udp.memory.Config) (start : H) :
    Gives heap log start (queueCost A cfg + queueCost A cfg) (fictionet_net.iface.owned.udp_row heap start cfg) (· = emptySocket cfg) := by
  unfold fictionet_net.iface.owned.udp_row
  refine (queue_gives keeps cfg start).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (queue_gives keeps cfg h) (fun _ => rfl) ?_
  rintro _ h rfl held
  have made : fictionet_net.iface.build.unbound (emptyQueue cfg) (emptyQueue cfg) = ok (emptySocket cfg) := by
    unfold fictionet_net.iface.build.unbound
    rfl
  exact .done (thenOk made rfl) rfl (held.as (by rintro _ ⟨_, _, rx, tx, rfl⟩; exact .udpRow rx tx))

/-- The steps of `fill_udp_rows`. -/
private theorem fills_rows (cfg : fictionet_layer_udp.memory.Config) :
    Fills heap (fun h => fictionet_net.iface.owned.udp_row heap h cfg) cfg.sockets
      (fun h rows => fictionet_net.iface.owned.fill_udp_rows_loop heap h cfg rows)
      (fun h rows => fictionet_net.iface.owned.fill_udp_rows heap h rows cfg) where
  done len := by
    rw [fictionet_net.iface.owned.fill_udp_rows_loop]
    exact thenOk len (ite_eq_right (by scalar_tac))
  stop len less made := by
    rw [fictionet_net.iface.owned.fill_udp_rows_loop]
    exact thenOk len ((ite_eq_left less).trans (thenOk made rfl))
  more len less made pushed := by
    rw [fictionet_net.iface.owned.fill_udp_rows_loop]
    exact thenOk len ((ite_eq_left less).trans (thenOk made (thenOk pushed rfl)))
  refused := by unfold fictionet_net.iface.owned.fill_udp_rows; exact rfl
  full looped full := by unfold fictionet_net.iface.owned.fill_udp_rows; exact thenOk looped (thenOk full rfl)
  short looped full back := by unfold fictionet_net.iface.owned.fill_udp_rows; exact thenOk looped (thenOk full (thenOk back rfl))

/-- **`udp_rows`**: `cfg.sockets` unbound rows, each on new blocks. -/
theorem udp_rows_gives (keeps : Keeps heap log) (cfg : fictionet_layer_udp.memory.Config) (start : H) :
    Gives heap log start (udpRowsCost A cfg) (fictionet_net.iface.owned.udp_rows heap start cfg)
      (· = same (emptySocket cfg) cfg.sockets) := by
  unfold fictionet_net.iface.owned.udp_rows
  exact rows_give keeps (fills_rows cfg) (udp_row_gives keeps cfg) start

end NetCalls
