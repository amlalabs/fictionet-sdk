import NetProofs.Lemmas.Calls.HeapRows
import NetProofs.Lemmas.Calls.QueueMemory
import UdpLayer.Top.Clone

/-! # `udp_rows`: the UDP rows of a new network on a heap

The one place the bodies of `queue`, `udp_memory` and `udp_row` on a heap with a log, and of what fills the table, are
opened. -/

open Aeneas Aeneas.Std Result
open NetAccept SameVec StackEffect
open fictionet_layer_udp.memory (QueueSizes)
open fictionet_stack.sockets.layout (UdpBuffers)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- The octets of the blocks of one queue. -/
noncomputable def queueCost (A : Type) (sizes : QueueSizes) : ℕ∞ :=
  costOf fictionet_layer_udp.Meta A sizes.entries + costOf U8 A sizes.payload_bytes

/-- `queue`: an empty queue on new blocks. -/
private theorem queue_gives (keeps : Keeps heap log) (sizes : QueueSizes) (start : H) :
    Gives heap log start (queueCost A sizes) (fictionet_net.iface.owned.queue heap start sizes) (· = emptyQueue sizes) := by
  unfold fictionet_net.iface.owned.queue
  refine (places_gives keeps .datagram UdpClone.meta_copies start _ _).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .octet (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  exact .done (thenOk (new_queue sizes) rfl) rfl
    (held.as (by rintro _ ⟨_, _, entries, octets, rfl⟩; exact .queue entries octets (new_queue sizes)))

/-- `udp_memory`: two such queues, and the unbound row on them holds every block. -/
private theorem udp_memory_ends (keeps : Keeps heap log) (sizes : QueueSizes) (start : H) :
    Ends heap log start (queueCost A sizes + queueCost A sizes) (fictionet_net.iface.owned.udp_memory heap start sizes)
      fun memory h => memory = ⟨emptyQueue sizes, emptyQueue sizes⟩ ∧
        Holding heap log start h (queueCost A sizes + queueCost A sizes) (emptySocket sizes) (Owns (emptySocket sizes)) := by
  unfold fictionet_net.iface.owned.udp_memory
  refine (queue_gives keeps sizes start).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (queue_gives keeps sizes h) (fun _ => rfl) ?_
  rintro _ h rfl held
  exact .inl ⟨_, h, rfl, rfl, held.as (by rintro _ ⟨_, _, rx, tx, rfl⟩; exact .udpRow rx tx)⟩

/-- `udp_row`: an unbound row on two such queues. -/
private theorem udp_row_gives (keeps : Keeps heap log) (sizes : QueueSizes) (start : H) :
    Gives heap log start (queueCost A sizes + queueCost A sizes) (fictionet_net.iface.owned.udp_row heap start sizes)
      (· = emptySocket sizes) := by
  unfold fictionet_net.iface.owned.udp_row
  rcases udp_memory_ends keeps sizes start with ⟨_, h, ran, rfl, held⟩ | ⟨h, ran, gaveUp⟩
  · exact .inl ⟨_, h, thenOk ran (thenOk (unbound_empty sizes) rfl), rfl, held⟩
  · exact .inr ⟨h, thenOk ran rfl, gaveUp⟩

/-- **`udp_rows`**: an unbound row on new blocks for each socket of the groups, with queues of the sizes it starts with. -/
theorem udp_rows_gives (keeps : Keeps heap log) {G : Type} {later : fictionet_net.iface.heap.Heap G A} {whether : Bool}
    (is : later.LATER = ok whether) {groups : Slice (Usize × UdpBuffers)} {n : Usize} (count : n.val = (eachOf groups).length) :
    ∃ queued : UdpBuffers → QueueSizes, (∀ asked, StartQueues later asked (queued asked)) ∧ ∀ start,
      Gives heap log start
        (rowsCost HeapUdpRow A n (fun asked => queueCost A (queued asked) + queueCost A (queued asked)) (eachOf groups))
        (fictionet_net.iface.owned.udp_rows heap start n groups whether)
        fun table => List.Forall₂ (NewUdpRow later) (eachOf groups) table.val := by
  choose queued chosen starts using start_queues is
  refine ⟨queued, starts, fun start => ?_⟩
  unfold fictionet_net.iface.owned.udp_rows
  exact rows_give (make := fun sizes h => fictionet_net.iface.owned.udp_row heap h sizes)
    (push := fun sizes h rows left => fictionet_net.iface.owned.push_udp_rows_loop heap h rows sizes left)
    (loop := fun h rows i => fictionet_net.iface.owned.fill_udp_rows_loop heap h groups whether rows i)
    (fill := fun h rows => fictionet_net.iface.owned.fill_udp_rows heap h rows groups whether)
    keeps chosen
    (fun asked h => (udp_row_gives keeps (queued asked) h).weaken fun is => is ▸ new_udp_row (starts asked))
    (fun _ _ _ _ => by
      rw [fictionet_net.iface.owned.push_udp_rows_loop]
      split
      exacts [congrArg _ (funext fun | (none, _) | (some _, _) => rfl), rfl])
    (fun _ _ _ => by rw [fictionet_net.iface.owned.fill_udp_rows_loop]; rfl)
    (fun _ => by rw [fictionet_net.iface.owned.fill_udp_rows]) (fun _ _ => by rw [fictionet_net.iface.owned.fill_udp_rows]) count start

end NetCalls
