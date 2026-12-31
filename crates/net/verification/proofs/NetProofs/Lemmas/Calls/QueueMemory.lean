import NetProofs.Lemmas.Calls.Times
import StackProofs.Lemmas.EmptyQueue
import UdpLayer.Top.QueueNew

/-! # A new UDP row

The one place the body of `unbound` is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept SameVec StackEffect
open fictionet_layer_udp.memory (QueueSizes)
open sockets.layout (UdpBuffers)

set_option autoImplicit false

namespace NetCalls

/-- `unbound` on two new queues. -/
theorem unbound_empty (sizes : QueueSizes) :
    fictionet_net.iface.build.unbound (emptyQueue sizes) (emptyQueue sizes) = ok (emptySocket sizes) := by
  unfold fictionet_net.iface.build.unbound
  rfl

/-- `Queue::new` on new memory. -/
theorem new_queue (sizes : QueueSizes) :
    newQueue (same fictionet_layer_udp.Meta.EMPTY sizes.entries) (same 0#u8 sizes.payload_bytes) = ok (emptyQueue sizes) :=
  UdpLayerTop.queue_new_eq _ _ _ _ _ _

variable {A G : Type} {later : fictionet_net.iface.heap.Heap G A} {asked : UdpBuffers} {sizes : QueueSizes} {row : HeapUdpRow}

/-- It is a new row for a socket that starts with queues of these sizes. -/
theorem new_udp_row (start : StartQueues later asked sizes) : NewUdpRow later asked (emptySocket sizes) :=
  ⟨sizes, _, _, _, _, _, _, start, same_val _ _, same_val _ _, same_val _ _, same_val _ _, new_queue sizes, new_queue sizes, rfl⟩

/-- And every new row is one. -/
theorem _root_.NetAccept.NewUdpRow.made (new : NewUdpRow later asked row) :
    ∃ sizes, StartQueues later asked sizes ∧ row = emptySocket sizes := by
  obtain ⟨sizes, _, _, _, _, _, _, start, rxMeta, txMeta, rx, tx, rxQueue, txQueue, rfl⟩ := new
  rw [rxMeta.same, rx.same, new_queue] at rxQueue
  rw [txMeta.same, tx.same, new_queue] at txQueue
  cases Library.ok_inj rxQueue
  cases Library.ok_inj txQueue
  exact ⟨sizes, start, rfl⟩

/-- The sizes a new network chooses for a row are those `StartQueues` says. -/
theorem start_queues {whether : Bool} (is : later.LATER = ok whether) (asked : UdpBuffers) : ∃ sizes,
    (if whether then ok QueueSizes.NONE else sockets.layout.queue_sizes asked) = ok sizes ∧ StartQueues later asked sizes := by
  cases whether with
  | true => exact ⟨_, rfl, .inl ⟨is, by rw [QueueSizes.NONE]⟩⟩
  | false => exact ⟨_, by rw [sockets.layout.queue_sizes]; rfl, .inr ⟨is, rfl⟩⟩

end NetCalls
