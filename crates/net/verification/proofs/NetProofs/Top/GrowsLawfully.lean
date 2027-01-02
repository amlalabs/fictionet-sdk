import NetProofs.Acceptance.HeapOfAllocator
import NetProofs.Lemmas.Calls.GrowMessages

/-! # Every memory that a network gives IP grows as IP's theorem asks

`IpLayerTop.ip_meets_rfc_with_acquisition` assumes `GrowsLawful` of IP's memory. `memory::OwnedIp` is the memory of every network
that a program makes, with the octets of the messages in a block, in octets that were lent, or on the heap of an allocator. -/

open Aeneas Aeneas.Std Result
open NetAccept (AnswersRequests Grows noHeap noHeap_grows onAllocator on_allocator_grows)
open fictionet_net.iface.heap (Heap)
open fictionet_net.iface.heap.OnHeapU8AH.Insts (Fictionet_layer_ipMemoryMessageOctets)

set_option autoImplicit false

namespace NetCalls

/-- What IP's theorem assumes of `memory::OwnedIp`, as translated, with the octets of the messages in `octets`. -/
def OwnedGrowsLawful (A : Type) {B : Type} (octets : fictionet_layer_ip.memory.MessageOctets B) : Prop :=
  let mem := fictionet_layer_ip.memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A
    A octets
  Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst mem.more_message_bytes

/-- On a heap that a network grows from. -/
theorem heap_grows_lawful {A G : Type} {heap : Heap G A} (grows : Grows heap) :
    OwnedGrowsLawful A (Fictionet_layer_ipMemoryMessageOctets heap) := by
  rw [OwnedGrowsLawful, ← heap_ip_is_translated grows]
  exact ⟨_, rfl, fun _ => messages_grow grows⟩

/-- **Every memory that a public constructor gives a network's IP is lawful**: a block, lent octets (`build_in`), and the heap of
any allocator (`build`) that answers each request (`AnswersRequests`): granted with the places and the old values, or refused with
nothing changed. -/
theorem owned_grows_lawful (A : Type) :
    OwnedGrowsLawful A (fictionet_layer_ip.fictionet_block.block.BlockU8A.Insts.Fictionet_layer_ipMemoryMessageOctets A) ∧
    OwnedGrowsLawful A (Fictionet_layer_ipMemoryMessageOctets (noHeap A)) ∧
    ∀ {G : Type} {asks : Heap G A}, AnswersRequests asks →
      OwnedGrowsLawful A (Fictionet_layer_ipMemoryMessageOctets (onAllocator asks)) :=
  ⟨⟨false, by
      simp only [fictionet_layer_ip.memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A.MESSAGE_BYTES_GROW,
        fictionet_layer_ip.fictionet_block.block.BlockU8A.Insts.Fictionet_layer_ipMemoryMessageOctets.GROW], nofun⟩,
    heap_grows_lawful (noHeap_grows A), fun answers => heap_grows_lawful (on_allocator_grows answers)⟩

end NetCalls
