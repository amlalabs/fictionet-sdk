import FictionetLayerUdp
import StackProofs.Lemmas.SameVec
import UdpLayer.Top.QueuesFit

/-! # A new queue on the heap, and a new UDP socket on two -/

open Aeneas Aeneas.Std Result fictionet_layer_udp SameVec

set_option autoImplicit false

namespace StackEffect

/-- A UDP row on the heap. -/
abbrev VecUdpRow := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

/-- An empty queue of the size `sizes`. -/
def emptyQueue (sizes : memory.QueueSizes) : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8) :=
  { «meta» := same Meta.EMPTY sizes.entries, payload := same 0#u8 sizes.payload_bytes,
    start := 0#usize, len := 0#usize, tail := 0#usize }

/-- An unbound socket on two such queues. -/
def emptySocket (sizes : memory.QueueSizes) : VecUdpRow :=
  { port := 0#u16, waiting := 0#usize, address := none, checked4 := .Unchecked,
    checked6 := .Unchecked, remote := none, bootstrap := .Off, rx := emptyQueue sizes, tx := emptyQueue sizes }

/-- Its size is the one asked for. -/
theorem empty_queue_sizes (sizes : memory.QueueSizes) : Queue.sizes (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Meta)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Meta) (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8) (emptyQueue sizes) = ok sizes :=
  (UdpLayerSim.sizes_of_reads rfl rfl).trans (by rw [emptyQueue, same_len, same_len])

/-- Both queues of such a socket have the sizes asked for. -/
theorem empty_socket_fits (sizes : memory.QueueSizes) {half : Nat} (entries : sizes.entries.val ≤ half)
    (payload : sizes.payload_bytes.val ≤ half) : UdpLayerSim.QueuesFit (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Meta)
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (emptySocket sizes) sizes.entries.val sizes.payload_bytes.val half
      ⟨(same Meta.EMPTY sizes.entries).slice, (same 0#u8 sizes.payload_bytes).slice,
        (same Meta.EMPTY sizes.entries).slice, (same 0#u8 sizes.payload_bytes).slice⟩ := by
  have metaLen := same_length Meta.EMPTY sizes.entries
  have byteLen := same_length 0#u8 sizes.payload_bytes
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

end StackEffect
