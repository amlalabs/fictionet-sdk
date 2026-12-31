import StackProofs.Effect.Sockets.UdpQueuesLeft

/-! # The lengths of the queues of a UDP row

A queue of a row with queues of some size has that many places and octets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackGlue.Poll (udpMemOf)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpHasQueues.lengths {row : Socket U P} {sizes : QueueSizes} (has : UdpHasQueues udp row sizes) {queue : Queue U P}
    (mine : queue ∈ [row.rx, row.tx]) {places : Slice Meta} {octets : Slice U8}
    (readPlaces : (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst.as_ref queue.meta = ok places)
    (readOctets : (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref queue.payload = ok octets) :
    places.length = sizes.entries.val ∧ octets.length = sizes.payload_bytes.val := by
  obtain ⟨_, again, entries⟩ := has.places queue mine
  cases Library.ok_inj (readPlaces.symm.trans again)
  obtain ⟨_, again, bytes⟩ := has.bytes queue mine
  cases Library.ok_inj (readOctets.symm.trans again)
  exact ⟨entries, bytes⟩

/-- A socket with room and no port is one that a bind may take. -/
theorem UdpHasQueues.unbound {row : Socket U P} {sizes : QueueSizes} (has : UdpHasQueues udp row sizes)
    (room : 0 < sizes.entries.val ∧ 0 < sizes.payload_bytes.val) (free : row.port = 0#u16) :
    UdpLayerSim.Unbound (udpMemOf udp) row := by
  obtain ⟨places, readPlaces, entries⟩ := has.places row.rx (by simp)
  obtain ⟨octets, readOctets, bytes⟩ := has.bytes row.rx (by simp)
  have some_ : places.len ≠ 0#usize := fun none_ => by
    have := congrArg UScalar.val none_
    rw [Slice.len_val, entries] at this
    exact room.1.ne' this
  simp [UdpLayerSim.Unbound, Socket.unbound, free, UdpLayerSim.sizes_of_reads readPlaces readOctets, QueueSizes.none, some_]

end StackEffect
