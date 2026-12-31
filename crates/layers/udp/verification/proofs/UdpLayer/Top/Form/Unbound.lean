import FictionetLayerUdp
import Library

/-! # Effect of `Socket::unbound` -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `Socket::unbound` says that a BIND may take the socket `s`. -/
abbrev Unbound (s : Socket M P) : Prop :=
  Socket.unbound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok true

variable {mem} in
/-- It says so just of a socket with no port and with memory for the datagrams it receives: places for them, or octets. -/
theorem unbound_iff {s : Socket M P} : Unbound mem s ↔ s.port = 0#u16 ∧
    ∃ places octets, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.rx.meta = ok places ∧
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.rx.payload = ok octets ∧
      (places.length ≠ 0 ∨ octets.length ≠ 0) := by
  have empty {α : Type} (list : Slice α) : Slice.len list = 0#usize ↔ list.length = 0 := by
    simp [UScalar.eq_equiv, Slice.length]
  unfold Unbound Socket.unbound
  split
  next free =>
    cases places : mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.rx.meta <;>
      cases octets : mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.rx.payload <;>
      simp [free, Queue.sizes, places, octets, memory.QueueSizes.none, empty]
  next named => simp [named]

variable {mem} in
theorem Unbound.port {s : Socket M P} (unbound : Unbound mem s) : s.port = 0#u16 := (unbound_iff.mp unbound).1

end UdpLayerSim
