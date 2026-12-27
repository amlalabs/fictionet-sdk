module

public import CoreProofs.Lemmas.Copies
public import FictionetLayerUdp
import all FictionetLayerUdp.Groups.BootstrapMode
import all FictionetLayerUdp.Groups.Meta_Insts_CoreCloneClone_clone
import all FictionetLayerUdp.Groups.Queue
import all FictionetLayerUdp.Groups.Socket_Insts_CoreCloneClone_clone
import all FictionetLayerUdp.Groups.memory_Config
import all FictionetLayerUdp.Groups.memory_Addresses

public section

/-! # `clone` of the UDP layer

A clone of the UDP layer is the layer itself: every socket with both its
queues, and everything the layer keeps beside them. `owned_copies` is the
theorem on vectors, the memory of `OwnedUdp` in `crates/net/src/iface/owned.rs`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp Machines.Storage

namespace UdpClone

theorem queue_copies {M P : Type} {m : core.clone.Clone M} {p : core.clone.Clone P}
    (hm : Copies m) (hp : Copies p) : Copies (Queue.Insts.CoreCloneClone m p) := by
  intro x
  have hm := hm x.meta
  have hp := hp x.payload
  simp [Queue.Insts.CoreCloneClone.clone, hm, hp, lift]

theorem socket_copies {M P : Type} {m : core.clone.Clone M} {p : core.clone.Clone P}
    (hm : Copies m) (hp : Copies p) : Copies (Socket.Insts.CoreCloneClone m p) := by
  intro x
  have hrx : Queue.Insts.CoreCloneClone.clone m p x.rx = ok x.rx := queue_copies hm hp x.rx
  have htx : Queue.Insts.CoreCloneClone.clone m p x.tx = ok x.tx := queue_copies hm hp x.tx
  simp [Socket.Insts.CoreCloneClone.clone, hrx, htx]

theorem addresses_copies {V4 V6 : Type} {v4 : core.clone.Clone V4} {v6 : core.clone.Clone V6}
    (h4 : Copies v4) (h6 : Copies v6) :
    Copies (memory.Addresses.Insts.CoreCloneClone v4 v6) := by
  intro x
  have h4 := h4 x.v4
  have h6 := h6 x.v6
  simp [memory.Addresses.Insts.CoreCloneClone.clone, h4, h6, lift]

theorem meta_copies : Copies Meta.Insts.CoreCloneClone := fun _ => rfl

theorem mode_copies (M : Type) : Copies (BootstrapMode.Insts.CoreCloneClone M) := fun _ => rfl

/-- A clone of the UDP layer is the layer, on any memory whose own `Clone`
copies. -/
theorem udp_copies {M Metas Payload Rows Addresses : Type}
    (memory : memory.Memory M Metas Payload Rows Addresses)
    {rows : core.clone.Clone Rows} {addresses : core.clone.Clone Addresses}
    (hrows : Copies rows) (haddresses : Copies addresses) :
    Copies (Udp.Insts.CoreCloneClone memory rows addresses) := by
  intro x
  have hrows := hrows x.rows
  have haddresses := haddresses x.addresses
  have hmode : BootstrapMode.Insts.CoreCloneClone.clone x.bootstrap = ok x.bootstrap :=
    mode_copies M x.bootstrap
  simp [Udp.Insts.CoreCloneClone.clone, hrows, haddresses, hmode]

/-- The same on vectors: a vector of sockets, each with vectors for its
queues. -/
theorem owned_copies {M Addresses : Type}
    (memory : memory.Memory M (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8))) Addresses)
    {addresses : core.clone.Clone Addresses} (haddresses : Copies addresses) :
    Copies (Udp.Insts.CoreCloneClone memory
      (core.clone.CloneallocvecVec (Socket.Insts.CoreCloneClone
        (core.clone.CloneallocvecVec Meta.Insts.CoreCloneClone)
        (core.clone.CloneallocvecVec core.clone.CloneU8))) addresses) :=
  udp_copies memory
    (copies_vec (socket_copies (copies_vec meta_copies) (copies_vec fun _ => rfl))) haddresses

end UdpClone
