module

public import CoreProofs.Lemmas.Copies
public import FictionetLayerUdp
import all FictionetLayerUdp.Groups.BootstrapMode
import all FictionetLayerUdp.Groups.Meta_Insts_CoreCloneClone_clone
import all FictionetLayerUdp.Groups.Queue
import all FictionetLayerUdp.Groups.Socket
import all FictionetLayerUdp.Groups.memory_Config
import all FictionetLayerUdp.Groups.memory_Addresses

public section

/-! # `clone` of the UDP layer

A clone of the UDP layer is the layer itself: every socket with both its
queues, and everything the layer keeps beside them. `udp_clone` says it for the
rows that the memory's own `clone` gives.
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

/-- A clone of the UDP layer is the layer on the clone of its rows. -/
theorem udp_clone {M Metas Payload Rows Addresses : Type}
    (memory : memory.Memory M Metas Payload Rows Addresses)
    {rows : core.clone.Clone Rows} {addresses : core.clone.Clone Addresses}
    (haddresses : Copies addresses) {x : Udp M Metas Payload Rows Addresses} {copy : Rows}
    (hrows : rows.clone x.rows = ok copy) :
    (Udp.Insts.CoreCloneClone memory rows addresses).clone x = ok { x with rows := copy } := by
  have haddresses := haddresses x.addresses
  have hmode : BootstrapMode.Insts.CoreCloneClone.clone x.bootstrap = ok x.bootstrap :=
    mode_copies M x.bootstrap
  simp [Udp.Insts.CoreCloneClone.clone, hrows, haddresses, hmode]

end UdpClone
