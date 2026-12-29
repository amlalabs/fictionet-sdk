import IpLayer.Top.Clone
import RfcFormIpCalls.Memory

/-! # `clone` of an IP layer that owns its memory -/

open Aeneas Aeneas.Std
open fictionet_layer_ip Machines.Storage
open _root_.Ip.Calls (IpMemory)

namespace IpClone

/-- `clone` of an IP layer that owns its memory gives the layer it was made from. -/
theorem owned_copies (A : Type) : Copies (Ip.Insts.CoreCloneClone IpMemory.owned.mem
    (Host.Insts.CoreCloneClone IpMemory.owned.mem
      (icmp.Icmp.Insts.CoreCloneClone (memory.OwnedIp.Insts.CoreCloneClone A) IpMemory.owned.mem
        (core.clone.CloneallocvecVec icmp.Message.Insts.CoreCloneClone)
        (core.clone.CloneallocvecVec core.clone.CloneU8))
      (core.clone.CloneArray 4#usize Cidr4.Insts.CoreCloneClone)
      (core.clone.CloneArray 4#usize Cidr6.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize routes.Route4.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize routes.Route6.Insts.CoreCloneClone)
      (core.clone.CloneArray 61#usize PathMtu4.Insts.CoreCloneClone)
      (core.clone.CloneArray 61#usize Pmtu6.Insts.CoreCloneClone))
    (reasm.Reassembly.Insts.CoreCloneClone (memory.OwnedIp.Insts.CoreCloneClone A) IpMemory.owned.mem
      (core.clone.CloneallocvecVec core.clone.CloneU8)
      (core.clone.CloneArray 4#usize reasm.Slot.Insts.CoreCloneClone))) :=
  ip_copies _ (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_vec (fun _ => rfl)) (copies_vec (fun _ => rfl))
    (copies_vec (fun _ => rfl)) (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)

end IpClone
