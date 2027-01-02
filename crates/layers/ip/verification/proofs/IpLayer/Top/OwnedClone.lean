import IpLayer.Top.Clone
import RfcFormIpCalls.Memory

/-! # `clone` of an IP layer that owns its memory -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines.Storage
open _root_.Ip.Calls (MessageMemory)

namespace IpClone

/-- `clone` of an IP layer that owns its memory gives the layer on the clone of the octets of its ICMP messages. -/
theorem owned_clone (A : Type) (octets : MessageMemory) {bytes : core.clone.Clone octets.MessageBytes} {x : octets.owned.State}
    {copy} (run : bytes.clone x.host.icmp.bytes = ok copy) :
    (Ip.Insts.CoreCloneClone octets.owned.mem
      (Host.Insts.CoreCloneClone octets.owned.mem
        (icmp.Icmp.Insts.CoreCloneClone (memory.OwnedIp.Insts.CoreCloneClone A octets.MessageBytes) octets.owned.mem
          (core.clone.CloneallocvecVec icmp.Message.Insts.CoreCloneClone) bytes)
        (core.clone.CloneArray 4#usize Cidr4.Insts.CoreCloneClone)
        (core.clone.CloneArray 4#usize Cidr6.Insts.CoreCloneClone)
        (core.clone.CloneArray 8#usize routes.Route4.Insts.CoreCloneClone)
        (core.clone.CloneArray 8#usize routes.Route6.Insts.CoreCloneClone)
        (core.clone.CloneArray 61#usize PathMtu4.Insts.CoreCloneClone)
        (core.clone.CloneArray 61#usize Pmtu6.Insts.CoreCloneClone))
      (reasm.Reassembly.Insts.CoreCloneClone (memory.OwnedIp.Insts.CoreCloneClone A octets.MessageBytes) octets.owned.mem
        (core.clone.CloneallocvecVec core.clone.CloneU8)
        (core.clone.CloneArray 4#usize reasm.Slot.Insts.CoreCloneClone))).clone x = ok { x with host.icmp.bytes := copy } :=
  ip_clone _ (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _)
    (copies_array (fun _ => rfl) _) (copies_vec (fun _ => rfl)) (copies_vec (fun _ => rfl))
    (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _) run

end IpClone
