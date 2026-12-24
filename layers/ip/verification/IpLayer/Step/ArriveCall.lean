import IpLayer.Step.V4.Arrive
import IpLayer.Step.V6.Arrive

/-! # What the arrival of a packet runs when the host has no routes of its own -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem arrive_ipv4 (none_ : ip.host.routes4_len = 0#usize) (now : U64) (p : Slice U8)
    (link : fictionet_interface_packets.LinkCast) :
    (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now (.Packet (.Ipv4 p link)) = v4.arrive mem ip (Machines.callNow now) link p := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Packet (.Ipv4 p link)) = _
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  have empty : (ip.host.routes4_len != 0#usize) = false := by rw [none_]; decide
  simp only [Machines.call_time_eq, empty, Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem arrive_ipv6 (none_ : ip.host.routes6_len = 0#usize) (now : U64) (p : Slice U8) (group : Bool) :
    (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now (.Packet (.Ipv6 p group)) =
        v6.arrive mem ip (Machines.callNow now) (if group then .Multicast else .Unicast) p := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Packet (.Ipv6 p group)) = _
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  have empty : (ip.host.routes6_len != 0#usize) = false := by rw [none_]; decide
  have cast : cast6 group = ok (if group then .Multicast else .Unicast) := by unfold cast6; cases group <;> rfl
  simp only [Machines.call_time_eq, empty, Bool.false_eq_true, ↓reduceIte, bind_ok, cast]

end IpLayerTop
