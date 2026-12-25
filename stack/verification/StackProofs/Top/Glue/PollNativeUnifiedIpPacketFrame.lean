import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame

/-! The native IPv4 packet arrival frame for capacity-aware IPv6 addressing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IPv4 packet receipt commutes with the reached IPv6 address configuration
and capacity fields, including the conditional native route clock. -/
theorem ip_takes_packet_arrive_sixLim
    (s : StackDriven.IpState R MB) (now : U64)
    (payload : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (six : Configured6) (limit : Usize × Usize) :
    (ipTakes R MB).arrive (withSixLimIp s six limit) now (.Packet (.Ipv4 payload link)) =
      Std.bind ((ipTakes R MB).arrive s now (.Packet (.Ipv4 payload link)))
        (fun result => ok (result.1, withSixLimIp result.2 six limit)) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  frame_steps [host_set_now_sixLim, v4_arrive_sixLim]
  · rename_i clock present host
    exact v4_arrive_sixLim (ipMem R MB) { s with host := host } clock link payload six limit
  · cases s
    rfl

end StackGlue.Poll
