import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame

/-! The native packet arrival frame for capacity-aware IPv6 addressing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Packet receipt commutes with the reached IPv6 address configuration
and capacity fields, including the conditional native route clocks of IPv4 and IPv6. -/
theorem ip_takes_packet_arrive_sixLim
    (s : StackDriven.IpState R MB) (now : U64)
    (packet : fictionet_interface_packets.IpInput (Slice U8)) (six : Configured6) (limit : Usize × Usize) :
    (ipTakes R MB).arrive (withSixLimIp s six limit) now (.Packet packet) =
      Std.bind ((ipTakes R MB).arrive s now (.Packet packet))
        (fun result => ok (result.1, withSixLimIp result.2 six limit)) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  cases packet <;> frame_steps [host_set_now_sixLim, v4_arrive_sixLim, v6_arrive_sixLim]
  · rename_i payload link clock present host
    exact v4_arrive_sixLim (ipMem R MB) { s with host := host } clock link payload six limit
  · cases s
    rfl
  · rename_i payload multicast clock present host link
    exact v6_arrive_sixLim (ipMem R MB) { s with host := host } clock link payload six limit
  · cases s
    rfl

end StackGlue.Poll
