import FictionetStack.Groups.error_taken

/-! # DeliverIpPacket readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem deliver_ip_packet_eq
  {U : Type _} (UpperInst : Upper U)
  (ip : fictionet_layer_ip.Ip (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (upper : U) (now : Std.U64)
  (packet : fictionet_interface_packets.ToIp (Slice Std.U8)) :

  deliver_ip_packet UpperInst ip upper now packet =
    ((do
      let (a, ip1) ←
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          ip now packet
      match a with
      | fictionet_core.layer.Arrival.Done => ok (none, ip1, upper)
      | fictionet_core.layer.Arrival.Up handed =>
        let error ← is_error handed
        let (o, upper1) ← UpperInst.arrive upper now handed
        match o with
        | none =>
          if error
          then
            let (ip2, upper2) ← error_taken UpperInst ip1 upper1 now
            ok (none, ip2, upper2)
          else ok (none, ip1, upper1)
        | some why =>
          let ip2 ←
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
              ip1 now why
          ok (none, ip2, upper1)
      | fictionet_core.layer.Arrival.Held =>
        let (ip2, upper1) ← deliver_ip_held UpperInst ip1 upper now
        ok (none, ip2, upper1)
      | fictionet_core.layer.Arrival.Refused why => ok (some why, ip1, upper)
    ) : Result ((Option fictionet_interface_packets.Taken) × (fictionet_layer_ip.Ip
    (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize) (Array
    fictionet_layer_ip.Cidr6 4#usize) (Array fictionet_layer_ip.routes.Route4
    8#usize) (Array fictionet_layer_ip.routes.Route6 8#usize) (Array
    fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
    fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
    fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
    61#usize)) × U)) := rfl

end StackEffect
