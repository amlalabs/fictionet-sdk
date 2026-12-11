import FictionetStack.Groups.error_taken

/-! # TakeLinkHeld readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem take_link_held_eq
  {U : Type _} (UpperInst : Upper U)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize))
  (ip : fictionet_layer_ip.Ip (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (upper : U) (now : Std.U64) :

  take_link_held UpperInst link ip upper now =
    ((do
      let o ←
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.held
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link
      match o with
      | none => ok (none, ip, upper)
      | some packet =>
        let (o1, ip1, upper1) ← deliver_ip_packet UpperInst ip upper now packet
        match o1 with
        | none => ok (none, ip1, upper1)
        | some why =>
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.held_refused
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            link why
          ok (some (), ip1, upper1)
    ) : Result ((Option Unit) × (fictionet_layer_ip.Ip (IpArena R MB) (Array
    fictionet_layer_ip.Cidr4 4#usize) (Array fictionet_layer_ip.Cidr6 4#usize)
    (Array fictionet_layer_ip.routes.Route4 8#usize) (Array
    fictionet_layer_ip.routes.Route6 8#usize) (Array
    fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
    fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
    fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
    61#usize)) × U)) := rfl

end StackEffect
