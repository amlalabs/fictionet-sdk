import FictionetStack.Groups.Stack_deliver_held

/-! # Held delivery sequencing
The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem deliver_held_eq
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

  Stack.deliver_held UpperInst link ip upper now =
    ((do
      let (refused, ip1, upper1) ← take_link_held UpperInst link ip upper now
      let link1 ←
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerHoldsTuple.release
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link now refused
      ok (link1, ip1, upper1)
    ) : Result ((fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
    Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
    fictionet_layer_link.nd.Own 4#usize) (Array
    fictionet_layer_link.nd.Neighbour6 8#usize) (Array
    fictionet_layer_link.nd.Router6 2#usize) (Array
    fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed
    8#usize) (Array fictionet_layer_link.OwedUp 32#usize)) ×
    (fictionet_layer_ip.Ip (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize) (Array
    fictionet_layer_ip.routes.Route4 8#usize) (Array
    fictionet_layer_ip.routes.Route6 8#usize) (Array
    fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
    fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
    fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
    61#usize)) × U)) := rfl

end StackEffect
