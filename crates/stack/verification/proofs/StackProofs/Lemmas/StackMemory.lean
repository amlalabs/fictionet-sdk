import FictionetStack.Groups.error_taken

/-! # Stack storage aliases -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackEffect

abbrev StackIp (R MB : Usize) :=
  fictionet_layer_ip.Ip (IpArena R MB)
    (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize)
    (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize)
    (Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Array U8 R)
    (Array fictionet_layer_ip.icmp.Message 16#usize)
    (Array U8 MB)
    (Array fictionet_layer_ip.PathMtu4 61#usize)
    (Array fictionet_layer_ip.Pmtu6 61#usize)

abbrev stackMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

end StackEffect
