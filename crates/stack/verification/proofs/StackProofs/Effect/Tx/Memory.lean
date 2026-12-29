import FictionetStack.Groups.IpArena_Insts_Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661
import FictionetLayerIp.Groups.routes_ROUTES

open Aeneas Aeneas.Std
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

/-- IP's memory instance as the stack holds it. -/
abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

end StackEffect.Tx
