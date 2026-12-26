import FictionetStack.Groups.IpArena_Insts_Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
import FictionetLayerIp.Groups.routes_ROUTES
import FictionetLayerLink.Groups.memory_Arrays

open Aeneas Aeneas.Std
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

/-- The link's memory instance as the stack holds it. -/
abbrev linkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- IP's memory instance as the stack holds it. -/
abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

end StackEffect.Tx
