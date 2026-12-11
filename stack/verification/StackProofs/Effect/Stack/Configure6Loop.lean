import FictionetStack.Groups.Stack_configure6_loop

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem configure6_loop_eq
  (a : Array fictionet_layer_ip.Cidr6 8#usize) (i : Std.Usize)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize))
  (host : fictionet_layer_ip.Host (IpArena R MB) (Array fictionet_layer_ip.Cidr4
  4#usize) (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 MB) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (i1 : Std.Usize) :
    Stack.configure6_loop a i link host i1 = (do
  if i1 < i
  then
    let cidr ← Array.index_usize a i1
    let o ←
      fictionet_layer_link.discovery.Link.report
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link cidr.address
    let assigned ←
      match o with
      | none => ok false
      | some ar =>
        match ar with
        | fictionet_interface_packets.AddressReport.Assigned _ => ok true
        | fictionet_interface_packets.AddressReport.Duplicate _ _ => ok false
        | fictionet_interface_packets.AddressReport.Deprecated _ => ok false
        | fictionet_interface_packets.AddressReport.Preferred _ => ok false
        | fictionet_interface_packets.AddressReport.Invalid _ => ok false
    let host1 ←
      if assigned
      then
        do
        let (_, host2) ←
          fictionet_layer_ip.Host.add6
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            host cidr
        ok host2
      else ok host
    let i2 ← i1 + 1#usize
    Stack.configure6_loop a i link host1 i2
  else ok host
  ) := by
  exact Stack.configure6_loop.eq_def a i link host i1

end StackEffect
