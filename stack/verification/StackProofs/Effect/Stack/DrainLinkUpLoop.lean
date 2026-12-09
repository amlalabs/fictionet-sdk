import FictionetStack.Groups.Stack_drain_link_up_loop

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem drain_link_up_loop_eq
  (l : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize))
  (i : fictionet_layer_ip.Ip IpArena (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 7280#usize) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 3000#usize) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (b : Bool) (now : Std.U64) (done1 : Bool) :
    Stack.drain_link_up_loop l i b now done1 = (do
  if done1
  then ok (l, i, b)
  else
    let (p, l1) ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l now
    match p with
    | fictionet_core.layer.Pulled.Up record =>
      let b1 ← link_notice_is_unreachable record
      let (is_done, i1) ← deliver_link_up_notice i now record
      massert is_done
      Stack.drain_link_up_loop l1 i1 (b || b1) now done1
    | fictionet_core.layer.Pulled.Taken =>
      Stack.drain_link_up_loop l1 i b now true
    | fictionet_core.layer.Pulled.Nothing =>
      Stack.drain_link_up_loop l1 i b now true
  ) := by
  exact Stack.drain_link_up_loop.eq_def l i b now done1

end StackEffect
