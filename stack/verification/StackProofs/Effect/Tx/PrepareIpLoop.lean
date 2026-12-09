import FictionetStack.Groups.tx_Stack_prepare_ip_loop

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem prepare_ip_loop_eq
  (now : Std.U64)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize))
  (ip : fictionet_layer_ip.Ip IpArena (Array fictionet_layer_ip.Cidr4 4#usize)
  (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 7280#usize) (Array
  fictionet_layer_ip.icmp.Message 2#usize) (Array Std.U8 3000#usize) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize)) (result : Option tx.IpStep) (done1 : Bool) :
    tx.Stack.prepare_ip_loop now link ip result done1 = (do
  if done1
  then ok (link, ip, result)
  else
    let (o, ip1) ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        ip now
    match o with
    | none => tx.Stack.prepare_ip_loop now link ip1 result true
    | some unit =>
      let s ←
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link unit.requested
      match s with
      | fictionet_core.layer.Sending.Now link_hdr =>
        let total ← link_hdr.len + unit.len
        if total < link_hdr.least
        then
          tx.Stack.prepare_ip_loop now link ip1 (some (tx.IpStep.Emit
            {
              link_len := link_hdr.len,
              total,
              frame_len := link_hdr.least,
              request := unit.requested
            })) true
        else
          tx.Stack.prepare_ip_loop now link ip1 (some (tx.IpStep.Emit
            {
              link_len := link_hdr.len,
              total,
              frame_len := total,
              request := unit.requested
            })) true
      | fictionet_core.layer.Sending.Later =>
        let link1 ←
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            link now unit.requested
        tx.Stack.prepare_ip_loop now link1 ip1 (some tx.IpStep.DrainLink) true
      | fictionet_core.layer.Sending.Never why =>
        let ip2 ←
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
            IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
            ip1 now why
        tx.Stack.prepare_ip_loop now link ip2 result done1
  ) := by
  exact tx.Stack.prepare_ip_loop.eq_def now link ip result done1

end StackEffect.Tx
