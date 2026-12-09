import FictionetStack.Groups.tx_Stack_ip_head_waits_on_link

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem ip_head_waits_on_link_eq (self : Stack) :
    tx.Stack.ip_head_waits_on_link self = (do
  let o ←
    fictionet_layer_ip.icmp.Icmp.front
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      self.ip.host.icmp
  match o with
  | none => ok false
  | some head =>
    let i ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link
    if i = core.num.U64.MAX
    then ok false
    else
      let s ←
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          self.link head.requested
      match s with
      | fictionet_core.layer.Sending.Now _ => ok false
      | fictionet_core.layer.Sending.Later =>
        fictionet_layer_link.Link.resolving
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          self.link head.requested.next_hop
      | fictionet_core.layer.Sending.Never _ => ok false

/-- [fictionet_stack::{fictionet_stack::Stack}::lower_wake]:
    Source: 'stack/src/lib.rs'
    Visibility: public -/
  ) := by
  rfl

end StackEffect.Tx
