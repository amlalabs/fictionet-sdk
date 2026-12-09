import FictionetStack.Groups.tx_Stack_tx_ip_header

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem tx_ip_header_eq
  (self : Stack) (request : fictionet_interface_datagrams.IpSend Std.U32 Unit) :
    tx.Stack.tx_ip_header self request = (do
  let s ←
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      self.ip request
  match s with
  | fictionet_core.layer.Sending.Now h =>
    let b ←
      fictionet_layer_link.Link.supports_family
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link h.requested.next_hop
    if b
    then ok s
    else
      ok (fictionet_core.layer.Sending.Never
        fictionet_interface_datagrams.SendRefusal.LocalNetwork)
  | fictionet_core.layer.Sending.Later => ok fictionet_core.layer.Sending.Later
  | fictionet_core.layer.Sending.Never _ => ok s
  ) := by
  rfl

end StackEffect.Tx
